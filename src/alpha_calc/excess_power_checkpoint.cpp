#include "excess_power_checkpoint.hpp"
#include "calculation_logger.hpp" // logs_dir
#include "calc_trace.hpp"
#include "../misc.hpp" // ensure_dir_exists

#include <cstdio> // std::remove
#include <fstream>
#include <iterator>
#include <string>
#include <vector>
#include <boost/multiprecision/cpp_int.hpp>

using std::ifstream;
using std::ofstream;
using std::string;
using std::vector;

namespace {
    // Bump this if the on-disk layout ever changes, so an old checkpoint from a previous binary
    // is rejected outright (via try_load's magic check) instead of misread.
    constexpr uint32_t MAGIC = 0x45504331; // "EPC1"

    template <typename T>
    void write_pod(ofstream& f, const T& value) {
        f.write(reinterpret_cast<const char*>(&value), sizeof(T));
    }

    template <typename T>
    bool read_pod(ifstream& f, T& value) {
        f.read(reinterpret_cast<char*>(&value), sizeof(T));
        return (bool)f;
    }

    template <typename T>
    void write_vector(ofstream& f, const vector<T>& v) {
        write_pod(f, (uint32_t)v.size());
        if (!v.empty()) f.write(reinterpret_cast<const char*>(v.data()), (std::streamsize)(v.size() * sizeof(T)));
    }

    template <typename T>
    bool read_vector(ifstream& f, vector<T>& v) {
        uint32_t n;
        if (!read_pod(f, n)) return false;
        v.resize(n);
        if (n > 0) f.read(reinterpret_cast<char*>(v.data()), (std::streamsize)(n * sizeof(T)));
        return (bool)f;
    }

    void write_cpp_int(ofstream& f, const cpp_int& value) {
        vector<unsigned char> bytes;
        boost::multiprecision::export_bits(value, std::back_inserter(bytes), 8);
        write_vector(f, bytes);
    }

    bool read_cpp_int(ifstream& f, cpp_int& value) {
        vector<unsigned char> bytes;
        if (!read_vector(f, bytes)) return false;
        value = 0;
        if (!bytes.empty()) boost::multiprecision::import_bits(value, bytes.begin(), bytes.end());
        return true;
    }
}

string excess_power_checkpoint::file_path(uint16_t p) {
    return logs_dir + "/excess_power_checkpoint_" + std::to_string(p) + ".bin";
}

void excess_power_checkpoint::save() const {
    ensure_dir_exists(logs_dir);
    const string path = file_path(p);
    ofstream f(path, std::ios::binary | std::ios::trunc);
    if (!f.is_open()) {
        // Best-effort: a failed checkpoint save shouldn't take down the calculation, just
        // means this particular save is lost (the next periodic save gets another chance).
        calc_trace::log("excess_power_checkpoint: failed to open " + path + " for writing, skipping this save");
        return;
    }
    write_pod(f, MAGIC);
    write_pod(f, p);
    write_pod(f, excess_trying);
    write_vector(f, q_components);
    write_pod(f, term_count);
    write_cpp_int(f, testpow);
    write_vector(f, alpha_terms);
    write_pod(f, (uint64_t)ip1);
    write_pod(f, result.capacity_bits);
    if (result.word_count > 0) {
        f.write(reinterpret_cast<const char*>(result.words), (std::streamsize)(result.word_count * sizeof(uint64_t)));
    }
}

bool excess_power_checkpoint::try_load(uint16_t p, excess_power_checkpoint& out) {
    ifstream f(file_path(p), std::ios::binary);
    if (!f.is_open()) return false;

    uint32_t magic;
    if (!read_pod(f, magic) || magic != MAGIC) return false;
    if (!read_pod(f, out.p) || out.p != p) return false;
    if (!read_pod(f, out.excess_trying)) return false;
    if (!read_vector(f, out.q_components)) return false;
    if (!read_pod(f, out.term_count)) return false;
    if (!read_cpp_int(f, out.testpow)) return false;
    if (!read_vector(f, out.alpha_terms)) return false;
    uint64_t ip1_wide;
    if (!read_pod(f, ip1_wide)) return false;
    out.ip1 = (size_t)ip1_wide;
    uint32_t capacity_bits;
    if (!read_pod(f, capacity_bits)) return false;
    out.result = term_array(capacity_bits); // zero-initialized, correctly sized from capacity_bits
    if (out.result.word_count > 0) {
        f.read(reinterpret_cast<char*>(out.result.words), (std::streamsize)(out.result.word_count * sizeof(uint64_t)));
        if (!f) return false;
    }
    out.result.bit_count = out.result.recompute_bit_count();
    return true;
}

void excess_power_checkpoint::remove(uint16_t p) {
    std::remove(file_path(p).c_str());
}
