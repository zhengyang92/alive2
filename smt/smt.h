#pragma once

// Copyright (c) 2018-present The Alive2 Authors.
// Distributed under the MIT license that can be found in the LICENSE file.

#include <cstdint>
#include <string>

namespace smt {

struct smt_initializer {
  smt_initializer();
  ~smt_initializer();
  void reset();

private:
  void init();
  void destroy();
};


void set_query_timeout(std::string ms);
const char* get_query_timeout();
void set_random_seed(std::string seed);
const char *get_random_seed();

// Use the cvc5 binary at `path` as a second solver; an empty path turns it
// off. It is asked when Z3 gives up on a query, or, with `always`, before Z3
// is asked at all. Queries that cvc5 cannot answer are left to Z3.
void set_cvc5(std::string path, bool always = false);
const std::string& get_cvc5_path();
bool cvc5_goes_first();

void set_memory_limit(uint64_t limit);
bool hit_memory_limit();
bool hit_half_memory_limit();

void start_logging(const char *path = "z3_log.txt");

}
