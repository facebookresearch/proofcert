/*
 * Copyright (c) 2026 Meta Platforms, Inc. and affiliates.
 * SPDX-License-Identifier: Apache-2.0
 *
 * Licensed under the Apache License, Version 2.0 (the "License");
 * you may not use this file except in compliance with the License.
 * You may obtain a copy of the License at
 *
 *     http://www.apache.org/licenses/LICENSE-2.0
 *
 * Unless required by applicable law or agreed to in writing, software
 * distributed under the License is distributed on an "AS IS" BASIS,
 * WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
 * See the License for the specific language governing permissions and
 * limitations under the License.
 */

/* Bit count of a byte through a constant lookup table: a library function
   that reads a `static const` global (the any-client form with library
   global variables, verifier/docs/calldag/ANY_CLIENT.md, section
   "Library global variables").  One side effect per statement (SafeC).
   Proofs: verifier/SafeCompCert/Testing/CDPopcount{WP,Transfer,Csem,CsemRun}.lean
   and CDPopcountAny*.lean. */

/* nibble_bits[i] is the number of 1 bits of i, for 0 <= i < 16. */
static const int nibble_bits[16] = { 0, 1, 1, 2, 1, 2, 2, 3, 1, 2, 2, 3, 2, 3, 3, 4 };

/* The number of 1 bits of x, for 0 <= x < 256: the bits of its two
   hexadecimal digits, read from the table. */
int popcount8(int x) {
  int hi = nibble_bits[x / 16];
  int lo = nibble_bits[x % 16];
  return hi + lo;
}

/* Returns 0 iff popcount8(165) = 4 (165 = 0xA5). */
int main(void) {
  int r = popcount8(165);
  if (r != 4) return 1;
  return 0;
}
