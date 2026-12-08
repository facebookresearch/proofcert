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

/* Insertion sort, after LeanifiedHL/Lang/CallDag/InsertionSort_Modular.lean
   (procedures `insertAt` and `main`), as realistic C: the array is passed as
   pointer + length instead of the globals `a`, `n`; the procedure-local
   variables are C locals.  One side effect per statement (SafeC).
   Proofs: verifier/SafeCompCert/Testing/CDInsertionSort{WP,Csem,CsemRun}.lean,
   doc: verifier/docs/calldag/InsertionSort.md. */

/* Shifts a[i] left into place within a[0..i]: the entries of a[0..i) larger
   than it move one slot right, and it fills the gap.  The guard reads a[j]
   only once j >= 0 is known. */
void insert_at(int *a, int i) {
  int key = a[i];
  int j = i - 1;
  while (j >= 0 && a[j] > key) {
    a[j + 1] = a[j];
    j = j - 1;
  }
  a[j + 1] = key;
}

/* Sorts a[0..n) in non-decreasing order, in place: inserts each of a[1], ...,
   a[n-1] in turn into the sorted prefix before it. */
void insertion_sort(int *a, int n) {
  int i;
  for (i = 1; i < n; i++) {
    insert_at(a, i);
  }
}

static int arr[6] = { 5, 2, 9, 1, 5, 3 };

/* Sorts a small array; returns 0 iff the result is [1, 2, 3, 5, 5, 9]. */
int main(void) {
  insertion_sort(arr, 6);
  if (arr[0] != 1 || arr[1] != 2 || arr[2] != 3) return 1;
  if (arr[3] != 5 || arr[4] != 5 || arr[5] != 9) return 1;
  return 0;
}
