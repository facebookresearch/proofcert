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

/* Selection sort, after LeanifiedHL/Lang/CallDag/SelectionSort_Modular.lean
   (procedures `swap`, `findMin`, `main`), as realistic C: the array is passed
   as pointer + length instead of the globals `a`, `n`; `findMin` returns the
   index instead of writing the global scratch `mn`.  One side effect per
   statement (SafeC).
   Proofs: verifier/SafeCompCert/Testing/CDSelectionSort{WP,Csem,CsemRun}.lean,
   doc: verifier/docs/calldag/SelectionSort.md. */

/* Exchanges a[i] and a[j]. */
void swap(int *a, int i, int j) {
  int t = a[i];
  a[i] = a[j];
  a[j] = t;
}

/* The index of the first least entry of a[i..n) (i < n). */
int find_min(const int *a, int n, int i) {
  int mn = i;
  int j;
  for (j = i + 1; j < n; j++) {
    if (a[j] < a[mn]) mn = j;
  }
  return mn;
}

/* Sorts a[0..n) in non-decreasing order, in place: for each position i from
   left to right, moves a least entry of the unsorted suffix a[i..n) to a[i]. */
void selection_sort(int *a, int n) {
  int i;
  int mn;
  for (i = 0; i < n; i++) {
    mn = find_min(a, n, i);
    swap(a, i, mn);
  }
}

static int arr[6] = { 5, 2, 9, 1, 5, 3 };

/* Sorts a small array; returns 0 iff the result is [1, 2, 3, 5, 5, 9]. */
int main(void) {
  selection_sort(arr, 6);
  if (arr[0] != 1 || arr[1] != 2 || arr[2] != 3) return 1;
  if (arr[3] != 5 || arr[4] != 5 || arr[5] != 9) return 1;
  return 0;
}
