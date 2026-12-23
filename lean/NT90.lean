/-
Theorem 1 and Corollary 2 of "Symmetric additive 2-bases with range (2/7)k^2".

For integers h ≥ 1 and q ≥ 0, with s = 8h+1, A = 8h²+16h+1 and m = 2A+qs, the set
B = P ∪ {A+js : 0 ≤ j ≤ q} ∪ (m - P), where P = P_G(h) is the preamble of equation (1),
satisfies B = m - B, |B| = 16h+3+q and B + B = [0,2m].

The proof follows Sections 2-5 of the paper: the stride argument of Lemma 6, with the
conditions (C0), (C1), (C2) checked by the case tables of Lemmas 7, 8, 9.
-/
import Mathlib

namespace NT90

open Finset
open scoped Pointwise

set_option linter.unusedVariables false

/-! ## Definitions -/

/-- The top `A = 8h² + 16h + 1 = (h+1)s + 7h` of the preamble, `s = 8h+1`. -/
def A (h : ℤ) : ℤ := 8 * h ^ 2 + 16 * h + 1

/-- The preamble `P_G(h)` of equation (1): the intervals `V₁ = [0,2h-1]`, `V₂ = [4h-1,6h-1]`,
the element `A`, and `αᵢ = 2h-1+i(s+1)`, `βᵢ = 4h-1+i(s-1)`, `γᵢ = 6h-1+i(s+1)`,
`δᵢ = (i+1)(s-1)` for `0 ≤ i ≤ h`, where `s = 8h+1`. -/
def P (h : ℤ) : Finset ℤ :=
  Icc 0 (2 * h - 1) ∪ Icc (4 * h - 1) (6 * h - 1) ∪ {A h} ∪
    (Icc 0 h).biUnion fun i =>
      {2 * h - 1 + i * (8 * h + 2), 4 * h - 1 + i * (8 * h),
        6 * h - 1 + i * (8 * h + 2), (i + 1) * (8 * h)}

/-- The largest element `m = 2A + qs`. -/
def m (h q : ℤ) : ℤ := 2 * A h + q * (8 * h + 1)

/-- The set `B_G(h,q) = P ∪ {A + js : 0 ≤ j ≤ q} ∪ (m - P)`. -/
def B (h q : ℤ) : Finset ℤ :=
  P h ∪ (Icc 0 q).image (fun j => A h + j * (8 * h + 1)) ∪ (P h).image (fun p => m h q - p)

/-- The profile `λ(c)` of equation (3): the level of the element of `P \ {A}` in column `c`. -/
def lam (h c : ℤ) : ℤ :=
  if c ≤ 2 * h - 1 then 0
  else if c ≤ 3 * h - 1 then c - 2 * h + 1
  else if c ≤ 4 * h - 1 then 4 * h - 1 - c
  else if c ≤ 6 * h - 1 then 0
  else if c ≤ 7 * h - 1 then c - 6 * h + 1
  else 8 * h - c

/-! ## Membership in the preamble (Table 1) -/

theorem mem_P {h x : ℤ} : x ∈ P h ↔
    (0 ≤ x ∧ x ≤ 2 * h - 1) ∨ (4 * h - 1 ≤ x ∧ x ≤ 6 * h - 1) ∨ x = A h ∨
    ∃ i, 0 ≤ i ∧ i ≤ h ∧ (x = 2 * h - 1 + i * (8 * h + 2) ∨ x = 4 * h - 1 + i * (8 * h) ∨
      x = 6 * h - 1 + i * (8 * h + 2) ∨ x = (i + 1) * (8 * h)) := by
  simp only [P, mem_union, mem_Icc, mem_singleton, mem_biUnion, mem_insert]
  constructor
  · rintro (((h1 | h1) | h1) | ⟨i, ⟨h0, h1⟩, h2⟩)
    · exact Or.inl h1
    · exact Or.inr (Or.inl h1)
    · exact Or.inr (Or.inr (Or.inl h1))
    · exact Or.inr (Or.inr (Or.inr ⟨i, h0, h1, h2⟩))
  · rintro (h1 | h1 | h1 | ⟨i, h0, h1, h2⟩)
    · exact Or.inl (Or.inl (Or.inl h1))
    · exact Or.inl (Or.inl (Or.inr h1))
    · exact Or.inl (Or.inr h1)
    · exact Or.inr ⟨i, ⟨h0, h1⟩, h2⟩

theorem memV1 {h x : ℤ} (h0 : 0 ≤ x) (h1 : x ≤ 2 * h - 1) : x ∈ P h :=
  mem_P.2 (Or.inl ⟨h0, h1⟩)

theorem memV2 {h x : ℤ} (h0 : 4 * h - 1 ≤ x) (h1 : x ≤ 6 * h - 1) : x ∈ P h :=
  mem_P.2 (Or.inr (Or.inl ⟨h0, h1⟩))

theorem memA {h : ℤ} : A h ∈ P h := mem_P.2 (Or.inr (Or.inr (Or.inl rfl)))

theorem memα {h x : ℤ} (i : ℤ) (h0 : 0 ≤ i) (h1 : i ≤ h) (hx : x = 2 * h - 1 + i * (8 * h + 2)) :
    x ∈ P h := mem_P.2 (Or.inr (Or.inr (Or.inr ⟨i, h0, h1, Or.inl hx⟩)))

theorem memβ {h x : ℤ} (i : ℤ) (h0 : 0 ≤ i) (h1 : i ≤ h) (hx : x = 4 * h - 1 + i * (8 * h)) :
    x ∈ P h := mem_P.2 (Or.inr (Or.inr (Or.inr ⟨i, h0, h1, Or.inr (Or.inl hx)⟩)))

theorem memγ {h x : ℤ} (i : ℤ) (h0 : 0 ≤ i) (h1 : i ≤ h) (hx : x = 6 * h - 1 + i * (8 * h + 2)) :
    x ∈ P h := mem_P.2 (Or.inr (Or.inr (Or.inr ⟨i, h0, h1, Or.inr (Or.inr (Or.inl hx))⟩)))

theorem memδ {h x : ℤ} (i : ℤ) (h0 : 0 ≤ i) (h1 : i ≤ h) (hx : x = (i + 1) * (8 * h)) :
    x ∈ P h := mem_P.2 (Or.inr (Or.inr (Or.inr ⟨i, h0, h1, Or.inr (Or.inr (Or.inr hx))⟩)))

/-! ## Condition (C0): Lemma 7 and Table 2 -/

/-- Every `ℓs + c` with `0 ≤ c ≤ 8h` and `ℓ ≤ h`, or `ℓ = h+1` and `c ≤ 7h-1`, is a sum of two
elements of `P`.  The cases are level 0 and the rows (a)-(h) of Table 2. -/
theorem C0_level {h : ℤ} (hh : 1 ≤ h) {l c : ℤ} (hl0 : 0 ≤ l) (hc0 : 0 ≤ c) (hc1 : c ≤ 8 * h)
    (hl : l ≤ h ∨ (l = h + 1 ∧ c ≤ 7 * h - 1)) :
    ∃ a ∈ P h, ∃ b ∈ P h, a + b = l * (8 * h + 1) + c := by
  rcases (by omega : l = 0 ∨ 1 ≤ l) with rfl | hl1
  · -- level 0: V₁+V₁, V₁+V₂, V₂+V₂
    rcases (by omega : c ≤ 2 * h - 1 ∨ (2 * h ≤ c ∧ c ≤ 4 * h - 2) ∨
        (4 * h - 1 ≤ c ∧ c ≤ 6 * h - 1) ∨ (6 * h ≤ c ∧ c ≤ 8 * h - 2) ∨ 8 * h - 1 ≤ c)
      with h1 | h1 | h1 | h1 | h1
    · exact ⟨0, memV1 (by omega) (by omega), c, memV1 (by omega) (by omega), by ring⟩
    · exact ⟨2 * h - 1, memV1 (by omega) (by omega), c - 2 * h + 1,
        memV1 (by omega) (by omega), by ring⟩
    · exact ⟨0, memV1 (by omega) (by omega), c, memV2 (by omega) (by omega), by ring⟩
    · exact ⟨2 * h - 1, memV1 (by omega) (by omega), c - 2 * h + 1,
        memV2 (by omega) (by omega), by ring⟩
    · exact ⟨4 * h - 1, memV2 (by omega) (by omega), c - 4 * h + 1,
        memV2 (by omega) (by omega), by ring⟩
  · rcases (by omega : c ≤ 2 * h - 1 - l ∨ (3 ≤ l ∧ 2 * h - l ≤ c ∧ c ≤ 2 * h + l - 5) ∨
        (2 * h - 4 + l ≤ c ∧ c ≤ 4 * h - 4 + l) ∨ (4 * h - 1 - l ≤ c ∧ c ≤ 6 * h - 1 - l) ∨
        (2 ≤ l ∧ 6 * h - l ≤ c ∧ c ≤ 6 * h - 3 + l) ∨
        (l ≤ h ∧ 6 * h - 2 + l ≤ c ∧ c ≤ 8 * h - 2 + l) ∨ (l = 1 ∧ c = 8 * h) ∨
        (l = h + 1 ∧ c = 7 * h - 1))
      with h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1
    · -- (a) δ_{ℓ-1} + v, v = c + ℓ ∈ V₁
      exact ⟨l * (8 * h), memδ (l - 1) (by omega) (by omega) (by ring), c + l,
        memV1 (by omega) (by omega), by ring⟩
    · -- (b)
      rcases Int.emod_two_eq_zero_or_one (c + l) with hp | hp
      · -- β_i + γ_{ℓ-1-i}, c = 2h-4+ℓ-2i
        obtain ⟨i, hi⟩ : ∃ i : ℤ, c = 2 * h - 4 + l - 2 * i := ⟨(2 * h - 4 + l - c) / 2, by omega⟩
        subst hi
        exact ⟨4 * h - 1 + i * (8 * h), memβ i (by omega) (by omega) rfl,
          6 * h - 1 + (l - 1 - i) * (8 * h + 2), memγ (l - 1 - i) (by omega) (by omega) rfl,
          by ring⟩
      · -- α_i + δ_{ℓ-1-i}, c = 2h-1-ℓ+2i
        obtain ⟨i, hi⟩ : ∃ i : ℤ, c = 2 * h - 1 - l + 2 * i := ⟨(c + l + 1 - 2 * h) / 2, by omega⟩
        subst hi
        exact ⟨2 * h - 1 + i * (8 * h + 2), memα i (by omega) (by omega) rfl,
          (l - i) * (8 * h), memδ (l - 1 - i) (by omega) (by omega) (by ring), by ring⟩
    · -- (c) γ_{ℓ-1} + v, v = c+2h+3-ℓ ∈ V₂
      exact ⟨6 * h - 1 + (l - 1) * (8 * h + 2), memγ (l - 1) (by omega) (by omega) rfl,
        c + 2 * h + 3 - l, memV2 (by omega) (by omega), by ring⟩
    · -- (d) δ_{ℓ-1} + v, v = c + ℓ ∈ V₂
      exact ⟨l * (8 * h), memδ (l - 1) (by omega) (by omega) (by ring), c + l,
        memV2 (by omega) (by omega), by ring⟩
    · -- (e)
      rcases Int.emod_two_eq_zero_or_one (c + l) with hp | hp
      · -- α_i + β_{ℓ-i}, c = 6h-2-ℓ+2i
        obtain ⟨i, hi⟩ : ∃ i : ℤ, c = 6 * h - 2 - l + 2 * i := ⟨(c + l + 2 - 6 * h) / 2, by omega⟩
        subst hi
        exact ⟨2 * h - 1 + i * (8 * h + 2), memα i (by omega) (by omega) rfl,
          4 * h - 1 + (l - i) * (8 * h), memβ (l - i) (by omega) (by omega) rfl, by ring⟩
      · -- γ_i + δ_{ℓ-1-i}, c = 6h-1-ℓ+2i
        obtain ⟨i, hi⟩ : ∃ i : ℤ, c = 6 * h - 1 - l + 2 * i := ⟨(c + l + 1 - 6 * h) / 2, by omega⟩
        subst hi
        exact ⟨6 * h - 1 + i * (8 * h + 2), memγ i (by omega) (by omega) rfl,
          (l - i) * (8 * h), memδ (l - 1 - i) (by omega) (by omega) (by ring), by ring⟩
    · -- (f) α_ℓ + v, v = c-2h+1-ℓ ∈ V₂
      exact ⟨2 * h - 1 + l * (8 * h + 2), memα l (by omega) (by omega) rfl,
        c - 2 * h + 1 - l, memV2 (by omega) (by omega), by ring⟩
    · -- (g) δ₁ + 1
      obtain ⟨rfl, rfl⟩ := h1
      exact ⟨2 * (8 * h), memδ 1 (by omega) (by omega) (by ring), 1,
        memV1 (by omega) (by omega), by ring⟩
    · -- (h) δ_h + δ₀
      obtain ⟨rfl, rfl⟩ := h1
      exact ⟨(h + 1) * (8 * h), memδ h (by omega) (by omega) rfl, 8 * h,
        memδ 0 (by omega) (by omega) (by ring), by ring⟩

/-- (C0): `[0, A-1] ⊆ P + P`. -/
theorem C0 {h : ℤ} (hh : 1 ≤ h) {x : ℤ} (hx0 : 0 ≤ x) (hx : x < A h) :
    ∃ a ∈ P h, ∃ b ∈ P h, a + b = x := by
  have hs : (0 : ℤ) < 8 * h + 1 := by omega
  have e := Int.emod_add_mul_ediv x (8 * h + 1)
  have c0 := Int.emod_nonneg x hs.ne'
  have c1 := Int.emod_lt_of_pos x hs
  have l0 : 0 ≤ x / (8 * h + 1) := Int.ediv_nonneg hx0 hs.le
  generalize x / (8 * h + 1) = l at *
  generalize x % (8 * h + 1) = c at *
  unfold A at hx
  have hl : l ≤ h + 1 := by
    by_contra hc
    have h2 : h + 2 ≤ l := by omega
    nlinarith [mul_le_mul_of_nonneg_left h2 hs.le]
  have hl' : l ≤ h ∨ (l = h + 1 ∧ c ≤ 7 * h - 1) := by
    rcases (by omega : l ≤ h ∨ l = h + 1) with h1 | h1
    · exact Or.inl h1
    · refine Or.inr ⟨h1, ?_⟩
      subst h1
      nlinarith
  obtain ⟨a, ha, b, hb, hab⟩ := C0_level hh l0 c0 (by omega) hl'
  exact ⟨a, ha, b, hb, by rw [hab]; linarith⟩

/-! ## Condition (C1): Lemma 8 and Table 3 -/

/-- Region `T₁` (under the first tent): `c = 3h-1+u`, `|u| ≤ h-1`, `0 ≤ ℓ ≤ h-1-|u|`. -/
theorem C1_T1 {h : ℤ} (hh : 1 ≤ h) {u l : ℤ} (hl0 : 0 ≤ l) (h1 : l ≤ h - 1 - u)
    (h2 : l ≤ h - 1 + u) :
    ∃ a ∈ P h, ∃ b ∈ P h, a + b = (3 * h - 1 + u) + l * (8 * h + 1) + A h := by
  unfold A
  rcases Int.emod_two_eq_zero_or_one (l + h + u) with hp | hp
  · -- β_i + γ_j
    obtain ⟨i, hi⟩ : ∃ i : ℤ, 2 * i = l + h - u := ⟨(l + h - u) / 2, by omega⟩
    obtain ⟨j, hj⟩ : ∃ j : ℤ, 2 * j = l + h + 2 + u := ⟨(l + h + 2 + u) / 2, by omega⟩
    obtain rfl : l = i + j - h - 1 := by omega
    obtain rfl : u = j - i - 1 := by omega
    exact ⟨4 * h - 1 + i * (8 * h), memβ i (by omega) (by omega) rfl,
      6 * h - 1 + j * (8 * h + 2), memγ j (by omega) (by omega) rfl, by ring⟩
  · -- α_i + δ_j
    obtain ⟨i, hi⟩ : ∃ i : ℤ, 2 * i = l + h + 1 + u := ⟨(l + h + 1 + u) / 2, by omega⟩
    obtain ⟨j, hj⟩ : ∃ j : ℤ, 2 * j = l + h + 1 - u := ⟨(l + h + 1 - u) / 2, by omega⟩
    obtain rfl : l = i + j - h - 1 := by omega
    obtain rfl : u = i - j := by omega
    exact ⟨2 * h - 1 + i * (8 * h + 2), memα i (by omega) (by omega) rfl,
      (j + 1) * (8 * h), memδ j (by omega) (by omega) rfl, by ring⟩

/-- Region `T₂` (under the second tent): `c = 7h-1+u`, `1-h ≤ u ≤ h`, `0 ≤ ℓ ≤ h-1+u` for
`u ≤ 0` and `0 ≤ ℓ ≤ h-u` for `u ≥ 1`. -/
theorem C1_T2 {h : ℤ} (hh : 1 ≤ h) {u l : ℤ} (hl0 : 0 ≤ l)
    (h1 : (u ≤ 0 ∧ l ≤ h - 1 + u) ∨ (1 ≤ u ∧ l ≤ h - u)) :
    ∃ a ∈ P h, ∃ b ∈ P h, a + b = (7 * h - 1 + u) + l * (8 * h + 1) + A h := by
  unfold A
  by_cases hsp : 1 ≤ u ∧ l = h - u
  · -- δ_h + δ_{h+1-u}
    obtain ⟨hu, rfl⟩ := hsp
    exact ⟨(h + 1) * (8 * h), memδ h (by omega) (by omega) rfl,
      (h + 2 - u) * (8 * h), memδ (h + 1 - u) (by omega) (by omega) (by ring), by ring⟩
  · rcases Int.emod_two_eq_zero_or_one (l + h + u) with hp | hp
    · -- α_i + β_j
      obtain ⟨i, hi⟩ : ∃ i : ℤ, 2 * i = l + h + 2 + u := ⟨(l + h + 2 + u) / 2, by omega⟩
      obtain ⟨j, hj⟩ : ∃ j : ℤ, 2 * j = l + h + 2 - u := ⟨(l + h + 2 - u) / 2, by omega⟩
      have hi1 : i ≤ h := by omega
      have hj1 : j ≤ h := by omega
      have hi0 : 0 ≤ i := by omega
      have hj0 : 0 ≤ j := by omega
      obtain rfl : l = i + j - h - 2 := by omega
      obtain rfl : u = i - j := by omega
      exact ⟨2 * h - 1 + i * (8 * h + 2), memα i hi0 hi1 rfl,
        4 * h - 1 + j * (8 * h), memβ j hj0 hj1 rfl, by ring⟩
    · -- γ_i + δ_j
      obtain ⟨i, hi⟩ : ∃ i : ℤ, 2 * i = l + h + 1 + u := ⟨(l + h + 1 + u) / 2, by omega⟩
      obtain ⟨j, hj⟩ : ∃ j : ℤ, 2 * j = l + h + 1 - u := ⟨(l + h + 1 - u) / 2, by omega⟩
      have hi1 : i ≤ h := by omega
      have hj1 : j ≤ h := by omega
      have hi0 : 0 ≤ i := by omega
      have hj0 : 0 ≤ j := by omega
      obtain rfl : l = i + j - h - 1 := by omega
      obtain rfl : u = i - j := by omega
      exact ⟨6 * h - 1 + i * (8 * h + 2), memγ i hi0 hi1 rfl,
        (j + 1) * (8 * h), memδ j hj0 hj1 rfl, by ring⟩

/-- (C1): for every point `c + ℓs` strictly below the profile, `c + ℓs + A ∈ P + P`. -/
theorem C1 {h : ℤ} (hh : 1 ≤ h) {c l : ℤ} (hc0 : 0 ≤ c) (hc1 : c ≤ 8 * h) (hl0 : 0 ≤ l)
    (hl : l < lam h c) :
    ∃ a ∈ P h, ∃ b ∈ P h, a + b = c + l * (8 * h + 1) + A h := by
  unfold lam at hl
  split_ifs at hl with h1 h2 h3 h4 h5
  · omega
  · have := C1_T1 hh (u := c - (3 * h - 1)) hl0 (by omega) (by omega)
    rwa [show 3 * h - 1 + (c - (3 * h - 1)) = c by ring] at this
  · have := C1_T1 hh (u := c - (3 * h - 1)) hl0 (by omega) (by omega)
    rwa [show 3 * h - 1 + (c - (3 * h - 1)) = c by ring] at this
  · omega
  · have := C1_T2 hh (u := c - (7 * h - 1)) hl0 (Or.inl ⟨by omega, by omega⟩)
    rwa [show 7 * h - 1 + (c - (7 * h - 1)) = c by ring] at this
  · have := C1_T2 hh (u := c - (7 * h - 1)) hl0 (Or.inr ⟨by omega, by omega⟩)
    rwa [show 7 * h - 1 + (c - (7 * h - 1)) = c by ring] at this

/-! ## Condition (C2): Lemma 9 -/

/-- The coverage part of Lemma 9: `gs + e ∈ P - P` for `g = 0` and `0 ≤ e ≤ 8h`, and for
`1 ≤ g ≤ h` and `e ∈ [g, 4h+1-g] ∪ [4h+g, 8h-g]`. -/
theorem C2_cover {h : ℤ} (hh : 1 ≤ h) {g e : ℤ}
    (H : (g = 0 ∧ 0 ≤ e ∧ e ≤ 8 * h) ∨
      (1 ≤ g ∧ g ≤ h ∧ ((g ≤ e ∧ e ≤ 4 * h + 1 - g) ∨ (4 * h + g ≤ e ∧ e ≤ 8 * h - g)))) :
    ∃ a ∈ P h, ∃ b ∈ P h, b - a = g * (8 * h + 1) + e := by
  rcases H with ⟨rfl, he0, he1⟩ | ⟨hg1, hgh, H⟩
  · rcases (by omega : e ≤ 2 * h - 1 ∨ (2 * h ≤ e ∧ e ≤ 4 * h - 2) ∨
        (4 * h - 1 ≤ e ∧ e ≤ 6 * h - 1) ∨ e = 6 * h ∨ 6 * h + 1 ≤ e) with h1 | h1 | h1 | h1 | h1
    · exact ⟨0, memV1 (by omega) (by omega), e, memV1 (by omega) (by omega), by ring⟩
    · exact ⟨4 * h - 1 - e, memV1 (by omega) (by omega), 4 * h - 1,
        memV2 (by omega) (by omega), by ring⟩
    · exact ⟨0, memV1 (by omega) (by omega), e, memV2 (by omega) (by omega), by ring⟩
    · subst h1
      exact ⟨6 * h - 1, memV2 (by omega) (by omega), 4 * h - 1 + 1 * (8 * h),
        memβ 1 (by omega) (by omega) rfl, by ring⟩
    · exact ⟨8 * h - e, memV1 (by omega) (by omega), 8 * h,
        memδ 0 (by omega) (by omega) (by ring), by ring⟩
  · rcases (by omega : (g ≤ e ∧ e ≤ 2 * h - 1 + g) ∨ (2 * h + g ≤ e ∧ e ≤ 4 * h + 1 - g) ∨
        (4 * h + g ≤ e ∧ e ≤ 6 * h - 1 + g) ∨ (6 * h + g ≤ e ∧ e ≤ 8 * h - g))
      with h1 | h1 | h1 | h1
    · exact ⟨2 * h - 1 + g - e, memV1 (by omega) (by omega), 2 * h - 1 + g * (8 * h + 2),
        memα g (by omega) hgh rfl, by ring⟩
    · exact ⟨8 * h - g - e, memV2 (by omega) (by omega), (g + 1) * (8 * h),
        memδ g (by omega) hgh rfl, by ring⟩
    · exact ⟨6 * h - 1 + g - e, memV1 (by omega) (by omega), 6 * h - 1 + g * (8 * h + 2),
        memγ g (by omega) hgh rfl, by ring⟩
    · exact ⟨8 * h - g - e, memV1 (by omega) (by omega), (g + 1) * (8 * h),
        memδ g (by omega) hgh rfl, by ring⟩

/-- (C2): for every `t = c + ℓs ≤ A` strictly above the profile, `A - t ∈ P - P`. -/
theorem C2 {h : ℤ} (hh : 1 ≤ h) {c l : ℤ} (hc0 : 0 ≤ c) (hc1 : c ≤ 8 * h) (hl : lam h c < l)
    (ht : c + l * (8 * h + 1) ≤ A h) :
    ∃ a ∈ P h, ∃ b ∈ P h, b - a = A h - (c + l * (8 * h + 1)) := by
  have hs : (0 : ℤ) < 8 * h + 1 := by omega
  have hl1 : l ≤ h + 1 := by
    by_contra hc
    have h2 : h + 2 ≤ l := by omega
    unfold A at ht
    nlinarith [mul_le_mul_of_nonneg_right h2 hs.le]
  have hc7 : l = h + 1 → c ≤ 7 * h := by
    rintro rfl
    unfold A at ht
    nlinarith
  rcases (by omega : c ≤ 7 * h ∨ 7 * h + 1 ≤ c) with h7 | h7
  · have key := C2_cover hh (g := h + 1 - l) (e := 7 * h - c) (by
      unfold lam at hl
      split_ifs at hl <;> omega)
    obtain ⟨a, ha, b, hb, e⟩ := key
    exact ⟨a, ha, b, hb, by rw [e]; unfold A; ring⟩
  · have hlh : l ≤ h := by
      by_contra hc
      have := hc7 (by omega)
      omega
    have key := C2_cover hh (g := h - l) (e := 15 * h + 1 - c) (by
      unfold lam at hl
      split_ifs at hl <;> omega)
    obtain ⟨a, ha, b, hb, e⟩ := key
    exact ⟨a, ha, b, hb, by rw [e]; unfold A; ring⟩

/-! ## The profile: one element of `P \ {A}` in every column (Section 3) -/

theorem lam_nonneg {h c : ℤ} (hh : 1 ≤ h) (hc0 : 0 ≤ c) (hc1 : c ≤ 8 * h) : 0 ≤ lam h c := by
  unfold lam; split_ifs <;> omega

theorem lam_le {h c : ℤ} (hh : 1 ≤ h) (hc0 : 0 ≤ c) (hc1 : c ≤ 8 * h) : lam h c ≤ h := by
  unfold lam; split_ifs <;> omega

/-- The element of column `c` at level `λ(c)` belongs to `P`. -/
theorem prof_mem {h c : ℤ} (hh : 1 ≤ h) (hc0 : 0 ≤ c) (hc1 : c ≤ 8 * h) :
    c + lam h c * (8 * h + 1) ∈ P h := by
  unfold lam
  split_ifs with h1 h2 h3 h4 h5
  · exact memV1 (by omega) (by omega)
  · exact memα (c - 2 * h + 1) (by omega) (by omega) (by ring)
  · exact memβ (4 * h - 1 - c) (by omega) (by omega) (by ring)
  · exact memV2 (by omega) (by omega)
  · exact memγ (c - 6 * h + 1) (by omega) (by omega) (by ring)
  · exact memδ (8 * h - c) (by omega) (by omega) (by ring)

/-- `P` consists of `A` and of the elements `c + λ(c)s`, `0 ≤ c ≤ 8h`. -/
theorem mem_P_iff_prof {h x : ℤ} (hh : 1 ≤ h) :
    x ∈ P h ↔ x = A h ∨ ∃ c, 0 ≤ c ∧ c ≤ 8 * h ∧ x = c + lam h c * (8 * h + 1) := by
  constructor
  · intro hx
    rcases mem_P.1 hx with h1 | h1 | h1 | ⟨i, h0, h1, h2 | h2 | h2 | h2⟩
    · refine Or.inr ⟨x, by omega, by omega, ?_⟩
      have : lam h x = 0 := by unfold lam; split_ifs <;> omega
      rw [this]; ring
    · refine Or.inr ⟨x, by omega, by omega, ?_⟩
      have : lam h x = 0 := by unfold lam; split_ifs <;> omega
      rw [this]; ring
    · exact Or.inl h1
    · refine Or.inr ⟨2 * h - 1 + i, by omega, by omega, ?_⟩
      have : lam h (2 * h - 1 + i) = i := by unfold lam; split_ifs <;> omega
      rw [this, h2]; ring
    · refine Or.inr ⟨4 * h - 1 - i, by omega, by omega, ?_⟩
      have : lam h (4 * h - 1 - i) = i := by unfold lam; split_ifs <;> omega
      rw [this, h2]; ring
    · refine Or.inr ⟨6 * h - 1 + i, by omega, by omega, ?_⟩
      have : lam h (6 * h - 1 + i) = i := by unfold lam; split_ifs <;> omega
      rw [this, h2]; ring
    · refine Or.inr ⟨8 * h - i, by omega, by omega, ?_⟩
      have : lam h (8 * h - i) = i := by unfold lam; split_ifs <;> omega
      rw [this, h2]; ring
  · rintro (rfl | ⟨c, hc0, hc1, rfl⟩)
    · exact memA
    · exact prof_mem hh hc0 hc1

/-- Elements of `P` other than `A` are smaller than `A`. -/
theorem prof_lt_A {h c : ℤ} (hh : 1 ≤ h) (hc0 : 0 ≤ c) (hc1 : c ≤ 8 * h) :
    c + lam h c * (8 * h + 1) < A h := by
  have h1 := lam_le hh hc0 hc1
  have hs : (0 : ℤ) ≤ 8 * h + 1 := by omega
  unfold A
  nlinarith [mul_le_mul_of_nonneg_right h1 hs]

theorem prof_nonneg {h c : ℤ} (hh : 1 ≤ h) (hc0 : 0 ≤ c) (hc1 : c ≤ 8 * h) :
    0 ≤ c + lam h c * (8 * h + 1) := by
  have h1 := lam_nonneg hh hc0 hc1
  have hs : (0 : ℤ) ≤ 8 * h + 1 := by omega
  nlinarith [mul_nonneg h1 hs]

theorem A_pos {h : ℤ} (hh : 1 ≤ h) : 0 < A h := by unfold A; nlinarith

theorem P_bounds {h x : ℤ} (hh : 1 ≤ h) (hx : x ∈ P h) : 0 ≤ x ∧ x ≤ A h := by
  rcases (mem_P_iff_prof hh).1 hx with rfl | ⟨c, hc0, hc1, rfl⟩
  · exact ⟨(A_pos hh).le, le_refl _⟩
  · exact ⟨prof_nonneg hh hc0 hc1, (prof_lt_A hh hc0 hc1).le⟩

/-- Distinct columns give distinct elements. -/
theorem prof_inj {h c c' : ℤ} (hh : 1 ≤ h) (hc0 : 0 ≤ c) (hc1 : c ≤ 8 * h) (hc0' : 0 ≤ c')
    (hc1' : c' ≤ 8 * h) (e : c + lam h c * (8 * h + 1) = c' + lam h c' * (8 * h + 1)) :
    c = c' := by
  have e2 := congrArg (fun z : ℤ => z % (8 * h + 1)) e
  simp only [Int.add_mul_emod_self_right] at e2
  rwa [Int.emod_eq_of_lt hc0 (by omega), Int.emod_eq_of_lt hc0' (by omega)] at e2

/-! ## Membership in `B` and symmetry (Lemma 5) -/

theorem mem_B {h q x : ℤ} : x ∈ B h q ↔
    x ∈ P h ∨ (∃ j, 0 ≤ j ∧ j ≤ q ∧ x = A h + j * (8 * h + 1)) ∨ ∃ p ∈ P h, x = m h q - p := by
  simp only [B, mem_union, mem_image, mem_Icc]
  constructor
  · rintro ((h1 | ⟨j, ⟨h0, h1⟩, rfl⟩) | ⟨p, hp, rfl⟩)
    · exact Or.inl h1
    · exact Or.inr (Or.inl ⟨j, h0, h1, rfl⟩)
    · exact Or.inr (Or.inr ⟨p, hp, rfl⟩)
  · rintro (h1 | ⟨j, h0, h1, rfl⟩ | ⟨p, hp, rfl⟩)
    · exact Or.inl (Or.inl h1)
    · exact Or.inl (Or.inr ⟨j, ⟨h0, h1⟩, rfl⟩)
    · exact Or.inr ⟨p, hp, rfl⟩

theorem refl_mem {h q x : ℤ} (hx : x ∈ B h q) : m h q - x ∈ B h q := by
  rcases mem_B.1 hx with h1 | ⟨j, h0, h1, rfl⟩ | ⟨p, hp, rfl⟩
  · exact mem_B.2 (Or.inr (Or.inr ⟨x, h1, rfl⟩))
  · exact mem_B.2 (Or.inr (Or.inl ⟨q - j, by omega, by omega, by unfold m; ring⟩))
  · exact mem_B.2 (Or.inl (by rwa [sub_sub_cancel]))

/-- `B = m - B`. -/
theorem B_symmetric (h q x : ℤ) : x ∈ B h q ↔ m h q - x ∈ B h q :=
  ⟨refl_mem, fun hx => by have := refl_mem hx; rwa [sub_sub_cancel] at this⟩

theorem B_bounds {h q x : ℤ} (hh : 1 ≤ h) (hq : 0 ≤ q) (hx : x ∈ B h q) :
    0 ≤ x ∧ x ≤ m h q := by
  have hA := A_pos hh
  have hs : (0 : ℤ) ≤ 8 * h + 1 := by omega
  have hqs : 0 ≤ q * (8 * h + 1) := mul_nonneg hq hs
  rcases mem_B.1 hx with h1 | ⟨j, h0, h1, rfl⟩ | ⟨p, hp, rfl⟩
  · have := P_bounds hh h1
    unfold m; constructor <;> linarith
  · have h2 := mul_nonneg h0 hs
    have h3 := mul_le_mul_of_nonneg_right h1 hs
    unfold m; constructor <;> linarith
  · have := P_bounds hh hp
    unfold m at *; constructor <;> linarith

theorem zero_mem_B {h q : ℤ} (hh : 1 ≤ h) : (0 : ℤ) ∈ B h q :=
  mem_B.2 (Or.inl (memV1 (by omega) (by omega)))

theorem m_mem_B {h q : ℤ} (hh : 1 ≤ h) : m h q ∈ B h q := by
  have := refl_mem (zero_mem_B (q := q) hh)
  rwa [sub_zero] at this

/-! ## The stride argument (Lemma 6) and the sumset -/

/-- `[0, m] ⊆ B + B`. -/
theorem cover_low {h q : ℤ} (hh : 1 ≤ h) (hq : 0 ≤ q) {x : ℤ} (hx0 : 0 ≤ x) (hx : x ≤ m h q) :
    ∃ a ∈ B h q, ∃ b ∈ B h q, a + b = x := by
  have inP : ∀ {z : ℤ}, z ∈ P h → z ∈ B h q := fun hz => mem_B.2 (Or.inl hz)
  by_cases hxA : x < A h
  · obtain ⟨a, ha, b, hb, e⟩ := C0 hh hx0 hxA
    exact ⟨a, inP ha, b, inP hb, e⟩
  · have hxA := not_lt.1 hxA
    have hs : (0 : ℤ) < 8 * h + 1 := by omega
    have e := Int.emod_add_mul_ediv (x - A h) (8 * h + 1)
    have c0 := Int.emod_nonneg (x - A h) hs.ne'
    have c1 := Int.emod_lt_of_pos (x - A h) hs
    have l0 : 0 ≤ (x - A h) / (8 * h + 1) := Int.ediv_nonneg (by omega) hs.le
    generalize (x - A h) / (8 * h + 1) = l at *
    generalize (x - A h) % (8 * h + 1) = c at *
    have hc1 : c ≤ 8 * h := by omega
    rcases lt_trichotomy l (lam h c) with h1 | h1 | h1
    · -- below the profile: (C1)
      obtain ⟨a, ha, b, hb, e'⟩ := C1 hh c0 hc1 l0 h1
      exact ⟨a, inP ha, b, inP hb, by rw [e']; linarith⟩
    · -- on the profile: P + M
      refine ⟨c + lam h c * (8 * h + 1), inP (prof_mem hh c0 hc1), A h, inP memA, ?_⟩
      rw [← h1]; linarith
    · by_cases h2 : l ≤ lam h c + q
      · -- P + M
        refine ⟨c + lam h c * (8 * h + 1), inP (prof_mem hh c0 hc1),
          A h + (l - lam h c) * (8 * h + 1),
          mem_B.2 (Or.inr (Or.inl ⟨l - lam h c, by omega, by omega, rfl⟩)), ?_⟩
        linarith
      · -- P + (m - P): (C2)
        have h2 := not_le.1 h2
        have ht : c + (l - q) * (8 * h + 1) ≤ A h := by unfold m at hx; linarith
        obtain ⟨a, ha, b, hb, e'⟩ := C2 hh c0 hc1 (show lam h c < l - q by omega) ht
        exact ⟨a, inP ha, m h q - b, mem_B.2 (Or.inr (Or.inr ⟨b, hb, rfl⟩)), by
          unfold m; linarith⟩

/-- `B + B = [0, 2m]`. -/
theorem B_add_B {h q : ℤ} (hh : 1 ≤ h) (hq : 0 ≤ q) : B h q + B h q = Icc 0 (2 * m h q) := by
  ext x
  simp only [mem_add, mem_Icc]
  constructor
  · rintro ⟨a, ha, b, hb, rfl⟩
    have := B_bounds hh hq ha
    have := B_bounds hh hq hb
    constructor <;> linarith
  · rintro ⟨hx0, hx1⟩
    by_cases hx : x ≤ m h q
    · exact cover_low hh hq hx0 hx
    · have hx := not_le.1 hx
      obtain ⟨a, ha, b, hb, e⟩ := cover_low hh hq (x := 2 * m h q - x) (by linarith) (by linarith)
      exact ⟨m h q - a, refl_mem ha, m h q - b, refl_mem hb, by linarith⟩

/-! ## The number of elements (Lemma 5 and Section 3) -/

/-- The elements of `P` other than `A`, one for each column. -/
def P0 (h : ℤ) : Finset ℤ := (Icc 0 (8 * h)).image fun c => c + lam h c * (8 * h + 1)

theorem mem_P0 {h x : ℤ} :
    x ∈ P0 h ↔ ∃ c, 0 ≤ c ∧ c ≤ 8 * h ∧ x = c + lam h c * (8 * h + 1) := by
  simp only [P0, mem_image, mem_Icc]
  constructor
  · rintro ⟨c, ⟨h0, h1⟩, rfl⟩; exact ⟨c, h0, h1, rfl⟩
  · rintro ⟨c, h0, h1, rfl⟩; exact ⟨c, ⟨h0, h1⟩, rfl⟩

theorem card_P0 {h : ℤ} (hh : 1 ≤ h) : ((P0 h).card : ℤ) = 8 * h + 1 := by
  unfold P0
  rw [card_image_of_injOn, Int.card_Icc]
  · omega
  · intro c hc c' hc' e
    simp only [coe_Icc, Set.mem_Icc] at hc hc'
    exact prof_inj hh hc.1 hc.2 hc'.1 hc'.2 e

/-- `|P| = s + 1`. -/
theorem card_P {h : ℤ} (hh : 1 ≤ h) : ((P h).card : ℤ) = 8 * h + 2 := by
  have : P h = insert (A h) (P0 h) := by
    ext x
    rw [mem_insert, mem_P0, mem_P_iff_prof hh]
  rw [this, card_insert_of_notMem, Nat.cast_succ, card_P0 hh]
  · ring
  · intro hA
    obtain ⟨c, h0, h1, e⟩ := mem_P0.1 hA
    have := prof_lt_A hh h0 h1
    omega

/-- `|B| = 16h + 3 + q`. -/
theorem card_B {h q : ℤ} (hh : 1 ≤ h) (hq : 0 ≤ q) : ((B h q).card : ℤ) = 16 * h + 3 + q := by
  have hA := A_pos hh
  have hs : (0 : ℤ) < 8 * h + 1 := by omega
  set M : Finset ℤ := (Icc 0 q).image (fun j => A h + j * (8 * h + 1)) with hM
  set R : Finset ℤ := (P0 h).image (fun p => m h q - p) with hR
  have memM : ∀ x, x ∈ M ↔ ∃ j, 0 ≤ j ∧ j ≤ q ∧ x = A h + j * (8 * h + 1) := by
    intro x
    simp only [hM, mem_image, mem_Icc]
    constructor
    · rintro ⟨j, ⟨h0, h1⟩, rfl⟩; exact ⟨j, h0, h1, rfl⟩
    · rintro ⟨j, h0, h1, rfl⟩; exact ⟨j, ⟨h0, h1⟩, rfl⟩
  have memR : ∀ x, x ∈ R ↔ ∃ p ∈ P0 h, x = m h q - p := by
    intro x
    simp only [hR, mem_image]
    constructor
    · rintro ⟨p, hp, rfl⟩; exact ⟨p, hp, rfl⟩
    · rintro ⟨p, hp, rfl⟩; exact ⟨p, hp, rfl⟩
  have bP0 : ∀ x ∈ P0 h, 0 ≤ x ∧ x < A h := by
    intro x hx
    obtain ⟨c, h0, h1, rfl⟩ := mem_P0.1 hx
    exact ⟨prof_nonneg hh h0 h1, prof_lt_A hh h0 h1⟩
  have bM : ∀ x ∈ M, A h ≤ x ∧ x ≤ m h q - A h := by
    intro x hx
    obtain ⟨j, h0, h1, rfl⟩ := (memM x).1 hx
    have h2 := mul_nonneg h0 hs.le
    have h3 := mul_le_mul_of_nonneg_right h1 hs.le
    unfold m; constructor <;> linarith
  have bR : ∀ x ∈ R, m h q - A h < x := by
    intro x hx
    obtain ⟨p, hp, rfl⟩ := (memR x).1 hx
    have := bP0 p hp
    linarith
  have hB : B h q = (P0 h ∪ M) ∪ R := by
    ext x
    rw [mem_B, mem_union, mem_union, memM, memR, mem_P_iff_prof hh, mem_P0]
    constructor
    · rintro ((rfl | h1) | h1 | ⟨p, hp, rfl⟩)
      · exact Or.inl (Or.inr ⟨0, le_refl _, hq, by ring⟩)
      · exact Or.inl (Or.inl h1)
      · exact Or.inl (Or.inr h1)
      · rcases (mem_P_iff_prof hh).1 hp with rfl | h2
        · exact Or.inl (Or.inr ⟨q, hq, le_refl _, by unfold m; ring⟩)
        · exact Or.inr ⟨p, mem_P0.2 h2, rfl⟩
    · rintro ((h1 | h1) | ⟨p, hp, rfl⟩)
      · exact Or.inl (Or.inr h1)
      · exact Or.inr (Or.inl h1)
      · exact Or.inr (Or.inr ⟨p, (mem_P_iff_prof hh).2 (Or.inr (mem_P0.1 hp)), rfl⟩)
  have d1 : Disjoint (P0 h) M := by
    rw [disjoint_left]
    intro x h1 h2
    have := bP0 x h1
    have := bM x h2
    omega
  have d2 : Disjoint (P0 h ∪ M) R := by
    rw [disjoint_left]
    intro x h1 h2
    have h3 := bR x h2
    rcases mem_union.1 h1 with h1 | h1
    · have := bP0 x h1
      have := bM (A h) ((memM _).2 ⟨0, le_refl _, hq, by ring⟩)
      omega
    · have := bM x h1
      omega
  have cM : (M.card : ℤ) = q + 1 := by
    rw [hM, card_image_of_injOn, Int.card_Icc]
    · omega
    · intro j _ j' _ e
      have e' : j * (8 * h + 1) = j' * (8 * h + 1) := by
        simpa using e
      exact mul_right_cancel₀ hs.ne' e'
  have cR : R.card = (P0 h).card := by
    rw [hR, card_image_of_injOn]
    intro p _ p' _ e
    have e' : m h q - p = m h q - p' := e
    linarith
  rw [hB, card_union_of_disjoint d2, card_union_of_disjoint d1, cR]
  push_cast
  rw [cM, card_P0 hh]
  ring

/-! ## Theorem 1 -/

/-- **Theorem 1.**  For integers `h ≥ 1` and `q ≥ 0` the set `B = B_G(h,q)` contains `0` and
`m`, lies in `[0, m]`, satisfies `B = m - B`, has `16h + 3 + q` elements, and `B + B = [0, 2m]`:
every integer from `0` to `2 max B` is a sum of two elements of `B`. -/
theorem theorem1 (h q : ℤ) (hh : 1 ≤ h) (hq : 0 ≤ q) :
    (0 : ℤ) ∈ B h q ∧ m h q ∈ B h q ∧ (∀ x ∈ B h q, 0 ≤ x ∧ x ≤ m h q) ∧
    (∀ x, x ∈ B h q ↔ m h q - x ∈ B h q) ∧
    ((B h q).card : ℤ) = 16 * h + 3 + q ∧
    B h q + B h q = Icc 0 (2 * m h q) :=
  ⟨zero_mem_B hh, m_mem_B hh, fun _ hx => B_bounds hh hq hx, B_symmetric h q, card_B hh hq,
    B_add_B hh hq⟩

/-- The sumset statement in elementwise form. -/
theorem theorem1_sums (h q : ℤ) (hh : 1 ≤ h) (hq : 0 ≤ q) (x : ℤ) (hx0 : 0 ≤ x)
    (hx : x ≤ 2 * m h q) : ∃ a ∈ B h q, ∃ b ∈ B h q, a + b = x := by
  have : x ∈ B h q + B h q := by rw [B_add_B hh hq]; exact mem_Icc.2 ⟨hx0, hx⟩
  simpa only [mem_add] using this

/-- The main member `q = 12h - 2`: `k = 28h + 1` elements and range
`n = 2m = 224h² + 56h = (2k² + 10k - 12)/7`. -/
theorem main_member (h : ℤ) (hh : 1 ≤ h) :
    ((B h (12 * h - 2)).card : ℤ) = 28 * h + 1 ∧
    2 * m h (12 * h - 2) = 224 * h ^ 2 + 56 * h ∧
    7 * (2 * m h (12 * h - 2)) = 2 * (28 * h + 1) ^ 2 + 10 * (28 * h + 1) - 12 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [card_B hh (by omega)]; ring
  · unfold m A; ring
  · unfold m A; ring

/-! ## Corollary 2 -/

/-- The interval `[0, k-1]`, used for `1 ≤ k ≤ 15`. -/
theorem interval_basis (k : ℤ) (hk : 1 ≤ k) :
    ((Icc (0 : ℤ) (k - 1)).card : ℤ) = k ∧
    Icc (0 : ℤ) (k - 1) + Icc (0 : ℤ) (k - 1) = Icc 0 (2 * (k - 1)) := by
  refine ⟨by rw [Int.card_Icc]; omega, ?_⟩
  ext x
  simp only [mem_add, mem_Icc]
  constructor
  · rintro ⟨a, ha, b, hb, rfl⟩; omega
  · rintro ⟨h0, h1⟩
    rcases (by omega : x ≤ k - 1 ∨ k ≤ x) with h2 | h2
    · exact ⟨0, by omega, x, by omega, by ring⟩
    · exact ⟨k - 1, by omega, x - (k - 1), by omega, by ring⟩

/-- The stride-6 bases of the proof, `P₆ ∪ {14+6j : 0 ≤ j ≤ q} ∪ (28+6q-P₆)` with
`P₆ = {0,1,3,4,5,8,14}`. -/
def S6 (q : ℤ) : Finset ℤ :=
  {0, 1, 3, 4, 5, 8} ∪ (Icc 0 q).image (fun j => 14 + 6 * j) ∪
    ({0, 1, 3, 4, 5, 8} : Finset ℤ).image (fun p => 28 + 6 * q - p)

set_option maxRecDepth 100000 in
theorem S6_facts (q : ℤ) (hq : q = 3 ∨ q = 4 ∨ q = 5) :
    ((S6 q).card : ℤ) = 13 + q ∧ (0 : ℤ) ∈ S6 q ∧ 28 + 6 * q ∈ S6 q ∧
    (∀ x ∈ S6 q, 0 ≤ x ∧ x ≤ 28 + 6 * q) ∧ (∀ x, x ∈ S6 q ↔ 28 + 6 * q - x ∈ S6 q) ∧
    S6 q + S6 q = Icc 0 (2 * (28 + 6 * q)) := by
  have sym : ∀ x ∈ S6 q, 28 + 6 * q - x ∈ S6 q := by
    rcases hq with rfl | rfl | rfl <;> decide
  refine ⟨?_, ?_, ?_, ?_, fun x => ⟨sym x, fun hx => ?_⟩, ?_⟩
  · rcases hq with rfl | rfl | rfl <;> decide
  · rcases hq with rfl | rfl | rfl <;> decide
  · rcases hq with rfl | rfl | rfl <;> decide
  · rcases hq with rfl | rfl | rfl <;> decide
  · have := sym _ hx
    rwa [sub_sub_cancel] at this
  · rcases hq with rfl | rfl | rfl <;> decide

/-- **Corollary 2.**  For every integer `k ≥ 1` there is a set `S` of `k` integers in `[0, M]`
with `0, M ∈ S`, `S = M - S` and `S + S = [0, n]`, where `7n ≥ 2k² + 10k - 404`. -/
theorem corollary2 (k : ℤ) (hk : 1 ≤ k) :
    ∃ (S : Finset ℤ) (M n : ℤ), (S.card : ℤ) = k ∧ (0 : ℤ) ∈ S ∧ M ∈ S ∧
      (∀ x ∈ S, 0 ≤ x ∧ x ≤ M) ∧ (∀ x, x ∈ S ↔ M - x ∈ S) ∧ S + S = Icc 0 n ∧
      2 * k ^ 2 + 10 * k - 404 ≤ 7 * n := by
  rcases (by omega : k ≤ 15 ∨ (16 ≤ k ∧ k ≤ 18) ∨ (19 ≤ k ∧ k ≤ 43) ∨ 44 ≤ k)
    with h1 | h1 | h1 | h1
  · -- the interval [0, k-1]
    obtain ⟨hc, hs⟩ := interval_basis k hk
    refine ⟨Icc 0 (k - 1), k - 1, 2 * (k - 1), hc, by simp; omega, by simp; omega,
      fun x hx => by simpa using hx, fun x => by simp only [mem_Icc]; omega, hs, ?_⟩
    nlinarith [mul_nonneg (show (0 : ℤ) ≤ 15 - k by omega) (show (0 : ℤ) ≤ k + 13 by omega)]
  · -- stride 6
    obtain ⟨hc, h0, hM, hb, hsym, hs⟩ := S6_facts (k - 13) (by omega)
    refine ⟨S6 (k - 13), 28 + 6 * (k - 13), 2 * (28 + 6 * (k - 13)), by rw [hc]; ring, h0, hM,
      hb, hsym, hs, ?_⟩
    nlinarith
  · -- B_G(1, k-19)
    obtain ⟨h0, hM, hb, hsym, hc, hs⟩ := theorem1 1 (k - 19) (by omega) (by omega)
    refine ⟨B 1 (k - 19), m 1 (k - 19), 2 * m 1 (k - 19), by rw [hc]; ring, h0, hM, hb, hsym,
      hs, ?_⟩
    unfold m A
    nlinarith [mul_nonneg (show (0 : ℤ) ≤ k - 15 by omega) (show (0 : ℤ) ≤ 43 - k by omega)]
  · -- B_G(h, q) with s = 8h+1 nearest to s* = (2k+5)/7
    obtain ⟨h, hh1, hh2⟩ : ∃ h : ℤ, 2 * k - 30 ≤ 56 * h ∧ 56 * h ≤ 2 * k + 25 :=
      ⟨(2 * k + 25) / 56, by omega, by omega⟩
    have hh : 1 ≤ h := by omega
    have hq : 0 ≤ k - 16 * h - 3 := by omega
    obtain ⟨h0, hM, hb, hsym, hc, hs⟩ := theorem1 h (k - 16 * h - 3) hh hq
    refine ⟨B h (k - 16 * h - 3), m h (k - 16 * h - 3), 2 * m h (k - 16 * h - 3),
      by rw [hc]; ring, h0, hM, hb, hsym, hs, ?_⟩
    have key : 2 * (7 * (2 * m h (k - 16 * h - 3))) - 2 * (2 * k ^ 2 + 10 * k - 404) =
        (28 - (56 * h - 2 * k + 2)) * (28 + (56 * h - 2 * k + 2)) := by
      unfold m A; ring
    have := mul_nonneg (show (0 : ℤ) ≤ 28 - (56 * h - 2 * k + 2) by omega)
      (show (0 : ℤ) ≤ 28 + (56 * h - 2 * k + 2) by omega)
    linarith

end NT90

#print axioms NT90.theorem1
#print axioms NT90.theorem1_sums
#print axioms NT90.main_member
#print axioms NT90.corollary2
