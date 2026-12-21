/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: [Your Name]
-/
import HyperrealTransfer.Transfer
import Mathlib.Topology.MetricSpace.Basic

/-!
# Nonstandard Analysis over the Hyperreals

This file develops basic nonstandard analysis using purely the Transfer Principle from
`HyperrealTransfer.Transfer` (`transfer_all`, `transfer_forall₁`, `transfer_forall_exists`,
`transfer_pos_exists`, and `simp_transfer`), without unfolding hyperreals into sequences or
ultrafilters.

## Main definitions

* `Hyperreal.IsFinite`: A hyperreal `x` is finite if `|x| ≤ (r : ℝ*)` for some `r : ℝ`.
* `Hyperreal.Infinitesimal`: A hyperreal `dx` is infinitesimal if `|dx| < (r : ℝ*)` for all
  `0 < r : ℝ`.
* `Hyperreal.InfClose`: Two hyperreals `x` and `y` are infinitely close (`x ≈ₕ y`) if `x - y` is
  infinitesimal.
* `Hyperreal.monad`: The monad of `x : ℝ*`, consisting of all `y : ℝ*` with `y ≈ₕ x`.

## Main statements

* `Hyperreal.exists_stdPart`: Every finite hyperreal is infinitely close to a standard real.
* `Hyperreal.isBounded_iff_forall_isFinite`: `M : Set ℝ` is bounded iff every element of
  `hyperSet M` is finite.
* `Hyperreal.isOpen_iff_monad`: `M : Set ℝ` is open iff `monad (m : ℝ*) ⊆ hyperSet M` for all
  `m ∈ M`.
* `Hyperreal.isClosed_iff_infClose`: `M : Set ℝ` is closed iff every standard real infinitely
  close to an element of `hyperSet M` belongs to `M`.
* `Hyperreal.isCompact_iff_nearstandard`: `M : Set ℝ` is compact iff every element of
  `hyperSet M` is infinitely close to some `y ∈ M`.
* `Hyperreal.continuousWithinAt_iff_infClose`: Nonstandard characterization of `ContinuousWithinAt`.
* `Hyperreal.continuousAt_iff_infClose`: Nonstandard characterization of `ContinuousAt`.
* `Hyperreal.uniformContinuousOn_iff_infClose`: Nonstandard characterization of
  `UniformContinuousOn`.
* `Hyperreal.uniformContinuousOn_of_compact`: Heine–Cantor theorem via nonstandard analysis.
* `Hyperreal.exists_zero_of_continuousOn_Icc`: Bolzano's Intermediate Value Theorem via
  nonstandard analysis.
* `Hyperreal.isBounded_image_of_compact`: Boundedness of continuous images of compact sets via
  nonstandard analysis.

## References

* [A. Shen, *Theories and Models*][shen_theories]
* [A. Robinson, *Non-standard Analysis*][robinson1966]
-/

open Topology
open scoped Hyperreal

noncomputable section

namespace Hyperreal

/-! ### Finite, infinitesimal, and infinitely close hyperreals -/

/-- A hyperreal `x` is finite if it is bounded in absolute value by some standard real. -/
def IsFinite (x : ℝ*) : Prop := ∃ r : ℝ, |x| ≤ (r : ℝ*)

/-- A hyperreal `dx` is infinitesimal if `|dx| < (r : ℝ*)` for every standard `r > 0`. -/
def Infinitesimal (dx : ℝ*) : Prop := ∀ r : ℝ, 0 < r → |dx| < (r : ℝ*)

/-- Two hyperreals `x` and `y` are infinitely close if their difference `x - y` is
infinitesimal. -/
def InfClose (x y : ℝ*) : Prop := Infinitesimal (x - y)

@[inherit_doc]
scoped infix:50 " ≈ₕ " => InfClose

/-- The monad of a hyperreal `x`, consisting of all hyperreals infinitely close to `x`. -/
def monad (x : ℝ*) : Set ℝ* := {y : ℝ* | y ≈ₕ x}

/-- Reflexivity of `InfClose`. -/
lemma InfClose.refl (x : ℝ*) : x ≈ₕ x := fun r hr => by
  rw [sub_self, abs_zero]
  exact coe_pos.mpr hr

/-- Symmetry of `InfClose`. -/
lemma InfClose.symm {x y : ℝ*} (h : x ≈ₕ y) : y ≈ₕ x := fun r hr => by
  rw [abs_sub_comm]
  exact h r hr

/-- Transitivity of `InfClose`. -/
lemma InfClose.trans {x y z : ℝ*} (hxy : x ≈ₕ y) (hyz : y ≈ₕ z) : x ≈ₕ z := fun r hr => by
  have h1 := add_lt_add (hxy (r / 2) (half_pos hr)) (hyz (r / 2) (half_pos hr))
  have h2 := abs_sub_le x y z
  push_cast at h1
  linarith

/-- Two standard reals that are infinitely close must be equal. -/
lemma std_eq_of_infClose {x y : ℝ} (h : (x : ℝ*) ≈ₕ (y : ℝ*)) : x = y := by
  by_contra hne
  have hpos : 0 < |x - y| := abs_pos.mpr (sub_ne_zero.mpr hne)
  have hlt := h (|x - y| / 2) (half_pos hpos)
  change |(x : ℝ*) - (y : ℝ*)| < ((|x - y| / 2 : ℝ) : ℝ*) at hlt
  rw [← coe_sub, ← coe_abs, coe_lt_coe] at hlt
  linarith

/-- Any hyperreal infinitely close to a standard real is finite. -/
lemma isFinite_of_infClose_coe {z : ℝ*} {r : ℝ} (h : z ≈ₕ (r : ℝ*)) : IsFinite z :=
  ⟨|r| + 1, by
    have h1 := h 1 zero_lt_one
    have h2 := abs_sub_abs_le_abs_sub z r
    have h3 : (|r| : ℝ*) = |(r : ℝ*)| := (coe_abs r).symm
    push_cast at h1 ⊢
    linarith⟩

/-- If `y` and `z` are both infinitely close to a nonzero standard real `r`, then `y * z > 0`. -/
lemma mul_pos_of_infClose_coe_ne_zero {y z : ℝ*} {r : ℝ}
    (hy : y ≈ₕ (r : ℝ*)) (hz : z ≈ₕ (r : ℝ*)) (hr : r ≠ 0) :
    0 < y * z := by
  have hy' := abs_lt.mp (hy (|r| / 2) (half_pos (abs_pos.mpr hr)))
  have hz' := abs_lt.mp (hz (|r| / 2) (half_pos (abs_pos.mpr hr)))
  rcases abs_cases r with ⟨h, _⟩ | ⟨h, _⟩ <;>
    simp only [h, coe_div, coe_neg, coe_ofNat] at hy' hz'
  · exact mul_pos (by linarith) (by linarith)
  · exact mul_pos_of_neg_of_neg (by linarith) (by linarith)

/-! ### Nonstandard set identities via transfer -/

@[simp]
lemma hyperSet_univ : hyperSet (Set.univ : Set ℝ) = Set.univ := by
  ext x
  refine ⟨fun _ => trivial, fun _ => ?_⟩
  have htr := transfer_forall₁ (fun u : ℝ => u ∈ (Set.univ : Set ℝ)) (fun _ => trivial) x
  simpa only [hyperRel_mem, hyperFun_proj, Matrix.cons_val_zero] using htr

@[simp]
lemma hyperSet_compl (M : Set ℝ) : hyperSet Mᶜ = (hyperSet M)ᶜ := by
  ext x
  have htr := transfer_forall₁ (fun u : ℝ => u ∈ Mᶜ ↔ ¬ u ∈ M) (fun _ => Iff.rfl) x
  simp_transfer at htr
  exact htr

/-- The nonstandard extension of the image `f '' M` coincides with the image of `hyperSet M`
under `hyperExt f`. -/
lemma hyperSet_image (f : ℝ → ℝ) (M : Set ℝ) :
    hyperSet (f '' M) = hyperExt f '' hyperSet M := by
  ext y
  refine ⟨fun hy => ?_, ?_⟩
  · have hex := transfer_forall_exists (fun y₀ x₀ => y₀ ∈ f '' M → x₀ ∈ M ∧ f x₀ = y₀)
      (fun y₀ => by
        by_cases h : y₀ ∈ f '' M
        · obtain ⟨x₀, hx₀, hfx₀⟩ := h
          exact ⟨x₀, fun _ => ⟨hx₀, hfx₀⟩⟩
        · exact ⟨0, fun h' => False.elim (h h')⟩) y
    obtain ⟨x, hx⟩ := hex
    simp_transfer at hx
    obtain ⟨hxM, hfx⟩ := hx hy
    exact ⟨x, hxM, hfx⟩
  · rintro ⟨x, hxM, rfl⟩
    have htr := transfer_forall₁ (fun x₀ => x₀ ∈ M → f x₀ ∈ f '' M)
      (fun x₀ hx₀ => ⟨x₀, hx₀, rfl⟩) x
    simp_transfer at htr
    exact htr hxM

/-- **Existence of Standard Part**: Every finite hyperreal is infinitely close to a standard
real number. -/
theorem exists_stdPart {x : ℝ*} (hx : IsFinite x) : ∃ y : ℝ, x ≈ₕ (y : ℝ*) := by
  obtain ⟨R, hR⟩ := hx
  rw [abs_le] at hR
  let S : Set ℝ := {r : ℝ | (r : ℝ*) ≤ x}
  have hne : S.Nonempty := ⟨-R, by change ((-R : ℝ) : ℝ*) ≤ x; push_cast; exact hR.1⟩
  have hbdd : BddAbove S := ⟨R, fun r hr => coe_le_coe.mp (hr.trans hR.2)⟩
  refine ⟨sSup S, fun r hr => abs_lt.mpr ⟨?_, ?_⟩⟩
  · obtain ⟨q, hqS, hlt⟩ := exists_lt_of_lt_csSup hne (sub_lt_self (sSup S) hr)
    change (q : ℝ*) ≤ x at hqS
    have hlt' : (sSup S - r : ℝ*) < (q : ℝ*) := coe_lt_coe.mpr hlt
    linarith
  · by_contra! hle
    have hmem : sSup S + r ∈ S := by
      change ((sSup S + r : ℝ) : ℝ*) ≤ x
      push_cast
      linarith
    linarith [le_csSup hbdd hmem]

/-! ### Nonstandard topological characterizations -/

/-- A subset `M : Set ℝ` is bounded if and only if every element of `hyperSet M` is finite. -/
theorem isBounded_iff_forall_isFinite (M : Set ℝ) :
    Bornology.IsBounded M ↔ ∀ z ∈ hyperSet M, IsFinite z := by
  rw [Metric.isBounded_iff_subset_closedBall (0 : ℝ)]
  simp only [Set.subset_def, Metric.mem_closedBall, Real.dist_eq, sub_zero]
  constructor
  · rintro ⟨a, ha⟩ z hz
    have htr := transfer_forall₁ (fun x : ℝ => x ∈ M → |x| ≤ a) ha z
    simp_transfer at htr
    exact ⟨a, htr hz⟩
  · intro hfin
    by_contra! hnot
    obtain ⟨z, hz⟩ := transfer_forall_exists (fun c x : ℝ => x ∈ M ∧ c < |x|) hnot ω
    simp_transfer at hz
    obtain ⟨r, hr⟩ := hfin z hz.1
    have hlt : (r : ℝ*) < ω := coe_lt_omega r
    linarith [hz.2]

/-- A subset `M : Set ℝ` is open if and only if `hyperSet M` contains the monad of every
standard point `m ∈ M`. -/
theorem isOpen_iff_monad (M : Set ℝ) :
    IsOpen M ↔ ∀ m ∈ M, monad (m : ℝ*) ⊆ hyperSet M := by
  rw [Metric.isOpen_iff]
  refine ⟨fun h m hm x hx => ?_, fun h m hm => ?_⟩
  · obtain ⟨δ, hδ, hsub⟩ := h m hm
    have htr := transfer_forall₁ (fun u => |u - m| < δ → u ∈ M)
      (fun u hu => hsub (by simpa [Metric.mem_ball, Real.dist_eq] using hu)) x
    simp_transfer at htr
    exact htr (hx δ hδ)
  · by_contra! hnot
    obtain ⟨x, hx⟩ := transfer_pos_exists (fun δ u => |u - m| < δ ∧ u ∉ M) fun δ hδ => by
      obtain ⟨u, hub, huM⟩ := Set.not_subset.mp (hnot δ hδ)
      exact ⟨u, by simpa [Metric.mem_ball, Real.dist_eq] using hub, huM⟩
    simp_transfer at hx
    have hxm : x ≈ₕ (m : ℝ*) := fun r hr => hx.1.trans (epsilon_lt_of_pos hr)
    exact hx.2 (h m hm hxm)

/-- A subset `M : Set ℝ` is closed if and only if every standard real infinitely close to an
element of `hyperSet M` belongs to `M`. -/
theorem isClosed_iff_infClose (M : Set ℝ) :
    IsClosed M ↔ ∀ x ∈ hyperSet M, ∀ y : ℝ, x ≈ₕ (y : ℝ*) → y ∈ M := by
  rw [← isOpen_compl_iff, isOpen_iff_monad]
  simp only [Set.mem_compl_iff, hyperSet_compl, Set.subset_def, monad, Set.mem_ofPred_eq]
  refine ⟨fun h x hx y hxy => by_contra fun hy => h y hy x hxy hx,
    fun h y hy x hxy hx => hy (h x hx y hxy)⟩

/-- A subset `M : Set ℝ` is compact if and only if every element of `hyperSet M` is infinitely
close to some standard point `y ∈ M`. -/
theorem isCompact_iff_nearstandard (M : Set ℝ) :
    IsCompact M ↔ ∀ x ∈ hyperSet M, ∃ y ∈ M, x ≈ₕ (y : ℝ*) := by
  rw [Metric.isCompact_iff_isClosed_bounded, isClosed_iff_infClose, isBounded_iff_forall_isFinite]
  refine ⟨fun ⟨hcl, hbd⟩ x hx => ?_, fun h => ⟨?_, ?_⟩⟩
  · obtain ⟨y, hxy⟩ := exists_stdPart (hbd x hx)
    exact ⟨y, hcl x hx y hxy, hxy⟩
  · intro x hx y hxy
    obtain ⟨m, hm, hxm⟩ := h x hx
    exact (std_eq_of_infClose (hxm.symm.trans hxy)) ▸ hm
  · intro x hx
    obtain ⟨y, _, hxy⟩ := h x hx
    exact isFinite_of_infClose_coe hxy

/-! ### Continuity and uniform continuity -/

/-- Nonstandard characterization of continuity within a set `M` at `m`. -/
theorem continuousWithinAt_iff_infClose (f : ℝ → ℝ) (M : Set ℝ) (m : ℝ) :
    ContinuousWithinAt f M m ↔
      ∀ m' ∈ hyperSet M, m' ≈ₕ (m : ℝ*) → hyperExt f m' ≈ₕ hyperExt f (m : ℝ*) := by
  rw [Metric.continuousWithinAt_iff]
  simp only [Real.dist_eq]
  refine ⟨fun hcont m' hm' hmm' eps heps => ?_, fun hinf => ?_⟩
  · obtain ⟨δ, hδ, hδ_imp⟩ := hcont eps heps
    have htr := transfer_forall₁ (fun u => u ∈ M → |u - m| < δ → |f u - f m| < eps) hδ_imp m'
    simp_transfer at htr
    simpa only [hyperExt_coe] using htr hm' (hmm' δ hδ)
  · by_contra! hnot
    obtain ⟨eps, heps, hex⟩ := hnot
    obtain ⟨x, hx⟩ := transfer_pos_exists
      (fun δ u => u ∈ M ∧ |u - m| < δ ∧ eps ≤ |f u - f m|) hex
    simp_transfer at hx
    have hxm : x ≈ₕ (m : ℝ*) := fun r hr => hx.2.1.trans (epsilon_lt_of_pos hr)
    have hlt := hinf x hx.1 hxm eps heps
    rw [hyperExt_coe] at hlt
    linarith [hx.2.2]

/-- Nonstandard characterization of continuity at a standard point `y`. -/
theorem continuousAt_iff_infClose (f : ℝ → ℝ) (y : ℝ) :
    ContinuousAt f y ↔ ∀ x : ℝ*, x ≈ₕ (y : ℝ*) → hyperExt f x ≈ₕ hyperExt f (y : ℝ*) := by
  rw [← continuousWithinAt_univ, continuousWithinAt_iff_infClose]
  simp only [hyperSet_univ, Set.mem_univ, forall_true_left]

/-- Nonstandard characterization of uniform continuity on `M : Set ℝ`. -/
theorem uniformContinuousOn_iff_infClose (f : ℝ → ℝ) (M : Set ℝ) :
    UniformContinuousOn f M ↔
      ∀ x ∈ hyperSet M, ∀ y ∈ hyperSet M, x ≈ₕ y → hyperExt f x ≈ₕ hyperExt f y := by
  rw [Metric.uniformContinuousOn_iff]
  simp only [Real.dist_eq]
  constructor
  · intro hunif x hx y hy hxy eps heps
    obtain ⟨δ, hδ, hδ_imp⟩ := hunif eps heps
    have htr := transfer_all
      (fun w : Fin 2 → ℝ => w 0 ∈ M → w 1 ∈ M → |w 0 - w 1| < δ → |f (w 0) - f (w 1)| < eps)
      (fun w h0 h1 hlt => hδ_imp (w 0) h0 (w 1) h1 hlt) ![x, y]
    simp_transfer at htr
    exact htr hx hy (hxy δ hδ)
  · intro h_inf
    by_contra! h_not_unif
    obtain ⟨eps, heps, h_ex⟩ := h_not_unif
    obtain ⟨x, y, hxy⟩ := transfer_pos_exists₂
      (fun δ u v => u ∈ M ∧ v ∈ M ∧ |u - v| < δ ∧ eps ≤ |f u - f v|)
      (fun δ hδ => by
        obtain ⟨u, hu, v, hv, hlt, hle⟩ := h_ex δ hδ
        exact ⟨u, v, hu, hv, hlt, hle⟩)
    simp_transfer at hxy
    have h_close : x ≈ₕ y := fun r hr => hxy.2.2.1.trans (epsilon_lt_of_pos hr)
    have hfxy := h_inf x hxy.1 y hxy.2.1 h_close eps heps
    linarith [hxy.2.2.2]

/-! ### Nonstandard proofs of classical theorems -/

/-- **Heine–Cantor theorem** via nonstandard analysis: a continuous function on a compact subset
of `ℝ` is uniformly continuous on it. -/
theorem uniformContinuousOn_of_compact {f : ℝ → ℝ} {M : Set ℝ}
    (hM : IsCompact M) (hf : ∀ m ∈ M, ContinuousWithinAt f M m) :
    UniformContinuousOn f M := by
  rw [uniformContinuousOn_iff_infClose]
  intro x hx y hy hxy
  obtain ⟨m, hm, hxm⟩ := (isCompact_iff_nearstandard M).mp hM x hx
  have hym : y ≈ₕ (m : ℝ*) := hxy.symm.trans hxm
  have hfxm : hyperExt f x ≈ₕ hyperExt f (m : ℝ*) :=
    (continuousWithinAt_iff_infClose f M m).mp (hf m hm) x hx hxm
  have hfym : hyperExt f y ≈ₕ hyperExt f (m : ℝ*) :=
    (continuousWithinAt_iff_infClose f M m).mp (hf m hm) y hy hym
  exact hfxm.trans hfym.symm

private lemma exists_grid_part {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b) (hsign : f a * f b ≤ 0) (c : ℝ)
    (hc : 0 < c) :
    ∃ x₀ x₁ : ℝ, x₀ ∈ Set.Icc a b ∧ x₁ ∈ Set.Icc a b ∧
      |x₀ - x₁| ≤ (b - a) / c ∧ f x₀ * f x₁ ≤ 0 := by
  obtain ⟨m, hm⟩ := exists_nat_gt c
  let p : ℕ → ℝ := fun j => a + (b - a) * j / (m + 1 : ℝ)
  have hba : 0 ≤ b - a := sub_nonneg.mpr hab
  have hp_mem : ∀ j ≤ m + 1, p j ∈ Set.Icc a b := fun j hj => by
    have h0 : 0 ≤ (b - a) * j / (m + 1 : ℝ) := by positivity
    have h1 : (b - a) * j / (m + 1 : ℝ) ≤ b - a := by
      rw [div_le_iff₀ (by positivity)]
      exact mul_le_mul_of_nonneg_left (by exact_mod_cast hj) hba
    exact ⟨by dsimp [p]; linarith, by dsimp [p]; linarith⟩
  have hex : ∃ j ≤ m, f (p j) * f (p (j + 1)) ≤ 0 := by
    by_contra! hall
    have hpos : ∀ j ≤ m + 1, 0 < f a * f (p j) := fun j hj => by
      induction j with
      | zero =>
        have h0 := hall 0 (Nat.zero_le m)
        simp only [p, Nat.cast_zero, mul_zero, zero_div, add_zero] at h0 ⊢
        exact mul_self_pos.mpr fun hz => by simp [hz] at h0
      | succ j ih =>
        have h1 := ih (by omega)
        have h2 := hall j (by omega)
        have hne : f (p j) ≠ 0 := fun hz => by simp [hz] at h1
        nlinarith [mul_self_pos.mpr hne]
    have hpm : p (m + 1) = b := by
      simp only [p, Nat.cast_add, Nat.cast_one]
      field_simp
      ring
    have h_end := hpos (m + 1) (le_refl _)
    rw [hpm] at h_end
    linarith
  obtain ⟨j, hjm, hjs⟩ := hex
  refine ⟨p j, p (j + 1), hp_mem j (by omega), hp_mem (j + 1) (by omega), ?_, hjs⟩
  have hdiff : p j - p (j + 1) = -((b - a) / (m + 1 : ℝ)) := by
    simp only [p, Nat.cast_add, Nat.cast_one]
    ring
  rw [hdiff, abs_neg, abs_of_nonneg (by positivity)]
  exact div_le_div_of_nonneg_left hba hc (by linarith)

private lemma exists_infinitesimal_sign_change {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hsign : f a * f b ≤ 0) :
    ∃ xL xR : ℝ*, xL ∈ hyperSet (Set.Icc a b) ∧ xR ∈ hyperSet (Set.Icc a b) ∧
      xL ≈ₕ xR ∧ hyperExt f xL * hyperExt f xR ≤ 0 := by
  have hex : ∀ c : ℝ, ∃ x₀ x₁ : ℝ, 0 < c →
      x₀ ∈ Set.Icc a b ∧ x₁ ∈ Set.Icc a b ∧ |x₀ - x₁| ≤ (b - a) / c ∧ f x₀ * f x₁ ≤ 0 := by
    intro c
    by_cases hc : 0 < c
    · obtain ⟨x₀, x₁, h1, h2, h3, h4⟩ := exists_grid_part hab hsign c hc
      exact ⟨x₀, x₁, fun _ => ⟨h1, h2, h3, h4⟩⟩
    · exact ⟨0, 0, fun h0 => False.elim (hc h0)⟩
  obtain ⟨xL, xR, hLR⟩ := transfer_forall_exists₂
    (fun c x₀ x₁ => 0 < c →
      x₀ ∈ Set.Icc a b ∧ x₁ ∈ Set.Icc a b ∧ |x₀ - x₁| ≤ (b - a) / c ∧ f x₀ * f x₁ ≤ 0) hex ω
  simp_transfer at hLR
  have h_all := hLR omega_pos
  refine ⟨xL, xR, h_all.1, h_all.2.1, fun r hr => ?_, h_all.2.2.2⟩
  have h_div_lt : ((b - a : ℝ) : ℝ*) / ω < (r : ℝ*) := by
    have htr := transfer_forall₁
      (fun c : ℝ => (|b - a| + 1) / r < c → (b - a) / c < r)
      (fun c hc => by
        have hc_pos : 0 < c := lt_trans (by positivity) hc
        rw [div_lt_iff₀ hc_pos]
        rw [div_lt_iff₀ hr] at hc
        nlinarith [abs_nonneg (b - a), le_abs_self (b - a)]) ω
    simp_transfer at htr
    exact htr (coe_lt_omega ((|b - a| + 1) / r))
  exact lt_of_le_of_lt h_all.2.2.1 h_div_lt

/-- **Bolzano's Intermediate Value Theorem** via nonstandard analysis. -/
theorem exists_zero_of_continuousOn_Icc {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf : ContinuousOn f (Set.Icc a b)) (hsign : f a * f b ≤ 0) :
    ∃ c ∈ Set.Icc a b, f c = 0 := by
  obtain ⟨xL, xR, hxL, hxR, hLR, h_change⟩ := exists_infinitesimal_sign_change hab hsign
  obtain ⟨c, hc, hxLc⟩ :=
    (isCompact_iff_nearstandard (Set.Icc a b)).mp isCompact_Icc xL hxL
  have hxRc : xR ≈ₕ (c : ℝ*) := hLR.symm.trans hxLc
  refine ⟨c, hc, ?_⟩
  by_contra hfc
  have hfL : hyperExt f xL ≈ₕ (f c : ℝ*) := by
    simpa only [hyperExt_coe] using
      (continuousWithinAt_iff_infClose f (Set.Icc a b) c).mp (hf c hc) xL hxL hxLc
  have hfR : hyperExt f xR ≈ₕ (f c : ℝ*) := by
    simpa only [hyperExt_coe] using
      (continuousWithinAt_iff_infClose f (Set.Icc a b) c).mp (hf c hc) xR hxR hxRc
  have h_same_sign : 0 < hyperExt f xL * hyperExt f xR :=
    mul_pos_of_infClose_coe_ne_zero hfL hfR hfc
  linarith

/-- **Extreme Value Boundedness Theorem** via nonstandard analysis: the continuous image of a
compact subset of `ℝ` is bounded. -/
theorem isBounded_image_of_compact {f : ℝ → ℝ} {M : Set ℝ}
    (hM : IsCompact M) (hf : ∀ y ∈ M, ContinuousAt f y) :
    Bornology.IsBounded (f '' M) := by
  rw [isBounded_iff_forall_isFinite, hyperSet_image]
  rintro _ ⟨x, hxM, rfl⟩
  obtain ⟨y, hyM, hxy⟩ := (isCompact_iff_nearstandard M).mp hM x hxM
  have hfxy : hyperExt f x ≈ₕ (f y : ℝ*) := by
    simpa only [hyperExt_coe] using (continuousAt_iff_infClose f y).mp (hf y hyM) x hxy
  exact isFinite_of_infClose_coe hfxy

end Hyperreal
