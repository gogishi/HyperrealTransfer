/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: [Your Name]
-/
import Mathlib.Analysis.Real.Hyperreal
import HyperrealTransfer.Germ

/-!
# The Transfer Principle for Hyperreal Numbers

This file defines the complete first-order language `Hyperreal.FullLanguage` containing symbols for
all `n`-ary functions and relations on `ℝ`, endows `ℝ*` with the corresponding ultraproduct
structure, and proves the Transfer Principle (`Hyperreal.transfer_sentence`, `Hyperreal.transfer_all`,
`Hyperreal.transfer_all_ex`, and convenience wrappers for 1- and 2-variable transfer).

Sequence and ultrafilter definitions (`ofSeq`, `hyperfilter`, `Germ`) are strictly encapsulated
within this module so downstream files work purely via the Transfer Principle (with
`open scoped Hyperreal`).

## Main definitions

* `Hyperreal.FullLanguage`: The full first-order language of `ℝ` with symbols for all `n`-ary
  functions and relations.
* `Hyperreal.hyperSet`: The nonstandard extension `^*M : Set ℝ*` of a subset `M : Set ℝ`.
* `Hyperreal.hyperExt`: The nonstandard extension `^*f : ℝ* → ℝ*` of a function `f : ℝ → ℝ`.
* `Hyperreal.hyperRel`: The `n`-ary nonstandard extension of a relation `(Fin n → ℝ) → Prop`.
* `Hyperreal.hyperFun`: The `n`-ary nonstandard extension of a function `(Fin n → ℝ) → ℝ`.

## Main statements

* `Hyperreal.transfer_sentence`: A sentence in `FullLanguage` holds in `ℝ*` iff it holds in `ℝ`.
* `Hyperreal.transfer_all`: Universal transfer for arbitrary `n`-ary predicates on `ℝ`.
* `Hyperreal.transfer_all_ex`: `∀∃`-transfer for arbitrary `(n + 1)`-ary relations on `ℝ`.
* `Hyperreal.transfer_forall₁`, `Hyperreal.transfer_forall_exists`,
  `Hyperreal.transfer_forall_imp_exists`, `Hyperreal.transfer_pos_exists`:
  Specialized transfer helpers for unary and binary predicates.
-/

open Filter FirstOrder Language

namespace Hyperreal

/-! ### Complete first-order signature on `ℝ` and `ℝ*` -/

/-- The complete first-order language of the real line, containing a function symbol for every
`n`-ary function `(Fin n → ℝ) → ℝ` and a relation symbol for every `n`-ary relation
`(Fin n → ℝ) → Prop`. -/
def FullLanguage : Language where
  Functions n := (Fin n → ℝ) → ℝ
  Relations n := (Fin n → ℝ) → Prop

scoped instance : FullLanguage.Structure ℝ where
  funMap f v := f v
  RelMap R v := R v

noncomputable scoped instance : FullLanguage.Structure ℝ* :=
  germStructure (hyperfilter ℕ) ℝ FullLanguage

/-- **The Transfer Principle** for sentences in `FullLanguage` between `ℝ` and `ℝ*`. -/
theorem transfer_sentence (φ : FullLanguage.Sentence) : ℝ* ⊨ φ ↔ ℝ ⊨ φ :=
  germ_realize_sentence (hyperfilter ℕ) ℝ FullLanguage φ

/-- Forward direction of `Hyperreal.transfer_sentence`: sentences true in `ℝ` hold in `ℝ*`. -/
lemma transfer_of_real {φ : FullLanguage.Sentence} (h : ℝ ⊨ φ) : ℝ* ⊨ φ :=
  (transfer_sentence φ).mpr h

/-! ### Nonstandard extensions of sets and unary functions -/

/-- Abbreviation viewing a subset `M : Set ℝ` as a unary relation symbol in `FullLanguage`. -/
abbrev setRel (M : Set ℝ) : FullLanguage.Relations 1 := fun v => v 0 ∈ M

/-- Abbreviation viewing a function `f : ℝ → ℝ` as a unary function symbol in `FullLanguage`. -/
abbrev unaryFun (f : ℝ → ℝ) : FullLanguage.Functions 1 := fun v => f (v 0)

/-- The nonstandard extension `^*M` of a subset `M : Set ℝ`. -/
noncomputable def hyperSet (M : Set ℝ) : Set ℝ* :=
  {x : ℝ* | Structure.RelMap (L := FullLanguage) (n := 1) (setRel M) ![x]}

/-- The nonstandard extension `^*f : ℝ* → ℝ*` of a function `f : ℝ → ℝ`. -/
noncomputable def hyperExt (f : ℝ → ℝ) (x : ℝ*) : ℝ* :=
  Structure.funMap (L := FullLanguage) (n := 1) (unaryFun f) ![x]

@[simp]
lemma mem_hyperSet_iff (M : Set ℝ) (x : ℝ*) :
    x ∈ hyperSet M ↔ Structure.RelMap (L := FullLanguage) (n := 1) (setRel M) ![x] :=
  Iff.rfl

/-- Characterization of `hyperExt` in terms of `Filter.Germ.map`. -/
lemma hyperExt_eq_map (f : ℝ → ℝ) (x : ℝ*) : hyperExt f x = Germ.map f x :=
  germ_funMap_unary (hyperfilter ℕ) ℝ FullLanguage (unaryFun f) f (fun _ => rfl) x

@[simp]
lemma hyperExt_coe (f : ℝ → ℝ) (c : ℝ) : hyperExt f (c : ℝ*) = (f c : ℝ*) := by
  rw [hyperExt_eq_map]; rfl

/-! ### `n`-ary extensions of relations and functions -/

/-- The `n`-ary nonstandard extension of a relation `R : (Fin n → ℝ) → Prop`. -/
noncomputable def hyperRel {n : ℕ} (R : (Fin n → ℝ) → Prop) (v : Fin n → ℝ*) : Prop :=
  Structure.RelMap (L := FullLanguage) (n := n) R v

/-- The `n`-ary nonstandard extension of a function `f : (Fin n → ℝ) → ℝ`. -/
noncomputable def hyperFun {n : ℕ} (f : (Fin n → ℝ) → ℝ) (v : Fin n → ℝ*) : ℝ* :=
  Structure.funMap (L := FullLanguage) (n := n) f v

private lemma hyperRel_ofSeq {n : ℕ} (R : (Fin n → ℝ) → Prop) (a : Fin n → ℕ → ℝ) :
    hyperRel R (fun i => ofSeq (a i)) ↔ ∀ᶠ k in hyperfilter ℕ, R (fun i => a i k) := by
  dsimp [hyperRel, germStructure, germEquivProduct, Structure.RelMap]
  change Quotient.lift _ _ (Quotient.finChoice fun i => Quotient.mk _ (a i)) ↔ _
  rw [Quotient.finChoice_eq]
  rfl

private lemma hyperFun_ofSeq {n : ℕ} (f : (Fin n → ℝ) → ℝ) (a : Fin n → ℕ → ℝ) :
    hyperFun f (fun i => ofSeq (a i)) = ofSeq (fun k => f (fun i => a i k)) := by
  dsimp [hyperFun, germStructure, germEquivProduct, Structure.funMap]
  change (Quotient.congrRight _).symm
    (Quotient.map _ _ (Quotient.finChoice fun i => Quotient.mk _ (a i))) = _
  rw [Quotient.finChoice_eq]
  rfl

/-! ### Homomorphism properties of `hyperRel` and `hyperFun` -/

section Homomorphism

variable {n : ℕ}

private lemma exists_seq_tuple (v : Fin n → ℝ*) :
    ∃ a : Fin n → ℕ → ℝ, v = fun i => ofSeq (a i) := by
  choose a ha using fun i => ofSeq_surjective (v i)
  exact ⟨a, funext fun i => (ha i).symm⟩

/-! #### Logical connectives -/

@[simp] lemma hyperRel_and (P Q : (Fin n → ℝ) → Prop) (v : Fin n → ℝ*) :
    hyperRel (fun x => P x ∧ Q x) v ↔ hyperRel P v ∧ hyperRel Q v := by
  rcases exists_seq_tuple v with ⟨a, rfl⟩
  simp only [hyperRel_ofSeq, Filter.eventually_and]

@[simp] lemma hyperRel_or (P Q : (Fin n → ℝ) → Prop) (v : Fin n → ℝ*) :
    hyperRel (fun x => P x ∨ Q x) v ↔ hyperRel P v ∨ hyperRel Q v := by
  rcases exists_seq_tuple v with ⟨a, rfl⟩
  simp only [hyperRel_ofSeq]
  exact (hyperfilter ℕ).eventually_or

@[simp] lemma hyperRel_not (P : (Fin n → ℝ) → Prop) (v : Fin n → ℝ*) :
    hyperRel (fun x => ¬ P x) v ↔ ¬ hyperRel P v := by
  rcases exists_seq_tuple v with ⟨a, rfl⟩
  simp only [hyperRel_ofSeq]
  exact (hyperfilter ℕ).compl_mem_iff_notMem

@[simp] lemma hyperRel_imp (P Q : (Fin n → ℝ) → Prop) (v : Fin n → ℝ*) :
    hyperRel (fun x => P x → Q x) v ↔ (hyperRel P v → hyperRel Q v) := by
  simp only [imp_iff_not_or, hyperRel_or, hyperRel_not]

@[simp] lemma hyperRel_iff (P Q : (Fin n → ℝ) → Prop) (v : Fin n → ℝ*) :
    hyperRel (fun x => P x ↔ Q x) v ↔ (hyperRel P v ↔ hyperRel Q v) := by
  simp only [iff_def, hyperRel_and, hyperRel_imp]

/-! #### Order and equality -/

@[simp] lemma hyperRel_lt (f g : (Fin n → ℝ) → ℝ) (v : Fin n → ℝ*) :
    hyperRel (fun x => f x < g x) v ↔ hyperFun f v < hyperFun g v := by
  rcases exists_seq_tuple v with ⟨a, rfl⟩
  simp only [hyperRel_ofSeq, hyperFun_ofSeq]
  exact ofSeq_lt_ofSeq.symm

@[simp] lemma hyperRel_le (f g : (Fin n → ℝ) → ℝ) (v : Fin n → ℝ*) :
    hyperRel (fun x => f x ≤ g x) v ↔ hyperFun f v ≤ hyperFun g v := by
  rcases exists_seq_tuple v with ⟨a, rfl⟩
  simp only [hyperRel_ofSeq, hyperFun_ofSeq]
  exact ofSeq_le_ofSeq.symm

@[simp] lemma hyperRel_eq (f g : (Fin n → ℝ) → ℝ) (v : Fin n → ℝ*) :
    hyperRel (fun x => f x = g x) v ↔ hyperFun f v = hyperFun g v := by
  rcases exists_seq_tuple v with ⟨a, rfl⟩
  simp only [hyperRel_ofSeq, hyperFun_ofSeq]
  exact Germ.coe_eq.symm

/-! #### Projections, constants, and arithmetic -/

@[simp] lemma hyperFun_proj (i : Fin n) (v : Fin n → ℝ*) :
    hyperFun (fun x => x i) v = v i := by
  rcases exists_seq_tuple v with ⟨a, rfl⟩
  simp only [hyperFun_ofSeq]

@[simp] lemma hyperFun_const (c : ℝ) (v : Fin n → ℝ*) :
    hyperFun (fun _ => c) v = (c : ℝ*) := by
  rcases exists_seq_tuple v with ⟨a, rfl⟩
  simp only [hyperFun_ofSeq]; rfl

@[simp] lemma hyperFun_add (f g : (Fin n → ℝ) → ℝ) (v : Fin n → ℝ*) :
    hyperFun (fun x => f x + g x) v = hyperFun f v + hyperFun g v := by
  rcases exists_seq_tuple v with ⟨a, rfl⟩
  simp only [hyperFun_ofSeq]; rfl

@[simp] lemma hyperFun_sub (f g : (Fin n → ℝ) → ℝ) (v : Fin n → ℝ*) :
    hyperFun (fun x => f x - g x) v = hyperFun f v - hyperFun g v := by
  rcases exists_seq_tuple v with ⟨a, rfl⟩
  simp only [hyperFun_ofSeq]; rfl

@[simp] lemma hyperFun_mul (f g : (Fin n → ℝ) → ℝ) (v : Fin n → ℝ*) :
    hyperFun (fun x => f x * g x) v = hyperFun f v * hyperFun g v := by
  rcases exists_seq_tuple v with ⟨a, rfl⟩
  simp only [hyperFun_ofSeq]; rfl

@[simp] lemma hyperFun_div (f g : (Fin n → ℝ) → ℝ) (v : Fin n → ℝ*) :
    hyperFun (fun x => f x / g x) v = hyperFun f v / hyperFun g v := by
  rcases exists_seq_tuple v with ⟨a, rfl⟩
  simp only [hyperFun_ofSeq]; rfl

@[simp] lemma hyperFun_neg (f : (Fin n → ℝ) → ℝ) (v : Fin n → ℝ*) :
    hyperFun (fun x => -f x) v = -hyperFun f v := by
  rcases exists_seq_tuple v with ⟨a, rfl⟩
  simp only [hyperFun_ofSeq]; rfl

@[simp] lemma hyperFun_inv (f : (Fin n → ℝ) → ℝ) (v : Fin n → ℝ*) :
    hyperFun (fun x => (f x)⁻¹) v = (hyperFun f v)⁻¹ := by
  rcases exists_seq_tuple v with ⟨a, rfl⟩
  simp only [hyperFun_ofSeq]; rfl

@[simp] lemma hyperFun_pow (f : (Fin n → ℝ) → ℝ) (k : ℕ) (v : Fin n → ℝ*) :
    hyperFun (fun x => f x ^ k) v = hyperFun f v ^ k := by
  rcases exists_seq_tuple v with ⟨a, rfl⟩
  simp only [hyperFun_ofSeq]; rfl

@[simp] lemma hyperFun_abs (f : (Fin n → ℝ) → ℝ) (v : Fin n → ℝ*) :
    hyperFun (fun x => |f x|) v = |hyperFun f v| := by
  rcases exists_seq_tuple v with ⟨a, rfl⟩
  simp only [hyperFun_ofSeq]; rfl

@[simp] lemma hyperFun_max (f g : (Fin n → ℝ) → ℝ) (v : Fin n → ℝ*) :
    hyperFun (fun x => max (f x) (g x)) v = max (hyperFun f v) (hyperFun g v) := by
  rcases exists_seq_tuple v with ⟨a, rfl⟩
  simp only [hyperFun_ofSeq]; rfl

@[simp] lemma hyperFun_min (f g : (Fin n → ℝ) → ℝ) (v : Fin n → ℝ*) :
    hyperFun (fun x => min (f x) (g x)) v = min (hyperFun f v) (hyperFun g v) := by
  rcases exists_seq_tuple v with ⟨a, rfl⟩
  simp only [hyperFun_ofSeq]; rfl

/-! #### Set membership and unary function application -/

@[simp] lemma hyperRel_mem (M : Set ℝ) (f : (Fin n → ℝ) → ℝ) (v : Fin n → ℝ*) :
    hyperRel (fun x => f x ∈ M) v ↔ hyperFun f v ∈ hyperSet M := by
  rcases exists_seq_tuple v with ⟨a, rfl⟩
  simp only [hyperRel_ofSeq, hyperFun_ofSeq]
  rfl

@[simp] lemma hyperFun_comp (g : ℝ → ℝ) (f : (Fin n → ℝ) → ℝ) (v : Fin n → ℝ*) :
    hyperFun (fun x => g (f x)) v = hyperExt g (hyperFun f v) := by
  rcases exists_seq_tuple v with ⟨a, rfl⟩
  simp only [hyperFun_ofSeq, hyperExt_eq_map]
  rfl

end Homomorphism

/-! ### Transfer simplification tactic -/

/-- Simplifies `hyperRel` and `hyperFun` homomorphism expressions along with tuple projections. -/
syntax "simp_transfer" (Lean.Parser.Tactic.location)? : tactic

macro_rules
  | `(tactic| simp_transfer $[$loc]?) =>
    `(tactic| simp only [hyperRel_and, hyperRel_or, hyperRel_not, hyperRel_imp, hyperRel_iff,
      hyperRel_lt, hyperRel_le, hyperRel_eq, hyperRel_mem, hyperFun_proj, hyperFun_const,
      hyperFun_add, hyperFun_sub, hyperFun_mul, hyperFun_div, hyperFun_neg, hyperFun_inv,
      hyperFun_pow, hyperFun_abs, hyperFun_max, hyperFun_min, hyperFun_comp, hyperExt_coe,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.tail_cons, Matrix.vecHead] $[$loc]?)

/-! ### General transfer principles for `n`-ary formulas -/

section GeneralTransfer

/-- Universal closure of a bounded formula with `n` free variables. -/
private def closeAll : ∀ {n : ℕ}, FullLanguage.BoundedFormula Empty n → FullLanguage.Sentence
  | 0, φ => φ
  | _ + 1, φ => closeAll (∀' φ)

private lemma realize_closeAll {M : Type*} [FullLanguage.Structure M] :
    ∀ {n : ℕ} (φ : FullLanguage.BoundedFormula Empty n),
      (M ⊨ closeAll φ) ↔ ∀ v : Fin n → M, φ.Realize Empty.elim v
  | 0, φ => by
    simp only [closeAll, Sentence.Realize, Formula.Realize]
    exact ⟨fun h v => by convert h, fun h => by convert h Fin.elim0⟩
  | n + 1, φ => by
    simp only [closeAll]
    rw [realize_closeAll (∀' φ)]
    refine ⟨fun h v => ?_, fun h v => BoundedFormula.realize_all.mpr fun x => h (Fin.snoc v x)⟩
    have := h (Fin.init v)
    rw [BoundedFormula.realize_all] at this
    convert this (v (Fin.last n))
    exact (Fin.snoc_init_self v).symm

/-- Atomic `n`-ary relation formula `R(&0, ..., &(n-1))` in `FullLanguage`. -/
private def relAtom {n : ℕ} (R : (Fin n → ℝ) → Prop) : FullLanguage.BoundedFormula Empty n :=
  BoundedFormula.rel (R : FullLanguage.Relations n) (fun i => Term.var (Sum.inr i))

private lemma realize_relAtom {M : Type*} [FullLanguage.Structure M] {n : ℕ}
    (R : (Fin n → ℝ) → Prop) (v : Fin n → M) :
    (relAtom R).Realize Empty.elim v ↔ Structure.RelMap (L := FullLanguage) R v := by
  dsimp [relAtom, BoundedFormula.realize_rel]
  rfl

/-- **Universal Transfer Principle (`∀`)**: Any `n`-ary property `P` that holds for all tuples in
`ℝ` holds in `hyperRel P v` for any tuple `v : Fin n → ℝ*`. -/
theorem transfer_all {n : ℕ} (P : (Fin n → ℝ) → Prop)
    (h : ∀ v : Fin n → ℝ, P v) (v : Fin n → ℝ*) :
    hyperRel P v := by
  have hR : ℝ ⊨ closeAll (relAtom P) := by
    rw [realize_closeAll]
    intro u
    rw [realize_relAtom]
    exact h u
  have hStar := transfer_of_real hR
  rw [realize_closeAll] at hStar
  exact (realize_relAtom P v).mp (hStar v)

/-- **Universal-Existential Transfer Principle (`∀∃`)**: If `∀ v : Fin n → ℝ, ∃ y : ℝ, R v y`,
then for any `v : Fin n → ℝ*`, there exists `y : ℝ*` such that
`hyperRel (fun w => R (Fin.init w) (w (Fin.last n))) (Fin.snoc v y)`. -/
theorem transfer_all_ex {n : ℕ} (R : (Fin n → ℝ) → ℝ → Prop)
    (h : ∀ v : Fin n → ℝ, ∃ y : ℝ, R v y) (v : Fin n → ℝ*) :
    ∃ y : ℝ*, hyperRel (fun w : Fin (n + 1) → ℝ => R (Fin.init w) (w (Fin.last n)))
      (Fin.snoc v y) := by
  let R' : (Fin (n + 1) → ℝ) → Prop := fun w => R (Fin.init w) (w (Fin.last n))
  have hR : ℝ ⊨ closeAll (∃' relAtom R') := by
    rw [realize_closeAll]
    intro u
    rw [BoundedFormula.realize_ex]
    obtain ⟨y, hy⟩ := h u
    refine ⟨y, (realize_relAtom R' (Fin.snoc u y)).mpr ?_⟩
    dsimp [R', Structure.RelMap]
    simpa only [Fin.init_snoc, Fin.snoc_last] using hy
  have hStar := transfer_of_real hR
  rw [realize_closeAll] at hStar
  have hv := hStar v
  rw [BoundedFormula.realize_ex] at hv
  obtain ⟨y, hy⟩ := hv
  exact ⟨y, (realize_relAtom R' (Fin.snoc v y)).mp hy⟩

/-- Two-quantifier variant of `transfer_all_ex` (`∀∃∃`). -/
theorem transfer_all_ex₂ {n : ℕ} (R : (Fin n → ℝ) → ℝ → ℝ → Prop)
    (h : ∀ v : Fin n → ℝ, ∃ y z : ℝ, R v y z) (v : Fin n → ℝ*) :
    ∃ y z : ℝ*, hyperRel
      (fun w : Fin (n + 2) → ℝ =>
        R (Fin.init (Fin.init w)) (w (Fin.last n).castSucc) (w (Fin.last (n + 1))))
      (Fin.snoc (Fin.snoc v y) z) := by
  let R' : (Fin (n + 2) → ℝ) → Prop :=
    fun w => R (Fin.init (Fin.init w)) (w (Fin.last n).castSucc) (w (Fin.last (n + 1)))
  have hR : ℝ ⊨ closeAll (∃' ∃' relAtom R') := by
    rw [realize_closeAll]
    intro u
    rw [BoundedFormula.realize_ex]
    obtain ⟨y, z, hyz⟩ := h u
    refine ⟨y, BoundedFormula.realize_ex.mpr
      ⟨z, (realize_relAtom R' (Fin.snoc (Fin.snoc u y) z)).mpr ?_⟩⟩
    dsimp [R', Structure.RelMap]
    simpa only [Fin.init_snoc, Fin.snoc_castSucc, Fin.snoc_last] using hyz
  have hStar := transfer_of_real hR
  rw [realize_closeAll] at hStar
  have hv := hStar v
  rw [BoundedFormula.realize_ex] at hv
  obtain ⟨y, hy⟩ := hv
  rw [BoundedFormula.realize_ex] at hy
  obtain ⟨z, hz⟩ := hy
  exact ⟨y, z, (realize_relAtom R' (Fin.snoc (Fin.snoc v y) z)).mp hz⟩

end GeneralTransfer

/-! ### Specialized transfer helpers for low-arity formulas -/

section SpecializedTransfer

/-- Universal transfer for unary predicates on `ℝ`. -/
theorem transfer_forall₁ (P : ℝ → Prop) (h : ∀ x : ℝ, P x) (x : ℝ*) :
    hyperRel (fun v : Fin 1 → ℝ => P (v 0)) ![x] :=
  transfer_all (fun v : Fin 1 → ℝ => P (v 0)) (fun v => h (v 0)) ![x]

/-- Universal-existential transfer for binary relations on `ℝ`. -/
theorem transfer_forall_exists (R : ℝ → ℝ → Prop) (h : ∀ x : ℝ, ∃ y : ℝ, R x y) (x : ℝ*) :
    ∃ y : ℝ*, hyperRel (fun w : Fin 2 → ℝ => R (w 0) (w 1)) ![x, y] := by
  obtain ⟨y, hy⟩ := transfer_all_ex (fun v : Fin 1 → ℝ => fun y => R (v 0) y)
    (fun v => h (v 0)) ![x]
  have hvec : Fin.snoc ![x] y = ![x, y] := funext fun i => by fin_cases i <;> rfl
  rw [hvec] at hy
  exact ⟨y, hy⟩

/-- Universal-existential transfer with two existential witnesses (`∀ x, ∃ y z, R x y z`). -/
theorem transfer_forall_exists₂ (R : ℝ → ℝ → ℝ → Prop)
    (h : ∀ x : ℝ, ∃ y z : ℝ, R x y z) (x : ℝ*) :
    ∃ y z : ℝ*, hyperRel (fun w : Fin 3 → ℝ => R (w 0) (w 1) (w 2)) ![x, y, z] := by
  obtain ⟨y, z, hyz⟩ := transfer_all_ex₂ (fun v : Fin 1 → ℝ => fun y z => R (v 0) y z)
    (fun v => h (v 0)) ![x]
  have hvec : Fin.snoc (Fin.snoc ![x] y) z = ![x, y, z] :=
    funext fun i => by fin_cases i <;> rfl
  rw [hvec] at hyz
  exact ⟨y, z, hyz⟩

private lemma hyperRel_comp_unary {n : ℕ} (P : ℝ → Prop) (f : (Fin n → ℝ) → ℝ) (v : Fin n → ℝ*) :
    hyperRel (fun x => P (f x)) v ↔ hyperRel (fun u : Fin 1 → ℝ => P (u 0)) ![hyperFun f v] := by
  rcases exists_seq_tuple v with ⟨a, rfl⟩
  simp only [hyperFun_ofSeq]
  set b : ℕ → ℝ := fun k => f (fun i => a i k)
  have h1 : (![ofSeq b] : Fin 1 → ℝ*) = fun j => ofSeq (![b] j) :=
    funext fun j => by fin_cases j; rfl
  rw [h1, hyperRel_ofSeq, hyperRel_ofSeq]
  simp only [Matrix.cons_val_zero]
  rfl

/-- Conditional universal-existential transfer (`∀ x, P x → ∃ y, R x y`): given `x : ℝ*`
satisfying `hyperRel (fun v => P (v 0)) ![x]`, produces `y : ℝ*` satisfying
`hyperRel (fun w => R (w 0) (w 1)) ![x, y]`. -/
theorem transfer_forall_imp_exists (P : ℝ → Prop) (R : ℝ → ℝ → Prop)
    (h : ∀ x : ℝ, P x → ∃ y : ℝ, R x y) (x : ℝ*)
    (hx : hyperRel (fun v : Fin 1 → ℝ => P (v 0)) ![x]) :
    ∃ y : ℝ*, hyperRel (fun w : Fin 2 → ℝ => R (w 0) (w 1)) ![x, y] := by
  have hex : ∀ u : ℝ, ∃ y : ℝ, P u → R u y := fun u => by
    by_cases hu : P u
    · obtain ⟨y, hy⟩ := h u hu
      exact ⟨y, fun _ => hy⟩
    · exact ⟨0, fun h0 => False.elim (hu h0)⟩
  obtain ⟨y, hy⟩ := transfer_forall_exists (fun u y => P u → R u y) hex x
  simp_transfer at hy
  rw [hyperRel_comp_unary] at hy
  simp_transfer at hy
  exact ⟨y, hy hx⟩

/-- Two-variable conditional universal-existential transfer (`∀ x, P x → ∃ y z, R x y z`). -/
theorem transfer_forall_imp_exists₂ (P : ℝ → Prop) (R : ℝ → ℝ → ℝ → Prop)
    (h : ∀ x : ℝ, P x → ∃ y z : ℝ, R x y z) (x : ℝ*)
    (hx : hyperRel (fun v : Fin 1 → ℝ => P (v 0)) ![x]) :
    ∃ y z : ℝ*, hyperRel (fun w : Fin 3 → ℝ => R (w 0) (w 1) (w 2)) ![x, y, z] := by
  have hex : ∀ u : ℝ, ∃ y z : ℝ, P u → R u y z := fun u => by
    by_cases hu : P u
    · obtain ⟨y, z, hyz⟩ := h u hu
      exact ⟨y, z, fun _ => hyz⟩
    · exact ⟨0, 0, fun h0 => False.elim (hu h0)⟩
  obtain ⟨y, z, hyz⟩ := transfer_forall_exists₂ (fun u y z => P u → R u y z) hex x
  simp_transfer at hyz
  rw [hyperRel_comp_unary] at hyz
  simp_transfer at hyz
  exact ⟨y, z, hyz hx⟩

/-- Pure nonstandard instantiation at `ε`: from `∀ δ > 0, ∃ u, P δ u`, produces a hyperreal
witness `x : ℝ*` satisfying `hyperRel (fun w : Fin 2 → ℝ => P (w 0) (w 1)) ![ε, x]`. -/
theorem transfer_pos_exists (P : ℝ → ℝ → Prop) (h : ∀ δ : ℝ, 0 < δ → ∃ u : ℝ, P δ u) :
    ∃ x : ℝ*, hyperRel (fun w : Fin 2 → ℝ => P (w 0) (w 1)) ![ε, x] :=
  transfer_forall_imp_exists (fun δ => 0 < δ) P h ε
    (by simp_transfer; exact epsilon_pos)

/-- Two-variable pure nonstandard instantiation at `ε`: from `∀ δ > 0, ∃ u v, P δ u v`,
produces hyperreal witnesses `x y : ℝ*` satisfying
`hyperRel (fun w : Fin 3 → ℝ => P (w 0) (w 1) (w 2)) ![ε, x, y]`. -/
theorem transfer_pos_exists₂ (P : ℝ → ℝ → ℝ → Prop)
    (h : ∀ δ : ℝ, 0 < δ → ∃ u v : ℝ, P δ u v) :
    ∃ x y : ℝ*, hyperRel (fun w : Fin 3 → ℝ => P (w 0) (w 1) (w 2)) ![ε, x, y] :=
  transfer_forall_imp_exists₂ (fun δ => 0 < δ) P h ε
    (by simp_transfer; exact epsilon_pos)

end SpecializedTransfer

end Hyperreal
