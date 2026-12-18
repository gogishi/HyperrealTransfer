import Mathlib.ModelTheory.Ultraproducts
import Mathlib.ModelTheory.ElementaryMaps
import Mathlib.Analysis.Real.Hyperreal

set_option linter.style.header false

/-!
# Принцип переноса (теорема Лося) для гипердействительных чисел

Минималистичная и самодостаточная база (Шень, «Теории и модели», § 5.7, с. 210–212):
1. Мост между `Filter.Germ (hyperfilter ℕ) ℝ` и ультрастепенью
(`germStructure`, `germ_realize_sentence`).
2. Полная сигнатура `FullRealLang` на `ℝ` и `ℝ*` и принцип переноса (`transfer_sentence`).
3. Нестандартные расширения множеств (`hyperSet`) и функций (`hyperExt`).
4. Чистые комбинаторы переноса (`transfer_forall₁`, `transfer_forall_exists`,
 `transfer_imp₁`, `transfer_iff₁`).
-/

open FirstOrder Language Filter

namespace FirstOrder.Language

section GermUltraproduct

variable {α : Type*} (U : Ultrafilter α) (M : Type*)

/-- Каноническая биекция между ростками фильтра и ультрастепенью по ультрафильтру. -/
def germEquivProduct : Germ (U : Filter α) M ≃ (U : Filter α).Product (fun _ => M) :=
  Quotient.congrRight fun _ _ => Iff.rfl

/-- Перенос структуры первого порядка языка `L` с `M` на `Germ U M` через ультрастепень. -/
@[instance_reducible]
def germStructure (L : Language) [L.Structure M] : L.Structure (Germ (U : Filter α) M) where
  funMap f v := (germEquivProduct U M).symm (Structure.funMap f (germEquivProduct U M ∘ v))
  RelMap R v := Structure.RelMap R (germEquivProduct U M ∘ v)

/-- Канонический изоморфизм `L`-структур между `Germ U M` и
ультрастепенью `U.Product (fun _ => M)`. -/
def germIsoProduct (L : Language) [L.Structure M] :
    letI := germStructure U M L
    Germ (U : Filter α) M ≃[L] (U : Filter α).Product (fun _ => M) :=
  letI := germStructure U M L
  { toEquiv := germEquivProduct U M
    map_fun' := fun _ _ => (germEquivProduct U M).apply_symm_apply _
    map_rel' := fun _ _ => Iff.rfl }

/-- **Теорема Лося** для замкнутых формул (предложений) на `Germ U M`. -/
theorem germ_realize_sentence [Nonempty M] (L : Language) [L.Structure M] (φ : L.Sentence) :
    letI := germStructure U M L
    Germ (U : Filter α) M ⊨ φ ↔ M ⊨ φ := by
  let := germStructure U M L
  rw [StrongHomClass.realize_sentence (germIsoProduct U M L), Ultraproduct.sentence_realize]
  exact eventually_const

/-- Совместимость унарной операции `funMap` на ростках с поточечным поднятием `Germ.map`. -/
lemma germ_funMap_unary (L : Language) [L.Structure M] (f : L.Functions 1) (g : M → M)
    (hg : ∀ x : M, Structure.funMap f ![x] = g x) (x : Germ (U : Filter α) M) :
    letI := germStructure U M L
    Structure.funMap f ![x] = Germ.map g x := by
  let := germStructure U M L
  induction x using Quotient.inductionOn with
  | h a =>
    refine Germ.coe_eq.mpr (Eventually.of_forall fun i => ?_)
    dsimp [germStructure, germEquivProduct, Germ.map]
    rw [← hg (a i)]
    exact congr_arg (Structure.funMap f) (funext fun j => by fin_cases j; rfl)

end GermUltraproduct

end FirstOrder.Language

namespace Hyperreal

open FirstOrder Language

/-! ### Полная сигнатура первого порядка на `ℝ` и `ℝ*` (Шень, с. 210–211) -/

/-- Полный язык первого порядка вещественной прямой:
содержит символы для всех `n`-арных функций и `n`-арных отношений на `ℝ`. -/
def FullRealLang : Language where
  Functions n := (Fin n → ℝ) → ℝ
  Relations n := (Fin n → ℝ) → Prop

instance : FullRealLang.Structure ℝ where
  funMap f v := f v
  RelMap R v := R v

noncomputable instance : FullRealLang.Structure ℝ* :=
  germStructure (hyperfilter ℕ) ℝ FullRealLang

/-- **Принцип переноса** для предложений языка `FullRealLang` между `ℝ` и `ℝ*`. -/
theorem transfer_sentence (φ : FullRealLang.Sentence) : ℝ* ⊨ φ ↔ ℝ ⊨ φ :=
  germ_realize_sentence (hyperfilter ℕ) ℝ FullRealLang φ

lemma transfer_of_real {φ : FullRealLang.Sentence} (h : ℝ ⊨ φ) : ℝ* ⊨ φ :=
  (transfer_sentence φ).mpr h

/-! ### Нестандартные расширения множеств (`^*M`) и функций (`^*f`) -/

abbrev setRel (M : Set ℝ) : FullRealLang.Relations 1 := fun v => v 0 ∈ M
abbrev unaryFun (f : ℝ → ℝ) : FullRealLang.Functions 1 := fun v => f (v 0)

/-- Нестандартное расширение `^*M` множества `M ⊆ ℝ` (Шень, с. 211–212). -/
noncomputable def hyperSet (M : Set ℝ) : Set ℝ* :=
  {x : ℝ* | Structure.RelMap (L := FullRealLang) (n := 1) (setRel M) ![x]}

/-- Нестандартное расширение `^*f : ℝ* → ℝ*` функции `f : ℝ → ℝ` (Шень, с. 211–213). -/
noncomputable def hyperExt (f : ℝ → ℝ) (x : ℝ*) : ℝ* :=
  Structure.funMap (L := FullRealLang) (n := 1) (unaryFun f) ![x]

@[simp]
lemma mem_hyperSet_iff (M : Set ℝ) (x : ℝ*) :
    x ∈ hyperSet M ↔ Structure.RelMap (L := FullRealLang) (n := 1) (setRel M) ![x] :=
  Iff.rfl

lemma hyperExt_eq_map (f : ℝ → ℝ) (x : ℝ*) : hyperExt f x = Germ.map f x :=
  germ_funMap_unary (hyperfilter ℕ) ℝ FullRealLang (unaryFun f) f (fun _ => rfl) x

@[simp]
lemma hyperExt_coe (f : ℝ → ℝ) (c : ℝ) : hyperExt f (c : ℝ*) = (f c : ℝ*) := by
  rw [hyperExt_eq_map]; rfl

/-! ### Вспомогательные леммы и тактика раскрытия `Realize` -/

lemma realize_boundedFormula₂ {L : Language} {M : Type*} [L.Structure M]
    {α : Type*} {n : ℕ} (R : L.Relations 2) (t₁ t₂ : L.Term (α ⊕ Fin n))
    (v : α → M) (xs : Fin n → M) :
    (Relations.boundedFormula₂ R t₁ t₂).Realize v xs ↔
      Structure.RelMap R ![t₁.realize (Sum.elim v xs), t₂.realize (Sum.elim v xs)] := by
  simp only [Relations.boundedFormula₂, BoundedFormula.realize_rel]
  refine iff_of_eq (congr_arg (Structure.RelMap R) ?_)
  ext i; fin_cases i <;> rfl

lemma realize_funMap₁ {L : Language} {M : Type*} [L.Structure M]
    (f : L.Functions 1) (v : Fin 1 → M) :
    Structure.funMap f v = Structure.funMap f ![v 0] :=
  congr_arg (Structure.funMap f) (funext fun i => by fin_cases i; rfl)

lemma snoc_fin2_zero {α : Type*} (v : Fin 1 → α) (x : α) :
    @Fin.snoc 1 (fun _ => α) v x (0 : Fin 2) = v 0 := rfl

lemma snoc_fin2_one {α : Type*} (v : Fin 1 → α) (x : α) :
    @Fin.snoc 1 (fun _ => α) v x (1 : Fin 2) = x := rfl

lemma snoc_fin1_zero {α : Type*} (v : Fin 0 → α) (x : α) :
    @Fin.snoc 0 (fun _ => α) v x (0 : Fin 1) = x := rfl

macro "unfold_realize" loc:(ppSpace Lean.Parser.Tactic.location)? : tactic =>
  `(tactic| simp only [Sentence.Realize, Formula.Realize, BoundedFormula.realize_all,
    BoundedFormula.realize_iff, BoundedFormula.realize_ex, BoundedFormula.realize_inf,
    BoundedFormula.realize_imp, BoundedFormula.realize_sup, BoundedFormula.realize_not,
    Relations.boundedFormula₁, Hyperreal.realize_boundedFormula₂,
    BoundedFormula.realize_rel, BoundedFormula.realize_bdEqual,
    Term.realize_func, Hyperreal.realize_funMap₁, Term.realize_var, Function.comp_apply,
    Sum.elim_inl, Sum.elim_inr,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
    Hyperreal.snoc_fin2_zero, Hyperreal.snoc_fin2_one, Hyperreal.snoc_fin1_zero] $(loc)?)

/-! ### Готовые комбинаторы принципа переноса -/

/-- Перенос унарного всеобщего утверждения `∀ x : ℝ, P x` на `ℝ*`. -/
theorem transfer_forall₁ (P : ℝ → Prop) (h : ∀ x : ℝ, P x) (x : ℝ*) :
    Structure.RelMap (L := FullRealLang) (n := 1) (fun v => P (v 0)) ![x] := by
  let R : FullRealLang.Relations 1 := fun v => P (v 0)
  have hs : ℝ ⊨ ∀' Relations.boundedFormula₁ R &0 := by
    unfold_realize; exact h
  have hs' := transfer_of_real hs
  unfold_realize at hs'
  exact hs' x

/-- Перенос утверждения вида `∀ x : ℝ, ∃ y : ℝ, P x y` на `ℝ*`. -/
theorem transfer_forall_exists (P : ℝ → ℝ → Prop) (h : ∀ x : ℝ, ∃ y : ℝ, P x y) (x : ℝ*) :
    ∃ y : ℝ*, Structure.RelMap (L := FullRealLang) (n := 2) (fun v => P (v 0) (v 1)) ![x, y] := by
  let R : FullRealLang.Relations 2 := fun v => P (v 0) (v 1)
  have hs : ℝ ⊨ ∀' ∃' Relations.boundedFormula₂ R &0 &1 := by
    unfold_realize; exact h
  have hs' := transfer_of_real hs
  unfold_realize at hs'
  exact hs' x

/-- Перенос унарной импликации `∀ x : ℝ, P x → Q x` на `ℝ*`. -/
theorem transfer_imp₁ (P Q : ℝ → Prop) (h : ∀ x : ℝ, P x → Q x) (x : ℝ*) :
    Structure.RelMap (L := FullRealLang) (n := 1) (fun v => P (v 0)) ![x] →
      Structure.RelMap (L := FullRealLang) (n := 1) (fun v => Q (v 0)) ![x] := by
  let RP : FullRealLang.Relations 1 := fun v => P (v 0)
  let RQ : FullRealLang.Relations 1 := fun v => Q (v 0)
  have hs : ℝ ⊨ ∀' (Relations.boundedFormula₁ RP &0 ⟹
      Relations.boundedFormula₁ RQ &0) := by
    unfold_realize; exact h
  have hs' := transfer_of_real hs
  unfold_realize at hs'
  exact hs' x

/-- Перенос унарной эквивалентности `∀ x : ℝ, P x ↔ Q x` на `ℝ*`. -/
theorem transfer_iff₁ (P Q : ℝ → Prop) (h : ∀ x : ℝ, P x ↔ Q x) (x : ℝ*) :
    Structure.RelMap (L := FullRealLang) (n := 1) (fun v => P (v 0)) ![x] ↔
      Structure.RelMap (L := FullRealLang) (n := 1) (fun v => Q (v 0)) ![x] :=
  ⟨transfer_imp₁ P Q (fun u => (h u).mp) x,
   transfer_imp₁ Q P (fun u => (h u).mpr) x⟩

end Hyperreal
