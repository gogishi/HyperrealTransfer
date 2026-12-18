import HyperrealTransfer.Transfer

set_option linter.style.header false

/-!
# Нестандартный анализ по Шеню («Теории и модели», гл. 5, § 5.7)

Систематическая формализация теорем и задач из § 5.7 книги А. Шеня
в обратном порядке — от последних теорем (Теорема 91, Теорема 90, …)
к базовым критериям.
-/

open FirstOrder Language Filter Topology Hyperreal
open scoped Hyperreal

noncomputable section

namespace HyperrealTransfer.Shen

/-- Универсальный распаковщик переноса: из `∀ x > 0, ∃ y, P x y` сразу получаем
последовательность `a : ℕ → ℝ`, для которой `P (n⁻¹) (a n)` выполнено почти всюду. -/
lemma transfer_pos_exists (P : ℝ → ℝ → Prop)
    (h : ∀ δ : ℝ, 0 < δ → ∃ u : ℝ, P δ u) :
    ∃ a : ℕ → ℝ, ∀ᶠ n : ℕ in hyperfilter ℕ, P (n : ℝ)⁻¹ (a n) := by
  have hex : ∀ δ : ℝ, ∃ u : ℝ, 0 < δ → P δ u := fun δ => by
    by_cases hδ : 0 < δ
    · obtain ⟨u, hu⟩ := h δ hδ; exact ⟨u, fun _ => hu⟩
    · exact ⟨0, fun h0 => False.elim (hδ h0)⟩
  obtain ⟨x, hx⟩ := transfer_forall_exists (fun δ u => 0 < δ → P δ u) hex ε
  rcases ofSeq_surjective x with ⟨a, rfl⟩
  refine ⟨a, ?_⟩
  filter_upwards [hx, Nat.hyperfilter_le_atTop (Filter.eventually_gt_atTop 0)] with n hxn hn
  exact hxn (inv_pos.mpr (Nat.cast_pos.mpr hn))

/-! ### Базовые определения (§ 5.7, с. 213–215) -/

/-- Конечное гипердействительное число: ограничено по модулю стандартным числом
(Шень, с. 213). -/
def IsFinite (x : ℝ*) : Prop := ∃ r : ℝ, |x| ≤ (r : ℝ*)

/-- Бесконечно малое гипердействительное число: по модулю меньше любого стандартного
положительного числа (Шень, с. 213–214). -/
def Infinitesimal (dx : ℝ*) : Prop := ∀ r : ℝ, 0 < r → |dx| < (r : ℝ*)

/-- Отношение бесконечной близости `x ≈ y`: разность `x - y` бесконечно мала
(Шень, с. 214). -/
def InfClose (x y : ℝ*) : Prop := Infinitesimal (x - y)

infix:50 " ≈ₕ " => InfClose

/-- Монада точки `x ∈ ℝ*` (Шень, с. 214). -/
def monad (x : ℝ*) : Set ℝ* := {y : ℝ* | y ≈ₕ x}

/-! ### Вспомогательные теоремы Шеня (будут доказаны при движении вверх) -/

/-- Симметрия и транзитивность отношения бесконечной близости `≈ₕ` (Шень, с. 214). -/
lemma InfClose.symm {x y : ℝ*} (h : x ≈ₕ y) : y ≈ₕ x := fun r hr => by
  rw [abs_sub_comm]; exact h r hr

lemma InfClose.trans {x y z : ℝ*} (hxy : x ≈ₕ y) (hyz : y ≈ₕ z) : x ≈ₕ z := fun r hr => by
  have := add_lt_add (hxy (r / 2) (half_pos hr)) (hyz (r / 2) (half_pos hr))
  have := abs_sub_le x y z; push_cast at *; linarith

/-- Всякое гипердействительное число, бесконечно близкое к стандартному, конечно
(Шень, с. 214–215). -/
lemma isFinite_of_infClose_coe {z : ℝ*} {r : ℝ} (h : z ≈ₕ (r : ℝ*)) : IsFinite z :=
  ⟨|r| + 1, by
  have := h 1 zero_lt_one; have := abs_sub_abs_le_abs_sub z r; push_cast at *; linarith⟩

/-- Если `y ≈ₕ r` и `z ≈ₕ r` для стандартного `r ≠ 0`, то `y` и `z` имеют тот же строгий знак,
что и `r`, поэтому `y * z > 0`. -/
lemma mul_pos_of_infClose_coe_ne_zero {y z : ℝ*} {r : ℝ}
    (hy : y ≈ₕ (r : ℝ*)) (hz : z ≈ₕ (r : ℝ*)) (hr : r ≠ 0) :
    0 < y * z := by
  have hy' := abs_lt.mp (hy (|r| / 2) (half_pos (abs_pos.mpr hr)))
  have hz' := abs_lt.mp (hz (|r| / 2) (half_pos (abs_pos.mpr hr)))
  rcases abs_cases r with ⟨h, _⟩ | ⟨h, _⟩ <;>
    simp only [h, Hyperreal.coe_div, Hyperreal.coe_neg, Hyperreal.coe_ofNat] at hy' hz'
  · exact mul_pos (by linarith) (by linarith)
  · exact mul_pos_of_neg_of_neg (by linarith) (by linarith)

lemma hyperSet_image (f : ℝ → ℝ) (M : Set ℝ) :
    hyperSet (f '' M) = hyperExt f '' hyperSet M := by
  ext y
  rw [mem_hyperSet_iff, Set.mem_image,
    transfer_iff₁ (· ∈ f '' M) (fun y₀ => ∃ x₀ ∈ M, f x₀ = y₀) (fun _ => Iff.rfl) y]
  rcases ofSeq_surjective y with ⟨b, rfl⟩
  refine ⟨fun hb => ?_, ?_⟩
  · have hex : ∀ n : ℕ, ∃ x₀ : ℝ, b n ∈ f '' M → x₀ ∈ M ∧ f x₀ = b n := fun n => by
      by_cases h : b n ∈ f '' M
      · obtain ⟨x₀, hx₀, hfx₀⟩ := h; exact ⟨x₀, fun _ => ⟨hx₀, hfx₀⟩⟩
      · exact ⟨0, fun h' => False.elim (h h')⟩
    choose a ha using hex
    exact ⟨ofSeq a, hb.mono fun n hn => (ha n hn).1,
      by rw [hyperExt_eq_map]; exact Germ.coe_eq.mpr (hb.mono fun n hn => (ha n hn).2)⟩
  · rintro ⟨x, hxM, hfx⟩
    rcases ofSeq_surjective x with ⟨a, rfl⟩
    rw [hyperExt_eq_map] at hfx
    filter_upwards [hxM, Germ.coe_eq.mp hfx] with n hna hnfa using ⟨a n, hna, hnfa⟩

/-- **Теорема 79 (существование стандартной части, Шень, с. 214–215)**:
всякое конечное гипердействительное число бесконечно близко к некоторому стандартному числу. -/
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
      change ((sSup S + r : ℝ) : ℝ*) ≤ x; push_cast; linarith
    linarith [le_csSup hbdd hmem]

/-- **Теорема 83 (нестандартный критерий ограниченности, с. 218)**:
множество `M ⊆ ℝ` ограничено тогда и только тогда, когда все элементы `^*M` конечны. -/
theorem isBounded_iff_forall_isFinite (M : Set ℝ) :
    Bornology.IsBounded M ↔ ∀ z ∈ hyperSet M, IsFinite z := by
  rw [Metric.isBounded_iff_subset_closedBall (0 : ℝ)]
  simp only [Set.subset_def, Metric.mem_closedBall, Real.dist_eq, sub_zero]
  constructor
  · rintro ⟨a, ha⟩ z hz
    have htr := transfer_forall₁ (fun x : ℝ => x ∈ M → |x| ≤ a) ha z
    rcases ofSeq_surjective z with ⟨s, rfl⟩
    refine ⟨a, ofSeq_le_ofSeq.mpr ?_⟩
    filter_upwards [hz, htr] with n hnm hna using hna hnm
  · intro hfin
    by_contra! hnot
    obtain ⟨z, hz⟩ := transfer_forall_exists (fun c x : ℝ => x ∈ M ∧ c < |x|) hnot ω
    rcases ofSeq_surjective z with ⟨s, rfl⟩
    obtain ⟨r, hr⟩ := hfin (ofSeq s) (hz.mono fun _ h => h.1)
    have hgt : ω < |ofSeq s| := ofSeq_lt_ofSeq.mpr (hz.mono fun _ h => h.2)
    have hlt : (r : ℝ*) < ω := coe_lt_omega r
    linarith

/-- **Теорема 86 (нестандартный критерий открытости, с. 219–220)**:
`M` открыто ⇔ `^*M` содержит монаду каждой точки `m ∈ M`. -/
theorem isOpen_iff_monad (M : Set ℝ) :
    IsOpen M ↔ ∀ m ∈ M, monad (m : ℝ*) ⊆ hyperSet M := by
  rw [Metric.isOpen_iff]
  refine ⟨fun h m hm x hx => ?_, fun h m hm => ?_⟩
  · obtain ⟨δ, hδ, hsub⟩ := h m hm
    have htr := transfer_forall₁ (fun u => |u - m| < δ → u ∈ M)
      (fun u hu => hsub (by simpa [Metric.mem_ball, Real.dist_eq] using hu)) x
    rcases ofSeq_surjective x with ⟨a, rfl⟩
    exact (ofSeq_lt_ofSeq.mp (hx δ hδ)).mp htr
  · by_contra! hnot
    obtain ⟨a, ha⟩ := transfer_pos_exists (fun δ u => |u - m| < δ ∧ u ∉ M) fun δ hδ => by
      obtain ⟨u, hub, huM⟩ := Set.not_subset.mp (hnot δ hδ)
      exact ⟨u, by simpa [Metric.mem_ball, Real.dist_eq] using hub, huM⟩
    have hxm : ofSeq a ≈ₕ (m : ℝ*) := fun r hr =>
      (ofSeq_lt_ofSeq.mpr (ha.mono fun _ h => h.1)).trans (epsilon_lt_of_pos hr)
    exact Eventually.frequently (ha.mono fun _ h => h.2)
      ((h m hm hxm).mono fun _ => not_not.mpr)

/-- **Следствие из Теоремы 86 (критерий замкнутости, с. 220)**: переходим к дополнениям. -/
theorem isClosed_iff_infClose (M : Set ℝ) :
    IsClosed M ↔ ∀ x ∈ hyperSet M, ∀ y : ℝ, x ≈ₕ (y : ℝ*) → y ∈ M := by
  rw [← isOpen_compl_iff, isOpen_iff_monad]
  refine ⟨fun h x hx y hxy => by_contra fun hy => ?_, fun h y hy x hxy => ?_⟩
  · rcases ofSeq_surjective x with ⟨a, rfl⟩
    exact Eventually.frequently hx (h y hy hxy)
  · rcases ofSeq_surjective x with ⟨a, rfl⟩
    change ∀ᶠ n in hyperfilter ℕ, a n ∈ Mᶜ
    by_contra hn
    have haM : ofSeq a ∈ hyperSet M :=
      Filter.Eventually.mono ((hyperfilter ℕ).compl_mem_iff_notMem.mpr hn) fun _ => not_not.mp
    exact hy (h (ofSeq a) haM y hxy)

lemma std_eq_of_infClose {x y : ℝ} (h : (x : ℝ*) ≈ₕ (y : ℝ*)) : x = y := by
  by_contra hne
  have hpos : 0 < |x - y| := abs_pos.mpr (sub_ne_zero.mpr hne)
  have hcoe : |(x : ℝ*) - (y : ℝ*)| = (|x - y| : ℝ*) := rfl
  have hlt := h (|x - y| / 2) (half_pos hpos); rw [hcoe] at hlt
  exact not_lt_of_ge (by exact_mod_cast half_le_self hpos.le) hlt


/-- **Теорема 87 (нестандартный критерий компактности, с. 220)**:
множество `M ⊆ ℝ` компактно тогда и только тогда, когда любой элемент `^*M`
бесконечно близок к некоторому стандартному элементу `M`. -/
theorem isCompact_iff_nearstandard (M : Set ℝ) :
    IsCompact M ↔ ∀ x ∈ hyperSet M, ∃ y ∈ M, x ≈ₕ (y : ℝ*) := by
  rw [Metric.isCompact_iff_isClosed_bounded, isClosed_iff_infClose, isBounded_iff_forall_isFinite]
  refine ⟨fun ⟨hcl, hbd⟩ x hx => ?_, fun h => ⟨?_, ?_⟩⟩
  · obtain ⟨y, hxy⟩ := exists_stdPart (hbd x hx); exact ⟨y, hcl x hx y hxy, hxy⟩
  · intro x hx y hxy; obtain ⟨m, hm, hxm⟩ := h x hx
    exact (std_eq_of_infClose (hxm.symm.trans hxy)) ▸ hm
  · intro x hx; obtain ⟨y, _, hxy⟩ := h x hx; exact isFinite_of_infClose_coe hxy

/-- **Задача 193 (критерий непрерывности на множестве `M`, с. 221)**:
функция `f` непрерывна на `M` в точке `m ∈ M` тогда и только тогда, когда
`^*f(m') ≈ ^*f(m)` для всякой точки `m' ∈ ^*M`, бесконечно близкой к `m`. -/
theorem continuousWithinAt_iff_infClose (f : ℝ → ℝ) (M : Set ℝ) (m : ℝ) :
    ContinuousWithinAt f M m ↔
      ∀ m' ∈ hyperSet M, m' ≈ₕ (m : ℝ*) → hyperExt f m' ≈ₕ hyperExt f (m : ℝ*) := by
  rw [Metric.continuousWithinAt_iff]; simp only [Real.dist_eq]
  refine ⟨fun hcont m' hm' hmm' eps heps => ?_, fun hinf => ?_⟩
  · obtain ⟨δ, hδ, hδ_imp⟩ := hcont eps heps
    have htr := transfer_forall₁ (fun u => u ∈ M → |u - m| < δ → |f u - f m| < eps) hδ_imp m'
    have hmm'_δ : |m' - (m : ℝ*)| < (δ : ℝ*) := hmm' δ hδ
    rcases ofSeq_surjective m' with ⟨a, rfl⟩
    rw [hyperExt_coe, hyperExt_eq_map]
    refine ofSeq_lt_ofSeq.mpr ?_
    filter_upwards [hm', ofSeq_lt_ofSeq.mp hmm'_δ, htr] with n hna hnd himp using himp hna hnd
  · by_contra! hnot
    obtain ⟨eps, heps, hex⟩ := hnot
    obtain ⟨a, ha⟩ := transfer_pos_exists
      (fun δ u => u ∈ M ∧ |u - m| < δ ∧ eps ≤ |f u - f m|) hex
    have hmm' : ofSeq a ≈ₕ (m : ℝ*) := fun r hr =>
      (ofSeq_lt_ofSeq.mpr (ha.mono fun _ h => h.2.1)).trans (epsilon_lt_of_pos hr)
    have hlt := hinf (ofSeq a) (ha.mono fun _ h => h.1) hmm' eps heps
    have hge : (eps : ℝ*) ≤ |hyperExt f (ofSeq a) - hyperExt f (m : ℝ*)| := by
      rw [hyperExt_coe, hyperExt_eq_map]; exact ofSeq_le_ofSeq.mpr (ha.mono fun _ h => h.2.2)
    linarith

/-- **Следствие из Теоремы 88 (нестандартный критерий непрерывности в точке, с. 221)**:
функция `f : ℝ → ℝ` непрерывна в стандартной точке `y` тогда и только тогда,
когда `^*f(x) ≈ ^*f(y)` для всех `x ≈ y`. -/
theorem continuousAt_iff (f : ℝ → ℝ) (y : ℝ) :
    ContinuousAt f y ↔ ∀ x : ℝ*, x ≈ₕ (y : ℝ*) → hyperExt f x ≈ₕ hyperExt f (y : ℝ*) := by
  rw [← continuousWithinAt_univ, continuousWithinAt_iff_infClose]
  refine ⟨fun h x hxy => h x ?_ hxy, fun h x _ hxy => h x hxy⟩
  rcases ofSeq_surjective x with ⟨a, rfl⟩
  exact Eventually.of_forall fun _ => trivial

lemma exists_grid_part {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b) (hsign : f a * f b ≤ 0) (m : ℕ) :
    ∃ x₀ x₁ : ℝ, x₀ ∈ Set.Icc a b ∧ x₁ ∈ Set.Icc a b ∧
      |x₀ - x₁| = (b - a) / (m + 1 : ℝ) ∧ f x₀ * f x₁ ≤ 0 := by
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
        have h1 := ih (by omega); have h2 := hall j (by omega)
        have hne : f (p j) ≠ 0 := fun hz => by simp [hz] at h1
        nlinarith [mul_self_pos.mpr hne]
    have hpm : p (m + 1) = b := by simp only [p, Nat.cast_add, Nat.cast_one]; field_simp; ring
    have := hpos (m + 1) (le_refl _); rw [hpm] at this; linarith
  obtain ⟨j, hjm, hjs⟩ := hex
  refine ⟨p j, p (j + 1), hp_mem j (by omega), hp_mem (j + 1) (by omega), ?_, hjs⟩
  have : p j - p (j + 1) = -((b - a) / (m + 1 : ℝ)) := by
    simp only [p, Nat.cast_add, Nat.cast_one]; ring
  rw [this, abs_neg, abs_of_nonneg (by positivity)]

/-- Перенос разбиения на бесконечное гипернатуральное число частей (Шень, с. 222):
найдётся часть `[xL, xR]` отрезка `^*[a, b]` с бесконечно близкими концами `xL ≈ xR`,
на которой `^*f` меняет знак (`^*f(xL) * ^*f(xR) ≤ 0`). -/
lemma exists_infinitesimal_sign_change {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hsign : f a * f b ≤ 0) :
    ∃ xL xR : ℝ*, xL ∈ hyperSet (Set.Icc a b) ∧ xR ∈ hyperSet (Set.Icc a b) ∧
      xL ≈ₕ xR ∧ hyperExt f xL * hyperExt f xR ≤ 0 := by
  choose xL xR hgrid using exists_grid_part hab hsign
  let g : ℕ → ℝ × ℝ := fun m => (xL m, xR m)
  refine ⟨ofSeq (fun m => xL m), ofSeq (fun m => xR m),
    Eventually.of_forall fun m => (hgrid m).1,
    Eventually.of_forall fun m => (hgrid m).2.1,
    fun r hr => ?_, ?_⟩
  · obtain ⟨N, hN⟩ := exists_nat_gt ((b - a) / r); refine ofSeq_lt_ofSeq.mpr ?_
    filter_upwards [Nat.hyperfilter_le_atTop (Filter.eventually_gt_atTop N)] with m hm
    change |xL m - xR m| < r; rw [(hgrid m).2.2.1, div_lt_iff₀ (by positivity)];
    rw [div_lt_iff₀ hr] at hN
    have : (N : ℝ) < (m : ℝ) := Nat.cast_lt.mpr hm; nlinarith [sub_nonneg.mpr hab]
  · rw [hyperExt_eq_map, hyperExt_eq_map];
    exact ofSeq_le_ofSeq.mpr (Eventually.of_forall fun m => (hgrid m).2.2.2)

/-- Перенос стандартного `ε-δ` условия равномерности на `^*M` (Шень, с. 221):
если на `M` точки ближе стандартного `δ > 0` переводятся в точки ближе `eps > 0`,
то то же верно для всех `x, y ∈ ^*M` с `|x - y| < δ`. -/
lemma transfer_uniform_eps_delta {f : ℝ → ℝ} {M : Set ℝ} {eps δ : ℝ}
    (h : ∀ u ∈ M, ∀ v ∈ M, |u - v| < δ → |f u - f v| < eps)
    {x y : ℝ*} (hx : x ∈ hyperSet M) (hy : y ∈ hyperSet M) (hxy : |x - y| < (δ : ℝ*)) :
    |hyperExt f x - hyperExt f y| < (eps : ℝ*) := by
  rcases ofSeq_surjective x with ⟨a, rfl⟩
  rcases ofSeq_surjective y with ⟨b, rfl⟩
  rw [hyperExt_eq_map, hyperExt_eq_map]
  change |ofSeq (f ∘ a) - ofSeq (f ∘ b)| < (eps : ℝ*)
  refine ofSeq_lt_ofSeq.mpr ?_
  filter_upwards [hx, hy, ofSeq_lt_ofSeq.mp hxy] with n hna hnb hnab
  exact h (a n) hna (b n) hnb hnab

/-- Перенос отрицания равномерной непрерывности (Шень, с. 221):
если для данного стандартного `eps > 0` при любом стандартном `δ > 0` в `M` найдутся точки
на расстоянии `< δ`, образы которых отстоят `≥ eps`, то существуют бесконечно близкие
`x, y ∈ ^*M` (`x ≈ₕ y`), образы которых отстоят не меньше чем на `eps`. -/
lemma transfer_not_uniform_eps_delta {f : ℝ → ℝ} {M : Set ℝ} {eps : ℝ}
    (h : ∀ δ : ℝ, 0 < δ → ∃ u ∈ M, ∃ v ∈ M, |u - v| < δ ∧ eps ≤ |f u - f v|) :
    ∃ x ∈ hyperSet M, ∃ y ∈ hyperSet M, x ≈ₕ y ∧ (eps : ℝ*) ≤ |hyperExt f x - hyperExt f y| := by
  let P : ℝ → ℝ → ℝ → Prop := fun δ u v => u ∈ M ∧ v ∈ M ∧ |u - v| < δ ∧ eps ≤ |f u - f v|
  obtain ⟨a, ha⟩ := transfer_pos_exists (fun δ u => ∃ v, P δ u v) fun δ hδ => by
    obtain ⟨u, hu, v, hv, h1, h2⟩ := h δ hδ; exact ⟨u, v, hu, hv, h1, h2⟩
  have hex : ∀ n : ℕ, ∃ v : ℝ, (∃ v₀, P (n : ℝ)⁻¹ (a n) v₀) → P (n : ℝ)⁻¹ (a n) v := fun n => by
    by_cases hc : ∃ v₀, P (n : ℝ)⁻¹ (a n) v₀
    · obtain ⟨v₀, hv₀⟩ := hc; exact ⟨v₀, fun _ => hv₀⟩
    · exact ⟨0, fun h' => False.elim (hc h')⟩
  choose b hb using hex
  have hev := ha.mono fun n hn => hb n hn
  refine ⟨ofSeq a, hev.mono fun _ h => h.1, ofSeq b, hev.mono fun _ h => h.2.1,
    fun r hr => (ofSeq_lt_ofSeq.mpr (hev.mono fun _ h => h.2.2.1)).trans (epsilon_lt_of_pos hr), ?_⟩
  rw [hyperExt_eq_map, hyperExt_eq_map]
  exact ofSeq_le_ofSeq.mpr (hev.mono fun _ h => h.2.2.2)

/-! ### Теорема 89 и теорема Гейне — Кантора (Шень, п. 5.7, с. 221–222) -/

/-- **Теорема 89**: Функция `f : ℝ → ℝ` равномерно непрерывна на множестве `M ⊆ ℝ`
тогда и только тогда, когда для всех `x, y ∈ ^*M` выполнено `x ≈ y ⇒ ^*f(x) ≈ ^*f(y)`. -/
theorem uniformContinuousOn_iff_infClose (f : ℝ → ℝ) (M : Set ℝ) :
    UniformContinuousOn f M ↔
      ∀ x ∈ hyperSet M, ∀ y ∈ hyperSet M, x ≈ₕ y → hyperExt f x ≈ₕ hyperExt f y := by
  rw [Metric.uniformContinuousOn_iff]
  simp only [Real.dist_eq]
  constructor
  · intro hunif x hx y hy hxy eps heps
    obtain ⟨δ, hδ, hδ_imp⟩ := hunif eps heps
    have hxy_δ : |x - y| < (δ : ℝ*) := hxy δ hδ
    exact transfer_uniform_eps_delta hδ_imp hx hy hxy_δ
  · intro h_inf
    by_contra! h_not_unif
    obtain ⟨eps, heps, h_ex⟩ := h_not_unif
    obtain ⟨x, hx, y, hy, hxy, h_far⟩ := transfer_not_uniform_eps_delta h_ex
    have hfxy_eps : |hyperExt f x - hyperExt f y| < (eps : ℝ*) := h_inf x hx y hy hxy eps heps
    linarith

/-- **Следствие из Теоремы 89 (теорема Гейне — Кантора, с. 221–222)**:
функция, непрерывная во всех точках компакта `M`, равномерно непрерывна на `M`. -/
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

/-! ### Теорема 90 (Шень, п. 5.7, с. 222) -/

/-- **Теорема 90**: Функция, непрерывная на отрезке и принимающая значения разных знаков
на его концах, имеет нуль на этом отрезке. -/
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

/-! ### Теорема 91 (Шень, п. 5.7, с. 222) -/

/-- **Теорема 91**: Непрерывная во всех точках компакта функция ограничена на нём. -/
theorem continuousOn_compact_isBounded {f : ℝ → ℝ} {M : Set ℝ}
    (hM : IsCompact M) (hf : ∀ y ∈ M, ContinuousAt f y) :
    Bornology.IsBounded (f '' M) := by
  rw [isBounded_iff_forall_isFinite, hyperSet_image]
  rintro _ ⟨x, hxM, rfl⟩
  obtain ⟨y, hyM, hxy⟩ := (isCompact_iff_nearstandard M).mp hM x hxM
  have hfxy : hyperExt f x ≈ₕ (f y : ℝ*) := by
    simpa only [hyperExt_coe] using (continuousAt_iff f y).mp (hf y hyM) x hxy
  exact isFinite_of_infClose_coe hfxy

end HyperrealTransfer.Shen
