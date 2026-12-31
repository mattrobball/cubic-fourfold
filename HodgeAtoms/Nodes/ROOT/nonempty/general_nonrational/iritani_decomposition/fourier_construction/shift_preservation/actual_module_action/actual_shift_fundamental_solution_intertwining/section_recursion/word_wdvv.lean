module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.structure_constants.bulk_coefficient_bookkeeping.coefficient_finiteness_public.bulkKoszulSign
public import HodgeAtoms.Nodes.«def».iritani.torus_gromov_witten.one_parameter
public import HodgeAtoms.Nodes.change.geometric_borel_fundamental_solution_inputs
public import HodgeAtoms.Nodes.change.borel_loop_expansion_at_infinity
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.word_trr
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.word_parity
import HodgeAtoms.Nodes.change.geometric_borel_descendant_value.stage_marking_swap.api
import HodgeAtoms.Nodes.change.geometric_borel_descendant_value.stage_marking_swap.mixed_swap
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.discrete_fourier_support.finite_actual_chamber_support.correlator_slot_smul
import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_bulk_derivative.koszul
import HodgeAtoms.Nodes.«def».iritani.master_fourier_homogeneous_input.sign.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.structure_constants.bulk_coefficient_bookkeeping.coefficient_finiteness_public.bulkKoszulSign.monotone.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.master_rationality_pole_support.stage_transfer_pairing
import Mathlib.Order.WithBot

public noncomputable section

open AlgebraicGeometry AlgebraicTopology.Singular CategoryTheory TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces HodgeAtoms.Stack MonoidalCategory CartesianMonoidalCategory
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.one_cycle_group
open scoped MonObj TensorProduct Manifold ContDiff BigOperators Classical

namespace HodgeAtoms

set_option quotPrecheck false
set_option cleanup.letToHave false
set_option autoImplicit false
local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)
local notation "T₁" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))
local notation "P" => MvPolynomial Bool ℂ
local notation "A" => HomogeneousParameterLocalization ℂ

variable (W : SmoothProjectiveComplexVariety)
    [ModObj (T₁).X W.over] [MulAction ℂˣ (ComplexPoint W.over)]
    [ContinuousSMul ℂˣ (ComplexPoint W.over)]

/-- The associativity equation for equivariant genus-zero correlators with a word of homogeneous
insertions. -/
@[blueprint "HodgeAtoms.geometricBorel_word_wdvv"]
theorem geometricBorel_word_wdvv (action : IsRankOneTorusAction W)
    [Finset.HasAntidiagonal (effectiveNumericalCurveClasses W.structureMap)] :
    let H := BorelCohomologyRing (ComplexPoint W.over) ℂ
    letI : Module (Polynomial ℂ) H := Module.compHom H
      (Polynomial.aeval (R := ℂ) (borelLambda (ComplexPoint W.over) ℂ)).toRingHom
    ∀ (B : H ≃ₗ[Polynomial ℂ] Module.Dual (Polynomial ℂ) H)
      (cor : effectiveNumericalCurveClasses W.structureMap → ℕ → List H →
        Module.Dual (Polynomial ℂ) H),
      GeometricBorelFundamentalSolutionInputs W B cor →
      ∀ {J : Type} [LinearOrder J] (cls : J → H) (deg : J → ℕ),
      (∀ j q, q ≠ deg j → cls j q = 0) →
      ∀ (b c e a : H) (nb nc ne : ℕ), (∀ q, q ≠ nb → b q = 0) → (∀ q, q ≠ nc → c q = 0) →
        (∀ q, q ≠ ne → e q = 0) →
      ∀ (d : effectiveNumericalCurveClasses W.structureMap) (w : List J),
      let half (c e : H) (nc ne : ℕ) : Polynomial ℂ :=
        ∑ p ∈ Finset.antidiagonal d, ∑ U : Finset (Fin w.length),
          let l := U.sort (· ≤ ·)
          let r := Uᶜ.sort (· ≤ ·)
          (-1 : Polynomial ℂ) ^ (ne * ((l.map w.get).map deg).sum) *
          (bulkKoszulSign (fun i => (deg (w.get i) : ℤ)) (l ++ r).get : Polynomial ℂ) *
            cor p.2 0 (B.symm (cor p.1 0 (b :: c :: (l.map w.get).map cls)) :: e ::
              (r.map w.get).map cls) a
      half c e nc ne = (-1 : Polynomial ℂ) ^ (nc * ne) * half e c ne nc := by
  intro H
  letI : Module (Polynomial ℂ) H := Module.compHom H
    (Polynomial.aeval (R := ℂ) (borelLambda (ComplexPoint W.over) ℂ)).toRingHom
  intro B cor hin J instJ cls deg hcls b c e a nb nc ne hb hc he d w
  have pair_sort : ∀ {m : ℕ} (s : Finset (Fin m)), (s.sort (· ≤ ·)).Pairwise (· ≤ ·) :=
    fun s => Finset.pairwise_sort s (· ≤ ·)
  have sign_sorted : ∀ {m : ℕ} (θ : Fin m → ℤ) (l : List (Fin m)),
      l.Pairwise (· ≤ ·) → bulkKoszulSign θ l.get = 1 := by
    intro m θ l hl
    apply bulkKoszulSign_of_monotone
    intro a b hab
    exact List.pairwise_iff_get.mp hl a b hab
  have countP_false : ∀ {α : Type} (l : List α), l.countP (fun _ => false) = 0 := by
    intro α l
    induction l with
    | nil => rfl
    | cons a t ih => simp [List.countP_cons, ih]
  have sort_unique : ∀ {m : ℕ} {l₁ l₂ : List (Fin m)}, l₁.Pairwise (· ≤ ·) →
      l₂.Pairwise (· ≤ ·) → l₁.Nodup → l₂.Nodup → (∀ x, x ∈ l₁ ↔ x ∈ l₂) → l₁ = l₂ := by
    intro m l₁
    induction l₁ with
    | nil =>
      intro l₂ _ _ _ _ hmem
      cases l₂ with
      | nil => rfl
      | cons b t => exact absurd ((hmem b).mpr (by simp)) (by simp)
    | cons a l₁ ih =>
      intro l₂ h1 h2 hnd1 hnd2 hmem
      cases l₂ with
      | nil => exact absurd ((hmem a).mp (by simp)) (by simp)
      | cons b l₂ =>
        have hle1 := (List.pairwise_cons.mp h1).1
        have hle2 := (List.pairwise_cons.mp h2).1
        have ha1 : a ∉ l₁ := (List.nodup_cons.mp hnd1).1
        have hb2 : b ∉ l₂ := (List.nodup_cons.mp hnd2).1
        have hab : a = b := by
          apply le_antisymm
          · by_cases hba : b = a
            · exact le_of_eq hba.symm
            · have hbmem : b ∈ l₁ := by
                have hbb : b ∈ a :: l₁ := (hmem b).mpr List.mem_cons_self
                exact (List.mem_cons.mp hbb).resolve_left hba
              exact hle1 b hbmem
          · by_cases hab' : a = b
            · exact le_of_eq hab'.symm
            · have hamem : a ∈ l₂ := by
                have haa : a ∈ b :: l₂ := (hmem a).mp List.mem_cons_self
                exact (List.mem_cons.mp haa).resolve_left hab'
              exact hle2 a hamem
        subst hab
        congr 1
        apply ih (List.pairwise_cons.mp h1).2 (List.pairwise_cons.mp h2).2
          (List.nodup_cons.mp hnd1).2 (List.nodup_cons.mp hnd2).2
        intro x
        constructor
        · intro hx
          have hx2 : x ∈ a :: l₂ := (hmem x).mp (List.mem_cons_of_mem a hx)
          refine (List.mem_cons.mp hx2).resolve_left ?_
          rintro rfl
          exact ha1 hx
        · intro hx
          have hx2 : x ∈ a :: l₁ := (hmem x).mpr (List.mem_cons_of_mem a hx)
          refine (List.mem_cons.mp hx2).resolve_left ?_
          rintro rfl
          exact hb2 hx
  have splitTRR : ∀ (y x : H) (ny nx : ℕ), (∀ q, q ≠ ny → y q = 0) →
      (∀ q, q ≠ nx → x q = 0) →
      cor d 1 (b :: y :: x :: w.map cls) a =
        (∑ p ∈ Finset.antidiagonal d, ∑ U : Finset (Fin w.length),
          (-1 : Polynomial ℂ) ^ (nx * (((U.sort (· ≤ ·)).map w.get).map deg).sum) *
          (bulkKoszulSign (fun i => (deg (w.get i) : ℤ))
            ((U.sort (· ≤ ·) ++ Uᶜ.sort (· ≤ ·)).get) : Polynomial ℂ) *
          cor p.2 0 (B.symm (cor p.1 0 (b :: y :: ((U.sort (· ≤ ·)).map w.get).map cls)) ::
            x :: (((Uᶜ.sort (· ≤ ·)).map w.get).map cls)) a) +
        (∑ p ∈ Finset.antidiagonal d, ∑ U : Finset (Fin w.length),
          (bulkKoszulSign (fun i => (deg (w.get i) : ℤ))
            ((U.sort (· ≤ ·) ++ Uᶜ.sort (· ≤ ·)).get) : Polynomial ℂ) *
          cor p.2 0 (B.symm (cor p.1 0 (b :: y :: x :: ((U.sort (· ≤ ·)).map w.get).map cls)) ::
            (((Uᶜ.sort (· ≤ ·)).map w.get).map cls)) a) := by
    intro y x ny nx hy hx
    haveI : LinearOrder (Option J) := inferInstanceAs (LinearOrder (WithBot J))
    set word' : List (Option J) := none :: w.map some with hword'
    set cls' : Option J → H := fun o => match o with | none => x | some j => cls j with hcls'def
    set deg' : Option J → ℕ := fun o => match o with | none => nx | some j => deg j with hdeg'def
    have hcls_none : cls' none = x := rfl
    have hcls_some : ∀ j, cls' (some j) = cls j := fun j => rfl
    have hdeg_none : deg' none = nx := rfl
    have hdeg_some : ∀ j, deg' (some j) = deg j := fun j => rfl
    have hlen : word'.length = w.length + 1 := by simp [hword']
    set succ' : Fin w.length → Fin word'.length :=
      fun i => ⟨i.val + 1, by rw [hlen]; exact Nat.succ_lt_succ i.isLt⟩ with hsucc'def
    set zero' : Fin word'.length := ⟨0, by rw [hlen]; exact Nat.zero_lt_succ _⟩ with hzero'def
    have hsucc'_val : ∀ i, (succ' i).val = i.val + 1 := fun i => rfl
    have hzero'_val : zero'.val = 0 := rfl
    have hsucc'_inj : Function.Injective succ' := by
      intro i j hij
      apply Fin.ext
      have h2 := congrArg Fin.val hij
      simp only [hsucc'_val] at h2
      omega
    have hsucc'_ne_zero' : ∀ i, succ' i ≠ zero' := by
      intro i hi
      have h2 := congrArg Fin.val hi
      simp only [hsucc'_val, hzero'_val] at h2
      omega
    have hget_succ' : ∀ i, word'.get (succ' i) = some (w.get i) := by
      intro i
      simp [hword', hsucc'def]
    have hget_zero' : word'.get zero' = none := by
      simp [hword', hzero'def]
    have hexists_succ' : ∀ z : Fin word'.length, z ≠ zero' → ∃ i, z = succ' i := by
      intro z hz
      have hz0 : z.val ≠ 0 := by
        intro hv
        apply hz
        apply Fin.ext
        rw [hzero'_val]
        exact hv
      have hzlt : z.val < w.length + 1 := by
        rw [← hlen]
        exact z.isLt
      refine ⟨⟨z.val - 1, by omega⟩, ?_⟩
      apply Fin.ext
      simp only [hsucc'_val]
      omega
    set wd : Fin w.length → ℤ := fun i => (deg (w.get i) : ℤ) with hwddef
    set wd' : Fin word'.length → ℤ := fun i => (deg' (word'.get i) : ℤ) with hwd'def
    have hwd'0 : wd' zero' = (nx : ℤ) := by
      show (deg' (word'.get zero') : ℤ) = (nx : ℤ)
      rw [hget_zero', hdeg_none]
    have hwd'succ : ∀ i, wd' (succ' i) = wd i := by
      intro i
      show (deg' (word'.get (succ' i)) : ℤ) = (deg (w.get i) : ℤ)
      rw [hget_succ', hdeg_some]
    have pair_map_succ' : ∀ (l : List (Fin w.length)), l.Pairwise (· ≤ ·) →
        (l.map succ').Pairwise (· ≤ ·) := by
      intro l
      induction l with
      | nil => intro _; simp
      | cons a t ih =>
        intro h
        rw [List.map_cons, List.pairwise_cons]
        rw [List.pairwise_cons] at h
        refine ⟨?_, ih h.2⟩
        intro x hx
        obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hx
        have hai := h.1 i hi
        exact Nat.succ_le_succ hai
    have nodup_map_succ' : ∀ (l : List (Fin w.length)), l.Nodup → (l.map succ').Nodup := by
      intro l
      induction l with
      | nil => intro _; exact List.nodup_nil
      | cons a t ih =>
        intro h
        rw [List.map_cons, List.nodup_cons]
        rw [List.nodup_cons] at h
        refine ⟨?_, ih h.2⟩
        intro hx
        obtain ⟨i, hi, hsi⟩ := List.mem_map.mp hx
        have hia : i = a := hsucc'_inj hsi
        subst hia
        exact h.1 hi
    have pair_cons_zero : ∀ (l : List (Fin w.length)), l.Pairwise (· ≤ ·) →
        (zero' :: l.map succ').Pairwise (· ≤ ·) := by
      intro l hl
      rw [List.pairwise_cons]
      refine ⟨?_, pair_map_succ' l hl⟩
      intro x hx
      obtain ⟨i, _, rfl⟩ := List.mem_map.mp hx
      exact Nat.zero_le _
    have nodup_cons_zero : ∀ (l : List (Fin w.length)), l.Nodup →
        (zero' :: l.map succ').Nodup := by
      intro l hl
      rw [List.nodup_cons]
      refine ⟨?_, nodup_map_succ' l hl⟩
      intro hx
      obtain ⟨i, _, hsi⟩ := List.mem_map.mp hx
      exact hsucc'_ne_zero' i hsi
    have sort_image_succ' : ∀ U : Finset (Fin w.length),
        (U.image succ').sort (· ≤ ·) = (U.sort (· ≤ ·)).map succ' := by
      intro U
      apply sort_unique (pair_sort _) (pair_map_succ' _ (pair_sort U))
        (Finset.sort_nodup _ _) (nodup_map_succ' _ (Finset.sort_nodup _ _))
      intro x
      simp only [Finset.mem_sort, Finset.mem_image, List.mem_map]
    have sort_insert_zero : ∀ U : Finset (Fin w.length),
        (insert zero' (U.image succ')).sort (· ≤ ·) = zero' :: (U.sort (· ≤ ·)).map succ' := by
      intro U
      apply sort_unique (pair_sort _) (pair_cons_zero _ (pair_sort U))
        (Finset.sort_nodup _ _) (nodup_cons_zero _ (Finset.sort_nodup _ _))
      intro x
      simp only [Finset.mem_sort, Finset.mem_insert, Finset.mem_image, List.mem_cons,
        List.mem_map]
    have compl_image_succ' : ∀ U : Finset (Fin w.length),
        (U.image succ')ᶜ = insert zero' (Uᶜ.image succ') := by
      intro U
      ext x
      by_cases hx : x = zero'
      · subst hx
        simp only [Finset.mem_compl, Finset.mem_insert]
        constructor
        · intro _
          exact Or.inl trivial
        · intro _
          simp only [Finset.mem_image]
          rintro ⟨i, _, hi⟩
          exact hsucc'_ne_zero' i hi
      · obtain ⟨i, rfl⟩ := hexists_succ' x hx
        simp only [Finset.mem_compl, Finset.mem_insert, Finset.mem_image]
        constructor
        · intro h
          refine Or.inr ⟨i, ?_, rfl⟩
          intro hiU
          exact h ⟨i, hiU, rfl⟩
        · rintro (h | ⟨j, hj, hji⟩)
          · exact absurd h (hsucc'_ne_zero' i)
          · have hji' : j = i := hsucc'_inj hji
            subst hji'
            intro hmem
            obtain ⟨a, haU, hai⟩ := hmem
            have hai' : a = j := hsucc'_inj hai
            subst hai'
            exact hj haU
    have compl_insert_zero : ∀ U : Finset (Fin w.length),
        (insert zero' (U.image succ'))ᶜ = Uᶜ.image succ' := by
      intro U
      have hcc : ∀ {α : Type} [Fintype α] [DecidableEq α] (s : Finset α), sᶜᶜ = s := by
        intro α _ _ s
        ext x
        simp only [Finset.mem_compl, not_not]
      have h := compl_image_succ' Uᶜ
      rw [hcc] at h
      rw [← h, hcc]
    have cross_cons_left : ∀ {m : ℕ} (θ : Fin m → ℤ) (x : Fin m) (l₁ l₂ : List (Fin m)),
        monomialCrossCount θ (x :: l₁) l₂ =
          (l₂.countP fun y => decide (Odd (θ x) ∧ Odd (θ y) ∧ y < x)) +
            monomialCrossCount θ l₁ l₂ := by
      intro m θ x l₁ l₂
      simp only [monomialCrossCount_def, List.map_cons, List.sum_cons]
    have cross_cons_right : ∀ {m : ℕ} (θ : Fin m → ℤ) (y : Fin m) (l₁ l₂ : List (Fin m)),
        monomialCrossCount θ l₁ (y :: l₂) =
          monomialCrossCount θ l₁ l₂ +
            l₁.countP (fun x => decide (Odd (θ y) ∧ Odd (θ x) ∧ y < x)) := by
      intro m θ y l₁
      induction l₁ with
      | nil =>
        intro l₂
        simp [monomialCrossCount_def]
      | cons x t ih =>
        intro l₂
        have hdec : decide (Odd (θ x) ∧ Odd (θ y) ∧ y < x) =
            decide (Odd (θ y) ∧ Odd (θ x) ∧ y < x) := by
          rw [decide_eq_decide]
          constructor <;> intro h <;> exact ⟨h.2.1, h.1, h.2.2⟩
        rw [cross_cons_left, cross_cons_left, ih, List.countP_cons, List.countP_cons]
        simp only [hdec]
        omega
    have cross_succ' : ∀ (l₁ l₂ : List (Fin w.length)),
        monomialCrossCount wd' (l₁.map succ') (l₂.map succ') =
          monomialCrossCount wd l₁ l₂ := by
      intro l₁
      induction l₁ with
      | nil =>
        intro l₂
        simp [monomialCrossCount_def]
      | cons x t ih =>
        intro l₂
        rw [List.map_cons, cross_cons_left, cross_cons_left, ih]
        congr 1
        rw [List.countP_map]
        apply List.countP_congr
        intro i _
        have hlt : (succ' i < succ' x) ↔ i < x := Nat.succ_lt_succ_iff
        simp only [Function.comp_apply]
        rw [hwd'succ x, hwd'succ i]
        simp [hlt]
    have signW : ∀ U : Finset (Fin w.length),
        bulkKoszulSign wd ((U.sort (· ≤ ·) ++ Uᶜ.sort (· ≤ ·)).get) =
          (-1 : ℤ) ^ monomialCrossCount wd (U.sort (· ≤ ·)) (Uᶜ.sort (· ≤ ·)) := by
      intro U
      rw [bulkKoszulSign_append_get, sign_sorted wd _ (pair_sort U),
        sign_sorted wd _ (pair_sort Uᶜ), one_mul, one_mul]
    have sign_in : ∀ U : Finset (Fin w.length),
        bulkKoszulSign wd' ((insert zero' (U.image succ')).sort (· ≤ ·) ++
          (insert zero' (U.image succ'))ᶜ.sort (· ≤ ·)).get =
        bulkKoszulSign wd ((U.sort (· ≤ ·) ++ Uᶜ.sort (· ≤ ·)).get) := by
      intro U
      rw [signW, sort_insert_zero, compl_insert_zero, sort_image_succ',
        bulkKoszulSign_append_get,
        sign_sorted wd' _ (pair_cons_zero _ (pair_sort U)),
        sign_sorted wd' _ (pair_map_succ' _ (pair_sort Uᶜ)), one_mul, one_mul,
        cross_cons_left, cross_succ']
      have hz : ((Uᶜ.sort (· ≤ ·)).map succ').countP
          (fun y => decide (Odd (wd' zero') ∧ Odd (wd' y) ∧ y < zero')) = 0 := by
        rw [List.countP_map]
        rw [List.countP_congr (q := fun _ => false) (by
          intro i _
          simp only [Function.comp_apply]
          have hlt : ¬ (succ' i < zero') := Nat.not_lt_zero _
          simp [hlt])]
        exact countP_false _
      rw [hz, zero_add]
    have sign_out : ∀ U : Finset (Fin w.length),
        bulkKoszulSign wd' ((U.image succ').sort (· ≤ ·) ++
          (U.image succ')ᶜ.sort (· ≤ ·)).get =
          (-1 : ℤ) ^ (nx * (((U.sort (· ≤ ·)).map w.get).map deg).sum) *
            bulkKoszulSign wd ((U.sort (· ≤ ·) ++ Uᶜ.sort (· ≤ ·)).get) := by
      intro U
      have hfactor : (-1 : ℤ) ^ (((U.sort (· ≤ ·)).map succ').countP
            (fun y => decide (Odd (wd' zero') ∧ Odd (wd' y) ∧ zero' < y))) =
          (-1 : ℤ) ^ (nx * (((U.sort (· ≤ ·)).map w.get).map deg).sum) := by
        have hextra : ((U.sort (· ≤ ·)).map succ').countP
              (fun y => decide (Odd (wd' zero') ∧ Odd (wd' y) ∧ zero' < y)) =
            (U.sort (· ≤ ·)).countP (fun i => decide (Odd (nx : ℤ) ∧ Odd (wd i))) := by
          rw [List.countP_map]
          apply List.countP_congr
          intro i _
          simp only [Function.comp_apply]
          rw [hwd'0, hwd'succ i]
          have hlt : zero' < succ' i := Nat.succ_pos _
          simp [hlt]
        rw [hextra]
        by_cases hodd : Odd (nx : ℤ)
        · have hcount : (U.sort (· ≤ ·)).countP
                (fun i => decide (Odd (nx : ℤ) ∧ Odd (wd i))) =
              (U.sort (· ≤ ·)).countP (fun i => decide (Odd (wd i))) := by
            apply List.countP_congr
            intro i _
            simp [hodd]
          rw [hcount]
          have hnxo : Odd nx := (Int.odd_natCast nx).mp hodd
          have hpar : Even ((U.sort (· ≤ ·)).countP (fun i => decide (Odd (wd i)))) ↔
              Even (((U.sort (· ≤ ·)).map w.get).map deg).sum := by
            have h := word_countP_odd_parity deg ((U.sort (· ≤ ·)).map w.get)
            rw [List.countP_map] at h
            have hceq : (U.sort (· ≤ ·)).countP (fun i => decide (Odd (wd i))) =
                (U.sort (· ≤ ·)).countP
                  ((fun j => decide (deg j % 2 = 1)) ∘ w.get) := by
              apply List.countP_congr
              intro i _
              simp only [Function.comp_apply, hwddef, decide_eq_true_eq]
              exact (Int.odd_natCast _).trans Nat.odd_iff
            rw [hceq]
            exact h
          apply neg_one_pow_congr
          rw [Nat.even_mul]
          constructor
          · intro h
            exact Or.inr (hpar.mp h)
          · rintro (h | h)
            · exact absurd h (Nat.not_even_iff_odd.mpr hnxo)
            · exact hpar.mpr h
        · have hcount0 : (U.sort (· ≤ ·)).countP
                (fun i => decide (Odd (nx : ℤ) ∧ Odd (wd i))) = 0 := by
            rw [List.countP_congr (q := fun _ => false) (by intro i _; simp [hodd])]
            exact countP_false _
          rw [hcount0, pow_zero]
          have hnx : Even nx := by
            rw [Int.odd_natCast] at hodd
            exact Nat.not_odd_iff_even.mp hodd
          exact (hnx.mul_right _).neg_one_pow.symm
      rw [signW, sort_image_succ', compl_image_succ', sort_insert_zero,
        bulkKoszulSign_append_get,
        sign_sorted wd' _ (pair_map_succ' _ (pair_sort U)),
        sign_sorted wd' _ (pair_cons_zero _ (pair_sort Uᶜ)), one_mul, one_mul,
        cross_cons_right, cross_succ', pow_add, hfactor]
      exact mul_comm _ _
    have hsub_succ : ∀ (l : List (Fin w.length)),
        ((l.map succ').map word'.get).map cls' = (l.map w.get).map cls := by
      intro l
      rw [List.map_map, List.map_map, List.map_map]
      congr 1
      funext i
      simp only [Function.comp_apply]
      rw [hget_succ', hcls_some]
    have hsub_zero : ∀ (l : List (Fin w.length)),
        (((zero' :: l.map succ').map word'.get).map cls') =
          x :: (l.map w.get).map cls := by
      intro l
      rw [List.map_cons, List.map_cons, hget_zero', hcls_none, hsub_succ]
    have hsplit : ∀ F : Finset (Fin word'.length) → Polynomial ℂ,
        (∑ U' : Finset (Fin word'.length), F U') =
          (∑ U : Finset (Fin w.length), F (insert zero' (U.image succ'))) +
          (∑ U : Finset (Fin w.length), F (U.image succ')) := by
      intro F
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun U' => zero' ∈ U') F]
      congr 1
      · refine (Finset.sum_nbij' (s := Finset.univ)
          (t := Finset.univ.filter (fun U' => zero' ∈ U'))
          (fun U => insert zero' (U.image succ'))
          (fun U' => Finset.univ.filter (fun i => succ' i ∈ U')) ?_ ?_ ?_ ?_ ?_).symm
        · intro U _
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          exact Finset.mem_insert_self _ _
        · intro U' _
          exact Finset.mem_univ _
        · intro U _
          ext i
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            Finset.mem_image]
          constructor
          · rintro (h | ⟨j, hjU, hji⟩)
            · exact absurd h (hsucc'_ne_zero' i)
            · have hji' : j = i := hsucc'_inj hji
              subst hji'
              exact hjU
          · intro hi
            exact Or.inr ⟨i, hi, rfl⟩
        · intro U' hU'
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hU'
          ext z
          simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_filter,
            Finset.mem_univ, true_and]
          constructor
          · rintro (rfl | ⟨i, hi, rfl⟩)
            · exact hU'
            · exact hi
          · intro hz
            by_cases hz0 : z = zero'
            · exact Or.inl hz0
            · obtain ⟨i, rfl⟩ := hexists_succ' z hz0
              exact Or.inr ⟨i, hz, rfl⟩
        · intro U _
          rfl
      · refine (Finset.sum_nbij' (s := Finset.univ)
          (t := Finset.univ.filter (fun U' => zero' ∉ U'))
          (fun U => U.image succ')
          (fun U' => Finset.univ.filter (fun i => succ' i ∈ U')) ?_ ?_ ?_ ?_ ?_).symm
        · intro U _
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
          rintro ⟨i, _, hi⟩
          exact hsucc'_ne_zero' i hi
        · intro U' _
          exact Finset.mem_univ _
        · intro U _
          ext i
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
          constructor
          · rintro ⟨j, hjU, hji⟩
            have hji' : j = i := hsucc'_inj hji
            subst hji'
            exact hjU
          · intro hi
            exact ⟨i, hi, rfl⟩
        · intro U' hU'
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hU'
          ext z
          simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨i, hi, rfl⟩
            exact hi
          · intro hz
            by_cases hz0 : z = zero'
            · subst hz0
              exact absurd hz hU'
            · obtain ⟨i, rfl⟩ := hexists_succ' z hz0
              exact ⟨i, hz, rfl⟩
        · intro U _
          rfl
    have hdeg' : ∀ (o : Option J) (q : ℕ), q ≠ deg' o → cls' o q = 0 := by
      intro o q hq
      cases o with
      | none =>
        rw [hdeg_none] at hq
        exact hx q hq
      | some j =>
        rw [hdeg_some] at hq
        exact hcls j q hq
    have hmap' : word'.map cls' = x :: w.map cls := by
      have htail : (w.map some).map cls' = w.map cls := by
        rw [List.map_map]
        congr 1
      rw [hword', List.map_cons, hcls_none, htail]
    have hTRR0 := geometricBorel_word_trr W action B cor hin cls' deg' hdeg' b y a nb ny hb hy
      d 0 word'
    rw [hmap'] at hTRR0
    have hTRR : cor d 1 (b :: y :: x :: w.map cls) a =
        ∑ p ∈ Finset.antidiagonal d, ∑ U' : Finset (Fin word'.length),
          (bulkKoszulSign wd' (U'.sort (· ≤ ·) ++ (U'ᶜ).sort (· ≤ ·)).get : Polynomial ℂ) *
          cor p.2 0 (B.symm (cor p.1 0 (b :: y ::
            (((U'.sort (· ≤ ·)).map word'.get).map cls'))) ::
            (((U'ᶜ.sort (· ≤ ·)).map word'.get).map cls')) a := by
      simpa only [hwd'def, show (0 + 1 : ℕ) = 1 from rfl] using hTRR0
    have caseIn : ∀ (p : effectiveNumericalCurveClasses W.structureMap ×
          effectiveNumericalCurveClasses W.structureMap) (U : Finset (Fin w.length)),
        (bulkKoszulSign wd' ((insert zero' (U.image succ')).sort (· ≤ ·) ++
            (insert zero' (U.image succ'))ᶜ.sort (· ≤ ·)).get : Polynomial ℂ) *
          cor p.2 0 (B.symm (cor p.1 0 (b :: y ::
            ((((insert zero' (U.image succ')).sort (· ≤ ·)).map word'.get).map cls'))) ::
            ((((insert zero' (U.image succ'))ᶜ.sort (· ≤ ·)).map word'.get).map cls')) a =
        (bulkKoszulSign (fun i => (deg (w.get i) : ℤ))
            ((U.sort (· ≤ ·) ++ Uᶜ.sort (· ≤ ·)).get) : Polynomial ℂ) *
          cor p.2 0 (B.symm (cor p.1 0 (b :: y :: x ::
            (((U.sort (· ≤ ·)).map w.get).map cls))) ::
            (((Uᶜ.sort (· ≤ ·)).map w.get).map cls)) a := by
      intro p U
      rw [sign_in, sort_insert_zero, compl_insert_zero, sort_image_succ', hsub_zero,
        hsub_succ]
    have caseOut : ∀ (p : effectiveNumericalCurveClasses W.structureMap ×
          effectiveNumericalCurveClasses W.structureMap) (U : Finset (Fin w.length)),
        (bulkKoszulSign wd' ((U.image succ').sort (· ≤ ·) ++
            (U.image succ')ᶜ.sort (· ≤ ·)).get : Polynomial ℂ) *
          cor p.2 0 (B.symm (cor p.1 0 (b :: y ::
            ((((U.image succ').sort (· ≤ ·)).map word'.get).map cls'))) ::
            ((((U.image succ')ᶜ.sort (· ≤ ·)).map word'.get).map cls')) a =
        (-1 : Polynomial ℂ) ^ (nx * (((U.sort (· ≤ ·)).map w.get).map deg).sum) *
          (bulkKoszulSign (fun i => (deg (w.get i) : ℤ))
            ((U.sort (· ≤ ·) ++ Uᶜ.sort (· ≤ ·)).get) : Polynomial ℂ) *
          cor p.2 0 (B.symm (cor p.1 0 (b :: y ::
            (((U.sort (· ≤ ·)).map w.get).map cls))) ::
            x :: (((Uᶜ.sort (· ≤ ·)).map w.get).map cls)) a := by
      intro p U
      rw [sign_out, sort_image_succ', compl_image_succ', sort_insert_zero, hsub_succ,
        hsub_zero]
      push_cast
      ring
    have hsum : (∑ p ∈ Finset.antidiagonal d, ∑ U' : Finset (Fin word'.length),
          (bulkKoszulSign wd' (U'.sort (· ≤ ·) ++ (U'ᶜ).sort (· ≤ ·)).get : Polynomial ℂ) *
          cor p.2 0 (B.symm (cor p.1 0 (b :: y ::
            (((U'.sort (· ≤ ·)).map word'.get).map cls'))) ::
            (((U'ᶜ.sort (· ≤ ·)).map word'.get).map cls')) a) =
        (∑ p ∈ Finset.antidiagonal d, ∑ U : Finset (Fin w.length),
          (bulkKoszulSign (fun i => (deg (w.get i) : ℤ))
            ((U.sort (· ≤ ·) ++ Uᶜ.sort (· ≤ ·)).get) : Polynomial ℂ) *
          cor p.2 0 (B.symm (cor p.1 0 (b :: y :: x ::
            (((U.sort (· ≤ ·)).map w.get).map cls))) ::
            (((Uᶜ.sort (· ≤ ·)).map w.get).map cls)) a) +
        (∑ p ∈ Finset.antidiagonal d, ∑ U : Finset (Fin w.length),
          (-1 : Polynomial ℂ) ^ (nx * (((U.sort (· ≤ ·)).map w.get).map deg).sum) *
          (bulkKoszulSign (fun i => (deg (w.get i) : ℤ))
            ((U.sort (· ≤ ·) ++ Uᶜ.sort (· ≤ ·)).get) : Polynomial ℂ) *
          cor p.2 0 (B.symm (cor p.1 0 (b :: y ::
            (((U.sort (· ≤ ·)).map w.get).map cls))) ::
            x :: (((Uᶜ.sort (· ≤ ·)).map w.get).map cls)) a) := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro p _
      rw [hsplit]
      congr 1
      · exact Finset.sum_congr rfl fun U _ => caseIn p U
      · exact Finset.sum_congr rfl fun U _ => caseOut p U
    rw [hTRR, hsum, add_comm]
  have hsymm : ∀ (dd : effectiveNumericalCurveClasses W.structureMap) (k : ℕ)
      (pre post : List H) (x y : H) (p q : ℕ), PureDegree p x → PureDegree q y →
      cor dd k (pre ++ x :: y :: post) =
        ((-1 : Polynomial ℂ) ^ (p * q)) • cor dd k (pre ++ y :: x :: post) :=
    fun dd k pre post x y p q hx hy =>
      correlator_adjacent_of_mixed_swap W (exists_mixed_stage_marking_swap W) B cor hin
        dd k pre post x y p q hx hy
  have hPure : ∀ {r : ℕ} {x : H}, (∀ q, q ≠ r → x q = 0) → PureDegree r x := by
    intro r x hx
    apply pureDegree_of_eq_of (c := x r)
    apply DirectSum.ext
    intro q
    by_cases e : q = r
    · subst e
      rw [DirectSum.of_eq_same]
    · rw [DirectSum.of_eq_of_ne _ _ _ e, hx q e]
  have hxswap : cor d 1 (b :: c :: e :: w.map cls) a =
      ((-1 : Polynomial ℂ) ^ (nc * ne)) * cor d 1 (b :: e :: c :: w.map cls) a := by
    have h := hsymm d 1 [b] (w.map cls) c e nc ne (hPure hc) (hPure he)
    have h2 := LinearMap.congr_fun h a
    simpa [LinearMap.smul_apply, smul_eq_mul] using h2
  have hmid : ∀ (p : effectiveNumericalCurveClasses W.structureMap ×
        effectiveNumericalCurveClasses W.structureMap) (U : Finset (Fin w.length)),
      cor p.2 0 (B.symm (cor p.1 0 (b :: c :: e ::
          (((U.sort (· ≤ ·)).map w.get).map cls))) ::
        (((Uᶜ.sort (· ≤ ·)).map w.get).map cls)) a =
      ((-1 : Polynomial ℂ) ^ (nc * ne)) *
        cor p.2 0 (B.symm (cor p.1 0 (b :: e :: c ::
          (((U.sort (· ≤ ·)).map w.get).map cls))) ::
          (((Uᶜ.sort (· ≤ ·)).map w.get).map cls)) a := by
    intro p U
    have hswap1 : cor p.1 0 (b :: c :: e :: (((U.sort (· ≤ ·)).map w.get).map cls)) =
        ((-1 : Polynomial ℂ) ^ (nc * ne)) •
          cor p.1 0 (b :: e :: c :: (((U.sort (· ≤ ·)).map w.get).map cls)) :=
      hsymm p.1 0 [b] _ c e nc ne (hPure hc) (hPure he)
    have hQ : B.symm (cor p.1 0 (b :: c :: e ::
          (((U.sort (· ≤ ·)).map w.get).map cls))) =
        ((-1 : Polynomial ℂ) ^ (nc * ne)) •
          B.symm (cor p.1 0 (b :: e :: c ::
            (((U.sort (· ≤ ·)).map w.get).map cls))) := by
      rw [hswap1]
      exact map_smul B.symm _ _
    have hslot := correlator_slot_smul_at W cor hin.2 borelLambda_aeval_punit_injective
      p.2 0 [] ((((Uᶜ.sort (· ≤ ·)).map w.get).map cls))
      ((-1 : Polynomial ℂ) ^ (nc * ne))
      (B.symm (cor p.1 0 (b :: e :: c :: (((U.sort (· ≤ ·)).map w.get).map cls))))
    have h3 := LinearMap.congr_fun hslot a
    rw [hQ]
    simpa [LinearMap.smul_apply, smul_eq_mul] using h3
  have h1 := splitTRR c e nc ne hc he
  have h2 := splitTRR e c ne nc he hc
  have hm : (∑ p ∈ Finset.antidiagonal d, ∑ U : Finset (Fin w.length),
        (bulkKoszulSign (fun i => (deg (w.get i) : ℤ))
          ((U.sort (· ≤ ·) ++ Uᶜ.sort (· ≤ ·)).get) : Polynomial ℂ) *
        cor p.2 0 (B.symm (cor p.1 0 (b :: c :: e ::
          (((U.sort (· ≤ ·)).map w.get).map cls))) ::
          (((Uᶜ.sort (· ≤ ·)).map w.get).map cls)) a) =
      ((-1 : Polynomial ℂ) ^ (nc * ne)) *
        (∑ p ∈ Finset.antidiagonal d, ∑ U : Finset (Fin w.length),
          (bulkKoszulSign (fun i => (deg (w.get i) : ℤ))
            ((U.sort (· ≤ ·) ++ Uᶜ.sort (· ≤ ·)).get) : Polynomial ℂ) *
          cor p.2 0 (B.symm (cor p.1 0 (b :: e :: c ::
            (((U.sort (· ≤ ·)).map w.get).map cls))) ::
            (((Uᶜ.sort (· ≤ ·)).map w.get).map cls)) a) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro p _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro U _
    rw [hmid p U]
    ring
  show (∑ p ∈ Finset.antidiagonal d, ∑ U : Finset (Fin w.length),
        (-1 : Polynomial ℂ) ^ (ne * (((U.sort (· ≤ ·)).map w.get).map deg).sum) *
        (bulkKoszulSign (fun i => (deg (w.get i) : ℤ))
          ((U.sort (· ≤ ·) ++ Uᶜ.sort (· ≤ ·)).get) : Polynomial ℂ) *
        cor p.2 0 (B.symm (cor p.1 0 (b :: c ::
          (((U.sort (· ≤ ·)).map w.get).map cls))) ::
          e :: (((Uᶜ.sort (· ≤ ·)).map w.get).map cls)) a) =
      ((-1 : Polynomial ℂ) ^ (nc * ne)) *
        (∑ p ∈ Finset.antidiagonal d, ∑ U : Finset (Fin w.length),
          (-1 : Polynomial ℂ) ^ (nc * (((U.sort (· ≤ ·)).map w.get).map deg).sum) *
          (bulkKoszulSign (fun i => (deg (w.get i) : ℤ))
            ((U.sort (· ≤ ·) ++ Uᶜ.sort (· ≤ ·)).get) : Polynomial ℂ) *
          cor p.2 0 (B.symm (cor p.1 0 (b :: e ::
            (((U.sort (· ≤ ·)).map w.get).map cls))) ::
            c :: (((Uᶜ.sort (· ≤ ·)).map w.get).map cls)) a)
  linear_combination hxswap - h1 - hm + ((-1 : Polynomial ℂ) ^ (nc * ne)) * h2

end HodgeAtoms
