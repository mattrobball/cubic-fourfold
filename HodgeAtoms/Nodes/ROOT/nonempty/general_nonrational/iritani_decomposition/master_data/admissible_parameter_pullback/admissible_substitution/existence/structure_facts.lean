module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.admissible_substitution.target_completion_public.IsActualConeBulkStructure
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.bulk_coordinate_completion.bulk_coordinate_ideal_filtration
public import TauCeti.LinearAlgebra.Submodule.CompleteFiltration
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.admissible_substitution.target_completion.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.admissible_substitution.actual_cone_bulk_super_grading
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.admissible_substitution.actual_cone_bulk_super_grading.cone_bulk_parity_split
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.admissible_substitution.existence.graded_components
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.coefficient_extensions.cofinal_graded_completion_map.truncations
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.pairing_extension.required_data.degreewise_completion_component.api
import TauCeti.Algebra.Category.ModuleCat.Tower.Filtration

public section

open scoped TensorProduct DirectSum Classical
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.bulk_coordinate_completion.bulk_coordinate_ideal_filtration
open HodgeAtoms.Nodes.«def».ROOT.nonempty.general_nonrational.iritani_decomposition.finite_slice.zero_origin_inverse

namespace HodgeAtoms.BlowupCoefficientRings

/-- The degree components of a degreewise completion are linear, detect zero, and take every
value while the other components vanish. -/
private theorem degreewiseComponents_exists {R P : Type} [CommRing R] [Ring P] [Algebra R P]
    {G : ℤ → Submodule R P} {K : ∀ w : ℤ, ℕ → Submodule R (G w)} {J : ℕ → Ideal P}
    {alg : ∀ a : R, algebraMap R P a ∈ G 0}
    {mul : ∀ u v (x : G u) (y : G v), (x : P) * y ∈ G (u + v)}
    (q : QuotientComponentProductData G K J alg mul) :
    ∃ c : ∀ w, degreewiseBulkCoordinateCompletion q →ₗ[R] (q.quotientTower w).lim,
      (∀ w x, c w x = degreewiseCompletionComponent q x w) ∧
      (∀ x, (∀ w, c w x = 0) → x = 0) ∧
      ∀ w l, ∃ x, c w x = l ∧ ∀ u, u ≠ w → c u x = 0 := by
  let c : ∀ w, degreewiseBulkCoordinateCompletion q →ₗ[R] (q.quotientTower w).lim := fun w =>
    { toFun := fun x => degreewiseCompletionComponent q x w
      map_add' := fun x y => by
        rw [degreewiseCompletionComponent_eq_apply, degreewiseCompletionComponent_eq_apply,
          degreewiseCompletionComponent_eq_apply]
        exact DFinsupp.add_apply _ _ _
      map_smul' := fun r x => by
        rw [degreewiseCompletionComponent_eq_apply, degreewiseCompletionComponent_eq_apply]
        exact DFinsupp.smul_apply _ _ _ }
  have hc : ∀ w x, c w x = degreewiseCompletionComponent q x w := fun _ _ => rfl
  refine ⟨c, hc, fun x hx => ?_, fun w l => ?_⟩
  · refine degreewiseCompletion_ext_of_limπ q fun w n => ?_
    rw [← hc, ← hc, hx w, map_zero, map_zero, map_zero]
  · let y : degreewiseBulkCoordinateCompletion q :=
      show ⨁ i : ℤ, ↥((q.quotientTower i).lim) from DirectSum.of _ w l
    exact ⟨y, (degreewiseCompletionComponent_eq_apply q y w).trans
        (DirectSum.of_eq_same (β := fun i => ↥((q.quotientTower i).lim)) w l),
      fun u hu => (degreewiseCompletionComponent_eq_apply q y u).trans
        (DirectSum.of_eq_of_ne (β := fun i => ↥((q.quotientTower i).lim)) w u l hu)⟩

/-- At a fixed level, if two limits are classes of elements of complementary parity and their
sum vanishes, then each of them vanishes. -/
private theorem limit_parts_eq_zero {P : Type} [Ring P] [Algebra ℂ P]
    {G : ℤ → Submodule ℂ P} {K : ∀ w : ℤ, ℕ → Submodule ℂ (G w)} {J : ℕ → Ideal P}
    {alg : ∀ a : ℂ, algebraMap ℂ P a ∈ G 0}
    {mul : ∀ u v (x : G u) (y : G v), (x : P) * y ∈ G (u + v)}
    (q : QuotientComponentProductData G K J alg mul) (π : ZMod 2 → P →ₗ[ℂ] P)
    (par : ZMod 2 → Submodule ℂ P)
    (hidem : ∀ (p s : ZMod 2) (x : P), π p (π s x) = if p = s then π p x else 0)
    (hmem : ∀ (p : ZMod 2) (x : P), x ∈ par p ↔ π p x = x)
    (hideal : ∀ (p : ZMod 2) (n : ℕ) (x : P), x ∈ J n → π p x ∈ J n) (u : ℤ) (m : ℕ)
    (y : ZMod 2 → (q.quotientTower u).lim)
    (hy : ∀ s, ∃ g : G u, (g : P) ∈ par s ∧ (q.quotientTower u).limπ m (y s) =
      (q.quotientTower u).limπ m
        (TauCeti.ModuleTower.toLimQuotients (K u) (q.kernel_antitone u) g))
    (hsum : (q.quotientTower u).limπ m (y 0 + y 1) = 0) (p : ZMod 2) :
    (q.quotientTower u).limπ m (y p) = 0 := by
  choose g hg hgl using hy
  have hlim : ∀ y : G u, (q.quotientTower u).limπ m
      (TauCeti.ModuleTower.toLimQuotients (K u) (q.kernel_antitone u) y) = 0 ↔ (y : P) ∈ J m :=
    fun y => (Iff.of_eq (congrArg (· = 0) (LinearMap.congr_fun
      (TauCeti.ModuleTower.limπ_comp_toLimQuotients (K u) (q.kernel_antitone u) m) y))).trans
        ((TauCeti.ModuleTower.quotientsπ_eq_zero_iff (K u) (q.kernel_antitone u)).trans
          (q.kernel_iff u m y))
  have h01 : ((g 0 : P) + (g 1 : P)) ∈ J m := by
    refine (hlim (g 0 + g 1)).mp ?_
    refine (congrArg ((q.quotientTower u).limπ m) (map_add
      (TauCeti.ModuleTower.toLimQuotients (K u) (q.kernel_antitone u)) (g 0) (g 1))).trans ?_
    refine (map_add ((q.quotientTower u).limπ m) _ _).trans ?_
    refine (congrArg₂ (· + ·) (hgl 0).symm (hgl 1).symm).trans ?_
    exact (map_add ((q.quotientTower u).limπ m) (y 0) (y 1)).symm.trans hsum
  rw [hgl p, hlim]
  exact parity_part_mem π par hidem hmem (J m).toAddSubgroup (fun s y hy => hideal s m y hy)
    (fun s => (g s : P)) hg h01 p

variable {S : Type} [CommRing S] [Algebra ℂ S] {GS : ℤ → Submodule ℂ S}
  {M : Type} [AddCommMonoid M] {degM : M →+ ℤ} {wt : M →+ ℝ} {d : {a : ℕ // 0 < a} → ℕ}
  (data : ConeBulkCompletionData ℂ S GS M degM wt d)
  {A : Type} [Ring A] [Algebra ℂ A] (e : A ≃ₐ[ℂ] coneBulkCompletedAlgebra data)
  (grading : ℤ × ZMod 2 → Submodule ℂ A) (𝒜 : ZMod 2 → Submodule ℂ A) (F : ℕ → Ideal A)

/-- The degree components of an actual cone-bulk structure. -/
private theorem IsActualConeBulkStructure.components_exists
    (hG : IsActualConeBulkStructure data e grading 𝒜 F) :
    ∃ c : ∀ w, A →ₗ[ℂ] (data.quotData.quotientTower w).lim,
      (∀ w x, c w x = degreewiseCompletionComponent data.quotData (e x) w) ∧
      (∀ x, (∀ w, c w x = 0) → x = 0) ∧
      (∀ w l, ∃ x, c w x = l ∧ ∀ u, u ≠ w → c u x = 0) ∧
      (∀ (i : ℤ × ZMod 2) (x : A), x ∈ grading i → ∀ u, u ≠ i.1 → c u x = 0) ∧
      ∀ n x, x ∈ F n ↔ ∀ w, (data.quotData.quotientTower w).limπ n (c w x) = 0 := by
  obtain ⟨c, hc, hinj, hsurj⟩ := degreewiseComponents_exists data.quotData
  have hce : ∀ w x, (c w).comp e.toLinearMap x =
      degreewiseCompletionComponent data.quotData (e x) w := fun w x => hc w (e x)
  refine ⟨fun w => (c w).comp e.toLinearMap, hce, fun x hx => ?_, fun w l => ?_,
    fun i x hx u hu => ?_, fun n x => ?_⟩
  · exact e.injective ((hinj (e x) hx).trans (map_zero e).symm)
  · obtain ⟨x, hx, hx0⟩ := hsurj w l
    refine ⟨e.symm x, ?_, fun u hu => ?_⟩
    · show c w (e (e.symm x)) = l
      rw [e.apply_symm_apply, hx]
    · show c u (e (e.symm x)) = 0
      rw [e.apply_symm_apply, hx0 u hu]
  · rw [hce]
    exact ((((isActualConeBulkStructure_iff data e grading 𝒜 F).mp hG).1 i.1 i.2 x).mp hx).1 u hu
  · refine (isActualConeBulkStructure_filtration_iff data e grading 𝒜 F hG n x).trans
      (forall_congr' fun w => ?_)
    rw [hce]

/-- The filtration of an actual cone-bulk structure decreases. -/
theorem IsActualConeBulkStructure.antitone (hG : IsActualConeBulkStructure data e grading 𝒜 F) :
    Antitone F := by
  obtain ⟨c, -, -, -, -, hF⟩ := hG.components_exists
  intro m n hmn x hx
  rw [hF] at hx ⊢
  exact fun w => (data.quotData.quotientTower w).ker_limπ_antitone hmn (hx w)

/-- The filtration of an actual cone-bulk structure is separated. -/
theorem IsActualConeBulkStructure.eq_zero (hG : IsActualConeBulkStructure data e grading 𝒜 F)
    (x : A) (hx : ∀ n, x ∈ F n) : x = 0 := by
  obtain ⟨c, -, hinj, -, -, hF⟩ := hG.components_exists
  refine hinj x fun w => (data.quotData.quotientTower w).lim_ext fun n => ?_
  rw [(hF n x).mp (hx n) w, map_zero]

/-- An actual cone-bulk structure is complete in each integer degree. -/
theorem IsActualConeBulkStructure.isCompleteFiltration [GradedRing grading]
    (hG : IsActualConeBulkStructure data e grading 𝒜 F) (w : ℤ) :
    TauCeti.IsCompleteFiltration (fun n =>
      ((F n).restrictScalars ℂ).comap (⨆ p : ZMod 2, grading (w, p)).subtype) := by
  obtain ⟨c, -, hinj, hsurj, hgr, hF⟩ := hG.components_exists
  refine isCompleteFiltration_degreePiece c hgr hinj hsurj
    (fun w n => (data.quotData.quotientTower w).limFiltration (n + 1))
    (fun w => (data.quotData.quotientTower w).isCompleteFiltration_lim.comp_add_right 1)
    (fun n => (F n).restrictScalars ℂ) (fun n x => ?_) w
  refine (hF n x).trans (forall_congr' fun u => ?_)
  rw [TauCeti.ModuleTower.limFiltration_succ, LinearMap.mem_ker]

/-- The filtration of an actual cone-bulk structure is homogeneous. -/
theorem IsActualConeBulkStructure.decompose_mem [GradedRing grading]
    (hG : IsActualConeBulkStructure data e grading 𝒜 F) (m : ℕ) (x : A) (hx : x ∈ F m)
    (i : ℤ × ZMod 2) : ((DirectSum.decompose grading x i : grading i) : A) ∈ F m := by
  obtain ⟨w, p⟩ := i
  obtain ⟨c, hcomp, hinj, hsurj, hgr, hF⟩ := hG.components_exists
  obtain ⟨π, -, hidem, hmem, -, hideal, -⟩ := (coneBulkCompletion_parity_split data).1
  rw [hF]
  intro u
  by_cases hu : u = w
  swap
  · rw [hgr (w, p) _ (SetLike.coe_mem _) u hu, map_zero]
  subst hu
  refine limit_parts_eq_zero data.quotData π _ hidem hmem hideal u m
    (fun s => c u (DirectSum.decompose grading x (u, s) : A)) (fun s => ?_) ?_ p
  · have h := ((((isActualConeBulkStructure_iff data e grading 𝒜 F).mp hG).1 u s _).mp
      (SetLike.coe_mem (DirectSum.decompose grading x (u, s)))).2 u m
    rw [hcomp]
    exact h
  · have h := (hF m x).mp hx u
    rwa [degreeComponent_eq_parts c hgr u x] at h

/-- The parity part of a bidegree lies in the parity grading. -/
theorem IsActualConeBulkStructure.grading_le
    (hG : IsActualConeBulkStructure data e grading 𝒜 F) (w : ℤ) (p : ZMod 2) (x : A)
    (hx : x ∈ grading (w, p)) : x ∈ 𝒜 p :=
  (hG.2.1 p x).mpr ((hG.1 w p x).mp hx).2

/-- Elements of the parity grading of an actual cone-bulk structure supercommute. -/
theorem IsActualConeBulkStructure.supercommute [GradedRing grading]
    [SupercommutativeAlgebra A grading]
    (hG : IsActualConeBulkStructure data e grading 𝒜 F) (i j : ZMod 2) (x y : A)
    (hx : x ∈ 𝒜 i) (hy : y ∈ 𝒜 j) : x * y = (-1 : A) ^ (i.val * j.val) * (y * x) := by
  obtain ⟨st, -, hact, -⟩ := actualConeBulkSuperGrading_exists data e
  have h𝒜 : st.2.2.2.1 = 𝒜 := by
    funext p
    ext x
    exact (hact.2.1 p x).trans (hG.2.1 p x).symm
  letI : DirectSum.Decomposition 𝒜 := h𝒜 ▸ st.2.2.2.2.1.toDecomposition
  have hle : ∀ (w : ℤ) (p : ZMod 2), grading (w, p) ≤ 𝒜 p :=
    fun w p x hx => hG.grading_le data e grading 𝒜 F w p x hx
  have h2 : ∀ q : ZMod 2, q = 0 ∨ q = 1 := by decide
  have hom : ∀ (v w : ℤ) (a b : A), a ∈ grading (v, i) → b ∈ grading (w, j) →
      a * b = (-1 : A) ^ (i.val * j.val) * (b * a) := by
    intro v w a b ha hb
    have ha' : a ∈ SupercommutativeRing.grading (A := A) (v, i) := by
      rw [← SupercommutativeAlgebra.grading_eq_ringGrading (moduleGrading := grading) (v, i)]
      exact ha
    have hb' : b ∈ SupercommutativeRing.grading (A := A) (w, j) := by
      rw [← SupercommutativeAlgebra.grading_eq_ringGrading (moduleGrading := grading) (w, j)]
      exact hb
    rw [SupercommutativeRing.supercomm ha' hb']
    rcases h2 i with rfl | rfl <;> rcases h2 j with rfl | rfl <;> simp [ZMod.val_one]
  have hxs := mem_iSup_of_mem_parity hle i x hx
  have hys := mem_iSup_of_mem_parity hle j y hy
  clear hx hy
  induction hxs using Submodule.iSup_induction' with
  | mem v a ha =>
    induction hys using Submodule.iSup_induction' with
    | mem w b hb => exact hom v w a b ha hb
    | zero => rw [mul_zero, zero_mul, mul_zero]
    | add b b' hb0 hb0' hb hb' =>
      rw [mul_add, add_mul, mul_add]
      exact congrArg₂ (· + ·) hb hb'
  | zero => rw [zero_mul, mul_zero, mul_zero]
  | add a a' ha0 ha0' ha ha' =>
    rw [add_mul, mul_add, mul_add]
    exact congrArg₂ (· + ·) ha ha'

end HodgeAtoms.BlowupCoefficientRings
