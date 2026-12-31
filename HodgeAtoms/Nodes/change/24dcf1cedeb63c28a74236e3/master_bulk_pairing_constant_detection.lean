module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.change.f3571694dd239b4fd8351573.novikov_coefficient_range
public import HodgeAtoms.Nodes.change.«24dcf1cedeb63c28a74236e3».master_loop_pairing_public.MasterCohomology.api
public import HodgeAtoms.Nodes.«def».iritani.master_blowup_stable_map_target
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.blowup_ample_energy_pos_and_finite
public import HodgeAtoms.Nodes.«def».iritani.master_blowup
import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.change.«24dcf1cedeb63c28a74236e3».master_loop_pairing_public.MasterCohomology
import HodgeAtoms.Nodes.«def».iritani.equivariant_quantum_cohomology_public.equivariantTargetPoincarePairing.api
import HodgeAtoms.Nodes.change.«24dcf1cedeb63c28a74236e3».borel_bulk_pairing_public.completedBorelPoincarePairing.api
import HodgeAtoms.Nodes.change.f3571694dd239b4fd8351573.borel_bulk_completion.api
import HodgeAtoms.Nodes.change.geometric_borel_fundamental_solution_inputs_unique
import HodgeAtoms.Nodes.«def».iritani.equivariant_quantum_cohomology
import HodgeAtoms.Nodes.«def».iritani.master_equivariant_target_public.masterTarget_action_coordinates
import HodgeAtoms.Nodes.change.«24dcf1cedeb63c28a74236e3».borel_bulk_pairing_symmetric
import HodgeAtoms.Nodes.change.«24dcf1cedeb63c28a74236e3».novikov_monomial_api.api
import HodgeAtoms.Nodes.change.«24dcf1cedeb63c28a74236e3».bilinear_completion_symmetric
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.curve_energy_and_cone_filtrations.homogeneous_module_completion.api.functoriality_public.limitProj.api
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.LinearAlgebra.TensorProduct.RightExactness

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory TauCeti.AlgebraicGeometry
open scoped MonObj AlgebraicGeometry

namespace HodgeAtoms

open EquivariantLoop
open Nodes.ROOT.nonempty.general_nonrational.blowup_forward.direct_sum_condition.common_ring_domain.energy_completion_ring.energy_series_comm_ring

set_option quotPrecheck false

local notation "Base" => Spec (CommRingCat.of ℂ)
local notation "Ttor" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)
local notation "Pline" => Over.mk (ProjectiveSpace.toBase (Fin 2) Base)
local notation "Zover[" X "," I "]" => Over.mk ((I).subschemeι ≫ (X).hom)
local notation "DeformationCenter[" X "," I "]" => masterBlowupCentre X I

open scoped TensorProduct
open NativeFilteredGradedModuleCompletion

/-- A separating family remains separating after tensoring and reducing the
second factor modulo a subspace. -/
private theorem tensorTests_mod
    {K L A : Type} [AddCommGroup K] [Module ℂ K] [AddCommGroup L] [Module ℂ L]
    [AddCommGroup A] [Module ℂ A] (J : Submodule ℂ A)
    (h : K →ₗ[ℂ] K →ₗ[ℂ] L) (hh : ∀ b, (∀ a, h a b = 0) → b = 0)
    (T : K → K ⊗[ℂ] A →ₗ[ℂ] L ⊗[ℂ] A)
    (ht : ∀ a b p, T a (b ⊗ₜ[ℂ] p) = h a b ⊗ₜ[ℂ] p)
    (x : K ⊗[ℂ] A)
    (hx : ∀ a, T a x ∈ Submodule.map₂ (TensorProduct.mk ℂ L A) ⊤ J) :
    x ∈ Submodule.map₂ (TensorProduct.mk ℂ K A) ⊤ J := by
  classical
  have hout : Submodule.map₂ (TensorProduct.mk ℂ L A) ⊤ J ≤
      LinearMap.ker (J.mkQ.lTensor L) := by
    refine Submodule.map₂_le.mpr fun l _ p hp => LinearMap.mem_ker.mpr ?_
    rw [TensorProduct.mk_apply, LinearMap.lTensor_tmul, Submodule.mkQ_apply,
      (Submodule.Quotient.mk_eq_zero J).mpr hp, TensorProduct.tmul_zero]
  let b := Module.Free.chooseBasis ℂ (A ⧸ J)
  let eK := TensorProduct.equivFinsuppOfBasisRight (M := K) b
  let eL := TensorProduct.equivFinsuppOfBasisRight (M := L) b
  have hcoord : ∀ a i (z : K ⊗[ℂ] A),
      h a (eK (J.mkQ.lTensor K z) i) = eL (J.mkQ.lTensor L (T a z)) i := by
    intro a i z
    induction z using TensorProduct.inductionOn with
    | tmul k p =>
      simp only [eK, eL, ht, LinearMap.lTensor_tmul,
        TensorProduct.equivFinsuppOfBasisRight_apply_tmul_apply, map_smul]
    | add z w hz hw => simp only [map_add, Finsupp.add_apply, hz, hw]
  have hz : x ∈ LinearMap.ker (J.mkQ.lTensor K) := by
    apply LinearMap.mem_ker.mpr
    apply eK.injective
    rw [map_zero]
    refine Finsupp.ext fun i => ?_
    rw [Finsupp.zero_apply]
    refine hh _ fun a => ?_
    rw [hcoord, LinearMap.mem_ker.mp (hout (hx a)), map_zero, Finsupp.zero_apply]
  clear hx
  rw [lTensor_mkQ] at hz
  obtain ⟨z, rfl⟩ := hz
  induction z using TensorProduct.inductionOn with
  | tmul k p =>
    rw [LinearMap.lTensor_tmul]
    exact Submodule.apply_mem_map₂ (TensorProduct.mk ℂ K A) Submodule.mem_top p.property
  | add z w hz hw => rw [map_add]; exact Submodule.add_mem _ hz hw

/-- Either vanishing test forces the corresponding polynomial value into
the filtration, even when the completed argument has mixed degree. -/
private theorem test_truncation
    {K L : Type} [AddCommGroup K] [Module ℂ K] [AddCommGroup L] [Module ℂ L]
    (G : ℤ → Submodule ℂ K) (F : ℕ → Submodule ℂ K) (hF : Antitone F)
    (H : ℤ → Submodule ℂ L) (E : ℕ → Submodule ℂ L) (hE : Antitone E)
    (β : K →ₗ[ℂ] K →ₗ[ℂ] L) (c : ℤ)
    (hG : ∀ u v x y, x ∈ G u → y ∈ G v → β x y ∈ H (u + v + c))
    (h₁ : ∀ n x y, x ∈ F n → β x y ∈ E n)
    (h₂ : ∀ n x y, y ∈ F n → β x y ∈ E n)
    (s : ℤ → ℤ → ℤ)
    (hs : ∀ u v x y, x ∈ G u → y ∈ G v → β x y = s u v • β y x)
    (u v : ℤ) (n : ℕ) (a : G u) (b : G v) (x : completion G F hF)
    (hb : ((F n).comap (G v).subtype).mkQ b = proj G F hF v n x)
    (hz : let B := bilinearMap G F hF G F hF H E hE β c hG h₁ h₂
          B x (of G F hF u a) = 0 ∨ B (of G F hF u a) x = 0) :
    β a b ∈ E n := by
  let B := bilinearMap G F hF G F hF H E hE β c hG h₁ h₂
  let A := of G F hF u a
  let P := proj H E hE (u + v + c) n
  let Q := quotientBilinear G F G F H E β c hG h₁ h₂ u v n
    (((F n).comap (G u).subtype).mkQ a)
  have ha := of_mem_piece G F hF u a
  have hp : ∀ y : completion G F hF,
      P (B A y) = Q (proj G F hF v n y) ∧
      P (B A y) = s u v • P (B y A) := by
    intro y
    obtain ⟨ys, rfl⟩ := (piece_isInternal G F hF).surjective y
    induction ys using DirectSum.induction_on with
    | zero => simp only [map_zero, LinearMap.zero_apply, smul_zero, and_self]
    | add y z hy hz =>
      simp only [map_add, LinearMap.add_apply, smul_add]
      exact ⟨congrArg₂ (· + ·) hy.1 hz.1, congrArg₂ (· + ·) hy.2 hz.2⟩
    | of w y =>
      rw [DirectSum.coeAddMonoidHom_of]
      by_cases hw : v = w
      · subst w
        constructor
        · have h := proj_bilinearMap G F hF G F hF H E hE β c hG h₁ h₂ u v A y ha y.property n
          rw [show A = of G F hF u a from rfl, proj_of] at h
          exact h
        · have h := bilinearMap_symmetric G F hF H E hE β c hG h₁ h₂ s hs u v A y ha y.property
          exact (congrArg P h).trans (map_zsmul P _ _)
      · have h₃ := bilinearMap_mem_piece G F hF G F hF H E hE β c hG h₁ h₂ u w A y ha y.property
        have h₄ := bilinearMap_mem_piece G F hF G F hF H E hE β c hG h₁ h₂ w u y A y.property ha
        have e₁ : P (B A y) = 0 :=
          (mem_piece_iff H E hE _ _).mp h₃ _ n (by omega)
        have e₂ : P (B y A) = 0 :=
          (mem_piece_iff H E hE _ _).mp h₄ _ n (by omega)
        rw [e₁, e₂, (mem_piece_iff G F hF w y).mp y.property v n hw, map_zero, smul_zero]
        exact ⟨rfl, rfl⟩
  have hzero : P (B A x) = 0 := by
    rcases hz with h | h
    · rw [(hp x).2, show B x A = 0 from h, map_zero, smul_zero]
    · rw [show B A x = 0 from h, map_zero]
  rw [(hp x).1, ← hb] at hzero
  have hm := quotientBilinear_mk G F G F H E β c hG h₁ h₂ u v n a b
  have hv := hm.symm.trans hzero
  rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at hv
  exact hv

/-- Check vanishing on representatives before specializing the ambient module. -/
private theorem zero_of_truncation_representatives
    {K : Type} [AddCommGroup K] [Module ℂ K]
    (G : ℤ → Submodule ℂ K) (F : ℕ → Submodule ℂ K) (hF : Antitone F)
    (x : completion G F hF)
    (h : ∀ v n (b : G v), ((F n).comap (G v).subtype).mkQ b = proj G F hF v n x →
      b.val ∈ F n) : x = 0 := by
  apply NativeFilteredGradedModuleCompletion.ext G F hF
  intro v n
  obtain ⟨b, hb⟩ := Submodule.mkQ_surjective ((F n).comap (G v).subtype)
    (proj G F hF v n x)
  rw [map_zero, ← hb, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
  exact h v n b hb

set_option backward.isDefEq.respectTransparency false in
/-- Use the uncompleted pairing to detect every truncation of a completed class. -/
private theorem bulkTests_detect
    {Y : Type} [TopologicalSpace Y] [MulAction ℂˣ Y] [ContinuousSMul ℂˣ Y]
    (m : ℕ) [ChartedSpace (Fin m → ℂ) Y] (hY : BorelStageComplexManifolds Y m)
    (d : ℕ+ → ℕ)
    (hh : ∀ b, (∀ a, borelPoincarePairing m hY a b = 0) → b = 0)
    (x : borelBulkCompletion Y d)
    (hx : ∀ a, completedBorelPoincarePairing m hY d x (borelBulkConstant Y d a) = 0 ∨
      completedBorelPoincarePairing m hY d (borelBulkConstant Y d a) x = 0) : x = 0 := by
  let h := borelPoincarePairing m hY
  let β := borelBulkBilinear h d
  have ht : ∀ (a b : BorelCohomologyRing Y ℂ) (p : ConeBulkSuperPoly ℂ d),
      β (a ⊗ₜ[ℂ] 1) (b ⊗ₜ[ℂ] p) = h a b ⊗ₜ[ℂ] p := by
    intro a b p
    have hp : coneBulkSuperParityMap ℂ d 1 = 1 := by
      rw [Algebra.TensorProduct.one_def, coneBulkSuperParityMap_tmul]
      simp
    rw [borelBulkBilinear_tmul h d a b 1 p]
    simp [hp, ← two_smul ℂ, smul_smul]
  let G := borelBulkDegreePiece Y d
  let F := borelBulkFiltration Y d
  have hF := borelBulkFiltration_antitone Y d
  refine zero_of_truncation_representatives G F hF x ?_
  intro v n b hb
  have htest : ∀ (k : ℕ) (z : borelCohomology (ModuleCat.of ℂ ℂ) Y k),
      β ((DirectSum.lof ℂ ℕ _ k z) ⊗ₜ[ℂ] 1) b ∈ borelBulkFiltration PUnit.{1} d n := by
    intro k z
    have hz := hx (DirectSum.lof ℂ ℕ _ k z)
    rw [borelBulkConstant_lof Y d k z, completedBorelPoincarePairing_eq_map m hY d] at hz
    have hv := test_truncation G F hF (borelBulkDegreePiece PUnit.{1} d)
      (borelBulkFiltration PUnit.{1} d) (borelBulkFiltration_antitone PUnit.{1} d)
      β (-(2 * m)) (borelBulkBilinear_mem h (-(2 * m)) (borelPoincarePairing_shiftsDegree m hY) d)
      (borelBulkBilinear_filtration_left h d) (borelBulkBilinear_filtration_right h d)
      (fun i j => (i*j).negOnePow) (borelBulkPoincarePairing_symmetric m hY d)
      k v n _ b x hb hz
    exact hv
  have hall : ∀ a : BorelCohomologyRing Y ℂ,
      β (a ⊗ₜ[ℂ] 1) b ∈ borelBulkFiltration PUnit.{1} d n := by
    intro a
    induction a using DirectSum.induction_on with
    | zero => simp
    | of k z => exact htest k z
    | add a a' ha ha' =>
      rw [TensorProduct.add_tmul, map_add, LinearMap.add_apply]
      exact Submodule.add_mem _ ha ha'
  have hmem : b.val ∈ borelBulkFiltration Y d n := by
    rw [borelBulkFiltration_eq_map₂]
    refine tensorTests_mod ((coneBulkSuperFiltration ℂ d n).restrictScalars ℂ) h hh (fun a => β (a ⊗ₜ[ℂ] 1)) ht b.val ?_
    intro a
    have hv := hall a
    rw [borelBulkFiltration_eq_map₂] at hv
    exact hv
  exact hmem

local notation "Tlift" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))

/-- Use polynomial duality and injectivity at the point to test an ordinary
Borel class against all classes in the first argument. -/
private theorem targetTests_detect
    (Y : SmoothProjectiveComplexVariety) [ModObj (Tlift).X Y.over]
    [MulAction ℂˣ (ComplexPoint Y.over)] [ContinuousSMul ℂˣ (ComplexPoint Y.over)]
    (action : letI : MulAction (𝟙_ (Over Base) ⟶ (Tlift).X) (ComplexPoint Y.over) :=
        CategoryTheory.Hom.mulAction (𝟙_ (Over Base))
      ∀ (g : 𝟙_ (Over Base) ⟶ (Tlift).X) (x : ComplexPoint Y.over),
        (TauCeti.SplitTorus.schemePointsMulEquiv (R := ℂ) (A := ℂ) (sigma := ULift (Fin 1))
          (ClosedPointAction.baseIso.hom ≫ g) ⟨0⟩) • x = g • x)
    (m : ℕ) [SmoothOfRelativeDimension m Y.over.hom] (hm : m = TopologicalSpace.dim Y.over.left)
    (hY : BorelStageComplexManifolds (ComplexPoint Y.over) m) :
    ∀ b, (∀ a, borelPoincarePairing m hY a b = 0) → b = 0 := by
  subst m
  let H := BorelCohomologyRing (ComplexPoint Y.over) ℂ
  let : Module (Polynomial ℂ) H := Module.compHom H (Polynomial.aeval (R := ℂ)
    (borelLambda (ComplexPoint Y.over) ℂ)).toRingHom
  obtain ⟨N, basis, -, ⟨j, hj⟩, -⟩ := (geometricBorelFundamentalSolutionRealization Y action).1
  have hinj := lambdaInjective (ComplexPoint Y.over) ⟨N, basis, j, hj⟩
  obtain ⟨B, hB⟩ : ∃ B : H ≃ₗ[Polynomial ℂ] Module.Dual (Polynomial ℂ) H,
      ∀ a b, Polynomial.aeval (borelLambda PUnit.{1} ℂ) (B a b) =
        equivariantTargetPoincarePairing Y action a b :=
    ⟨_, equivariantTargetPoincarePairing_eq Y action⟩
  intro b hb
  apply basis.repr.injective
  rw [map_zero]
  refine Finsupp.ext fun i => ?_
  rw [Finsupp.zero_apply, ← Module.Basis.coord_apply]
  obtain ⟨a, ha⟩ := B.surjective (basis.coord i)
  rw [← ha]
  apply hinj
  rw [map_zero, hB, equivariantTargetPoincarePairing_eq_borel]
  exact hb a

variable (X : SmoothProjectiveComplexVariety) (I : X.scheme.IdealSheafData)
  [IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)]
  (r : ℕ) (hr : 2 ≤ r)
  (hcodim : ∀ z : I.subscheme, ∃ m : ℕ,
    (m : ℕ∞) = Order.coheight z ∧
    ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
  (gKir : degenerationGeometry X.over I
    ⟨Ttor, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩)
  (ω : AmpleRealDivisorClass (DeformationCenter[X.over,I]).blowUp)
  (d : {a : ℕ // 0 < a} → ℕ)

/-- Constant Borel classes detect the bulk-completed Poincaré pairing in both variables. -/
@[blueprint "master_bulk_pairing_constant_detection"]
theorem masterBulkPairing_constant_detection :
    letI := masterTorusAction X I gKir
    letI := masterTorusAction_continuousSMul X I gKir
    letI : IsIntegral (masterTarget X I).left := (masterBlowupStableMapTarget X I).1
    letI : Smooth (masterTarget X I).hom := (masterBlowupStableMapTarget X I).2.1
    letI : SmoothOfRelativeDimension (masterTargetDimension X I) (masterTarget X I).hom :=
      masterTarget_smooth_dimension X I
    let hStage : BorelStageComplexManifolds (ComplexPoint (masterTarget X I))
      (masterTargetDimension X I) := masterTarget_borelStage_dimension X I r hr hcodim gKir
    ∀ c : borelBulkCompletion (ComplexPoint (masterTarget X I)) d,
      ((∀ α : MasterCohomology X I gKir,
        completedBorelPoincarePairing (masterTargetDimension X I) hStage d c
          (borelBulkConstant (ComplexPoint (masterTarget X I)) d α) = 0) → c = 0) ∧
      ((∀ α : MasterCohomology X I gKir,
        completedBorelPoincarePairing (masterTargetDimension X I) hStage d
          (borelBulkConstant (ComplexPoint (masterTarget X I)) d α) c = 0) → c = 0) := by
  let := masterTorusAction X I gKir
  let := masterTorusAction_continuousSMul X I gKir
  let : IsIntegral (masterTarget X I).left := (masterBlowupStableMapTarget X I).1
  let : Smooth (masterTarget X I).hom := (masterBlowupStableMapTarget X I).2.1
  let : SmoothOfRelativeDimension (masterTargetDimension X I) (masterTarget X I).hom :=
    masterTarget_smooth_dimension X I
  intro hStage c
  have hh := @targetTests_detect (masterEquivariantTarget X I) (masterTargetModObj gKir)
    (masterTargetMulAction gKir) (masterTorusAction_continuousSMul X I gKir)
    (masterTarget_action_coordinates gKir) (masterTargetDimension X I)
    (masterTarget_smooth_dimension X I) (masterTargetDimension_eq X I) hStage
  exact ⟨fun h => bulkTests_detect (masterTargetDimension X I) hStage d hh c fun a => Or.inl (h a),
    fun h => bulkTests_detect (masterTargetDimension X I) hStage d hh c fun a => Or.inr (h a)⟩

end HodgeAtoms
