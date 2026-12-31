module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.euler_restrictions.coefficient_equivariance.betti_comparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.euler_operator.restricted_product.complex_betti_transport_public.complexBettiToTauCeti
public import HodgeAtoms.Nodes.«def».iritani.master_equivariant_frame
public import HodgeAtoms.Nodes.«def».iritani.geometric_fourier_unit_factorization
public import HodgeAtoms.Nodes.«def».iritani.master_center_branch_transform
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.fourier_initial_constants.lambda_phase
public import HodgeAtoms.Nodes.«def».iritani.master_normal_grothendieck_chern_public.ordinaryCohomologyPullback
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.grading_and_scalar_roots

public import HodgeAtoms.Nodes.«def».iritani.initial_slice_columns

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.normalized_fourier_columns
public import Mathlib.RingTheory.LaurentSeries
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.initial_hodge_invariance.mirror_maps_fixed
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.initial_hodge_invariance.initial_comparison_equivariant
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.initial_hodge_invariance.initial_comparison_equivariant.base_component_equivariant
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.initial_hodge_invariance.initial_comparison_equivariant.center_components_equivariant
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.initial_hodge_invariance.initial_psi_coeffs
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.initial_hodge_invariance.psi_is_unit
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.initial_hodge_invariance.psi_equivariance

public noncomputable section

open AlgebraicGeometry CategoryTheory AlgebraicTopology.Singular
open HodgeAtoms.TwistInvariance
open MonoidalCategory CartesianMonoidalCategory TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open scoped MonObj DirectSum TensorProduct
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.grading_and_scalar_roots
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.fourier_initial_constants

open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.blowup_forward.direct_sum_condition.common_ring_domain.energy_completion_ring.energy_series_comm_ring (AmpleRealDivisorClass)
open scoped Classical

namespace HodgeAtoms

set_option cleanup.letToHave false

local notation "Torus" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)

/-- The direct sum of the normalized Fourier columns on the lifted slice intertwines the blowup Hodge action coefficientwise. -/
@[blueprint "ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.initial_hodge_invariance"]
theorem initialHodgeInvariance
    (X : SmoothProjectiveComplexVariety) (I : X.scheme.IdealSheafData)
    [AlgebraicGeometry.IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)]
    (n r : ℕ) [SmoothOfRelativeDimension n X.over.hom]
    [SmoothOfRelativeDimension (n - r) (I.subschemeι ≫ X.over.hom)]
    (hr : 2 ≤ r) (hrn : r ≤ n)
    (codimension : ∀ z : I.subscheme, ∃ m : ℕ, (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
    (g : degenerationGeometry X.over I
      ⟨Torus, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩)
    (h : DegenerationHyperplaneClasses g)
    (ampleW : AmpleRealDivisorClass (masterBlowupCentre X.over I).blowUp)
    {ιX ιZ : ℕ → Type}
    (bX : ∀ d, Module.Basis (ιX d) ℂ ((TopCat.of (ComplexPoint X.over)).singularCohomology
      (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) d))
    (bZ : ∀ d, Module.Basis (ιZ d) ℂ ((TopCat.of (ComplexPoint
      (Over.mk (I.subschemeι ≫ X.over.hom)))).singularCohomology
      (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) d))
    (unitX : ∃ i, bX 0 i = (TopCat.of (ComplexPoint X.over)).singularCohomologyZeroOne (k := ℂ))
    (unitZ : ∃ i, bZ 0 i = (TopCat.of (ComplexPoint
      (Over.mk (I.subschemeι ≫ X.over.hom)))).singularCohomologyZeroOne (k := ℂ))
    [Fintype ((Σ q, ιX q) ⊕ (Σ q, Fin (r - 1) × ιZ q))]
    {N : ℕ} (frame : MasterEquivariantFrame X I g N)
    (one : Fin N) (hOne : frame.basis one = 1) :
    let cn := masterCenterNormalData X I r hr codimension
    let YB := Over.mk (I.blowUpπ ≫ X.over.hom)
    letI : IsProjective X.over.hom := X.projective
    letI : SmoothOfRelativeDimension n YB.hom :=
      smoothOfRelativeDimension_blowUpπ_comp X.over.hom n r I hrn
    letI : Smooth YB.hom := SmoothOfRelativeDimension.smooth (n := n) (f := YB.hom)
    letI : IsProjective YB.hom :=
      cn.2.2.2.2.2.2.2.2.2.2.2.1
    let HB := smoothProjectiveBettiHodgeStructure YB
    let VB := ⨁ d : ℕ, (Cohomology ℚ (TopCat.of (ComplexPoint YB)) d : Type)
    letI : FiniteDimensional ℚ VB := (componentwiseBettiHodgeFacts YB).1
    let fixed := Offline.hodgeGroupComplexFixedSubspace VB HB
    let dec := blowupDecompositionMap X.over.hom n r I hr hrn
    let HX := OrdinaryCohomologyRing (ComplexPoint X.over) ℂ
    let decX := dec ∘ₗ LinearMap.inl ℚ _ _
    let embedX (v : HX) :=
      decX.baseChange ℂ ((eulerBettiComparison X).symm
        ((complexBettiToTauCeti (TopCat.of (ComplexPoint X.over))).symm v))
    let YZ := Over.mk (I.subschemeι ≫ X.over.hom)
    let TC := TopCat.of (ComplexPoint cn.1.over)
    let TZ := TopCat.of (ComplexPoint YZ)
    let VC := ⨁ d : ℕ, (Cohomology ℚ TC d : Type)
    let VZ := ⨁ d : ℕ, (Cohomology ℚ TZ d : Type)
    let isoZ : TZ ⟶ TC := TopCat.ofHom (Point.continuousMap cn.2.1.inv)
    let pullZ : VC →ₗ[ℚ] VZ := DirectSum.lmap fun d => cohomologyMap ℚ d isoZ
    let decZ (l : Fin (r - 1)) :=
      dec ∘ₗ LinearMap.inr ℚ _ _ ∘ₗ LinearMap.single ℚ _ l ∘ₗ pullZ
    let HC := OrdinaryCohomologyRing (ComplexPoint cn.1.over) ℂ
    let embedZ (l : Fin (r - 1)) (v : HC) :=
      (decZ l).baseChange ℂ ((eulerBettiComparison cn.1).symm ((complexBettiToTauCeti TC).symm v))
    let hj (j : Fin (r - 1)) : HC :=
      ordinaryCohomologyPullback ℂ (Point.continuousMap cn.2.1.hom)
        (masterCenterBranchShift X I r hr codimension j)
    let unitShift (j : Fin (r - 1)) : HC := (((r : ℂ) - 1) * lambdaPhase r j.val) • (1 : HC)
    let factors := MasterFourierParameterSpace X I r hr codimension g
      (fun (a : Fin N ×ₗ ℕ) => 2 - (frame.degree a.1 : ℤ) - 2 * (a.2 : ℤ))
    let normalized (P : factors) :=
      GeometricFourierUnitFactorization X I r hr codimension g N frame.basis one frame.degree P
    let K := (Σ d, ιX d) ⊕ (Σ d, Fin (r - 1) × ιZ d)
    let basisClass : K → ℂ ⊗[ℚ] VB := Sum.elim
      (fun i => embedX (DirectSum.of _ i.1 (bX i.1 i.2)))
      (fun i => embedZ i.2.1 (ordinaryCohomologyPullback ℂ (Point.continuousMap cn.2.1.hom)
        (DirectSum.of _ i.1 (bZ i.1 i.2.2))))
    let decCoord (v : K →₀ ℂ) := v.sum fun i a => a • basisClass i
    let exactCols (P : factors) := IritaniInitialSliceColumns X I r hr codimension g ampleW h bX bZ
      (unitX.imp fun _ hi => hi.trans (TopCat.singularCohomologyZeroOne_def _))
      (unitZ.imp fun _ hi => hi.trans (TopCat.singularCohomologyZeroOne_def _)) frame P
    let action := hodgeGroupComplexPointActionHom VB HB
    ∀ (P : factors), normalized P →
      let τ (k : ℤ) := P.source.primary ((-k) • qExponent _) 0
      let eta (j : Fin (r - 1)) (k : ℤ) :=
        (if k = 0 then hj j else 0) + (P.center j).primary (0,k) 0 -
          (if k = -1 then unitShift j else 0)
      (∀ k, embedX (τ k) ∈ fixed) ∧ (∀ j k l, embedZ l (eta j k) ∈ fixed) ∧
      IritaniNormalizedFourierColumns X I r hr codimension g h bX bZ
        (unitX.imp fun _ hi => hi.trans (TopCat.singularCohomologyZeroOne_def _))
        (unitZ.imp fun _ hi => hi.trans (TopCat.singularCohomologyZeroOne_def _)) frame P ∧
      (∃ B C, exactCols P B C) ∧ ∀ B C, exactCols P B C →
      ∃ Ψ : Matrix K K (LaurentSeries (Polynomial ℂ)),
        (∀ i j k m, ((Ψ (.inl i) j).coeff k).coeff m =
          (bX i.1).repr (((B j k).coeff m) i.1) i.2) ∧
        (∀ (i : Σ d, ιZ d) l j k m, ((Ψ (.inr ⟨i.1,l,i.2⟩) j).coeff k).coeff m =
          (bZ i.1).repr ((ordinaryCohomologyPullback ℂ (Point.continuousMap cn.2.1.inv)
            ((C l j k).coeff m)) i.1) i.2) ∧
        IsUnit Ψ ∧
        ∀ pt, ∃ U : Matrix K K ℂ,
          (∀ i, action pt (basisClass i) = ∑ j : K, U j i • basisClass j) ∧
          let gMat := U.map (fun a => (HahnSeries.C (Polynomial.C a) : LaurentSeries (Polynomial ℂ)))
          gMat * Ψ = Ψ * gMat ∧ Ring.inverse Ψ * gMat = gMat * Ring.inverse Ψ := by
  refine fun P hP => ?_
  have hmir := mirrorMapsFixed X I n r hr hrn codimension g frame one hOne P hP
  have hcomp := initialComparisonEquivariant X I n r hr hrn codimension g h ampleW bX bZ
    unitX unitZ frame one hOne P hP
  refine ⟨hmir.1, hmir.2, hcomp.1, hcomp.2.1, ?_⟩
  refine fun B C hBC => ?_
  have hBform := ((initialBaseColumnEquivariant X I n r hr hrn codimension g h ampleW bX bZ
    unitX unitZ frame one hOne P hP).2 B C hBC).1
  have hCform := ((initialCenterColumnsEquivariant X I n r hr hrn codimension g h ampleW bX bZ
    unitX unitZ frame one hOne P hP).2 B C hBC).2.1
  have hBsupp : ∀ i k, B i k ≠ 0 →
      0 ≤ k ∧ (if Even r then (1 : ℤ) else 2) * ((r : ℤ) - 1) ∣ k := by
    intro i k hk
    by_contra hcond
    apply hk
    apply Polynomial.toLaurent_injective
    rw [hBform i k, if_neg hcond, map_zero]
  have hCsuppInl : ∀ (j : Fin (r - 1)) (i : Σ d, ιX d) (k : ℤ),
      C j (Sum.inl i) k ≠ 0 → centerAmplitudePower r hr ≤ k := by
    intro j i k hk
    by_contra hlt
    push_neg at hlt
    apply hk
    apply Polynomial.toLaurent_injective
    have hcontra : ¬ (0 ≤ k - centerAmplitudePower r hr +
        (if Even r then (1 : ℤ) else 2) *
          ↑(Sum.elim (fun _ : Σ d, ιX d => (0 : ℕ))
            (fun i : Σ d, Fin (r - 1) × ιZ d => (i.2.1.val + 1 : ℕ)) (Sum.inl i)) ∧
        (if Even r then (1 : ℤ) else 2) ∣ (k - centerAmplitudePower r hr +
        (if Even r then (1 : ℤ) else 2) *
          ↑(Sum.elim (fun _ : Σ d, ιX d => (0 : ℕ))
            (fun i : Σ d, Fin (r - 1) × ιZ d => (i.2.1.val + 1 : ℕ)) (Sum.inl i)))) := by
      rintro ⟨h1, -⟩
      change 0 ≤ k - centerAmplitudePower r hr +
        (if Even r then (1 : ℤ) else 2) * ((0 : ℕ) : ℤ) at h1
      simp only [Nat.cast_zero, mul_zero, add_zero] at h1
      omega
    rw [hCform j (Sum.inl i) k, map_zero]
    simp only [hcontra, if_false]
  have hCsuppInr : ∀ (j : Fin (r - 1)) (i : Σ d, Fin (r - 1) × ιZ d) (k : ℤ),
      C j (Sum.inr i) k ≠ 0 →
      centerAmplitudePower r hr -
        (if Even r then (1 : ℤ) else 2) * ((i.2.1.val + 1 : ℕ) : ℤ) ≤ k := by
    intro j i k hk
    by_contra hlt
    push_neg at hlt
    apply hk
    apply Polynomial.toLaurent_injective
    have hcontra : ¬ (0 ≤ k - centerAmplitudePower r hr +
        (if Even r then (1 : ℤ) else 2) *
          ↑(Sum.elim (fun _ : Σ d, ιX d => (0 : ℕ))
            (fun i : Σ d, Fin (r - 1) × ιZ d => (i.2.1.val + 1 : ℕ)) (Sum.inr i)) ∧
        (if Even r then (1 : ℤ) else 2) ∣ (k - centerAmplitudePower r hr +
        (if Even r then (1 : ℤ) else 2) *
          ↑(Sum.elim (fun _ : Σ d, ιX d => (0 : ℕ))
            (fun i : Σ d, Fin (r - 1) × ιZ d => (i.2.1.val + 1 : ℕ)) (Sum.inr i)))) := by
      rintro ⟨h1, -⟩
      change 0 ≤ k - centerAmplitudePower r hr +
        (if Even r then (1 : ℤ) else 2) * ((i.2.1.val + 1 : ℕ) : ℤ) at h1
      omega
    rw [hCform j (Sum.inr i) k, map_zero]
    simp only [hcontra, if_false]
  obtain ⟨Ψ, hΨinl, hΨinr⟩ := initialPsiCoeffs X I r hr codimension bX bZ B C
    hBsupp hCsuppInl hCsuppInr
  have hΨ_unit : IsUnit Ψ := initialPsiIsUnit X I n r hr hrn codimension g h ampleW bX bZ
    unitX unitZ frame one hOne P hP B C hBC Ψ hΨinl hΨinr
  refine ⟨Ψ, hΨinl, hΨinr, hΨ_unit, ?_⟩
  exact initialPsiEquivariance X I n r hr hrn codimension g h ampleW bX bZ
    unitX unitZ frame one hOne P hP B C hBC Ψ hΨinl hΨinr hΨ_unit

end HodgeAtoms
