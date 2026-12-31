module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.euler_restrictions.coefficient_equivariance.betti_comparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.euler_operator.restricted_product.complex_betti_transport_public.complexBettiToTauCeti
public import HodgeAtoms.Nodes.«def».iritani.master_equivariant_frame
public import HodgeAtoms.Nodes.«def».iritani.geometric_fourier_unit_factorization
public import HodgeAtoms.Nodes.«def».iritani.iritani_base_euler_series
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.grading_and_scalar_roots
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.initial_hodge_invariance.mirror_maps_fixed.base_mirror_origin_fixed.origin_support
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.initial_hodge_invariance.mirror_maps_fixed.base_mirror_origin_fixed.origin_columns
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.initial_hodge_invariance.mirror_maps_fixed.base_mirror_origin_fixed.origin_reindex
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.initial_hodge_invariance.mirror_maps_fixed.base_mirror_origin_fixed.origin_linear
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.initial_hodge_invariance.mirror_maps_fixed.base_mirror_origin_fixed.origin_residue
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.initial_hodge_invariance.mirror_maps_fixed.base_mirror_origin_fixed.raw_euler_origin
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.initial_hodge_invariance.mirror_maps_fixed.base_mirror_origin_fixed.origin_linear_ne_zero
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.initial_hodge_invariance.mirror_maps_fixed.base_mirror_origin_fixed.origin_hodge_action
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.initial_hodge_invariance.mirror_maps_fixed.base_mirror_origin_fixed.origin_euler_fixed
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.initial_hodge_invariance.mirror_maps_fixed.base_mirror_origin_fixed.origin_log_fixed
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.rational_hodge_classes_fixed.fixed_subspace.abstract_complex_fixed_subspace.api

public noncomputable section

open AlgebraicGeometry CategoryTheory AlgebraicTopology.Singular
open HodgeAtoms.TwistInvariance
open MonoidalCategory CartesianMonoidalCategory TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open scoped MonObj DirectSum TensorProduct
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.grading_and_scalar_roots

namespace HodgeAtoms

set_option cleanup.letToHave false

local notation "Torus" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)

open scoped Classical in
/-- At zero master degree and bulk, the dressed unit has raw image E_X.
Its positive column is exp(−τ°/z) E_X and the logarithmic residue is τ°.
The fixed-subspace tests apply to all coefficients in the actual X summand
of the complexified blowup decomposition. -/
@[blueprint "ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.initial_hodge_invariance.mirror_maps_fixed.base_mirror_origin_fixed"]
theorem baseMirrorOriginFixed
    (X : SmoothProjectiveComplexVariety) (I : X.scheme.IdealSheafData)
    [AlgebraicGeometry.IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)]
    (n r : ℕ) [SmoothOfRelativeDimension n X.over.hom]
    [SmoothOfRelativeDimension (n - r) (I.subschemeι ≫ X.over.hom)]
    (hr : 2 ≤ r) (hrn : r ≤ n)
    (codimension : ∀ z : I.subscheme, ∃ m : ℕ, (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
    (g : degenerationGeometry X.over I
      ⟨Torus, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩)
    {N : ℕ} (frame : MasterEquivariantFrame X I g N)
    (one : Fin N) (hOne : frame.basis one = 1)
    (P : MasterFourierParameterSpace X I r hr codimension g
      (fun (a : Fin N ×ₗ ℕ) => 2 - (frame.degree a.1 : ℤ) - 2 * (a.2 : ℤ)))
    (hP : GeometricFourierUnitFactorization X I r hr codimension g N
      frame.basis one frame.degree P) :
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
    let τ (k : ℤ) := P.source.primary ((-k) • qExponent _) 0
    let E := iritaniBaseEulerSeries X I n r hr hrn codimension
    let V : PowerSeries (LaurentPolynomial HX) := PowerSeries.mk fun k : ℕ =>
      Polynomial.toLaurent (P.source.regular ((-(k : ℤ)) • qExponent _) 0)
    let U : PowerSeries (LaurentPolynomial HX) := PowerSeries.mk fun k : ℕ =>
      LaurentPolynomial.C (τ k) * LaurentPolynomial.T (-1)
    let expQ (u : PowerSeries (LaurentPolynomial HX)) : PowerSeries (LaurentPolynomial HX) :=
      PowerSeries.mk fun k : ℕ => ∑ i ∈ Finset.range (k + 1),
        (i.factorial : ℂ)⁻¹ • PowerSeries.coeff k (u ^ i)
    let logE : PowerSeries (LaurentPolynomial HX) := PowerSeries.mk fun k : ℕ =>
      ∑ i ∈ Finset.range k, ((-1 : ℂ) ^ i / ((i : ℂ) + 1)) •
        PowerSeries.coeff k ((E - 1) ^ (i + 1))
    let J := Fin N ×ₗ ℕ
    let weight (a : J) := 2 - (frame.degree a.1 : ℤ) - 2 * (a.2 : ℤ)
    let ex := masterFourierNovikovExponents X I r hr codimension g
    (∀ k : ℤ, embedX (τ k) ∈ fixed) ∧
      (∀ k : ℤ, k < 0 → τ k = 0 ∧ P.source.regular ((-k) • qExponent _) 0 = 0) ∧
      τ 0 = 0 ∧ PowerSeries.coeff 0 E = 1 ∧
      PowerSeries.coeff 1 E = LaurentPolynomial.C (τ 1) * LaurentPolynomial.T (-1) ∧
      (PowerSeries.coeff 1 E).coeff (-1) ≠ 0 ∧
      (∀ k : ℕ, τ k = (PowerSeries.coeff k logE).coeff (-1)) ∧
      (∀ (k : ℕ) (z : ℤ), embedX ((PowerSeries.coeff k E).coeff z) ∈ fixed ∧
        embedX ((PowerSeries.coeff k logE).coeff z) ∈ fixed) ∧
      V = expQ (-U) * E ∧ E = expQ U * V ∧
      (∀ (k : ℕ) (z : ℤ), z < 0 → (PowerSeries.coeff k V).coeff z = 0) ∧
      (∀ a : HX, ∃ Ma, OrdinaryFourierSolutionValue X weight ex.1 (fun _ => 1)
          P.source.primary (fun d m => if d = 0 ∧ m = 0 then Polynomial.C a else 0) Ma ∧
        ∀ (k z : ℤ), Ma ((-k) • qExponent _) 0 z =
          if 0 ≤ k then ((PowerSeries.coeff k.toNat (expQ U)).coeff z) * a else 0) ∧
      ∃ f bx bt cz,
        MasterFourierDressedSeries X I g N frame.basis frame.degree
          (fun d m => if d = 0 ∧ m = 0 then Finsupp.single (one, 0) 1 else 0) f ∧
        MasterFourierImages X I r hr codimension g (J →₀ ℕ) f bx bt cz ∧
        OrdinaryFourierSolutionValue X weight ex.1 (fun _ => 1)
          P.source.primary P.source.regular bx ∧
        ∀ (k z : ℤ), bx ((-k) • qExponent _) 0 z =
          if 0 ≤ k then (PowerSeries.coeff k.toNat E).coeff z else 0 := by
  intro cn YB
  let : IsProjective X.over.hom := X.projective
  let : SmoothOfRelativeDimension n YB.hom :=
    smoothOfRelativeDimension_blowUpπ_comp X.over.hom n r I hrn
  let : Smooth YB.hom := SmoothOfRelativeDimension.smooth (n := n) (f := YB.hom)
  let : IsProjective YB.hom := cn.2.2.2.2.2.2.2.2.2.2.2.1
  intro HB VB
  let : FiniteDimensional ℚ VB := (componentwiseBettiHodgeFacts YB).1
  intro fixed dec HX decX embedX τ E V U expQ logE J weight ex
  obtain ⟨hneg, ⟨ht0, -⟩, hE0, hVneg⟩ :=
    baseMirrorOriginFixed_support X I n r hr hrn codimension g frame one P hP
  have hres := baseMirrorOriginFixed_residue X I n r hr hrn codimension g frame one hOne P hP
  have hfac := baseMirrorOriginFixed_factorization X I n r hr hrn codimension g frame one hOne P hP
  have h8 : ∀ (k : ℕ) (z : ℤ), embedX ((PowerSeries.coeff k E).coeff z) ∈ fixed ∧
      embedX ((PowerSeries.coeff k logE).coeff z) ∈ fixed := by
    intro k z
    constructor <;> rw [Offline.mem_hodgeGroupComplexFixedSubspace_iff] <;> intro pt <;>
      obtain ⟨σX, σZ, hX, hG, hC, -⟩ := baseHodgeActionAlgEquiv X I n r hr hrn codimension pt
    · exact (hX _).trans (congrArg embedX
        (baseEuler_coeff_fixed X I n r hr hrn codimension g σX σZ hG hC k z))
    · refine (hX _).trans (congrArg embedX ?_)
      have hE : ∀ (k : ℕ) (z : ℤ), (σX : HX →ₐ[ℂ] HX) ((PowerSeries.coeff k E).coeff z) =
          (PowerSeries.coeff k E).coeff z :=
        baseEuler_coeff_fixed X I n r hr hrn codimension g σX σZ hG hC
      have h := baseOrigin_log_coeff_fixed (R := HX) (σX : HX →ₐ[ℂ] HX) E hE k z
      simp only [logE, PowerSeries.coeff_mk]
      exact h
  have h1 : ∀ k : ℤ, embedX (τ k) ∈ fixed := by
    intro k
    rcases lt_or_ge k 0 with hk | hk
    · rw [show τ k = 0 from (hneg k hk).1]
      dsimp only [embedX]
      simp only [map_zero]
      exact fixed.zero_mem
    · obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le hk
      rw [show τ (m : ℤ) = _ from hres m]
      exact (h8 m (-1)).2
  exact ⟨h1, hneg, ht0, hE0,
    baseMirrorOriginFixed_linear X I n r hr hrn codimension g frame one hOne P hP,
    baseOrigin_linear_ne_zero X I n r hr hrn codimension g, hres, h8, hfac.1, hfac.2, hVneg,
    baseMirrorOriginFixed_constant X I n r hr hrn codimension g frame one P hP,
    baseMirrorOriginFixed_raw_euler X I n r hr hrn codimension g frame one hOne P hP⟩

end HodgeAtoms
