module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.Topology.VectorBundle.EulerClass
public import TauCeti.Topology.VectorBundle.Orientation.EulerClass
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_tilde.weight_one_chern_class.complex_integral_class
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_classes.singular_cohomology_ulift_equiv
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_tilde.kunneth_map_bijective.finite_projective_cohomology_kunneth.topological_power_gysin_euler_transport
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_tilde.kunneth_map_bijective.finite_projective_cohomology_kunneth.topological_power_gysin_euler_thom
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_tilde.kunneth_map_bijective.finite_projective_cohomology_kunneth.topological_power_gysin_thom_transfer
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_tilde.kunneth_map_bijective.finite_projective_cohomology_kunneth.complex_integral_class_ulift_coeff_change

open CategoryTheory

public section

noncomputable section

namespace HodgeAtoms

/-- The integral Euler value of the Thom class of an oriented bundle, formed in the
`ModuleCat.instLinear` structure, is the oriented Euler class `o.eulerClass hd`; hence
both sides have the same image under absolute change of coefficients along any
`φ : ℤ →+* K`, read through the ULift comparison in degree `r + 1`. -/
theorem eulerClass_hom_singularCoefficientChange_instLinear_eq_eulerClass
    {B F : Type} [TopologicalSpace B]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {E : B → Type} [TopologicalSpace (Bundle.TotalSpace F E)]
    [∀ b, AddCommMonoid (E b)] [∀ b, Module ℝ (E b)] [∀ b, TopologicalSpace (E b)]
    [FiberBundle F E] [VectorBundle ℝ F E]
    {r : ℕ} (o : TauCeti.VectorBundleOrientation F E (Fin (r + 1)))
    (hd : Module.finrank ℝ F = r + 1)
    {K : Type} [CommRing K] (φ : ℤ →+* K) :
    (HomologicalComplex.homologyMapIso
        (singularCochainULiftIso K (TopCat.of B)).1 (r + 1)).hom
      (((singularCoefficientChange φ (TopCat.of B)).1.2 (r + 1)).hom
        ((@TauCeti.eulerClass (ModuleCat.{0} ℤ) _ _ _
            (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ Int.instCommRing.toRing ModuleCat.instLinear
            (ModuleCat.of ℤ (ULift.{0} ℤ)) B _ F _ _ E _ _ _ _ _ _ (r + 1)).hom
          (o.thomClass hd))) =
    (HomologicalComplex.homologyMapIso
        (singularCochainULiftIso K (TopCat.of B)).1 (r + 1)).hom
      (((singularCoefficientChange φ (TopCat.of B)).1.2 (r + 1)).hom (o.eulerClass hd)) := by
  have e2 := eulerClass_hom_preadditiveIntLinear_eq_instLinear (r + 1) (o.thomClass hd)
  have hident : ((@TauCeti.eulerClass (ModuleCat.{0} ℤ) _ _ _
        (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ Int.instCommRing.toRing ModuleCat.instLinear
        (ModuleCat.of ℤ (ULift.{0} ℤ)) B _ F _ _ E _ _ _ _ _ _ (r + 1)).hom
      (o.thomClass hd)) = o.eulerClass hd :=
    e2.symm.trans (TauCeti.VectorBundleOrientation.eulerClass_def o hd).symm
  have hcong : ∀ {α β : Type} (f : α → β) {x y : α}, x = y → f x = f y :=
    fun {α β} (f : α → β) {x y : α} (h : x = y) => congrArg f h
  exact hcong (fun w => (HomologicalComplex.homologyMapIso
      (singularCochainULiftIso K (TopCat.of B)).1 (r + 1)).hom
    (((singularCoefficientChange φ (TopCat.of B)).1.2 (r + 1)).hom w)) hident

/-- There is a complex Thom class of an oriented real bundle whose Euler value,
transported to the orientation degree `r + 1`, is the complex integral class of the
oriented Euler class `o.eulerClass hd`. -/
theorem exists_isThomClass_euler_eq_complexIntegralClass
    {B F : Type} [TopologicalSpace B]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {E : B → Type} [TopologicalSpace (Bundle.TotalSpace F E)]
    [∀ b, AddCommMonoid (E b)] [∀ b, Module ℝ (E b)] [∀ b, TopologicalSpace (E b)]
    [FiberBundle F E] [VectorBundle ℝ F E]
    {r : ℕ} (o : TauCeti.VectorBundleOrientation F E (Fin (r + 1)))
    (hd : Module.finrank ℝ F = r + 1) :
    ∃ u : (TauCeti.thomPair F E).singularCohomology
        (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) (Module.finrank ℝ F),
      TauCeti.IsThomClass F E u ∧
      (hd ▸ (TauCeti.eulerClass (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) F E
          (Module.finrank ℝ F)).hom u :
        (TopCat.of B).singularCohomology (ModuleCat.of ℂ ℂ) ℂ
          (ModuleCat.of ℂ ℂ) (r + 1)) =
        complexIntegralClass (TopCat.of B) (r + 1)
          (((cochainModelComparison ℤ (TopCat.of B) (r + 1)).inv).hom
            (singularCohomologyULiftEquiv ℤ (TopCat.of B) (r + 1) (o.eulerClass hd))) := by
  refine ⟨_, isThomClass_singularRelativeCoefficientChange_thomClass o hd
    (Int.castRingHom ℂ), ?_⟩
  exact (eulerClass_hom_singularRelativeCoefficientChange_thomClass o hd
      (Int.castRingHom ℂ)).trans
    ((eulerClass_hom_singularCoefficientChange_instLinear_eq_eulerClass o hd
      (Int.castRingHom ℂ)).trans
      (complexIntegralClass_inv_cochainModelComparison_uliftEquiv (TopCat.of B) (r + 1)
        (o.eulerClass hd)).symm)

end HodgeAtoms
