module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.Topology.VectorBundle.EulerClass
public import TauCeti.Topology.VectorBundle.Orientation.EulerClass
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_tilde.kunneth_map_bijective.finite_projective_cohomology_kunneth.topological_power_gysin_euler_transport

open CategoryTheory

public section

noncomputable section

namespace HodgeAtoms

/-- The Euler class in target coefficients of the coefficient-changed Thom class of an
oriented real bundle, transported back to the orientation degree `r + 1`, is the direct
coefficient change of the integral Euler value of the Thom class (formed in the
`ModuleCat.instLinear` linear structure, as in `eulerClass_hom_singularRelativeCoefficientChange_apply`),
read through the ULift comparison. The whole composition is done at the abstract bundle:
a local cast lemma moves the degree cast past relative coefficient change followed by
Euler evaluation, then `eulerClass_hom_singularRelativeCoefficientChange_apply` is applied
at degree `r + 1`. -/
@[blueprint "topological_power_gysin_euler_thom"]
theorem eulerClass_hom_singularRelativeCoefficientChange_thomClass
    {B F : Type} [TopologicalSpace B]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {E : B → Type} [TopologicalSpace (Bundle.TotalSpace F E)]
    [∀ b, AddCommMonoid (E b)] [∀ b, Module ℝ (E b)] [∀ b, TopologicalSpace (E b)]
    [FiberBundle F E] [VectorBundle ℝ F E]
    {r : ℕ} (o : TauCeti.VectorBundleOrientation F E (Fin (r + 1)))
    (hd : Module.finrank ℝ F = r + 1)
    {K : Type} [CommRing K] (φ : ℤ →+* K) :
    (hd ▸ (TauCeti.eulerClass (ModuleCat.of K K) K (ModuleCat.of K K) F E
        (Module.finrank ℝ F)).hom
        (((singularRelativeCoefficientChange φ (TauCeti.thomPair F E)).1.2
          (Module.finrank ℝ F)).hom (hd ▸ o.thomClass hd)) :
      (TopCat.of B).singularCohomology (ModuleCat.of K K) K (ModuleCat.of K K) (r + 1)) =
    (HomologicalComplex.homologyMapIso
        (singularCochainULiftIso K (TopCat.of B)).1 (r + 1)).hom
      (((singularCoefficientChange φ (TopCat.of B)).1.2 (r + 1)).hom
        ((@TauCeti.eulerClass (ModuleCat.{0} ℤ) _ _ _
            (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ Int.instCommRing.toRing ModuleCat.instLinear
            (ModuleCat.of ℤ (ULift.{0} ℤ)) B _ F _ _ E _ _ _ _ _ _ (r + 1)).hom
          (o.thomClass hd))) := by
  have cast_comp : ∀ {d : ℕ} (h : Module.finrank ℝ F = d)
      (α : (TauCeti.thomPair F E).singularCohomology
        (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ (ModuleCat.of ℤ (ULift.{0} ℤ)) d),
      (h ▸ (TauCeti.eulerClass (ModuleCat.of K K) K (ModuleCat.of K K) F E
          (Module.finrank ℝ F)).hom
          (((singularRelativeCoefficientChange φ (TauCeti.thomPair F E)).1.2
            (Module.finrank ℝ F)).hom (h ▸ α)) :
        (TopCat.of B).singularCohomology (ModuleCat.of K K) K (ModuleCat.of K K) d) =
      (TauCeti.eulerClass (ModuleCat.of K K) K (ModuleCat.of K K) F E d).hom
        (((singularRelativeCoefficientChange φ (TauCeti.thomPair F E)).1.2 d).hom α) := by
    intro d h α
    subst h
    rfl
  refine (cast_comp hd (o.thomClass hd)).trans ?_
  refine (eulerClass_hom_singularRelativeCoefficientChange_apply φ (r + 1)
    (o.thomClass hd)).trans ?_
  rfl

end HodgeAtoms
