module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.Topology.VectorBundle.EulerClass
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_tilde.kunneth_map_bijective.finite_projective_cohomology_kunneth.topological_power_gysin_euler_coeff

open CategoryTheory

@[expose] public section

noncomputable section

namespace HodgeAtoms

/-- Change of coefficients commutes with the Euler class, applied to a class: the Euler class
in the target coefficients of the coefficient-changed relative class is, through the ULift
comparison, the absolute coefficient change of the Euler class in ULift source coefficients.
Both Euler classes use the `ModuleCat` linear instances chosen in `TauCeti.eulerClass_def`. -/
@[blueprint "topological_power_gysin_euler_apply"]
theorem eulerClass_hom_singularRelativeCoefficientChange_apply
    {B F : Type} [TopologicalSpace B]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {E : B → Type} [TopologicalSpace (Bundle.TotalSpace F E)]
    [∀ b, AddCommMonoid (E b)] [∀ b, Module ℝ (E b)] [∀ b, TopologicalSpace (E b)]
    [FiberBundle F E] [VectorBundle ℝ F E]
    {k K : Type} [CommRing k] [CommRing K] (φ : k →+* K) (d : ℕ)
    (β : (TauCeti.thomPair F E).singularCohomology
      (ModuleCat.of k (ULift.{0} k)) k (ModuleCat.of k (ULift.{0} k)) d) :
    (TauCeti.eulerClass (ModuleCat.of K K) K (ModuleCat.of K K) F E d).hom
        (((singularRelativeCoefficientChange φ (TauCeti.thomPair F E)).1.2 d).hom β) =
      (HomologicalComplex.homologyMapIso
          (singularCochainULiftIso K (TopCat.of B)).1 d).hom
        (((singularCoefficientChange φ (TopCat.of B)).1.2 d).hom
          ((TauCeti.eulerClass (ModuleCat.of k (ULift.{0} k)) k
            (ModuleCat.of k (ULift.{0} k)) F E d).hom β)) := by
  have hL : (TauCeti.eulerClass (ModuleCat.of K K) K (ModuleCat.of K K) F E d).hom
        (((singularRelativeCoefficientChange φ (TauCeti.thomPair F E)).1.2 d).hom β) =
      TopCat.singularCohomologyMap (TauCeti.zeroSectionHom F E) d
        ((TauCeti.thomPair F E).singularCohomologyπ
          (ModuleCat.of K K) K (ModuleCat.of K K) d
          (((singularRelativeCoefficientChange φ (TauCeti.thomPair F E)).1.2 d).hom β)) := by
    have h := ConcreteCategory.congr_hom
      (TauCeti.eulerClass_def (R := ModuleCat.of K K) (k := K)
        (M := ModuleCat.of K K) F E d)
      (((singularRelativeCoefficientChange φ (TauCeti.thomPair F E)).1.2 d).hom β)
    exact h
  have hR : (TauCeti.eulerClass (ModuleCat.of k (ULift.{0} k)) k
        (ModuleCat.of k (ULift.{0} k)) F E d).hom β =
      TopCat.singularCohomologyMap (TauCeti.zeroSectionHom F E) d
        ((TauCeti.thomPair F E).singularCohomologyπ
          (ModuleCat.of k (ULift.{0} k)) k (ModuleCat.of k (ULift.{0} k)) d β) := by
    have h := ConcreteCategory.congr_hom (TauCeti.eulerClass_def F E d) β
    simp only [ModuleCat.comp_apply] at h
    exact h
  refine hL.trans ?_
  refine (singularCohomologyMap_singularCohomologyπ_singularRelativeCoefficientChange φ
    (TauCeti.zeroSectionHom F E) d β).trans ?_
  exact congrArg _ (congrArg _ hR.symm)

end HodgeAtoms
