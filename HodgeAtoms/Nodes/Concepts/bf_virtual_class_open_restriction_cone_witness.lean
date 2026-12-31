module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.relative_obstruction_base_change_compatibility
public import HodgeAtoms.Nodes.Concepts.relative_behrend_fantechi_cone_presentation_public.BehrendFantechiConeWitness
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_open_restriction_cone_witness.geometry
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_open_restriction_cone_witness.open_restriction_flat_inputs
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.matching_witnesses
import HodgeAtoms.Nodes.«def».chow.is_two_cartesian_swap
import HodgeAtoms.Nodes.«def».chow.refined_gysin_flat_helpers.base_change_transfer
import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.api

public section

set_option autoImplicit false

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

attribute [local instance] smallEtaleHasDerivedCategory

/-- Termwise-presented compatible obstruction theories over an open immersion admit cone
witnesses, one for each theory, whose presenting bundles and cone substacks restrict compatibly.
Both witnesses are chosen. Derived compatibility alone does not imply this. -/
@[blueprint "bf_virtual_class_open_restriction_cone_witness"]
theorem behrendFantechi_openRestrictionConeWitness
    {K : Type} [Field K]
    {X U B : StackOver (Spec (CommRingCat.of K))} {b : ℤ} {r₁ r₀ : ℕ}
    (hX : IsSeparatedDMFiniteType X) (hU : IsSeparatedDMFiniteType U)
    (hB : SmoothAlgebraicStackOfDimension B b) (j : StackOver.Hom U X)
    (openImmersion : representableOpenImmersion X.X.toSchPseudofunctor
      U.X.toSchPseudofunctor j.left)
    (flat : IsFlatMorphismDMStacks j.left) (pure : IsPureRelativeDimensionDMStacks j.left 0)
    (p : StackOver.Hom X B) (pU : StackOver.Hom U B)
    (e : (j.left ≫ p.left : U.X.toSchPseudofunctor ⟶ B.X.toSchPseudofunctor) ≅
      pU.left ≫ (𝟙 B.X : StackInGroupoids.Hom B.X B.X))
    (E : RelativePerfectObstructionTheory p.left hX.1 hB.1)
    (EU : RelativePerfectObstructionTheory pU.left hU.1 hB.1)
    (compatible : E.IsBaseChangeCompatible EU j.left (𝟙 B.X) e)
    (termwise : let F := Sheaf.modulePullback (structureSheafCommRing X.X.toSchPseudofunctor) (structureSheafCommRing U.X.toSchPseudofunctor) (inducedEtaleRingedToposMorphism j.left hX.1 hU.1); letI : F.Additive := (Sheaf.modulePullback_preserves_kflat_and_quasi_iso (structureSheafCommRing X.X.toSchPseudofunctor) (structureSheafCommRing U.X.toSchPseudofunctor) (inducedEtaleRingedToposMorphism j.left hX.1 hU.1)).choose; ∃ (eTerm : (F.mapHomologicalComplex (ComplexShape.up ℤ)).obj E.resolution ≅ EU.resolution), (Sheaf.ringedToposPullbackCochainComparison (structureSheafCommRing X.X.toSchPseudofunctor) (structureSheafCommRing U.X.toSchPseudofunctor) (inducedEtaleRingedToposMorphism j.left hX.1 hU.1)).app E.resolution ≫ DerivedCategory.Q.map eTerm.hom ≫ EU.morphism = (dmStackDerivedPullback j.left hX.1 hU.1).map E.morphism ≫ (RelativeDmCotangentDescent hX.1 hU.1 hB.1 hB.1 p.left pU.left j.left (𝟙 B.X) e E.presentation EU.presentation).val)
    (geometry : E.ConeHypotheses hX hB p r₁ r₀) :
    ∃ (hE : BehrendFantechiConeWitness (E := E) hX hB p r₁ r₀)
      (witnessU : BehrendFantechiConeWitness (E := EU) hU hB pU r₁ r₀)
      (q : StackOver.Hom witnessU.presentation.bundle hE.presentation.bundle),
        IsFlatMorphismDMStacks q.left ∧
        IsPureRelativeDimensionDMStacks q.left 0 ∧
        Nonempty ((q.left ≫ hE.presentation.projection.left :
          witnessU.presentation.bundle.X.toSchPseudofunctor ⟶ X.X.toSchPseudofunctor) ≅
          witnessU.presentation.projection.left ≫ j.left) ∧
        witnessU.presentation.cone.subcone.inverseImage witnessU.presentation.quotient.left =
          (hE.presentation.cone.subcone.inverseImage hE.presentation.quotient.left).inverseImage q.left := by
  have ranks : EU.HasRanks r₁ r₀ :=
    hasRanks_of_termwise hX hU hB j openImmersion p pU E EU termwise.choose geometry.ranks
  obtain ⟨hE, hF, k, hcart, hcone⟩ := bfConeWitnesses_matching hX hU hB hB p pU j
    (𝟙 (StackOver.toOver B)) e
    (openRestriction_twoFiberProduct_lift_isRepresentableWith_etale p pU j openImmersion e)
    identity_isRepresentableWith_flat E geometry EU compatible ranks
    (termwise.elim fun eTerm _ => ⟨eTerm⟩)
  obtain ⟨c⟩ := hcart.twoCell
  have hk := isFlat_and_pure_of_isTwoCartesian_left (isTwoCartesian_swap hcart) flat pure
  exact ⟨hE, hF, k, hk.1, hk.2, ⟨c⟩, hcone⟩

end HodgeAtoms.Stack
