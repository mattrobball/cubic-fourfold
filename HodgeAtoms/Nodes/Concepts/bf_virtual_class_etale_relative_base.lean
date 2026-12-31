module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.relative_obstruction_base_change_compatibility
public import HodgeAtoms.Nodes.Concepts.behrend_fantechi_virtual_class
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_etale_relative_base.relative_dm_cotangent_etale_base
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.class_of_matching
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.compatible_theory_termwise
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.fibre_product_lift_etale
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.matching_witnesses
import HodgeAtoms.Nodes.«def».chow.refined_gysin_segre.degree_transport

@[expose] public section

set_option autoImplicit false

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

attribute [local instance] smallEtaleHasDerivedCategory

/-- The relative class is unchanged by compatible étale composition of the relative base. -/
@[blueprint "bf_virtual_class_etale_relative_base"]
theorem behrendFantechiVirtualClass_etaleRelativeBase
    {K : Type} [Field K]
    {X B B' : StackOver (Spec (CommRingCat.of K))} {b : ℤ} {r₁ r₀ : ℕ}
    (hX : IsSeparatedDMFiniteType X)
    (hB : SmoothAlgebraicStackOfDimension B b) (hB' : SmoothAlgebraicStackOfDimension B' b)
    (p : StackOver.Hom X B) (p' : StackOver.Hom X B') (i : StackOver.Hom B' B)
    (e : ((𝟙 X.X : StackInGroupoids.Hom X.X X.X) ≫ p.left :
      X.X.toSchPseudofunctor ⟶ B.X.toSchPseudofunctor) ≅ p'.left ≫ i.left)
    (etale : IsRepresentableWith (HoldsViaSome @Etale) i.left)
    (E : RelativePerfectObstructionTheory p.left hX.1 hB.1)
    (E' : RelativePerfectObstructionTheory p'.left hX.1 hB'.1)
    (compatible : E.IsBaseChangeCompatible E' (𝟙 X.X) i.left e)
    (hE : BehrendFantechiConeWitness (E := E) hX hB p r₁ r₀) (hE' : BehrendFantechiConeWitness (E := E') hX hB' p' r₁ r₀) :
    behrendFantechiVirtualClass hX hB p E hE =
      behrendFantechiVirtualClass hX hB' p' E' hE' := by
  have hκ := relativeDmCotangent_etaleBase_isIso hX.1 hB.1 hB'.1 p.left p'.left i.left e etale
    E.presentation E'.presentation
  obtain ⟨F, -, compatibleF, ranks, termwise⟩ :=
    RelativePerfectObstructionTheory.exists_compatibleBaseChange_termwise_of_comparison
      (hX' := hX.1) (hB' := hB'.1) E (𝟙 X.X) i.left e E'.presentation
      ((DerivedCategory.homologyFunctor _ 0).mapIso (@asIso _ _ _ _ _ hκ)).isIso_hom
      (@IsIso.epi_of_iso _ _ _ _ _
        ((DerivedCategory.homologyFunctor _ (-1)).mapIso (@asIso _ _ _ _ _ hκ)).isIso_hom)
  obtain ⟨hE₀, hF, k, cartesian, coneEq⟩ := bfConeWitnesses_matching hX hX hB hB' p p'
    (𝟙 (StackOver.toOver X)) i e
    (isRepresentableEtale_lift_of_etale p.left i.left (𝟙 X.X) p'.left e
      (isRepresentableEtale_of_isFiberwiseEquiv _ (StackInGroupoids.Hom.isFiberwiseEquiv_id X.X))
      etale) (isRepresentableFlat_of_isRepresentableEtale etale) E hE.geometry F compatibleF
    (ranks r₁ r₀ hE.geometry.ranks) termwise
  obtain ⟨flat, pure, hid⟩ := rationalChowFlatPullback_id X hX
  have h := behrendFantechiVirtualClass_pullback_of_matching (s := 0) hX hX hB hB' p p'
    (𝟙 (StackOver.toOver X)) i e flat pure (by omega) E E' compatible hE hE' hE₀ F compatibleF hF k
    cartesian coneEq
  exact (hid _ _).symm.trans h

end HodgeAtoms.Stack
