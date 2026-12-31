module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.stable_family
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.slice_extension_total_comparison_is_equivalence

public section
open CategoryTheory Opposite AlgebraicGeometry
namespace HodgeAtoms
open Stack
set_option backward.isDefEq.respectTransparency false

set_option quotPrecheck false in
local notation "H₂(" Y ")" =>
  AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint (SmoothProjectiveComplexVariety.over Y))

/-- The family functor for genus-zero n-marked stable maps of class `β` is full and faithful. -/
theorem qrrStableMapFamilyFullyFaithful (Y : SmoothProjectiveComplexVariety) (n : ℕ) (β : H₂(Y)) :
    (stableMapFamily Y n β).Full ∧ (stableMapFamily Y n β).Faithful := by
  haveI := degreeStableMapProperty_isClosed Y n β
  haveI : (sliceExtensionTotalComparison (degreeStableMapProperty Y n β).fullsubcategory).IsEquivalence :=
    sliceExtensionTotalComparison_isEquivalence (degreeStableMapProperty Y n β).fullsubcategory
  haveI : (Pseudofunctor.CoGrothendieck.map (degreeStableMapProperty Y n β).ι).Faithful := ⟨by
    rintro A B ⟨b, f⟩ ⟨b', f'⟩ h
    have hb : b = b' := congrArg Pseudofunctor.CoGrothendieck.Hom.base h
    subst hb
    have hfib := (Pseudofunctor.CoGrothendieck.Hom.congr h).trans (Category.comp_id _)
    have k : f.hom = f'.hom :=
      (Category.comp_id f.hom).symm.trans (hfib.trans (Category.comp_id f'.hom))
    exact congrArg _ (ObjectProperty.hom_ext _ k)⟩
  haveI : (Pseudofunctor.CoGrothendieck.map (degreeStableMapProperty Y n β).ι).Full := ⟨by
    intro A B φ
    refine ⟨⟨φ.base, ObjectProperty.homMk φ.fiber⟩, ?_⟩
    refine Pseudofunctor.CoGrothendieck.Hom.ext _ _ rfl ?_
    exact (Category.comp_id φ.fiber).symm⟩
  have hF : (sliceExtensionTotalComparison (degreeStableMapProperty Y n β).fullsubcategory ⋙
      Pseudofunctor.CoGrothendieck.map (degreeStableMapProperty Y n β).ι).Full :=
    Functor.Full.comp (sliceExtensionTotalComparison (degreeStableMapProperty Y n β).fullsubcategory)
      (Pseudofunctor.CoGrothendieck.map (degreeStableMapProperty Y n β).ι)
  have hFa : (sliceExtensionTotalComparison (degreeStableMapProperty Y n β).fullsubcategory ⋙
      Pseudofunctor.CoGrothendieck.map (degreeStableMapProperty Y n β).ι).Faithful :=
    Functor.Faithful.comp (sliceExtensionTotalComparison (degreeStableMapProperty Y n β).fullsubcategory)
      (Pseudofunctor.CoGrothendieck.map (degreeStableMapProperty Y n β).ι)
  exact ⟨hF, hFa⟩

end HodgeAtoms
