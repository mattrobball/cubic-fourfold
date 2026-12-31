module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_split_pullback_sections.relative_cech_identity_chart_comparison.chart_function_linear
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_descent_module_counit_affine_levelwise.relative_cech_counit_section_bijective_of_split_chart.relative_cech_counit_reflect_bijective_of_split.etale_chart_sections.api
import HodgeAtoms.Nodes.«def».stack_layer.discrete_hom_composition.homOfStrongTrans_app
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.homOfEq
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.hom_eq
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.pt
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.instSubsingletonHom_CategoryObjLocallyDiscreteOppositeCatPre

/-!
# The identity chart of an algebraic space

The identity chart is the terminal object of the small étale site of an algebraic space, and the
section pair of a morphism between identity charts is cartesian.
-/

public section

open CategoryTheory CategoryTheory.Limits Opposite TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces

namespace HodgeAtoms.Stack

universe u

set_option backward.isDefEq.respectTransparency false in
private theorem isTerminal_of_eq_identity (A : AlgSpace.{u})
    (c : AlgebraicSpaceEtaleObject (ofAlgSpace A).toSchPseudofunctor)
    (hc : c = ⟨A, Pseudofunctor.ofPresheafMap (𝟙 A : A ⟶ A).hom,
      (isEtaleSpaceHom_iff (𝟙 A)).mp (iso_isEtaleSpaceHom (Iso.refl A))⟩) :
    Nonempty (IsTerminal c) := by
  subst hc
  have hsub : ∀ (C : AlgebraicGeometry.Scheme.{u}ᵒᵖ)
      (M N : (ofAlgSpace A).toSchPseudofunctor.obj ⟨C⟩),
      Subsingleton (M ⟶ N) := fun C M N => inferInstanceAs
    (Subsingleton ((show ULift (Discrete _) from M).down ⟶ (show ULift (Discrete _) from N).down))
  have isoOf : ∀ {C : AlgebraicGeometry.Scheme.{u}ᵒᵖ}
      {M N : (ofAlgSpace A).toSchPseudofunctor.obj ⟨C⟩},
      pt A.obj (T := C.unop) M = pt A.obj (T := C.unop) N → (M ≅ N) :=
    fun h => ⟨homOfEq _ h, homOfEq _ h.symm, (hsub _ _ _).elim _ _, (hsub _ _ _).elim _ _⟩
  refine ⟨IsTerminal.ofUniqueHom (fun W => EtaleSiteHom.ofComponents (U := W)
    (V := ⟨A, Pseudofunctor.ofPresheafMap (𝟙 A : A ⟶ A).hom,
      (isEtaleSpaceHom_iff (𝟙 A)).mp (iso_isEtaleSpaceHom (Iso.refl A))⟩)
    (sliceMap W) (fun C x => isoOf rfl)
    (fun _ _ => (hsub _ _ _).elim _ _)) fun W f => ?_⟩
  have hφ : EtaleSiteHom.φ f = sliceMap W := by
    apply ObjectProperty.hom_ext
    ext C x
    exact (hom_eq A.obj (T := C.unop) (EtaleSiteHom.α f C x).hom).symm
  exact EtaleSiteHom.ext_α hφ (fun C x => by
    rcases f with ⟨φ, iso⟩
    dsimp at hφ
    subst hφ
    exact heq_of_eq ((hsub _ _ _).elim _ _))

/-- The identity chart of an algebraic space is terminal in its small étale site. -/
@[blueprint "identity_chart_terminal"]
theorem identityChart_isTerminal (A : AlgSpace.{u}) :
    Nonempty (IsTerminal (identityChart A)) :=
  isTerminal_of_eq_identity A _ (identityChart_eq A)

set_option backward.isDefEq.respectTransparency false in
/-- The slice map of the identity chart is an isomorphism. -/
private theorem isIso_sliceMap_of_eq_identity (A : AlgSpace.{u})
    (c : AlgebraicSpaceEtaleObject (ofAlgSpace A).toSchPseudofunctor)
    (hc : c = ⟨A, Pseudofunctor.ofPresheafMap (𝟙 A : A ⟶ A).hom,
      (isEtaleSpaceHom_iff (𝟙 A)).mp (iso_isEtaleSpaceHom (Iso.refl A))⟩) :
    IsIso (sliceMap c) := by
  subst hc
  exact inferInstanceAs (IsIso (𝟙 A))

/-- The section pair of a morphism of algebraic spaces between the identity charts is
cartesian. -/
@[blueprint "identity_section_pair_cartesian"]
theorem spSectionPair_cartesian {A B : AlgSpace.{u}} (q : A ⟶ B)
    (W : AlgebraicSpaceEtaleObject (ofAlgSpace A).toSchPseudofunctor) :
    Function.Bijective (fun a : W ⟶ identityChart A =>
      (sectionPairPresheaf (X := ofAlgSpace B) (X' := ofAlgSpace A)
        (Pseudofunctor.ofPresheafMap q.hom) (identityChart B)
        (algebraicSpace_isDeligneMumford B) (algebraicSpace_isDeligneMumford A)).map a.op
          (spSectionPair q)) := by
  obtain ⟨hA⟩ := identityChart_isTerminal A
  refine ⟨fun a b _ => hA.hom_ext a b, fun t => ⟨hA.from W, ?_⟩⟩
  refine spSectionPair_ext _ _ _ ?_
  have := isIso_sliceMap_of_eq_identity B _ (identityChart_eq B)
  refine (cancel_mono (sliceMap (identityChart B))).mp ?_
  exact (slicePair_square q (identityChart B) W _).trans
    (slicePair_square q (identityChart B) W t).symm

end HodgeAtoms.Stack
