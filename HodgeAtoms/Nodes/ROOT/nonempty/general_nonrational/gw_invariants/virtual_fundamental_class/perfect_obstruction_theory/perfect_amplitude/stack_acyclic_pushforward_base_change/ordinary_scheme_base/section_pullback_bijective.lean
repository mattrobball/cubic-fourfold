module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.smooth_virtual_class.behrend_fantechi_open_restriction_datum.etale_postcomp_pullback_iso
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_split_pullback_sections.chart_section_pullback.laws
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.etale_test_pullback_initial_sections_restrict
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.dm_stack_nowhere_vanishing_section.etale_chart_hom_underlying_iso

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms.Stack

universe u

set_option backward.isDefEq.respectTransparency false in
/-- Pullback of sections along a representable étale morphism is bijective at a section pair
whose map of algebraic spaces is an isomorphism. -/
theorem etaleSectionPullbackPub_bijective_of_isIso {X Y : StackInGroupoids.{u}}
    (hX : IsDeligneMumford X) (hY : IsDeligneMumford Y) (g : StackInGroupoids.Hom Y X)
    (hg : IsRepresentableWith (HoldsViaSome @Etale) g)
    (M : SheafOfModules.{u + 1} (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)))
    (V : AlgebraicSpaceEtaleObject X.toSchPseudofunctor)
    (W : AlgebraicSpaceEtaleObject Y.toSchPseudofunctor)
    (s : (sectionPairPresheaf g V hX hY).obj (op W)) [hs : IsIso s.1] :
    Function.Bijective (fun x : M.val.obj (op V) =>
      etaleSectionPullbackPub g hX hY M V W s x) := by
  have hc := etalePostcomp_isContinuous hX hY g hg
  obtain ⟨C, hC⟩ := etalePostcompPullbackIso_exists_evalForm hX hY g hg hc
  let arrow : (etalePostcompFunctor g hg).obj W ⟶ V :=
    etalePostcompSectionPairToHom hX hY g hg s
  have transport : ∀ {A A' B : AlgSpace.{u}} (f : A ⟶ B) (f' : A' ⟶ B), A = A' → HEq f f' →
      IsIso f' → IsIso f := by
    intro A A' B f f' h hf hf'
    subst h
    obtain rfl := eq_of_heq hf
    exact hf'
  have : IsIso arrow.φ :=
    transport arrow.φ s.1 (etalePostcompFunctor_obj_underlying g hg W)
      (etalePostcompSectionPairToHom_φ_heq hX hY g hg s) hs
  have : IsIso arrow := etaleSiteHom_isIso_of_underlying_isIso arrow
  have hrestrict : Function.Bijective (fun x : M.val.obj (op V) => M.val.map arrow.op x) :=
    ConcreteCategory.bijective_of_isIso (M.val.presheaf.map arrow.op)
  have hcompare : Function.Bijective (fun y => (C.hom.app M).val.app (op W) y) :=
    ConcreteCategory.bijective_of_isIso
      (((SheafOfModules.forget _ ⋙ PresheafOfModules.toPresheaf _).map (C.hom.app M)).app (op W))
  have heq : (fun y => (C.hom.app M).val.app (op W) y) ∘
      (fun x => etaleSectionPullbackPub g hX hY M V W s x) =
      fun x => M.val.map arrow.op x := by
    funext x
    have h : etaleSectionPullbackPub g hX hY M V W s x =
        etaleSectionPullback g hX hY M V W s x := by
      rw [etaleSectionPullback_apply, etaleSectionPullback_eq_eval,
        etaleEvalPub_apply, etaleEval_apply]
    change (C.hom.app M).val.app (op W) (etaleSectionPullbackPub g hX hY M V W s x) = _
    rw [h]
    exact hC M V W s x
  rw [← heq] at hrestrict
  exact (Function.Bijective.of_comp_iff' hcompare _).mp hrestrict

end HodgeAtoms.Stack
