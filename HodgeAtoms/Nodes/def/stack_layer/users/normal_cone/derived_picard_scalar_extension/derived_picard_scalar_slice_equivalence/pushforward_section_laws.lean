module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.derived_picard_scalar_extension.derived_picard_scalar_slice_equivalence.pushforward_square
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.picard_stack_diagram_public.quotientPicardSection
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.picard_stack_diagram_public.quotientPicardSymmetric
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.local_additivity
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.restriction_comparison_component.api
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.restriction_pullback_comparison
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.joint_monoidal_assignment.pushforward_generator

public section

set_option linter.style.haveILetI false

open CategoryTheory Opposite MonoidalCategory

namespace HodgeAtoms.Stack

universe u v w

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  [∀ U : C, HasWeakSheafify (J.over U) (Type w)]
  [∀ U : C, (J.over U).WEqualsLocallyBijective (Type w)]

section Fibre

variable {A B A' B' : Sheaf J AddCommGrpCat.{w}} {d : A ⟶ B} {d' : A' ⟶ B'}
  (φ₀ : A ⟶ A') (φ₁ : B ⟶ B') (h : d ≫ φ₁ = φ₀ ≫ d')

/-- The tensorator of the selected braided structure sends the contracted section of two images to
the image of the contracted section. -/
theorem pushforwardSectionOf_ten {U : C}
    {G : sliceQuotientObjects J A B d U ⥤ sliceQuotientObjects J A' B' d' U}
    (hG : G = sliceChainPushforward φ₀ φ₁ h U) :
    letI : MonoidalCategory (sliceQuotientObjects J A B d U) :=
      quotientPicardMonoidal J (Arrow.mk d) ⟨op U⟩
    letI : MonoidalCategory (sliceQuotientObjects J A' B' d' U) :=
      quotientPicardMonoidal J (Arrow.mk d') ⟨op U⟩
    letI : SymmetricCategory (sliceQuotientObjects J A B d U) :=
      quotientPicardSymmetric J (Arrow.mk d) ⟨op U⟩
    letI : SymmetricCategory (sliceQuotientObjects J A' B' d' U) :=
      quotientPicardSymmetric J (Arrow.mk d') ⟨op U⟩
    ∀ (β : G.Braided)
      (_ : HEq β (Classical.choose (QuotientObject.pushforward_local_additive
        (d := d) (d' := d') U ((J.overPullback AddCommGrpCat.{w} U).map φ₀) 0
        ((J.overPullback AddCommGrpCat.{w} U).map φ₁) 0
        (((J.overPullback AddCommGrpCat.{w} U).map_commSq (CommSq.mk h)).w)
        ((Limits.comp_zero).trans (Limits.zero_comp).symm)).1))
      (x y : sliceQuotientObjects J A B d U) (W : Over U)
      (p : x.torsor.sheaf.obj.obj (op W)) (q : y.torsor.sheaf.obj.obj (op W)),
      (@Functor.LaxMonoidal.μ _ _ _ _ _ _ G β.toMonoidal.toLaxMonoidal
          x y).toIso.hom.hom.hom.app (op W)
        (quotientPicardSection J A' B' d' U (G.obj x) (G.obj y) W
          (pushforwardSectionOf φ₀ φ₁ h hG x W p) (pushforwardSectionOf φ₀ φ₁ h hG y W q)) =
        pushforwardSectionOf φ₀ φ₁ h hG (x ⊗ y) W (quotientPicardSection J A B d U x y W p q) := by
  subst hG
  intro β hβ x y W p q
  cases eq_of_heq hβ
  simp only [pushforwardSectionOf_rfl]
  exact QuotientObject.pushforward_generator (d := d) (d' := d') U _ _
    (((J.overPullback AddCommGrpCat.{w} U).map_commSq (CommSq.mk h)).w) x y W p q

/-- For the specified restriction comparison `n`, pushing a section forward along the chain map
`(φ₀, φ₁)` from `d` to `d'` commutes with restriction along `g`: `n` sends the pushforward at
`V` of `p`, regarded over `W`, to the pushforward at `U` of `p`, regarded over the image of
`W` along `g`. -/
theorem pushforwardSectionOf_res {U V : C} (g : V ⟶ U)
    (tu : (abelianQuotientStack J A B d).obj ⟨op U⟩ ⟶ (abelianQuotientStack J A' B' d').obj ⟨op U⟩)
    (tv : (abelianQuotientStack J A B d).obj ⟨op V⟩ ⟶ (abelianQuotientStack J A' B' d').obj ⟨op V⟩)
    (hu : tu = (sliceChainPushforward φ₀ φ₁ h U).toCatHom)
    (hv : tv = (sliceChainPushforward φ₀ φ₁ h V).toCatHom)
    (n : (abelianQuotientStack J A B d).map g.op.toLoc ≫ tv ≅
      tu ≫ (abelianQuotientStack J A' B' d').map g.op.toLoc)
    (hn : n = eqToIso (congrArg (fun F => (abelianQuotientStack J A B d).map g.op.toLoc ≫ F) hv) ≪≫
      Cat.Hom.isoMk (QuotientObject.restrictionPullbackComparison φ₀ φ₁ h g) ≪≫
      eqToIso (congrArg (fun F => F ≫ (abelianQuotientStack J A' B' d').map g.op.toLoc) hu.symm))
    (x : sliceQuotientObjects J A B d U) (W : Over V)
    (p : x.torsor.sheaf.obj.obj (op ((Over.map g).obj W))) :
    (n.hom.toNatTrans.app x).toIso.hom.hom.hom.app (op W)
        (pushforwardSectionOf φ₀ φ₁ h (congrArg Cat.Hom.toFunctor hv)
          ((QuotientObject.pullbackFunctor J A B d g).obj x) W p) =
      pushforwardSectionOf φ₀ φ₁ h (congrArg Cat.Hom.toFunctor hu) x ((Over.map g).obj W) p := by
  subst hu hv hn
  simp only [eqToIso_refl, Iso.refl_trans, Iso.trans_refl]
  refine (congrArg _ (pushforwardSectionOf_rfl φ₀ φ₁ h
    ((QuotientObject.pullbackFunctor J A B d g).obj x) W p)).trans
    (Eq.trans ?_ (pushforwardSectionOf_rfl φ₀ φ₁ h x ((Over.map g).obj W) p).symm)
  change ((QuotientObject.restrictionComparisonComponent φ₀ φ₁ h g x).hom).toIso.hom.hom.hom.app
    (op W) _ = _
  exact congrArg (fun k => k.hom.app (op W) p)
    (QuotientObject.restrictionComparisonComponent_toMap φ₀ φ₁ h g x)

end Fibre

end HodgeAtoms.Stack
