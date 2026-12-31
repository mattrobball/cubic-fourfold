module
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.frame_arrow

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.relative_cone_ambient_quotient_comparison_public.coneSchemeMapComp
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.relative_cone_ambient_quotient_comparison_public.relative_cone_lift_projection_agrees.api
public meta import HodgeAtoms.Blueprint.Attr
public section
open CategoryTheory AlgebraicGeometry Opposite Bicategory TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
open Pseudofunctor.CoGrothendieck (map)
namespace HodgeAtoms.Stack

set_option quotPrecheck false
local notation "sch(" f ")" => (show (schemeStack _).toSchPseudofunctor ⟶ (schemeStack _).toSchPseudofunctor from schemeStackMap f)
local notation "η(" U ")" => (⟨U, ⟨⟨𝟙 U⟩⟩⟩ : (schemeStack U).toSchPseudofunctor.CoGrothendieck)
local notation "ar(" A "," t "," f "," e ")" => ((coGrothendieckMapIso e).hom.app η(A) ≫
  (map t).map (schemeStackHomT (A) (𝟙 (A) ≫ f)))

set_option backward.isDefEq.respectTransparency false in
/-- A commuting triangle of source cells gives a commuting triangle of test arrows. -/
theorem regularSpecialization_frameTriangle {X : StackInGroupoids.{0}} : ∀ {A B C : Scheme.{0}}
      (t : (schemeStack A).toSchPseudofunctor ⟶ X.toSchPseudofunctor)
      (j : (schemeStack B).toSchPseudofunctor ⟶ X.toSchPseudofunctor)
      (k : (schemeStack C).toSchPseudofunctor ⟶ X.toSchPseudofunctor)
      (f : A ⟶ B) (g : B ⟶ C) (l : A ⟶ C)
      (a : sch(f) ≫ j ≅ t) (b : j ≅ sch(g) ≫ k) (c : sch(l) ≫ k ≅ t)
      (h : f ≫ g = l),
      whiskerRightIso (coneSchemeMapComp f g) k ≪≫ (α_ sch(f) sch(g) k) ≪≫
        whiskerLeftIso sch(f) b.symm ≪≫ a =
      whiskerRightIso (eqToIso (congrArg (fun z : A ⟶ C => sch(z)) h)) k ≪≫ c →
      ar(A,j,f,a.symm) ≫ ar(B,k,g,b) = ar(A,k,l,c.symm) := by
    intro A B C t j k f g l a b c h hc
    subst l
    have he : whiskerRightIso (Iso.refl sch(f ≫ g)) k = Iso.refl _ := by
      apply Iso.ext
      simp only [whiskerRightIso_hom, Iso.refl_hom, id_whiskerRight]
    simp only [eqToIso_refl, he, Iso.refl_trans] at hc
    subst c
    exact regularSpecialization_frameArrow t j k f g a.symm b
end HodgeAtoms.Stack
