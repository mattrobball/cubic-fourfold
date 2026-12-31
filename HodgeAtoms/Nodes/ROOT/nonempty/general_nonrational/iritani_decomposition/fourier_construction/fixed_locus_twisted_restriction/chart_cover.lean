module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_presentation
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.stack_two_fibre_products.lift
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.stack_two_fibre_products.lift.api
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.stack_two_fibre_products_public.twoFibreProduct_universal
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.is_representable_with_of_iso
import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.Pseudo
import TauCeti.CategoryTheory.Category.Cat

public section
namespace HodgeAtoms
open CategoryTheory HodgeAtoms.Stack AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
universe u

set_option backward.isDefEq.respectTransparency false in
/-- The canonical lift of the presentation square is an étale cover. -/
theorem bigJFixed_chart_cover {X S : StackInGroupoids.{u}} {f : StackInGroupoids.Hom X S}
    (P : RelativeDmCotangentPresentation f) :
    let L := twoFibreProductLift.{u,u+1,u,u+1} f P.base.map P.source.map
      (ofPresheafHom (yoneda.map P.chartMap)) P.chartComm.symm
    IsRepresentableWith (HoldsViaSome @Etale) L ∧
      IsRepresentableWith (HoldsViaSome @Surjective) L := by
  intro L
  obtain ⟨r,x,y,e,hr,hs⟩ := P.etaleCover
  let a := twoFibreProductLift_fstIso.{u,u+1,u,u+1} f P.base.map _ _ P.chartComm.symm
  let b := twoFibreProductLift_sndIso.{u,u+1,u,u+1} f P.base.map _ _ P.chartComm.symm
  have hc := twoFibreProductLift_comm.{u,u+1,u,u+1} f P.base.map _ _ P.chartComm.symm
  have he := congrArg Iso.hom e
  simp only [Iso.trans_hom, Bicategory.whiskerRightIso_hom, Bicategory.whiskerLeftIso_hom,
    Iso.symm_hom] at he
  obtain ⟨m,-⟩ := (twoFibreProduct_universal f P.base.map _).2 r L
    (x.hom ≫ a.inv) (y.hom ≫ b.inv) (by
      dsimp only [L,a,b]
      rw [Bicategory.comp_whiskerRight, Bicategory.comp_whiskerRight]
      simp only [Category.assoc] at hc he ⊢
      apply (cancel_mono (b.hom ▷ P.base.map)).mp
      simp only [Category.assoc]
      rw [← hc]
      simp only [← Category.assoc]
      simp [← Bicategory.comp_whiskerRight, he, Category.assoc, b])
  have : IsIso m := by
    refine @Pseudofunctor.StrongTrans.isIso_of_isIso_app _ _ _ _ _ _ _ _ m ?_
    intro t
    refine @Cat.Hom₂.isIso_of_isIso_app _ _ _ _ _ ?_
    intro z
    have h := (twoFibreProductStack f P.base.map).isGroupoid t.as.unop
    exact h.all_isIso _
  exact ⟨isRepresentableWith_of_iso (asIso m) hr, isRepresentableWith_of_iso (asIso m) hs⟩

end HodgeAtoms
