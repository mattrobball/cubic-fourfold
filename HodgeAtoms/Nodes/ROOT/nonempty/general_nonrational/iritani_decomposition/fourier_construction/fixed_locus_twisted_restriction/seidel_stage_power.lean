module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.labelled_total_category.api
public import HodgeAtoms.Nodes.«def».stack_layer.homotopy_fixed_fiber
public import HodgeAtoms.Nodes.«def».stack_layer.coherent_action_restriction
public import HodgeAtoms.Nodes.«def».stack_layer.grothendieck_precomp
public import HodgeAtoms.Nodes.«def».stack_layer.torus_reparametrizations.api
public import Mathlib.CategoryTheory.Endomorphism
public import HodgeAtoms.Nodes.«def».stack_layer.torus_fixed_diagram_exists.cocone.legs.evaluate
import HodgeAtoms.Nodes.«def».chow.virtual_localization.descended_moving_bundle.stage_loops
import HodgeAtoms.Nodes.«def».chow.virtual_localization.fixed_point_free.labelled_fixed_object
import HodgeAtoms.Nodes.«def».stack_layer.torus_reparametrizations_filtered.split_torus_power_isogeny
import HodgeAtoms.Nodes.«def».stack_layer.homotopy_fixed_fiber.restrict.api
import HodgeAtoms.Nodes.«def».stack_layer.torus_reparametrizations_public.isogeny_stage.api
import HodgeAtoms.Nodes.«def».chow.virtual_localization.fixed_point_free.global_labels.api

public section
open CategoryTheory Limits Opposite AlgebraicGeometry
open scoped Bicategory MonObj Pseudofunctor.StrongTrans
namespace HodgeAtoms
open HomotopyFixedFiber Stack
set_option backward.isDefEq.respectTransparency false
universe u
theorem seidelStagePower {S : Scheme.{u}} {T : Grp (Over S)}
    (hT : IsSplitTorusOver T)
    {F : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1}}
    (A : CoherentGroupPresheafAction (yonedaGrp.obj T) F)
    {U : Scheme.{u}} (b : U ⟶ S) (x : F.obj ⟨op (Over.mk b)⟩)
    (Z : (Over U)ᵒᵖ ⥤ A.action.Grothendieck)
    (hZ : Z ⋙ Pseudofunctor.Grothendieck.forget A.action =
      (Over.map b).op ⋙ (yonedaGrp.obj T).singleObjSection.toFunctor)
    (hx : Z.obj (op (Over.mk (𝟙 U))) = (actionFiberInclusion A (Over.mk b)).obj x)
    (n : ℕ) (hn : 0 < n)
    (σ : ∀ W : Over U, (yonedaGrp.obj T).obj (op ((Over.map b).obj W)) →* Aut (Z.obj (op W)))
    (hσ : ∀ {W V : Over U} (f : V ⟶ W) (g : (yonedaGrp.obj T).obj (op ((Over.map b).obj W))),
      (σ W g).asIso.hom ≫ Z.map f.op =
        Z.map f.op ≫ (σ V ((yonedaGrp.obj T).map ((Over.map b).map f).op g)).asIso.hom)
    (hlabel : ∀ (W : Over U) (g : (yonedaGrp.obj T).obj (op ((Over.map b).obj W))),
      (σ W g).asIso.hom.base = eqToHom (Functor.congr_obj hZ (op W)) ≫
        Stack.singleObjSectionLabel (P := yonedaGrp.obj T) (op ((Over.map b).obj W)) (g ^ n) ≫
        eqToHom (Functor.congr_obj hZ (op W)).symm) :
    ∃ (i : TorusReparametrizations T) (y : HomotopyFixedFiber i.overTarget A (Over.mk b)),
      (evaluateToFiber i.overTarget A (Over.mk b)).obj y = x := by
  have := hT.isCommMonObj
  let m : LocallyConstant S ℕ := LocallyConstant.const S n
  let p := locallyConstantPow T m
  have hi := hT.isIsogeny_locallyConstantPow m fun _ => hn
  have hN : Over.iteratedSliceForward (Over.mk b) ⋙ Over.map b = Over.forget (Over.mk b) := by
    have hl {P Q : Over S} (h : P = Q) : (eqToHom h).left = eqToHom (congrArg (·.left) h) := by
      subst h; rfl
    refine CategoryTheory.Functor.ext (fun g => congrArg Over.mk (Over.w g.hom)) ?_
    intro g h f
    apply Over.OverMorphism.ext
    refine Eq.trans ?_ (congrArg₂ (fun u v => u ≫ f.left.left ≫ v) (hl _) (hl _)).symm
    exact ((Category.id_comp _).trans (Category.comp_id _)).symm
  let P := Pseudofunctor.Grothendieck.forget A.action
  let G := yonedaGrp.obj T
  have hq : 𝟭 _ ⋙ P = P ⋙ Grothendieck.map
      (Functor.whiskerRight (𝟙 G) (forget₂ GrpCat MonCat ⋙ MonCat.toCat)) := by
    change _ = P ⋙ Grothendieck.map (𝟙 (G ⋙ forget₂ GrpCat MonCat ⋙ MonCat.toCat))
    rw [Grothendieck.map_id_eq]
    rfl
  obtain ⟨hB,σ',h₁,h₂⟩ := exists_slice_labelled_aut (𝟙 G) (Over.mk b)
    (Over.map b) (Over.iteratedSliceForward (Over.mk b)) hN P P (𝟭 _) hq Z hZ
    (yonedaGrp.map p) σ hσ (by
      intro W g
      have hp : (yonedaGrp.map p).app _ g = g ^ n :=
        comp_locallyConstantPow T m _ n (fun _ => rfl) g
      rw [hp]
      exact hlabel W g)
  rw [Category.comp_id] at h₂
  obtain ⟨y,hy⟩ := exists_evaluate_of_labelled_aut (yonedaGrp.map p) A (Over.mk b) _ hB σ' h₁ h₂
  obtain ⟨i,y',hy'⟩ := exists_stage_evaluate_of_isogeny hT p hi A (Over.mk b) y
  refine ⟨i,y',actionFiberInclusion_obj_injective A (Over.mk b) ?_⟩
  exact (Functor.congr_obj (evaluateToFiber_spec i.overTarget A (Over.mk b)) y').trans
    (hy'.trans (hy.trans hx))
end HodgeAtoms
