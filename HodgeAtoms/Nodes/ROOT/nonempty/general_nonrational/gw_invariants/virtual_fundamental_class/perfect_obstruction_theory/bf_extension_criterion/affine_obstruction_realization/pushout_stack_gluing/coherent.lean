module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.def.stack_layer.stacks_bridge.is_algebraic
public import HodgeAtoms.Nodes.«def».c.square_zero_thickening
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
import HodgeAtoms.Nodes.change.«4dc3bda2fc2f17511ff14076».scheme_stack_map_app_obj_point
import HodgeAtoms.Nodes.Concepts.ulift_discrete_hom_subsingleton
import TauCeti.AlgebraicGeometry.Stack.Yoneda
import Mathlib.CategoryTheory.Bicategory.Grothendieck
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.affine_obstruction_realization.pushout_stack_gluing.overlap
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.affine_obstruction_realization.pushout_stack_gluing.square
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.affine_obstruction_realization.pushout_stack_gluing.evaluation
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.affine_obstruction_realization.pushout_stack_gluing.realize_legs

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
open CategoryTheory.Pseudofunctor.CoGrothendieck Bicategory

namespace HodgeAtoms.Stack

universe u

public section

set_option quotPrecheck false in
local notation "Rep" T:max => (schemeStack T).toSchPseudofunctor

set_option backward.isDefEq.respectTransparency false in
/-- Gluing along a square-zero pushout realizes the specified overlap and
determines the resulting stack map up to isomorphism. -/
theorem exists_stack_thickening_pushout_coherent_gluing {X X' Z P : Scheme.{u}} [IsAffine X] [IsAffine X'] [IsAffine Z] [IsAffine P]
    (i : X ⟶ X') (f : X ⟶ Z)
    (hi : HodgeAtoms.Nodes.«def».c.square_zero_thickening.IsSquareZeroThickening i)
    (a : X' ⟶ P) (b : Z ⟶ P) (hP : IsPushout i f a b)
    (h : (schemeStackMap f ≫ schemeStackMap b : Rep X ⟶ Rep P) =
      (schemeStackMap i ≫ schemeStackMap a : Rep X ⟶ Rep P))
    (S : StackInGroupoids.{u}) (hS : IsAlgebraicStack S)
    (qZ : (schemeStack Z).toSchPseudofunctor ⟶ S.toSchPseudofunctor)
    (qX' : (schemeStack X').toSchPseudofunctor ⟶ S.toSchPseudofunctor)
    (γ : @Iso (Rep X ⟶ S.toSchPseudofunctor)
      (Bicategory.homCategory (Rep X) S.toSchPseudofunctor)
      ((schemeStackMap f).vcomp qZ) ((schemeStackMap i).vcomp qX')) :

    let ok := fun (q : Rep P ⟶ S.toSchPseudofunctor)
        (e : @Iso (Rep Z ⟶ S.toSchPseudofunctor)
          (Bicategory.homCategory (Rep Z) S.toSchPseudofunctor)
          ((schemeStackMap b).vcomp q) qZ) (d : @Iso (Rep X' ⟶ S.toSchPseudofunctor)
          (Bicategory.homCategory (Rep X') S.toSchPseudofunctor)
          ((schemeStackMap a).vcomp q) qX') =>
      @pushoutOverlap SchPseudofunctor.{u} _ (Rep X) (Rep Z) (Rep X') (Rep P)
        S.toSchPseudofunctor (schemeStackMap f) (schemeStackMap i)
        (schemeStackMap b) (schemeStackMap a) h q qZ qX' e d = γ
    ∃ q e d, ok q e d ∧ ∀ q' e' d', ok q' e' d' → Nonempty (q ≅ q') := by
  intro ok
  let pt := fun (T : Scheme.{u}) => (⟨T,
    (Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj T) (op T)).symm (𝟙 T)⟩ :
      (Rep T).CoGrothendieck)
  have lift : ∀ {T U : Scheme.{u}} (k : T ⟶ U),
      ((map (schemeStackMap k)).obj (pt T)).fiber =
        ((Rep U).map k.op.toLoc).toFunctor.obj (pt U).fiber := by
    intro T U k
    exact schemeStackMap_app_obj_point k (b := op T) (𝟙 T)
  let l : (map (schemeStackMap f)).obj (pt X) ⟶ pt Z := ⟨f,eqToHom (lift f)⟩
  let m : (map (schemeStackMap i)).obj (pt X) ⟶ pt X' := ⟨i,eqToHom (lift i)⟩
  let n : (map (schemeStackMap b)).obj (pt Z) ⟶ pt P := ⟨b,eqToHom (lift b)⟩
  let o : (map (schemeStackMap a)).obj (pt X') ⟶ pt P := ⟨a,eqToHom (lift a)⟩
  let G := fun (T : Scheme.{u}) => (StackInGroupoids.yonedaEquiv T S).functor
  let x := (G X).obj (schemeStackMap f ≫ qZ)
  let z := (G Z).obj qZ
  let y := (G X').obj qX'
  let F := S.toSchPseudofunctor
  let uZ : x ⟶ (F.map f.op.toLoc).toFunctor.obj z := ((map qZ).map l).fiber
  let uY : x ⟶ (F.map i.op.toLoc).toFunctor.obj y :=
    (G X).map γ.hom ≫ ((map qX').map m).fiber
  let compatible := fun (t : S.toSchPseudofunctor.obj ⟨op P⟩)
        (r : z ⟶ (S.toSchPseudofunctor.map b.op.toLoc).toFunctor.obj t)
        (s : y ⟶ (S.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj t) =>
      (uZ ≫ (S.toSchPseudofunctor.map f.op.toLoc).toFunctor.map r ≫
        (Cat.Hom.toNatIso (S.toSchPseudofunctor.mapComp b.op.toLoc f.op.toLoc)).inv.app t) ≫
        eqToHom (congrArg (fun k : X ⟶ P =>
          (S.toSchPseudofunctor.map k.op.toLoc).toFunctor.obj t) hP.w.symm) =
      uY ≫ (S.toSchPseudofunctor.map i.op.toLoc).toFunctor.map s ≫
        (Cat.Hom.toNatIso (S.toSchPseudofunctor.mapComp a.op.toLoc i.op.toLoc)).inv.app t

  have criterion : ∀ (q : Rep P ⟶ S.toSchPseudofunctor)
      (e : @Iso (Rep Z ⟶ S.toSchPseudofunctor)
          (Bicategory.homCategory (Rep Z) S.toSchPseudofunctor)
          ((schemeStackMap b).vcomp q) qZ) (d : @Iso (Rep X' ⟶ S.toSchPseudofunctor)
          (Bicategory.homCategory (Rep X') S.toSchPseudofunctor)
          ((schemeStackMap a).vcomp q) qX'),
      ok q e d ↔ compatible ((G P).obj q)
        ((G Z).map e.inv ≫ ((map q).map n).fiber)
        ((G X').map d.inv ≫ ((map q).map o).fiber) := by
    intro q e d
    refine (@pushoutOverlap_iff SchPseudofunctor.{u} _ (Rep X) (Rep Z) (Rep X') (Rep P)
        S.toSchPseudofunctor (schemeStackMap f) (schemeStackMap i)
        (schemeStackMap b) (schemeStackMap a) h q qZ qX' e d γ).trans ?_
    refine ((G X).map_injective_iff _ _).symm.trans ?_
    exact mapTotalFiber_square (A := Rep X) (D := Rep Z) (D' := Rep X') (E := Rep P)
      (F := S.toSchPseudofunctor) (φ := schemeStackMap f) (ι := schemeStackMap i)
      (β := schemeStackMap b) (α := schemeStackMap a) (q := q) (r := qZ) (s := qX')
      h (pt X) (pt Z) (pt X') (pt P) l m n o hP.w.symm
      (fun _ _ => ⟨fun _ _ => HodgeAtoms.uliftDiscrete_hom_subsingleton _ _⟩)
      (S.isGroupoid X) e d γ
  obtain ⟨q,r,s,hw,hu⟩ := thickening_pushout_evaluation i f hi a b hP S hS
    (StackInGroupoids.yonedaEquiv P S) x z y uZ uY
  obtain ⟨e,he⟩ := exists_preimage_restriction (StackInGroupoids.yonedaEquiv Z S)
    (S.isGroupoid Z) (schemeStackMap b ≫ q) qZ ((map q).map n).fiber r
  obtain ⟨d,hd⟩ := exists_preimage_restriction (StackInGroupoids.yonedaEquiv X' S)
    (S.isGroupoid X') (schemeStackMap a ≫ q) qX' ((map q).map o).fiber s
  refine ⟨q,e,d,(criterion q e d).mpr ?_,?_⟩
  · exact (congrArg₂ (compatible ((G P).obj q)) he hd).mpr hw
  · intro q' e' d' hw'
    exact hu q' _ _ ((criterion q' e' d').mp hw')

end
end HodgeAtoms.Stack
