module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square
public import HodgeAtoms.Nodes.«def».chow.trivial_action_mixed_stage_projection
import HodgeAtoms.Nodes.«def».chow.refined_gysin_flat_helpers.base_change_transfer
import HodgeAtoms.Nodes.«def».chow.is_two_cartesian_swap
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.strongTrans_eq_of_pt
import HodgeAtoms.Nodes.«def».stack_layer.scheme_stack.hom_schemeStack_eq_of_iso
import HodgeAtoms.Nodes.Concepts.two_cartesian_square_cancellation
import HodgeAtoms.Nodes.Concepts.strongTrans_vcomp_assoc
import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.api
import HodgeAtoms.Nodes.Concepts.scheme_pullback_is_two_cartesian
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.schemeStackMap_comp_eq
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.rational_fourfolds_property.isomorphism_invariance.transport_data.stable_map_virtual_class_target_iso.target_postcomp_eval

public noncomputable section
open CategoryTheory Limits Opposite AlgebraicGeometry
open TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack

set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

/-- Cartesian comparison over the base and agreement at each marking imply a
Cartesian evaluation square. The stack projection inherits the flat dimension. -/
theorem mixedEvaluationCartesian_of_projections {A X : StackInGroupoids.{0}}
    {B W R : Scheme.{0}} (n e : ℕ) (Y : Over B)
    (p : R ⟶ (∏ᶜ fun _ : Fin n => Y).left) (q : R ⟶ W) (d : W ⟶ B)
    (pb : IsPullback p q (∏ᶜ fun _ : Fin n => Y).hom d)
    [Flat d] [LocallyOfFiniteType d] [PureRelativeDimension e d]
    (k : StackInGroupoids.Hom A X)
    (w : StackInGroupoids.Hom A (schemeStack R))
    (ev : StackInGroupoids.Hom X (schemeStack (∏ᶜ fun _ : Fin n => Y).left))
    (a : StackInGroupoids.Hom A (schemeStack W))
    (x : StackInGroupoids.Hom X (schemeStack B))
    (hw : w.vcomp (schemeStackMap q) = a)
    (hx : ev.vcomp (schemeStackMap (∏ᶜ fun _ : Fin n => Y).hom) = x)
    (hc : IsTwoCartesian k a x (schemeStackMap d))
    (hm : ∀ i : Fin n,
      (k.vcomp ev).vcomp (schemeStackMap (Pi.π (fun _ : Fin n => Y) i).left) =
      (w.vcomp (schemeStackMap p)).vcomp (schemeStackMap (Pi.π (fun _ : Fin n => Y) i).left)) :
    IsTwoCartesian k w ev (schemeStackMap p) ∧ IsFlatMorphismDMStacks k ∧
      IsPureRelativeDimensionDMStacks k e := by
  let P := ∏ᶜ fun _ : Fin n => Y
  have hbase : (k.vcomp ev).vcomp (schemeStackMap P.hom) =
      (w.vcomp (schemeStackMap p)).vcomp (schemeStackMap P.hom) := by
    obtain ⟨cell⟩ := hc.twoCell
    have hh : k.vcomp x = a.vcomp (schemeStackMap d) := HodgeAtoms.hom_schemeStack_eq_of_iso cell
    rw [strongTrans_vcomp_assoc, hx, hh, ← hw, strongTrans_vcomp_assoc,
      strongTrans_vcomp_assoc, ← schemeStackMap_comp_eq, ← schemeStackMap_comp_eq, pb.w]
  have hcmp : k.vcomp ev = w.vcomp (schemeStackMap p) := by
    refine strongTrans_eq_of_pt (P := yoneda.obj P.left) ?_
    intro V z
    let f := k.vcomp ev
    let g := w.vcomp (schemeStackMap p)
    let l := pt (yoneda.obj P.left) ((f.app (.mk (op V))).toFunctor.obj z)
    let r := pt (yoneda.obj P.left) ((g.app (.mk (op V))).toFunctor.obj z)
    have leg {D : Scheme.{0}} (h : P.left ⟶ D)
        (eq : f.vcomp (schemeStackMap h) = g.vcomp (schemeStackMap h)) : l ≫ h = r ≫ h := by
      have t := congrArg (fun (b : StackInGroupoids.Hom A (schemeStack D)) =>
        pt (yoneda.obj D) ((b.app (.mk (op V))).toFunctor.obj z)) eq
      exact (@HodgeAtoms.pt_schemeStackMap_apply P.left D h V
        ((f.app (.mk (op V))).toFunctor.obj z)).symm.trans (t.trans
        (@HodgeAtoms.pt_schemeStackMap_apply P.left D h V ((g.app (.mk (op V))).toFunctor.obj z)))
    let L : Over.mk (l ≫ P.hom) ⟶ P := Over.homMk l rfl
    let J : Over.mk (l ≫ P.hom) ⟶ P := Over.homMk r (leg P.hom hbase).symm
    have hL : L = J := Pi.hom_ext L J (fun i => Over.OverMorphism.ext
      (leg (Pi.π (fun _ : Fin n => Y) i).left (hm i)))
    exact congrArg (fun b : Over.mk (l ≫ P.hom) ⟶ P => b.left) hL
  obtain ⟨sq,_⟩ := HodgeAtoms.exists_squareAt_of_outer
    (A := A) (B := schemeStack R) (X := X) (Y := schemeStack P.left) (D := schemeStack W)
    k w ev (schemeStackMap p) (schemeStackMap q) (schemeStackMap P.hom) (schemeStackMap d)
    (schemePullbackIsTwoCartesian pb) a hw x hx hc (eqToIso hcmp)
  exact ⟨⟨sq.square,sq.apex_eq,sq.fst_heq,sq.snd_heq⟩,
    isFlat_and_pure_of_isTwoCartesian_left (isTwoCartesian_swap hc)
      (schemeStackMap_isFlatMorphismDMStacks (φ := d))
      (schemeStackMap_isPureRelativeDimensionDMStacks (φ := d) (n := e))⟩

end HodgeAtoms.Stack
