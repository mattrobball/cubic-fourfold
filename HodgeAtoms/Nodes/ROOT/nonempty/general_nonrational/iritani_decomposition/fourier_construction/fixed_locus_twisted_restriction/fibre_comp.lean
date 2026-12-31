module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.marked_map_total
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.marked_map_total.api
import StacksFrontier.CategoryTheory.FiberedCategory.CoGrothendieckPullbackPseudofunctor
public section
open AlgebraicGeometry CategoryTheory Limits HodgeAtoms.Stack Pseudofunctor.CoGrothendieck
namespace HodgeAtoms
set_option backward.isDefEq.respectTransparency false

/-- The comparison from a twice pulled-back marked family to the single
pullback commutes with projection to the original curve. -/
theorem bigJFixed_fibre_comp {S Y : Scheme.{0}} {f : Y ⟶ S}
    {U V W : Over S} {n : ℕ} (F : MarkedMapObject f U.hom n)
    (v : V ⟶ U) (s : W ⟶ V) (r : W ⟶ U) (h : s ≫ v = r) :
    let fam := fun (M : MarkedMapObject f W.hom n) =>
      (⟨W,M⟩ : Pseudofunctor.CoGrothendieck (markedMapSlicePseudofunctor f n))
    let G := (markedMapPull f n v).obj F
    ∃ u : fam ((markedMapPull f n s).obj G) ≅ fam ((markedMapPull f n r).obj F),
      u.hom.base = 𝟙 W ∧
      markedMapCurveMap u.hom ≫ pullback.fst F.of.obj.curve.toBase r.left =
        pullback.fst G.of.obj.curve.toBase s.left ≫ pullback.fst F.of.obj.curve.toBase v.left := by
  subst r
  intro fam G
  let A := markedMapSlicePseudofunctor f n
  let u := (ι A W).mapIso ((markedMapPullComp f n v s).app F)
  refine ⟨u.symm,rfl,?_⟩
  have comp : cartesianLift (F := A) F (s ≫ v) =
      u.hom ≫ cartesianLift (F := A) G s ≫ cartesianLift (F := A) F v :=
    Stacks.CategoryTheory.Pseudofunctor.CoGrothendieck.cartesianLift_comp.{0,1,0,1} A v s F
  have eq := congrArg (u.inv ≫ ·) comp
  rw [Iso.inv_hom_id_assoc] at eq
  have lift {B C : Over S} (a : C ⟶ B) (M : MarkedMapObject f B.hom n) :
      markedMapCurveMap (cartesianLift (F := A) M a) =
        pullback.fst M.of.obj.curve.toBase a.left := by
    rw [markedMapCurveMap_eq]
    exact Category.id_comp _
  have E := congrArg (fun t => markedMapCurveMap (sY := f) (n := n) t) eq
  rw [markedMapCurveMap_comp,markedMapCurveMap_comp,lift,lift,lift] at E
  exact E
end HodgeAtoms
