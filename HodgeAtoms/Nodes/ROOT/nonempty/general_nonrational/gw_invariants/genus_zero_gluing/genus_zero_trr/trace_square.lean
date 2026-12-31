module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.trace_transfer
import StacksFrontier.AlgebraicGeometry.WeilCohomology.Concrete.RealizationClopen

public section

open CategoryTheory CategoryTheory.Limits Stacks.WeilCohomology
open Stacks.WeilCohomology.SmoothProjectiveScheme Stacks.WeilCohomology.WeilData

namespace HodgeAtoms

set_option backward.isDefEq.respectTransparency false

/-- Trace base change on the actual cartesian square over a node, when the
right-hand node map is presented as a product projection. -/
@[blueprint "HodgeAtoms.trrTrace_square"]
theorem trrTrace_square {k F : Type*} [Field k] [Field F] {W : WeilData k F}
    (hA : W.PoincareDuality) (hB : W.Kunneth) (hC : W.CycleClassAxiom hA.perfectPairing)
    {L Y Z R P : (SmoothProjectiveScheme k).FullSubcategory} {d e f : ℕ}
    (hL : IsNonemptyEquidimensional L d) (hY : IsNonemptyEquidimensional Y e)
    (hZ : IsNonemptyEquidimensional Z f) (hR : IsNonemptyEquidimensional R (e + f))
    (hP : IsNonemptyEquidimensional P (d + f))
    (a : L ⟶ Y) (b : R ⟶ Y) (t : R ⟶ Z) (l : P ⟶ L) (r : P ⟶ R)
    (hr : IsPullback b.hom.left t.hom.left Y.obj.hom Z.obj.hom)
    (hp : IsPullback l.hom.left r.hom.left a.hom.left b.hom.left)
    (u : W.H L) (v : W.H Y)
    (hu : ∀ y, W.traceProj Y e hY (v * y) = W.traceProj L d hL (u * W.pull a y))
    (w : W.H R) :
    W.traceProj P (d + f) hP (W.pull l u * W.pull r w) =
      W.traceProj R (e + f) hR (W.pull b v * w) := by
  have invProd {M X : (SmoothProjectiveScheme k).FullSubcategory}
      (p : M ⟶ X) (q : M ⟶ Z)
      (h : IsPullback p.hom.left q.hom.left X.obj.hom Z.obj.hom) :
      ∃ j : SmoothProjectiveScheme.prod X Z ⟶ M,
        IsIso j.hom.left ∧ j ≫ p = fst X Z ∧ j ≫ q = snd X Z := by
    let j : SmoothProjectiveScheme.prod X Z ⟶ M :=
      ObjectProperty.homMk (Over.homMk (U := (SmoothProjectiveScheme.prod X Z).obj)
        (V := M.obj) h.isoPullback.inv (by
          rw [← Over.w p.hom, ← Category.assoc, h.isoPullback_inv_fst]
          rfl))
    exact ⟨j, inferInstanceAs (IsIso h.isoPullback.inv),
      hom_ext_left h.isoPullback_inv_fst, hom_ext_left h.isoPullback_inv_snd⟩
  have hw := hp.paste_vert hr
  rw [Over.w a.hom] at hw
  obtain ⟨i, hi, hil, hit⟩ := invProd l (r ≫ t) hw
  obtain ⟨j, hj, hjb, hjt⟩ := invProd b t hr
  let m := prodLift (fst L Z ≫ a) (snd L Z)
  have hm : i ≫ r = m ≫ j := by
    apply hom_ext_left
    apply hr.hom_ext
    · have hc : r ≫ b = l ≫ a := hom_ext_left hp.w.symm
      exact congrArg (fun g => g.hom.left) (show (i ≫ r) ≫ b = (m ≫ j) ≫ b by
        rw [Category.assoc, hc, ← Category.assoc, hil, Category.assoc, hjb, prodLift_fst])
    · exact congrArg (fun g => g.hom.left) (show (i ≫ r) ≫ t = (m ≫ j) ≫ t by
        rw [Category.assoc, hit, Category.assoc, hjt, prodLift_snd])
  rw [← traceProj_pull_of_isIso (hA := hA) (hB := hB) (hC := hC) i hP
        (isNonemptyEquidimensional_prod hL hZ),
      ← traceProj_pull_of_isIso (hA := hA) (hB := hB) (hC := hC) j hR
        (isNonemptyEquidimensional_prod hY hZ)]
  simp only [map_mul, pull_pull, hil, hm, hjb]
  rw [← pull_pull m j]
  exact trrTrace_transfer hB.kunnethIsomorphism hB.kunnethTrace hL hY hZ a u v hu (W.pull j w)

end HodgeAtoms
