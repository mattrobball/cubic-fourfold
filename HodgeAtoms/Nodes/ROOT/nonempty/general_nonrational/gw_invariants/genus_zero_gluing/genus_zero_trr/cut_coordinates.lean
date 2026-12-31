module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.divisor_equation.correlator_evaluation_public.schemePowerProjTop
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.rational_fourfolds_property.isomorphism_invariance.transport_data.stable_map_virtual_class_target_iso.target_postcomp_eval
public import Mathlib.Data.Finset.Sort

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace HodgeAtoms

set_option backward.isDefEq.respectTransparency false

/-- The map out of the matched pair has the prescribed analytic coordinates
on both ordered branches after forgetting the common node. -/
@[blueprint "HodgeAtoms.trrCutProduct_coordinates"]
theorem trrCutProduct_coordinates (Y P : Over (Spec (.of ℂ))) {s : ℕ} (I : Finset (Fin s))
    (l : P ⟶ schemePower Y (I.card + 2)) (r : P ⟶ schemePower Y (Iᶜ.card + 3)) :
    let π (n : ℕ) (i : Fin n) : schemePower Y n ⟶ Y :=
      Over.homMk (WidePullback.π (fun _ : Fin n => Y.hom) i)
        (WidePullback.π_arrow (fun _ : Fin n => Y.hom) i)
    let tail (t : Fin s) : P ⟶ Y :=
      if h : t ∈ I then l ≫ π _ (((I.orderIsoOfFin rfl).symm ⟨t, h⟩).succ.castSucc)
      else r ≫ π _ (((Iᶜ.orderIsoOfFin rfl).symm ⟨t, Finset.mem_compl.mpr h⟩).succ.succ.succ)
    let q := schemePowerLift Y _ (Fin.cons (l ≫ π _ 0)
      (Fin.cons (r ≫ π _ 1) (Fin.cons (r ≫ π _ 2) tail)))
    let f := Stack.schemePowerProjTop Y (s + 3)
    let g := Stack.schemePowerProjTop Y (I.card + 2)
    let h := Stack.schemePowerProjTop Y (Iᶜ.card + 3)
    let M := complexAnalytification
    M.map q ≫ f 0 = M.map l ≫ g 0 ∧ M.map q ≫ f 1 = M.map r ≫ h 1 ∧
      M.map q ≫ f 2 = M.map r ≫ h 2 ∧
      (∀ t, M.map q ≫ f (I.orderEmbOfFin rfl t).succ.succ.succ = M.map l ≫ g t.succ.castSucc) ∧
      (∀ t, M.map q ≫ f (Iᶜ.orderEmbOfFin rfl t).succ.succ.succ = M.map r ≫ h t.succ.succ.succ) := by
  intro π tail q f g h M
  let labels : Fin (s + 3) → (P ⟶ Y) := Fin.cons (l ≫ π _ 0)
    (Fin.cons (r ≫ π _ 1) (Fin.cons (r ≫ π _ 2) tail))
  have he (i : Fin (s + 3)) : M.map q ≫ f i = M.map (labels i) :=
    (M.map_comp q (π _ i)).symm.trans (congrArg M.map (schemePowerLift_proj Y _ labels i))
  refine ⟨(he 0).trans (M.map_comp l (π _ 0)), (he 1).trans (M.map_comp r (π _ 1)),
    (he 2).trans (M.map_comp r (π _ 2)), ?_, ?_⟩
  · intro t
    rw [he]
    simp only [labels, Fin.cons_succ]
    let u := I.orderIsoOfFin rfl t
    change M.map (tail u.val) = _
    rw [show tail u.val = l ≫ π _ t.succ.castSucc from by
      unfold tail
      rw [dite_eq_left u.property]
      change l ≫ π _ (((I.orderIsoOfFin rfl).symm u).succ.castSucc) = _
      rw [show (I.orderIsoOfFin rfl).symm u = t from (I.orderIsoOfFin rfl).symm_apply_apply t]]
    exact M.map_comp _ _
  · intro t
    rw [he]
    simp only [labels, Fin.cons_succ]
    let u := Iᶜ.orderIsoOfFin rfl t
    change M.map (tail u.val) = _
    rw [show tail u.val = r ≫ π _ t.succ.succ.succ from by
      unfold tail
      rw [dite_eq_right (Finset.mem_compl.mp u.property)]
      change r ≫ π _ (((Iᶜ.orderIsoOfFin rfl).symm u).succ.succ.succ) = _
      rw [show (Iᶜ.orderIsoOfFin rfl).symm u = t from (Iᶜ.orderIsoOfFin rfl).symm_apply_apply t]]
    exact M.map_comp _ _

end HodgeAtoms
