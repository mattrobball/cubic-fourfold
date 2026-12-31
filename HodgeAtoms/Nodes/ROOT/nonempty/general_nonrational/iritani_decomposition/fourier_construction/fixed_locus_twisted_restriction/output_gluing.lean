module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.glued
import Mathlib.Logic.Equiv.Fin.Basic

public section
open AlgebraicGeometry CategoryTheory Limits TauCeti.AlgebraicGeometry
namespace HodgeAtoms
open Stack
set_option backward.isDefEq.respectTransparency false

/-- Orient a gluing with increasing marking lists by the output.
It is the final retained marking on the first branch. -/
theorem bigJFixed_output_gluing {S Y : Scheme.{0}} {f : Y ⟶ S} {V : Over S}
    {n : ℕ} (F : MarkedMapObject f V.hom (n+1))
    (H : ∀ {m}, MarkedMapObject f V.hom (m+1) → Prop)
    {m : Fin 2 → ℕ} (P : ∀ w, MarkedMapObject f V.hom (m w + 1))
    (h : ∀ w, H (P w)) :
    let fam := fun {j} (M : MarkedMapObject f V.hom j) =>
      (⟨V,M⟩ : Pseudofunctor.CoGrothendieck (markedMapSlicePseudofunctor f j))
    let ordered := fun {i j} (e : OneNodeMarks (Fin.last i) (Fin.last j) ≃ Fin (n+1)) =>
      StrictMono (fun x => e (.inl (finSuccAboveEquiv (Fin.last _) x))) ∧
      StrictMono (fun x => e (.inr (finSuccAboveEquiv (Fin.last _) x)))
    ∀ {e : OneNodeMarks (Fin.last (m 0)) (Fin.last (m 1)) ≃ Fin (n+1)}
      (d : OneNodeGlued (Fin.last _) (Fin.last _) e (fam (P 0)) (fam (P 1)) (fam F)),
    d.baseLeft = Iso.refl V → d.baseRight = Iso.refl V → ordered e →
    ∃ (l k : ℕ) (A : MarkedMapObject f V.hom (l+1+1)) (B : MarkedMapObject f V.hom (k+1))
      (z : OneNodeMarks (Fin.last (l+1)) (Fin.last k) ≃ Fin (n+1))
      (g : OneNodeGlued (Fin.last _) (Fin.last _) z (fam A) (fam B) (fam F)),
      g.baseLeft = Iso.refl V ∧ g.baseRight = Iso.refl V ∧ H A ∧ H B ∧ ordered z ∧
      z (.inl (finSuccAboveEquiv (Fin.last _) (Fin.last l))) = Fin.last n ∧
      Set.range g.left ∩ Set.range g.right = Set.range d.left ∩ Set.range d.right := by
  intro fam ordered e d bl br ord
  have build {i j : ℕ} (A : MarkedMapObject f V.hom (i+1)) (B : MarkedMapObject f V.hom (j+1))
      (z : OneNodeMarks (Fin.last i) (Fin.last j) ≃ Fin (n+1))
      (g : OneNodeGlued (Fin.last _) (Fin.last _) z (fam A) (fam B) (fam F))
      (gl : g.baseLeft = Iso.refl V) (gr : g.baseRight = Iso.refl V)
      (ha : H A) (hb : H B) (o : ordered z)
      (t : {x // x ≠ Fin.last i}) (ht : z (.inl t) = Fin.last n)
      (same : Set.range g.left ∩ Set.range g.right = Set.range d.left ∩ Set.range d.right) :
      ∃ (l k : ℕ) (A : MarkedMapObject f V.hom (l+1+1)) (B : MarkedMapObject f V.hom (k+1))
        (z : OneNodeMarks (Fin.last (l+1)) (Fin.last k) ≃ Fin (n+1))
        (g : OneNodeGlued (Fin.last _) (Fin.last _) z (fam A) (fam B) (fam F)),
        g.baseLeft = Iso.refl V ∧ g.baseRight = Iso.refl V ∧ H A ∧ H B ∧ ordered z ∧
        z (.inl (finSuccAboveEquiv (Fin.last _) (Fin.last l))) = Fin.last n ∧
        Set.range g.left ∩ Set.range g.right = Set.range d.left ∩ Set.range d.right := by
    obtain ⟨x,rfl⟩ := (finSuccAboveEquiv (Fin.last i)).surjective t
    cases i with
    | zero => exact Fin.elim0 x
    | succ l =>
      refine ⟨l,j,A,B,z,g,gl,gr,ha,hb,o,?_,same⟩
      exact le_antisymm (Fin.le_last _) (ht ▸ o.1.monotone (Fin.le_last x))
  obtain ⟨t,ht⟩ := e.surjective (Fin.last n)
  cases t with
  | inl t => exact build (P 0) (P 1) e d bl br (h 0) (h 1) ord t ht rfl
  | inr t =>
    let z := (Equiv.sumComm _ _).trans e
    let g : OneNodeGlued (Fin.last _) (Fin.last _) z (fam (P 1)) (fam (P 0)) (fam F) :=
      ⟨d.baseRight,d.baseLeft,d.right,d.left,d.isPushout.flip,d.right_base,d.left_base,
        d.right_map,d.left_map,d.right_mark,d.left_mark⟩
    exact build (P 1) (P 0) z g br bl (h 1) (h 0) ⟨ord.2,ord.1⟩ t ht (Set.inter_comm _ _)
end HodgeAtoms
