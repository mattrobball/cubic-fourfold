module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.glued
import Mathlib.Logic.Equiv.Fin.Basic

public section
open AlgebraicGeometry CategoryTheory Limits TauCeti.AlgebraicGeometry
namespace HodgeAtoms
open Stack
set_option backward.isDefEq.respectTransparency false
/-- After exchanging the output with the attaching mark on the left,
the original input labels are exactly the other left inputs and all
right inputs. The equations hold for the actual marking sections. -/
theorem bigJFixed_graft_marks {S Y : Scheme.{0}} {f : Y ⟶ S} {V : Over S}
    {m l k : ℕ} (G : MarkedMapObject f V.hom (m+1))
    (P : MarkedMapObject f V.hom (l+1+1)) (Q : MarkedMapObject f V.hom (k+1))
    {e : OneNodeMarks (Fin.last (l+1)) (Fin.last k) ≃ Fin (m+1)}
    (out : e (.inl (finSuccAboveEquiv (Fin.last _) (Fin.last l))) = Fin.last m) :
    let fam := fun {j} (M : MarkedMapObject f V.hom j) =>
      (⟨V,M⟩ : Pseudofunctor.CoGrothendieck (markedMapSlicePseudofunctor f j))
    ∀ c : OneNodeGlued (Fin.last _) (Fin.last _) e (fam P) (fam Q) (fam G),
      c.baseLeft = Iso.refl V → c.baseRight = Iso.refl V →
    let τ := Equiv.swap (Fin.last l).castSucc (Fin.last (l+1))
    let M := P.of.obj.reindex τ.toEmbedding
    let L := fun a => e (.inl (finSuccAboveEquiv (Fin.last _) a))
    let R := fun a => e (.inr (finSuccAboveEquiv (Fin.last _) a))
    M.curve.marking (Fin.last _) ≫ c.left = G.of.obj.curve.marking (Fin.last _) ∧
    (∀ a : Fin (l+1), a ≠ Fin.last l →
      M.curve.marking a.castSucc ≫ c.left = G.of.obj.curve.marking (L a)) ∧
    (∀ b : Fin k, Q.of.obj.curve.marking b.castSucc ≫ c.right =
      G.of.obj.curve.marking (R b)) ∧
    (∀ t : Fin m, (∃ a, a ≠ Fin.last l ∧ L a = t.castSucc) ∨ ∃ b, R b = t.castSucc) ∧
    ∀ t : V.left ⟶ G.of.obj.curve.total,
      (∃ b : Fin m, G.of.obj.curve.marking b.castSucc = t) ↔
      (∃ b : Fin (l+1), b ≠ Fin.last l ∧ M.curve.marking b.castSucc ≫ c.left = t) ∨
        ∃ b : Fin k, Q.of.obj.curve.marking b.castSucc ≫ c.right = t := by
  intro fam c cl cr τ M L R
  have left (a : Fin (l+1)) : P.of.obj.curve.marking a.castSucc ≫ c.left =
      G.of.obj.curve.marking (L a) := by
    have h := c.left_mark (finSuccAboveEquiv (Fin.last _) a)
    rw [cl] at h
    rw [← Fin.succAbove_last]
    exact h.trans (Category.id_comp _)
  have right (a : Fin k) : Q.of.obj.curve.marking a.castSucc ≫ c.right =
      G.of.obj.curve.marking (R a) := by
    have h := c.right_mark (finSuccAboveEquiv (Fin.last _) a)
    rw [cr] at h
    rw [← Fin.succAbove_last]
    exact h.trans (Category.id_comp _)
  have keep (a : Fin (l+1)) (ne : a ≠ Fin.last l) :
      M.curve.marking a.castSucc ≫ c.left = G.of.obj.curve.marking (L a) := by
    change P.of.obj.curve.marking (τ a.castSucc) ≫ c.left = _
    rw [Equiv.swap_apply_of_ne_of_ne (fun h => ne (Fin.castSucc_injective _ h))
      (Fin.castSucc_ne_last a)]
    exact left a
  have full (t : Fin m) : (∃ a, a ≠ Fin.last l ∧ L a = t.castSucc) ∨ ∃ b, R b = t.castSucc := by
    obtain ⟨u|u,h⟩ := e.surjective t.castSucc
    · obtain ⟨a,rfl⟩ := (finSuccAboveEquiv (Fin.last _)).surjective u
      refine .inl ⟨a,?_,h⟩
      rintro rfl
      exact Fin.castSucc_ne_last t (h.symm.trans out)
    · obtain ⟨a,rfl⟩ := (finSuccAboveEquiv (Fin.last _)).surjective u
      exact .inr ⟨a,h⟩
  refine ⟨?_,keep,right,full,?_⟩
  · change P.of.obj.curve.marking (τ (Fin.last _)) ≫ c.left = _
    rw [Equiv.swap_apply_right,left]
    exact congrArg _ out
  intro t
  constructor
  · rintro ⟨b,rfl⟩
    rcases full b with ⟨a,ne,h⟩|⟨a,h⟩
    · exact .inl ⟨a,ne,by rw [keep a ne,h]⟩
    · exact .inr ⟨a,by rw [right,h]⟩
  · rintro (⟨a,ne,rfl⟩|⟨a,rfl⟩)
    · have hn : L a ≠ Fin.last m :=
        fun h => ne ((finSuccAboveEquiv (Fin.last _)).injective
          (Sum.inl.inj (e.injective (h.trans out.symm))))
      obtain ⟨b,h⟩ := Fin.exists_castSucc_eq.mpr hn
      exact ⟨b,by rw [keep a ne,h]⟩
    · have hn : R a ≠ Fin.last m := by
        intro h
        cases e.injective (h.trans out.symm)
      obtain ⟨b,h⟩ := Fin.exists_castSucc_eq.mpr hn
      exact ⟨b,by rw [right,h]⟩
end HodgeAtoms
