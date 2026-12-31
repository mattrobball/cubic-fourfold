module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.glued
public import HodgeAtoms.Nodes.«def».stack_layer.genus_zero
public import TauCeti.AlgebraicGeometry.Curves.StableMaps.Stable.Basic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.star

public section
open CategoryTheory Limits AlgebraicGeometry TauCeti.AlgebraicGeometry
namespace HodgeAtoms

/-- Two genus-zero maps with the same value at one mark of each can be glued there. The glued
map has genus zero, and is stable exactly when both pieces are. -/
theorem oneNodeGluing_exists {V S : Scheme.{0}} {q : V ⟶ S} [LocallyOfFiniteType q] {n₁ n₂ k : ℕ}
    (i₁ : Fin n₁) (i₂ : Fin n₂) (e : OneNodeMarks i₁ i₂ ≃ Fin k)
    (A : PrestableMap q n₁) (B : PrestableMap q n₂)
    (hA : Stack.GenusZero A.curve.toBase) (hB : Stack.GenusZero B.curve.toBase)
    (h : A.ev i₁ = B.ev i₂) :
    ∃ G : PrestableMap q k, Stack.GenusZero G.curve.toBase ∧
      (G.IsStableMap ↔ A.IsStableMap ∧ B.IsStableMap) ∧
      ∃ (a : A.curve.total ⟶ G.curve.total) (b : B.curve.total ⟶ G.curve.total),
        IsPushout (A.curve.marking i₁) (B.curve.marking i₂) a b ∧
        (a ≫ G.curve.toBase = A.curve.toBase ∧ b ≫ G.curve.toBase = B.curve.toBase) ∧
        (a ≫ G.map = A.map ∧ b ≫ G.map = B.map) ∧
        (∀ t : {t // t ≠ i₁}, A.curve.marking t.1 ≫ a = G.curve.marking (e (.inl t))) ∧
        ∀ t : {t // t ≠ i₂}, B.curve.marking t.1 ≫ b = G.curve.marking (e (.inr t)) := by
  have h01 : (0 : Fin 2) ≠ 1 := by decide
  let m : Fin 2 → ℕ := Fin.cons n₁ (fun _ => n₂)
  let F : ∀ i, PrestableMap q (m i) := Fin.cons A (fun _ => B)
  let node : (Σ i, Fin (m i)) → Prop := fun x => x = ⟨0, i₁⟩ ∨ x = ⟨1, i₂⟩
  let lab : OneNodeMarks i₁ i₂ → Σ i, Fin (m i) :=
    Sum.elim (fun t => ⟨0, t.1⟩) (fun t => ⟨1, t.1⟩)
  obtain ⟨G, ι, hg, hs, -, hm, hn, hl, -, hu, -⟩ := bigJFixed_star (n := 1) (k := k) F
    (Fin.cases hA (fun _ => hB)) ⟨fun _ => i₁, fun _ _ _ => Subsingleton.elim _ _⟩ (fun _ => i₂)
    (fun _ => h) (fun j => (lab (e.symm j)).1) (fun j => (lab (e.symm j)).2)
    (by
      intro j l hj
      apply e.symm.injective
      have hj : lab (e.symm j) = lab (e.symm l) := hj
      revert hj
      rcases e.symm j with t | t <;> rcases e.symm l with t' | t' <;> intro hj
      · exact congrArg Sum.inl (Subtype.ext (eq_of_heq (Sigma.mk.inj hj).2))
      · exact absurd (congrArg Sigma.fst hj) h01
      · exact absurd (congrArg Sigma.fst hj) h01.symm
      · exact congrArg Sum.inr (Subtype.ext (eq_of_heq (Sigma.mk.inj hj).2)))
    (by
      intro j w
      change lab (e.symm j) ≠ ⟨0, i₁⟩
      rcases e.symm j with t | t <;> intro hj
      · exact t.2 (eq_of_heq (Sigma.mk.inj hj).2)
      · exact absurd (congrArg Sigma.fst hj) h01.symm)
    (by
      intro j w
      obtain rfl : w = 0 := Subsingleton.elim _ _
      change lab (e.symm j) ≠ ⟨1, i₂⟩
      rcases e.symm j with t | t <;> intro hj
      · exact absurd (congrArg Sigma.fst hj) h01
      · exact t.2 (eq_of_heq (Sigma.mk.inj hj).2))
    (by
      intro i
      refine Fin.cases ?_ (fun l => ?_) i
      · intro y
        by_cases hy : y = i₁
        · exact Or.inr (Or.inl ⟨0, by rw [hy]; rfl⟩)
        · refine Or.inl ⟨e (.inl ⟨y, hy⟩), ?_⟩
          exact congrArg lab (e.symm_apply_apply (.inl ⟨y, hy⟩)).symm
      · obtain rfl : l = 0 := Subsingleton.elim _ _
        intro y
        by_cases hy : y = i₂
        · exact Or.inr (Or.inr ⟨0, by rw [hy]⟩)
        · refine Or.inl ⟨e (.inr ⟨y, hy⟩), ?_⟩
          exact congrArg lab (e.symm_apply_apply (.inr ⟨y, hy⟩)).symm)
  have mark (x : OneNodeMarks i₁ i₂) :
      (F (lab x).1).curve.marking (lab x).2 ≫ ι (lab x).1 = G.curve.marking (e x) := by
    have := hl (e x)
    rwa [e.symm_apply_apply] at this
  have base (i) : ι i ≫ G.curve.toBase = (F i).curve.toBase := by
    rw [← G.w, ← Category.assoc, hm, (F i).w]
  refine ⟨G, hg, hs.trans ⟨fun H => ⟨H 0, H 1⟩, fun H => Fin.cases H.1 (fun _ => H.2)⟩, ι 0, ι 1,
    ?_, ⟨base 0, base 1⟩, ⟨hm 0, hm 1⟩, fun t => mark (.inl t), fun t => mark (.inr t)⟩
  refine ⟨⟨hn 0⟩, ⟨PushoutCocone.IsColimit.mk _
    (fun s => (hu s.pt (Fin.cons s.inl (fun _ => s.inr)) (fun _ => s.condition)).choose)
    (fun s => (hu s.pt (Fin.cons s.inl (fun _ => s.inr)) (fun _ => s.condition)).choose_spec.1 0)
    (fun s => (hu s.pt (Fin.cons s.inl (fun _ => s.inr)) (fun _ => s.condition)).choose_spec.1 1)
    (fun s b h0 h1 => (hu s.pt (Fin.cons s.inl (fun _ => s.inr)) (fun _ => s.condition)).choose_spec.2
      b (Fin.cases h0 (fun l => by obtain rfl : l = 0 := Subsingleton.elim _ _; exact h1)))⟩⟩

end HodgeAtoms
