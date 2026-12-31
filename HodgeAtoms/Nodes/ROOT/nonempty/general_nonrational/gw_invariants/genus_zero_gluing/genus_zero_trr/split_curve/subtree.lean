module

public import HodgeAtoms.Nodes.«def».stack_layer.genus_zero
public import TauCeti.AlgebraicGeometry.Curves.PointedPrestable.Basic
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.Basic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.split_curve.lines

/-! # The curve of a connected part of a tree of projective lines -/

public section
open AlgebraicGeometry CategoryTheory Limits TauCeti.AlgebraicGeometry
universe u
namespace HodgeAtoms.Stack

/-- **The curve of a connected part of a tree of projective lines.** In a tree of projective lines glued along
pairs of rational points, take the lines `i` with `P i` and the pairs `n` with `E n`, all joining such lines, and
suppose that these lines are connected by these pairs. Gluing them gives a prestable curve of genus zero with the
universal property of the quotient. A rational point of one of the lines that is not glued is a smooth point. -/
theorem exists_subtree_curve {K : Type u} [Field K] {m : ℕ} {N : Type u} [Finite N]
    (a b : N → Fin m) (p q : N → (Spec (.of K) ⟶ projectiveLine K))
    (hp : ∀ n, p n ≫ (projectiveLine K ↘ Spec (.of K)) = 𝟙 _)
    (hq : ∀ n, q n ≫ (projectiveLine K ↘ Spec (.of K)) = 𝟙 _)
    (haa : ∀ n n', a n = a n' → p n = p n' → n = n') (hbb : ∀ n n', b n = b n' → q n = q n' → n = n')
    (hab : ∀ n n', a n = b n' → p n ≠ q n')
    (htree : ∀ (κ : Type u) [Field κ] (v : N → κ), ∃ c : Fin m → κ, ∀ n, c (a n) - c (b n) = v n)
    (P : Fin m → Prop) (E : N → Prop) (hE : ∀ n, E n → P (a n) ∧ P (b n)) (r : Fin m) (hr : P r)
    (hconn : ∀ i, P i →
      Relation.ReflTransGen (fun c d => ∃ n, E n ∧ ((a n = c ∧ b n = d) ∨ (a n = d ∧ b n = c))) r i) :
    ∃ (C : Scheme.{u}) (π : C ⟶ Spec (.of K)) (_ : PrestableFamily π) (ι : ∀ i, P i → (projectiveLine K ⟶ C)),
      GenusZero π ∧ (∀ i h, ι i h ≫ π = projectiveLine K ↘ Spec (.of K)) ∧
      (∀ n, E n → ∀ h h', p n ≫ ι (a n) h = q n ≫ ι (b n) h') ∧
      (∀ (Z : Scheme.{u}) (f g : C ⟶ Z), (∀ i h, ι i h ≫ f = ι i h ≫ g) → f = g) ∧
      (∀ (Z : Scheme.{u}) (f : ∀ i, P i → (projectiveLine K ⟶ Z)),
        (∀ n, E n → ∀ h h', p n ≫ f (a n) h = q n ≫ f (b n) h') → ∃ φ : C ⟶ Z, ∀ i h, ι i h ≫ φ = f i h) ∧
      ∀ [LocallyOfFinitePresentation π] (i : Fin m) (h : P i) (s : Spec (.of K) ⟶ projectiveLine K),
        s ≫ (projectiveLine K ↘ Spec (.of K)) = 𝟙 _ → (∀ n, E n → a n = i → s ≠ p n) →
        (∀ n, E n → b n = i → s ≠ q n) → Set.range (s ≫ ι i h) ⊆ π.smoothLocus := by
  classical
  let e : {i // P i} ≃ Fin (Fintype.card {i // P i}) := Fintype.equivFin _
  let a' : {n // E n} → Fin (Fintype.card {i // P i}) := fun n => e ⟨a n.1, (hE n.1 n.2).1⟩
  let b' : {n // E n} → Fin (Fintype.card {i // P i}) := fun n => e ⟨b n.1, (hE n.1 n.2).2⟩
  have hea : ∀ (n : {n // E n}) (i : {i // P i}), a' n = e i ↔ a n.1 = i.1 := fun n i =>
    e.injective.eq_iff.trans Subtype.ext_iff
  have heb : ∀ (n : {n // E n}) (i : {i // P i}), b' n = e i ↔ b n.1 = i.1 := fun n i =>
    e.injective.eq_iff.trans Subtype.ext_iff
  let R : Fin (Fintype.card {i // P i}) → Fin (Fintype.card {i // P i}) → Prop :=
    fun c d => ∃ n, (a' n = c ∧ b' n = d) ∨ (a' n = d ∧ b' n = c)
  have hroot : ∀ i (h : P i), Relation.ReflTransGen R (e ⟨r, hr⟩) (e ⟨i, h⟩) := by
    intro i h
    have key : ∀ i, Relation.ReflTransGen
        (fun c d => ∃ n, E n ∧ ((a n = c ∧ b n = d) ∨ (a n = d ∧ b n = c))) r i →
        ∀ h : P i, Relation.ReflTransGen R (e ⟨r, hr⟩) (e ⟨i, h⟩) := by
      intro i hi
      induction hi with
      | refl => exact fun _ => .refl
      | tail _ hstep ih =>
        obtain ⟨n, hn, h'⟩ := hstep
        intro hd
        rcases h' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact (ih (hE n hn).1).tail ⟨⟨n, hn⟩, Or.inl ⟨rfl, rfl⟩⟩
        · exact (ih (hE n hn).2).tail ⟨⟨n, hn⟩, Or.inr ⟨rfl, rfl⟩⟩
    exact key i (hconn i h) h
  have hsymm : ∀ {c d}, Relation.ReflTransGen R c d → Relation.ReflTransGen R d c := by
    intro c d h
    have : Std.Symm R := ⟨by
      rintro _ _ ⟨n, h⟩
      exact ⟨n, h.symm⟩⟩
    exact Relation.ReflTransGen.stdSymm.symm _ _ h
  obtain ⟨C, π, hC, ι, hg, hπ, hid, hu, hd, hs⟩ := exists_glued_lines ⟨e ⟨r, hr⟩⟩ a' b'
    (fun n => p n.1) (fun n => q n.1) (fun n => hp n.1) (fun n => hq n.1)
    (fun n n' h h' => Subtype.ext (haa n.1 n'.1 ((hea n _).mp h) h'))
    (fun n n' h h' => Subtype.ext (hbb n.1 n'.1 ((heb n _).mp h) h'))
    (fun n n' h => hab n.1 n'.1 ((hea n _).mp h))
    (fun i j => by
      obtain ⟨i, rfl⟩ := e.surjective i
      obtain ⟨j, rfl⟩ := e.surjective j
      exact (hsymm (hroot i.1 i.2)).trans (hroot j.1 j.2))
    (fun κ _ v => by
      obtain ⟨c, hc⟩ := htree κ (fun n => if h : E n then v ⟨n, h⟩ else 0)
      refine ⟨fun i => c (e.symm i).1, fun n => ?_⟩
      have h := hc n.1
      rw [dite_eq_left n.2] at h
      simpa only [a', b', Equiv.symm_apply_apply] using h)
  refine ⟨C, π, hC, fun i h => ι (e ⟨i, h⟩), hg, fun i h => hπ _, fun n hn _ _ => hid ⟨n, hn⟩, ?_, ?_, ?_⟩
  · intro Z f g h
    refine hu Z f g fun i => ?_
    obtain ⟨i, rfl⟩ := e.surjective i
    exact h i.1 i.2
  · intro Z f h
    obtain ⟨φ, hφ⟩ := hd Z (fun i => f (e.symm i).1 (e.symm i).2) (fun n => by
      have h' : ∀ (x y : {i // P i}), a n.1 = x.1 → b n.1 = y.1 →
          p n.1 ≫ f x.1 x.2 = q n.1 ≫ f y.1 y.2 := by
        rintro ⟨x, hx⟩ ⟨y, hy⟩ rfl rfl
        exact h n.1 n.2 _ _
      exact h' _ _ (by simp only [a', Equiv.symm_apply_apply]) (by simp only [b', Equiv.symm_apply_apply]))
    refine ⟨φ, fun i h => (hφ _).trans ?_⟩
    have h' : ∀ x : {i // P i}, x = ⟨i, h⟩ → f x.1 x.2 = f i h := by
      rintro _ rfl
      rfl
    exact h' _ (e.symm_apply_apply _)
  · intro _ i h s hs' h1 h2
    exact hs (e ⟨i, h⟩) s hs' (fun n hn => h1 n.1 n.2 ((hea n _).mp hn)) (fun n hn => h2 n.1 n.2 ((heb n _).mp hn))

end HodgeAtoms.Stack
