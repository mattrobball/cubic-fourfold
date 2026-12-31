module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.hpiece
public noncomputable section
open CategoryTheory AlgebraicGeometry AlgebraicTopology.Singular TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces HodgeAtoms.Stack _root_.AlgebraicGeometry
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open scoped Classical

namespace HodgeAtoms


set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

local notation "Laur" => LaurentPolynomial ℂ
open Finset
/-- Sum the evaluations of ordered covers using the branch data indexed
only by stable arity-degree pairs. The coefficient counts the shape stabilizer. -/
theorem bigJFixed_hpiece_sum (Y F : SmoothProjectiveComplexVariety)
    {m₀ s n : ℕ} (e : effectiveNumericalCurveClasses F.over.hom)
    (d₀ : effectiveNumericalCurveClasses Y.over.hom)
    (σ : Fin m₀ → Fin s) (d : Fin s → ↥(effectiveNumericalCurveClasses Y.over.hom))
    (u : Fin n ↪ Fin s)
    (free : ∀ i, i ∉ Set.range u ↔ #{a | σ a = i} = 1 ∧ d i = 0)
    (stable : ∀ j, d (u j) ≠ 0 ∨ 3 ≤ #{a | σ a = u j} + 1) :
    let Param := {p : ℕ × ↥(effectiveNumericalCurveClasses Y.over.hom) // p.2 ≠ 0 ∨ 3 ≤ p.1 + 1}
    let pack := fun j => (⟨(#{a | σ a = u j},d (u j)),stable j⟩ : Param)
    ∀ (U : Param → Type) [∀ p, Fintype (U p)] {M : Type} [AddCommMonoid M]
      (g₀ : ↥(representedStableMapNumericalFiber F e) → M)
      (g : ∀ p, U p → M)
      (β : ↥(representedStableMapNumericalFiber Y d₀) → M),
    let T := ↥(representedStableMapNumericalFiber F e) × (∀ l, U (pack l))
    let I := ↥(representedStableMapNumericalFiber Y d₀)
    let count := (Finset.univ.filter fun τ : Equiv.Perm (Fin s) =>
      τ ∘ σ = σ ∧ d ∘ τ.symm = d).card
    ∀ (C : I → Type) [∀ i, Fintype (C i)] (piece : ∀ i, C i → T → Laur)
      (selected : ∀ i, C i → Prop) (fixed : ∀ i, C i → Laur),
    let glue := fun t : T => g₀ t.1 + ∑ j, g _ (t.2 j)
    let ok := fun (z t : T) (π : Equiv.Perm (Fin n)) =>
      (∀ a j, σ a = u j → π j = j) ∧ (∀ j, d (u (π j)) = d (u j)) ∧
      t.1 = z.1 ∧ ∀ j, HEq (t.2 j) (z.2 (π j))
    (∀ i c t, piece i c t ≠ 0 → selected i c ∧ glue t = β i) →
    (∀ i c, selected i c → ∃ z : T, glue z = β i ∧
      ∀ t : T, glue t = β i →
        bigJFixed_piece_data (Function.Embedding.subtype (ok z t)) (fixed i c) (piece i c t)) →
    (∑ i, ∑ c, if selected i c then (count : ℚ) • fixed i c else 0) =
      ∑ i, ∑ c, ∑ t, piece i c t := by
  intro Param pack U ft M inst g₀ g β
  let Data := Σ A : Type, Fintype A × (A → M)
  let B : Param → Data := fun p => ⟨U p, ft p, g p⟩
  let pad := fun (k : ℕ) (b : ↥(effectiveNumericalCurveClasses Y.over.hom)) =>
    if hs : b ≠ 0 ∨ 3 ≤ k + 1 then B ⟨(k,b),hs⟩ else (⟨Empty,inferInstance,Empty.elim⟩ : Data)
  let X := fun j => pad #{a | σ a = u j} (d (u j))
  have eq : (fun j => B (pack j)) = X := by
    funext j
    unfold X pad
    rw [dite_eq_left (stable j)]
  let Goal := fun (W : Fin n → Data) =>
    letI : ∀ l, Fintype (W l).1 := fun l => (W l).2.1
    let T := ↥(representedStableMapNumericalFiber F e) × (∀ l, (W l).1)
    let I := ↥(representedStableMapNumericalFiber Y d₀)
    let count := (Finset.univ.filter fun τ : Equiv.Perm (Fin s) =>
      τ ∘ σ = σ ∧ d ∘ τ.symm = d).card
    ∀ (C : I → Type) [∀ i, Fintype (C i)] (piece : ∀ i, C i → T → Laur)
      (selected : ∀ i, C i → Prop) (fixed : ∀ i, C i → Laur),
    let glue := fun t : T => g₀ t.1 + ∑ j, (W j).2.2 (t.2 j)
    let ok := fun (z t : T) (π : Equiv.Perm (Fin n)) =>
      (∀ a j, σ a = u j → π j = j) ∧ (∀ j, d (u (π j)) = d (u j)) ∧
      t.1 = z.1 ∧ ∀ j, HEq (t.2 j) (z.2 (π j))
    (∀ i c t, piece i c t ≠ 0 → selected i c ∧ glue t = β i) →
    (∀ i c, selected i c → ∃ z : T, glue z = β i ∧
      ∀ t : T, glue t = β i →
        bigJFixed_piece_data (Function.Embedding.subtype (ok z t)) (fixed i c) (piece i c t)) →
    (∑ i, ∑ c, if selected i c then (count : ℚ) • fixed i c else 0) =
      ∑ i, ∑ c, ∑ t, piece i c t
  change Goal (fun j => B (pack j))
  rw [eq]
  intro C fin piece selected fixed glue ok support charts
  let A₀ := fun k b => (pad k b).1
  let : ∀ k b, Fintype (A₀ k b) := fun k b => (pad k b).2.1
  have parts := bigJFixed_hpiece Y F e d₀ σ d u free A₀ g₀ (fun k b => (pad k b).2.2)
    β C piece selected fixed support charts
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun c _ => ?_
  rcases parts i c with ⟨hn, hz⟩ | ⟨hy, J, hJ, hc, h⟩
  · rw [ite_eq_right hn]
    exact (Finset.sum_eq_zero fun t _ => hz t).symm
  · rw [ite_eq_left hy, ← hc]
    exact (bigJFixed_tuple_virtual_degree (fixed i c) (piece i c) J h).symm

end HodgeAtoms
