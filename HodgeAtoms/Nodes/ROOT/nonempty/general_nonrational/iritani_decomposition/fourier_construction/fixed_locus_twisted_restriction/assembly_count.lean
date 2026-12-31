module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.assembly_rows
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.card_sum

public noncomputable section
open AlgebraicGeometry CategoryTheory AlgebraicTopology.Singular TauCeti.AlgebraicGeometry
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open Finset
open scoped Classical

namespace HodgeAtoms.BigJAssembly

set_option cleanup.letToHave false

local notation "Laur" => LaurentPolynomial ℂ

private theorem selectGeom {I : Type} [Fintype I] (C : I → Type) [∀ i, Fintype (C i)]
    (sel geom : ∀ i, C i → Prop) (fixed : ∀ i, C i → Laur)
    (incl : ∀ i c, sel i c → geom i c)
    (zero : ∀ i c, geom i c → ¬ sel i c → fixed i c = 0) (count : ℕ) :
    (∑ i, ∑ c, if sel i c then (count : ℚ) • fixed i c else 0) =
    (∑ i, ∑ c, if geom i c then (count : ℚ) • fixed i c else 0) := by
  refine sum_congr rfl fun i _ => sum_congr rfl fun c _ => ?_
  by_cases h : sel i c
  · rw [ite_eq_left h,ite_eq_left (incl i c h)]
  rw [ite_eq_right h]
  split
  · next g => rw [zero i c g h, smul_zero]
  · rfl


private theorem recard {A : Type} (f g : Fintype A) {v x : Laur}
    (h : v = (@Fintype.card A f : ℚ) • x) : v = (@Fintype.card A g : ℚ) • x := by
  rw [Subsingleton.elim g f]
  exact h



/-- Count the ordered matching on the selected fixed components. Extra geometric components have zero class, and the chart multiplicity is the stabilizer cardinal. -/
theorem fromPieces
    (Y F : SmoothProjectiveComplexVariety)
    {m₀ s n : ℕ} (e : effectiveNumericalCurveClasses F.over.hom)
    (d₀ : effectiveNumericalCurveClasses Y.over.hom)
    (σ : Fin m₀ → Fin s) (d : Fin s → ↥(effectiveNumericalCurveClasses Y.over.hom))
    (u : Fin n ↪ Fin s)
    (free : ∀ i, i ∉ Set.range u ↔ #{a | σ a = i} = 1 ∧ d i = 0)
    (stable : ∀ j, d (u j) ≠ 0 ∨ 3 ≤ #{a | σ a = u j} + 1) :
    let Param := {p : ℕ × ↥(effectiveNumericalCurveClasses Y.over.hom) // p.2 ≠ 0 ∨ 3 ≤ p.1 + 1}
    let pack := fun j => (⟨(#{a | σ a = u j},d (u j)),stable j⟩ : Param)
    ∀ (U : Param → Type) [∀ p, Fintype (U p)]
      (g₀ : ↥(representedStableMapNumericalFiber F e) → IntegralSingularHomology 2 (ComplexPoint Y.over))
      (g : ∀ p, U p → IntegralSingularHomology 2 (ComplexPoint Y.over)),
    let Tup := ↥(representedStableMapNumericalFiber F e) × (∀ l, U (pack l))
    let I := ↥(representedStableMapNumericalFiber Y d₀)
    let count := (Finset.univ.filter fun τ : Equiv.Perm (Fin s) =>
      τ ∘ σ = σ ∧ d ∘ τ.symm = d).card
    ∀ (C : I → Type) [∀ i, Fintype (C i)]
      (selected : ∀ i, C i → Prop) (fixed : ∀ i, C i → Laur)
      (k₀ : Fin s → ℕ) (j : ℕ) (slots : Finset (Fin s)) (ev : Tup → (Fin s → ℕ) → Laur),
    let glue := fun t : Tup => g₀ t.1 + ∑ j, g _ (t.2 j)
    let ok := fun (z t : Tup) (π : Equiv.Perm (Fin n)) =>
      (∀ a j, σ a = u j → π j = j) ∧ (∀ j, d (u (π j)) = d (u j)) ∧
      t.1 = z.1 ∧ ∀ j, HEq (t.2 j) (z.2 (π j))
    Nonempty (Matching ⟨Y,d₀,C,selected,fixed,n,s,slots,k₀,j,Tup,ev,glue,ok⟩) →
    (∑ i, ∑ c, if selected i c then (count : ℚ) • fixed i c else 0) =
      ∑ t, ∑ᶠ w, ev t w := by
  intro Param pack U ft g₀ g Tuple I count C fin selected fixed k₀ j slots ev glue ok
  rintro ⟨W⟩
  let r : Request := ⟨Y,d₀,C,selected,fixed,n,s,slots,k₀,j,Tuple,ev,glue,ok⟩
  obtain ⟨piece,sum,supp,chart⟩ := @orderedPieces r W (inferInstanceAs (Fintype Tuple)) fin
  let row := @Matching.row r W
  with_reducible_and_instances
    refine Eq.trans (selectGeom C selected (fun i => (row i).geom) fixed (fun i => (row i).incl) (fun i => (row i).zero) count)
      (Eq.trans (bigJFixed_card_sum Y F e d₀ σ d u free stable U g₀
        g (fun a => a.val.2) C piece (fun i => (row i).geom) fixed supp ?_) sum)
  intro i c h
  obtain ⟨z,hz,hc⟩ := chart i c h
  refine ⟨z,hz,fun t ht => ?_⟩
  exact recard _ _ (hc t ht)

end HodgeAtoms.BigJAssembly
