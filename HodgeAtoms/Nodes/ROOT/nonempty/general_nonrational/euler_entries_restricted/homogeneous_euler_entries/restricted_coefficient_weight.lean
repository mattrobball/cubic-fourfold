module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.euler_entries_restricted.homogeneous_euler_entries.numerical_correlator_degree
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.euler_operator.restricted_product_value
import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.numerical_tangent_first_chern_degree
import Mathlib.Algebra.Group.Action.Sigma
import Mathlib.CategoryTheory.Sigma.Basic
import Mathlib.Data.Sigma.Interval
import TauCeti.Topology.Separation.Sigma

@[expose] public section

open AlgebraicGeometry AlgebraicTopology CategoryTheory
open scoped Classical DirectSum
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes

namespace HodgeAtoms

/-- A nonzero coefficient of the restricted correlator on homogeneous external classes of degrees
`a, b, c`, with bulk classes `ψ_r` of degree `2 k_r`, has weight `a + b + c - 2 N`. -/
theorem restrictedProductCoefficient_weight
    (Y : SmoothProjectiveComplexVariety) (N : ℕ) [SmoothOfRelativeDimension N Y.structureMap]
    (s m : ℕ)
    (ψ : Fin (s + 1) → ⨁ r : ℕ, ↥((TopCat.of (ComplexPoint Y.over)).singularCohomology
      (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) r))
    (k : {i : Fin (s + 1) // m < i.val} → ℕ)
    (hψ : ∀ i : {i : Fin (s + 1) // m < i.val}, ∃ x, ψ i.1 = DirectSum.of
      (fun r => ↥((TopCat.of (ComplexPoint Y.over)).singularCohomology
        (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) r)) (2 * k i) x)
    (δ : effectiveNumericalCurveClasses Y.structureMap)
    (a b c : ℕ)
    (α : ↥((TopCat.of (ComplexPoint Y.over)).singularCohomology
      (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) a))
    (β : ↥((TopCat.of (ComplexPoint Y.over)).singularCohomology
      (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) b))
    (γ : ↥((TopCat.of (ComplexPoint Y.over)).singularCohomology
      (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) c))
    (ex : Option {i : Fin (s + 1) // m < i.val} →₀ ℕ)
    (hne : restrictedProductCoefficient Y s m ψ δ (DirectSum.of _ a α) (DirectSum.of _ b β)
      (DirectSum.of _ c γ) ex ≠ 0) :
    letI : IsProper (Y.over.left ↘ Spec (.of ℂ)) := inferInstanceAs (IsProper Y.structureMap)
    letI : SmoothOfRelativeDimension N (Y.over.left ↘ Spec (.of ℂ)) :=
      inferInstanceAs (SmoothOfRelativeDimension N Y.structureMap)
    2 * numericalTangentFirstChernDegree (k := ℂ) (X := Y.over.left) N δ + 2 * (ex none : ℤ) +
      ∑ r, (2 - 2 * (k r : ℤ)) * (ex (some r) : ℤ) = (a : ℤ) + b + c - 2 * N := by
  let : IsProper (Y.over.left ↘ Spec (.of ℂ)) := inferInstanceAs (IsProper Y.structureMap)
  let : Smooth (Y.over.left ↘ Spec (.of ℂ)) := inferInstanceAs (Smooth Y.structureMap)
  let : SmoothOfRelativeDimension N (Y.over.left ↘ Spec (.of ℂ)) :=
    inferInstanceAs (SmoothOfRelativeDimension N Y.structureMap)
  let HC : ℕ → Type := fun r => ↥((TopCat.of (ComplexPoint Y.over)).singularCohomology
    (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) r)
  let f : (Σ r, HC r) → ⨁ r, HC r := fun p => DirectSum.of HC p.1 p.2
  let q := numericalTangentFirstChernDegree (k := ℂ) (X := Y.over.left) N δ
  have aux : ∀ (bs : List (⨁ r, HC r)) (pl : List (Σ r, HC r)), bs = pl.map f →
      numericalPrimaryCorrelator Y (3 + bs.length) δ
        (Fin.append ![DirectSum.of HC a α, DirectSum.of HC b β, DirectSum.of HC c γ] bs.get) ≠ 0 →
      ((a + b + c + (pl.map Sigma.fst).sum : ℕ) : ℤ) =
        2 * ((N : ℤ) + q + ((3 + pl.length : ℕ) : ℤ) - 3) := by
    rintro _ pl rfl hcorr
    have hlen : (pl.map f).length = pl.length := List.length_map _
    let D : Fin (3 + (pl.map f).length) → ℕ :=
      Fin.append ![a, b, c] (fun i => (pl.get (i.cast hlen)).1)
    have hv : ∀ t, ∃ x : HC (D t),
        (Fin.append ![DirectSum.of HC a α, DirectSum.of HC b β, DirectSum.of HC c γ]
          (pl.map f).get) t = DirectSum.of HC (D t) x := by
      intro t
      refine Fin.addCases (fun i => ?_) (fun i => ?_) t
      · have hD : D (Fin.castAdd _ i) = ![a, b, c] i := by simp [D]
        rw [hD]
        fin_cases i
        · exact ⟨α, by simp only [Fin.append_left]; rfl⟩
        · exact ⟨β, by simp only [Fin.append_left]; rfl⟩
        · exact ⟨γ, by simp only [Fin.append_left]; rfl⟩
      · have hD : D (Fin.natAdd 3 i) = (pl.get (i.cast hlen)).1 := by simp [D]
        rw [hD]
        refine ⟨(pl.get (i.cast hlen)).2, ?_⟩
        simp [f]
    choose A hA using hv
    rw [show (Fin.append ![DirectSum.of HC a α, DirectSum.of HC b β, DirectSum.of HC c γ]
        (pl.map f).get) = fun t => DirectSum.of HC (D t) (A t) from funext hA] at hcorr
    have hdim := numericalPrimaryCorrelator_degree Y N _ δ D A hcorr
    have hsum : (∑ t, D t) = a + b + c + (pl.map Sigma.fst).sum := by
      have hright : ∑ i : Fin (pl.map f).length, (pl.get (i.cast hlen)).1 =
          (pl.map Sigma.fst).sum := by
        refine (Fintype.sum_equiv (finCongr hlen) _ (fun i => (pl.get i).1)
          (fun _ => rfl)).trans ?_
        simp
      rw [Fin.sum_univ_add]
      simp only [D, Fin.append_left, Fin.append_right, hright]
      simp [Fin.sum_univ_three]
    rw [hsum] at hdim
    simpa [q] using hdim
  have hne' := hne
  unfold restrictedProductCoefficient at hne'
  have hnum := (div_ne_zero_iff.mp hne').1
  choose x hx using hψ
  let vars : List {i : Fin (s + 1) // m < i.val} :=
    (Finset.univ : Finset {i : Fin (s + 1) // m < i.val}).sort (· ≤ ·)
  let unitHC : HC 0 := (TopCat.of (ComplexPoint Y.over)).singularCohomologyZeroOne (k := ℂ)
  let pl : List (Σ r, HC r) := List.replicate (ex none) ⟨0, unitHC⟩ ++
    vars.flatMap (fun i => List.replicate (ex (some i)) ⟨2 * k i, x i⟩)
  have hbs : List.replicate (ex none) (DirectSum.of HC 0 unitHC) ++
      vars.flatMap (fun i => List.replicate (ex (some i)) (ψ i.val)) = pl.map f := by
    have hflat : ∀ vs : List {i : Fin (s + 1) // m < i.val},
        vs.flatMap (fun i => List.replicate (ex (some i)) (ψ i.val)) =
          (vs.flatMap (fun i => List.replicate (ex (some i))
            (⟨2 * k i, x i⟩ : Σ r, HC r))).map f := by
      intro vs
      induction vs with
      | nil => rfl
      | cons v vs ih =>
        simp only [List.flatMap_cons, List.map_append, List.map_replicate, ← ih]
        rw [hx v]
    simp only [pl, List.map_append, List.map_replicate, ← hflat]
    rfl
  have hmain := aux _ pl hbs hnum
  have hfst : ∀ vs : List {i : Fin (s + 1) // m < i.val},
      ((vs.flatMap (fun i => List.replicate (ex (some i))
        (⟨2 * k i, x i⟩ : Σ r, HC r))).map Sigma.fst).sum =
        (vs.map fun i => ex (some i) * (2 * k i)).sum := by
    intro vs
    induction vs with
    | nil => simp
    | cons v vs ih => simp [List.flatMap_cons, ih]
  have hlen : ∀ vs : List {i : Fin (s + 1) // m < i.val},
      (vs.flatMap (fun i => List.replicate (ex (some i))
        (⟨2 * k i, x i⟩ : Σ r, HC r))).length = (vs.map fun i => ex (some i)).sum := by
    intro vs
    induction vs with
    | nil => simp
    | cons v vs ih => simp [List.flatMap_cons, ih]
  have hvars : ∀ g : {i : Fin (s + 1) // m < i.val} → ℕ, (vars.map g).sum = ∑ i, g i := by
    intro g
    exact (((Finset.sort_perm_toList _ _).map g).sum_eq).trans (Finset.sum_map_toList _ g)
  have hS1 : (pl.map Sigma.fst).sum = ∑ i, ex (some i) * (2 * k i) := by
    simp [pl, hfst, hvars]
  have hS2 : pl.length = ex none + ∑ i, ex (some i) := by
    simp [pl, hlen, hvars]
  rw [hS1, hS2] at hmain
  have hdiff : ∑ r, (2 - 2 * (k r : ℤ)) * (ex (some r) : ℤ) =
      2 * ((∑ i, ex (some i) : ℕ) : ℤ) - ((∑ i, ex (some i) * (2 * k i) : ℕ) : ℤ) := by
    push_cast
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun _ _ => by ring
  rw [hdiff]
  push_cast at hmain ⊢
  change _ = _ at hmain
  linarith

end HodgeAtoms
