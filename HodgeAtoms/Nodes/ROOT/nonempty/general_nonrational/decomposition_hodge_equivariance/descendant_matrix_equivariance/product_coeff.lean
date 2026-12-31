module

public import Mathlib.Data.Matrix.Basic
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Data.Finsupp.Weight
public import Mathlib.Data.Finset.Sort
public import Mathlib.Algebra.Order.Antidiag.Finsupp
public import TauCeti.RingTheory.SuperMvPowerSeries.Basic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.descendant_matrix_equivariance.pair_variables
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.descendant_matrix_equivariance.sorted_span
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.descendant_matrix_equivariance.homogeneous_pair
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.descendant_matrix_equivariance.sorted_coeff
import Mathlib.Algebra.Algebra.Prod

public section
namespace HodgeAtoms
open TauCeti SuperMvPowerSeries

/-- Linear substitution commutes with extracting a coefficient of an ordered
product of homogeneous blocks. Each block has its own fixed total degree. -/
theorem ordered_homogeneous_products_linear_coeff
    {K B : Type} [Fintype K] [LinearOrder K] (p : K → ZMod 2)
    (U : Matrix K K ℂ) (hU : ∀ i j, U i j ≠ 0 → p i = p j)
    (a b : B → (K →₀ ℕ) → ℂ) (d : B → ℕ) (bs : List B) (m : K →₀ ℕ) :
    let s := fun k => Finset.finsuppAntidiag (Finset.univ : Finset K) k
    let Y := fun i => ∑ j, U i j • X p (AlgHom.id ℂ ℂ) j
    let L := fun n : K →₀ ℕ => (n.support.sort.map fun i => Y i ^ n i).prod
    let H := fun (f : B → (K →₀ ℕ) → ℂ) (t : B) =>
      ∑ u ∈ s (d t), f t u • monomial p (AlgHom.id ℂ ℂ) u 1
    (∀ t u, b t u = ∑ v ∈ s u.degree, (L v).coeff u * a t v) →
    (bs.map (H b)).prod.coeff m =
      ∑ n ∈ s m.degree, (L n).coeff m * (bs.map (H a)).prod.coeff n := by
  classical
  intro s Y L H h
  let V := fun i => (X p (AlgHom.id ℂ ℂ) i, Y i)
  let M := Submodule.span ℂ (Set.range (fun n : K →₀ ℕ =>
      (n.support.sort.map fun i => V i ^ n i).prod))
  obtain ⟨hcomm, hsq⟩ := supercommute_linear_variable_pairs p U hU
  have hmem (t : B) : (H a t, H b t) ∈ M := by
    refine homogeneous_pair_mem_sortedProd_span p U (a t) (b t) (d t) ?_
    intro u hu
    have hd : u.degree = d t := (Finset.mem_finsuppAntidiag'.mp hu).1
    exact hd ▸ h t u
  have hbs : ((bs.map (H a)).prod, (bs.map (H b)).prod) ∈ M := by
    induction bs with
    | nil =>
      have h1 : (1 : SuperMvPowerSeries p (AlgHom.id ℂ ℂ) ×
          SuperMvPowerSeries p (AlgHom.id ℂ ℂ)) ∈ M := by
        refine Submodule.subset_span ⟨0, ?_⟩
        simp
      exact h1
    | cons t ts ih =>
      rw [List.map_cons, List.prod_cons, List.map_cons, List.prod_cons]
      exact mul_mem_sortedProd_span (p := p) V hcomm (H a t, H b t)
        ((ts.map (H a)).prod, (ts.map (H b)).prod) (hmem t) ih
  exact coeff_of_mem_sortedProd_pair_span p U ((bs.map (H a)).prod, (bs.map (H b)).prod) m hsq hbs

end HodgeAtoms
