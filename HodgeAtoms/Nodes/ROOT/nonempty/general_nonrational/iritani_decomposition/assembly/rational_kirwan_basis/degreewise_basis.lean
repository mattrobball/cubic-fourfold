module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.euler_restrictions.coefficient_equivariance.betti_comparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.euler_operator.restricted_product.complex_betti_transport_public.complexBettiToTauCeti
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.tate_twist_same_action.componentwise_betti_hodge_facts

public import Other.AlgebraicTopology.Singular.CohomologyZero
public import Other.AlgebraicGeometry.ComplexPoint.ProjectiveConnected
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing.topological_duality.analytic_manifold_orientation_fundamental_class.complex_points_connected

public import Mathlib.Algebra.DirectSum.Basic
public import Mathlib.Algebra.DirectSum.Module
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.LinearAlgebra.Dimension.Finite
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Dimension.Free
public import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.LinearAlgebra.LinearIndependent.Basic

public section

open AlgebraicGeometry AlgebraicTopology CategoryTheory
open scoped DirectSum TensorProduct

namespace HodgeAtoms

/-- A finite-dimensional `ℕ`-graded vector space `⨁ n, V n` over a field `F` has a basis in
each degree whose index types are finite together (only finitely many degrees are nonzero), and
the degree-zero basis can be chosen to contain a given nonzero vector `u : V 0`. The index
types all have the form `Fin (finrank F (V q))`, hence lie in `Type`. -/
theorem exists_degreewise_basis_of_ne_zero
    {F : Type*} [Field F] {V : ℕ → Type*} [∀ n, AddCommGroup (V n)] [∀ n, Module F (V n)]
    [FiniteDimensional F (DirectSum ℕ V)]
    (u : V 0) (hu : u ≠ 0) :
    ∃ (ι : ℕ → Type)
      (β : ∀ q, Module.Basis (ι q) F (V q))
      (i₀ : ι 0), β 0 i₀ = u ∧ Finite (Σ q, ι q) := by
  classical
  have hfd : ∀ n, FiniteDimensional F (V n) := fun n =>
    Module.Finite.of_injective (DirectSum.lof F ℕ V n) (DirectSum.of_injective n)
  -- Only finitely many degrees carry a nonzero vector.
  have hfin_supp : ∃ Nset : Finset ℕ, ∀ n ∉ Nset, ∀ x : V n, x = 0 := by
    let bH := Module.finBasis F (DirectSum ℕ V)
    refine ⟨Finset.univ.biUnion (fun i => (bH i).support), ?_⟩
    intro n hn x
    have hx_mem : DirectSum.of V n x =
        ∑ i, bH.repr (DirectSum.of V n x) i • bH i := (bH.sum_repr _).symm
    have hcomp := congrArg (DirectSum.component F ℕ V n) hx_mem
    simp only [map_sum, map_smul] at hcomp
    change (DirectSum.of V n x) n = ∑ i, bH.repr (DirectSum.of V n x) i • (bH i) n at hcomp
    rw [DirectSum.of_eq_same] at hcomp
    rw [hcomp]
    refine Finset.sum_eq_zero fun i _ => ?_
    have hi : n ∉ (bH i).support := fun hmem =>
      hn (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hmem⟩)
    rw [DFinsupp.notMem_support_iff.mp hi, smul_zero]
  obtain ⟨Nset, hNset⟩ := hfin_supp
  have hfin0 : ∀ n ∉ Nset, Module.finrank F (V n) = 0 := by
    intro n hn
    haveI : FiniteDimensional F (V n) := hfd n
    exact (finrank_zero_iff_forall_zero).mpr (hNset n hn)
  -- Degree zero: extend the nonzero vector to a basis, indexed by a finite set, then reindex
  -- the extended basis onto `Fin (finrank F (V 0))`.
  have hli : LinearIndepOn F id ({u} : Set (V 0)) := (linearIndepOn_singleton_iff F).mpr hu
  let bExt := Module.Basis.extend hli
  have hfinite_ext : Finite (hli.extend (Set.subset_univ {u})) :=
    Module.Basis.finite_index_of_rank_lt_aleph0 bExt (Module.rank_lt_aleph0 F (V 0))
  letI : Fintype (hli.extend (Set.subset_univ {u})) := Fintype.ofFinite _
  have hcard : Fintype.card (hli.extend (Set.subset_univ {u})) = Module.finrank F (V 0) :=
    (Module.finrank_eq_card_basis bExt).symm
  let e0 : hli.extend (Set.subset_univ {u}) ≃ Fin (Module.finrank F (V 0)) :=
    Fintype.equivFinOfCardEq hcard
  let b0 : Module.Basis (Fin (Module.finrank F (V 0))) F (V 0) := bExt.reindex e0
  let uext : hli.extend (Set.subset_univ {u}) :=
    ⟨u, Module.Basis.subset_extend hli (Set.mem_singleton u)⟩
  let i₀ : Fin (Module.finrank F (V 0)) := e0 uext
  have hb0_i₀ : b0 i₀ = u := by
    have hre : b0 i₀ = bExt uext := by
      rw [Module.Basis.reindex_apply]
      congr 1
      exact e0.symm_apply_apply uext
    rw [hre]
    exact Module.Basis.extend_apply_self hli uext
  -- All degrees, with one basis each, indexed by `Fin (finrank F (V q))`.
  let β : ∀ q, Module.Basis (Fin (Module.finrank F (V q))) F (V q) := fun q =>
    Nat.casesOn q (motive := fun q => Module.Basis (Fin (Module.finrank F (V q))) F (V q)) b0
      (fun n => Module.finBasis F (V (n + 1)))
  have hβ0 : β 0 = b0 := rfl
  have hmem : ∀ q : ℕ, Fin (Module.finrank F (V q)) → q ∈ Nset := by
    intro q i
    by_contra hq
    rw [hfin0 q hq] at i
    exact Fin.elim0 i
  have hfinite_sub : Fintype (Σ q : {q // q ∈ Nset}, Fin (Module.finrank F (V q.1))) :=
    inferInstance
  let surj : (Σ q : {q // q ∈ Nset}, Fin (Module.finrank F (V q.1))) →
      Σ q : ℕ, Fin (Module.finrank F (V q)) := fun p => ⟨p.1.1, p.2⟩
  have hsurj : Function.Surjective surj := by
    rintro ⟨q, i⟩
    exact ⟨⟨⟨q, hmem q i⟩, i⟩, rfl⟩
  have hfinSE : Finite (Σ q : ℕ, Fin (Module.finrank F (V q))) :=
    haveI := hfinite_sub
    Finite.of_surjective surj hsurj
  refine ⟨fun q => Fin (Module.finrank F (V q)), β, i₀, ?_, hfinSE⟩
  rw [hβ0]
  exact hb0_i₀

/-- The rational cohomology of a smooth projective variety has bases in each degree, finite in
total, one member of which is the unit. -/
theorem exists_degreewise_rational_basis (Y : SmoothProjectiveComplexVariety) :
    ∃ (ι : ℕ → Type)
      (β : ∀ q, Module.Basis (ι q) ℚ (Singular.Cohomology ℚ (TopCat.of (ComplexPoint Y.over)) q))
      (i₀ : ι 0), β 0 i₀ = Singular.cohomologyUnitZero ℚ (TopCat.of (ComplexPoint Y.over)) ∧
        Finite (Σ q, ι q) := by
  let T : TopCat := TopCat.of (ComplexPoint Y.over)
  have hconn : ConnectedSpace (ComplexPoint Y.over) := complexPoint_connectedSpace Y.over
  haveI : PathConnectedSpace ↥T :=
    (ComplexPoint.pathConnectedSpace_iff_connectedSpace Y.over).mpr hconn
  have hfin_tot : FiniteDimensional ℚ (DirectSum ℕ (fun q => Singular.Cohomology ℚ T q)) :=
    (TwistInvariance.componentwiseBettiHodgeFacts Y.over).1
  have hu : Singular.cohomologyUnitZero ℚ T ≠ 0 :=
    Singular.cohomologyUnitZero_ne_zero ℚ T
  obtain ⟨ι, β, i₀, hi₀, hfin⟩ :=
    exists_degreewise_basis_of_ne_zero (F := ℚ)
      (V := fun q => Singular.Cohomology ℚ T q)
      (u := Singular.cohomologyUnitZero ℚ T) hu
  exact ⟨ι, β, i₀, hi₀, hfin⟩

end HodgeAtoms
