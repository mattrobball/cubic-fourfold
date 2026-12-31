module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.bulk_coordinate_completion.degreewise_bulk_coordinate_completion
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.bulk_coordinate_completion.degreewise_bulk_coordinate_completion.degreewise_inverse_limits
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.bulk_coordinate_completion.degreewise_bulk_coordinate_completion.degreewise_inverse_limits.scalar_sequence.api

@[expose] public section

open scoped DirectSum Classical

universe u v

namespace HodgeAtoms

/-- The canonical `R`-algebra homomorphism `P →ₐ[R] degreewiseBulkCoordinateCompletion qdata`,
decomposing each `x : P` into its homogeneous components `G w` and sending each component to
its compatible quotient sequence in `(qdata.quotientTower w).lim`. -/
@[blueprint "degreewise_completion_canonical_map"]
noncomputable def degreewiseCompletionCanonicalMap
    {R : Type v} [CommRing R]
    {P : Type u} [Ring P] [Algebra R P]
    {G : ℤ → Submodule R P}
    {K : ∀ w : ℤ, ℕ → Submodule R (G w)}
    {J : ℕ → Ideal P}
    {alg_mem : ∀ a : R, algebraMap R P a ∈ G 0}
    {hmul : ∀ a b (x : G a) (y : G b), (x : P) * (y : P) ∈ G (a + b)}
    (qdata : QuotientComponentProductData G K J alg_mem hmul) :
    P →ₐ[R] degreewiseBulkCoordinateCompletion qdata := by
  letI : ∀ w : ℤ, AddCommGroup ↥((qdata.quotientTower w).lim) :=
    fun _ => Module.addCommMonoidToAddCommGroup R
  letI : DirectSum.GRing (fun w => ↥((qdata.quotientTower w).lim)) := qdata.sequenceGRing
  letI : DirectSum.GAlgebra R (fun w => ↥((qdata.quotientTower w).lim)) := qdata.sequenceGAlgebra
  let eG : (⨁ w : ℤ, ↥(G w)) ≃ₗ[R] P :=
    LinearEquiv.ofBijective (DirectSum.coeLinearMap G) qdata.internal
  let toLim (w : ℤ) : G w →ₗ[R] (qdata.quotientTower w).lim :=
    TauCeti.ModuleTower.toLimQuotients (K w) (qdata.kernel_antitone w)
  let toDS : P →ₗ[R] degreewiseBulkCoordinateCompletion qdata :=
    (DirectSum.lmap toLim).comp eG.symm.toLinearMap
  have htoDS_of : ∀ (w : ℤ) (g : G w),
      toDS (g : P) =
        DirectSum.of (fun u => ↥((qdata.quotientTower u).lim)) w (toLim w g) := by
    intro w g
    have heG : eG.symm (g : P) = DirectSum.lof R ℤ (fun u => ↥(G u)) w g := by
      apply eG.injective
      rw [eG.apply_symm_apply]
      change (g : P) = DirectSum.coeLinearMap G (DirectSum.lof R ℤ (fun u => ↥(G u)) w g)
      rw [DirectSum.lof_eq_of, DirectSum.coeLinearMap_of]
    change DirectSum.lmap toLim (eG.symm (g : P)) = _
    rw [heG, DirectSum.lof_eq_of, DirectSum.lmap_of]
  have hcommutes : ∀ r : R,
      toDS (algebraMap R P r) =
        algebraMap R (degreewiseBulkCoordinateCompletion qdata) r := by
    intro r
    have h1 := htoDS_of 0 ⟨algebraMap R P r, alg_mem r⟩
    change toDS (algebraMap R P r) = _ at h1
    rw [h1]
    change DirectSum.of (fun u => ↥((qdata.quotientTower u).lim)) 0
        (toLim 0 ⟨algebraMap R P r, alg_mem r⟩) =
      DirectSum.of (fun u => ↥((qdata.quotientTower u).lim)) 0 (qdata.scalarSequence r)
    congr 1
    apply Subtype.ext; funext n
    apply (TauCeti.ModuleTower.quotientsObjEquiv (K 0) (qdata.kernel_antitone 0) n).injective
    rw [qdata.scalarSequence_apply, qdata.scalar_mk]
    change (TauCeti.ModuleTower.quotientsObjEquiv (K 0) (qdata.kernel_antitone 0) n)
      ((TauCeti.ModuleTower.toLimQuotients (K 0) (qdata.kernel_antitone 0)
        ⟨algebraMap R P r, alg_mem r⟩).val n) = _
    rw [TauCeti.ModuleTower.coe_toLimQuotients_apply]
    exact TauCeti.ModuleTower.quotientsObjEquiv_quotientsπ (K 0) (qdata.kernel_antitone 0) n _
  have hmul_hom : ∀ (u v : ℤ) (x : G u) (y : G v),
      toDS ((x : P) * (y : P)) = toDS (x : P) * toDS (y : P) := by
    intro u v x y
    have hxy := htoDS_of (u + v) ⟨(x : P) * (y : P), hmul u v x y⟩
    change toDS ((x : P) * (y : P)) = _ at hxy
    rw [hxy, htoDS_of u x, htoDS_of v y]
    change DirectSum.of (fun w => ↥((qdata.quotientTower w).lim)) (u + v) _ =
      DirectSum.of (fun w => ↥((qdata.quotientTower w).lim)) u (toLim u x) *
      DirectSum.of (fun w => ↥((qdata.quotientTower w).lim)) v (toLim v y)
    rw [DirectSum.of_mul_of]
    congr 1
    apply Subtype.ext; funext n
    apply (TauCeti.ModuleTower.quotientsObjEquiv (K (u + v)) (qdata.kernel_antitone (u + v)) n).injective
    have hprod :
        TauCeti.ModuleTower.quotientsObjEquiv (K (u + v)) (qdata.kernel_antitone (u + v)) n
          ((qdata.coordinatewiseProduct u v (toLim u x) (toLim v y)).val n) =
        qdata.product u v n
          (TauCeti.ModuleTower.quotientsObjEquiv (K u) (qdata.kernel_antitone u) n ((toLim u x).val n))
          (TauCeti.ModuleTower.quotientsObjEquiv (K v) (qdata.kernel_antitone v) n ((toLim v y).val n)) :=
      (qdata.degreewise_inverse_limits).2.1 u v (toLim u x) (toLim v y) n
    change _ = TauCeti.ModuleTower.quotientsObjEquiv (K (u + v)) (qdata.kernel_antitone (u + v)) n
      ((qdata.coordinatewiseProduct u v (toLim u x) (toLim v y)).val n)
    rw [hprod]
    change (TauCeti.ModuleTower.quotientsObjEquiv (K (u + v))
        (qdata.kernel_antitone (u + v)) n)
        ((TauCeti.ModuleTower.toLimQuotients (K (u + v))
          (qdata.kernel_antitone (u + v)) ⟨(x : P) * (y : P), hmul u v x y⟩).val n) =
      qdata.product u v n
        ((TauCeti.ModuleTower.quotientsObjEquiv (K u) (qdata.kernel_antitone u) n)
          ((TauCeti.ModuleTower.toLimQuotients (K u) (qdata.kernel_antitone u) x).val n))
        ((TauCeti.ModuleTower.quotientsObjEquiv (K v) (qdata.kernel_antitone v) n)
          ((TauCeti.ModuleTower.toLimQuotients (K v) (qdata.kernel_antitone v) y).val n))
    simp only [TauCeti.ModuleTower.coe_toLimQuotients_apply,
      TauCeti.ModuleTower.quotientsObjEquiv_quotientsπ, qdata.product_mk]
  exact
    { toFun := toDS
      map_one' := by
        rw [← map_one (algebraMap R P), hcommutes 1, map_one]
      map_mul' := fun x y => by
        have hx : x = ∑ u ∈ (eG.symm x).support, ((eG.symm x u : G u) : P) := by
          conv_lhs => rw [← eG.apply_symm_apply x]
          change DirectSum.coeLinearMap G (eG.symm x) = _
          rw [DirectSum.coeLinearMap_eq_dfinsuppSum, DFinsupp.sum]
        have hy : y = ∑ v ∈ (eG.symm y).support, ((eG.symm y v : G v) : P) := by
          conv_lhs => rw [← eG.apply_symm_apply y]
          change DirectSum.coeLinearMap G (eG.symm y) = _
          rw [DirectSum.coeLinearMap_eq_dfinsuppSum, DFinsupp.sum]
        conv_lhs => rw [hx, hy, Finset.sum_mul]
        simp_rw [Finset.mul_sum, map_sum, hmul_hom]
        simp_rw [← Finset.mul_sum]
        rw [← Finset.sum_mul, ← map_sum, ← map_sum, ← hx, ← hy]
      map_zero' := map_zero toDS
      map_add' := map_add toDS
      commutes' := hcommutes }

end HodgeAtoms
