module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Analysis.Complex.Basic
public import TauCeti.LinearAlgebra.Alternating.Alternatization
public import TauCeti.Geometry.Manifold.DifferentialForm.Wedge.Smooth.Assoc
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hodge_component.smooth_form_type_pq.exterior_derivative.wedge_algebra_public.fibreWedge

/-! # The wedge product of complex-valued smooth differential forms: the shuffle sum on the fibres,
finite-dimensional real normed spaces, applied pointwise to the smooth sections `A^k(M;ℂ)` of the
node `complex_valued_forms`. -/

@[expose] public section

open Bundle
open scoped Manifold ContDiff Bundle

universe u v w



/-- The constant `0`-form `1` is a two-sided unit for the fibre wedge product, read on evaluations
(the degrees `0 + l` and `k + 0` are related to `l` and `k` by re-indexing). -/
@[blueprint "def.ROOT.nonempty.noether_lefschetz_general.hodge_component.smooth_form_type_pq.exterior_derivative.wedge_algebra.fibre_wedge_unit"]
theorem HodgeAtoms.fibreWedge_unit (V : Type u) [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] :
    (∀ (l : ℕ) (b : V [⋀^Fin l]→L[ℝ] ℂ) (v : Fin (0 + l) → V),
      (HodgeAtoms.fibreWedge V).1 (ContinuousAlternatingMap.constOfIsEmpty ℝ V (Fin 0) (1 : ℂ))
          b v = b (fun i => v (Fin.cast (Nat.zero_add l).symm i))) ∧
    (∀ (k : ℕ) (a : V [⋀^Fin k]→L[ℝ] ℂ) (v : Fin (k + 0) → V),
      (HodgeAtoms.fibreWedge V).1 a (ContinuousAlternatingMap.constOfIsEmpty ℝ V (Fin 0) (1 : ℂ))
          v = a (fun i => v (Fin.cast (Nat.add_zero k).symm i))) := by
  constructor
  · intro l b v
    change ((ContinuousAlternatingMap.constOfIsEmpty ℝ V (Fin 0) (1 : ℂ)).wedgeMul b) v = _
    rw [ContinuousAlternatingMap.wedgeMul_def,
      ContinuousAlternatingMap.pairedWedge_apply_zero_left]
    simp [Function.comp_def]
  · intro k a v
    change (a.wedgeMul (ContinuousAlternatingMap.constOfIsEmpty ℝ V (Fin 0) (1 : ℂ))) v = _
    rw [ContinuousAlternatingMap.wedgeMul_def,
      ContinuousAlternatingMap.pairedWedge_apply_zero_right]
    simp


