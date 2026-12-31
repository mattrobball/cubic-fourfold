module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.master_normal_grothendieck_chern_public.ordinaryCohomologyPullback
public import Mathlib.Algebra.DirectSum.Module
public import Mathlib.LinearAlgebra.TensorProduct.Tower
public import Mathlib.Logic.Function.Iterate
public import Mathlib.RingTheory.TensorProduct.Basic

import Mathlib.RingTheory.Flat.Equalizer
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.ordinary_pullback_parity
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.rat_cup_cover
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.seidelSeparatingCover

public noncomputable section

open CategoryTheory
open scoped TensorProduct DirectSum

namespace HodgeAtoms

/-- A parity sign and an arbitrary middle factor preserve vanishing for disjoint supports. -/
theorem seidelSupportedProduct {A : Type} [CommRing A] [Algebra ℚ A]
    {B : Type} [TopologicalSpace B] [T2Space B] [CompactSpace B]
    {K L : Set B} (hK : IsCompact K) (hL : IsCompact L) (hd : Disjoint K L)
    (n : ℕ) (x e y : A ⊗[ℚ] OrdinaryCohomologyRing B ℚ)
    (hx : ∀ U : Set B, IsOpen U → Disjoint (closure U) K →
      (ordinaryCohomologyPullback ℚ (ContinuousMap.subtypeVal U)).toLinearMap.baseChange A x = 0)
    (hy : ∀ V : Set B, IsOpen V → Disjoint (closure V) L →
      (ordinaryCohomologyPullback ℚ (ContinuousMap.subtypeVal V)).toLinearMap.baseChange A y = 0) :
    let sign := LinearMap.baseChange A (DirectSum.lmap (R := ℚ)
      (fun q : ℕ => ((-1 : ℚ) ^ q) • LinearMap.id (R := ℚ)
        (M := ((TopCat.of B).singularCohomology (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) q : Type))))
    sign^[n] x * e * y = 0 := by
  intro sign
  obtain ⟨U, V, hu, hv, hcover, hku, hlv⟩ := seidelSeparatingCover hK hL hd
  let f := (ordinaryCohomologyPullback ℚ (ContinuousMap.subtypeVal U)).toLinearMap
  let g := (ordinaryCohomologyPullback ℚ (ContinuousMap.subtypeVal V)).toLinearMap
  have hsign : f.baseChange A (sign^[n] x) = 0 := by
    unfold sign f
    rw [ordinaryCohomologyPullback_parity_iterate, hx U hu hku]
    exact Function.iterate_fixed (map_zero _) n
  have hu' : sign^[n] x ∈ LinearMap.ker (TensorProduct.AlgebraTensorModule.lTensor A A f) :=
    LinearMap.mem_ker.mpr hsign
  have hv' : y ∈ LinearMap.ker (TensorProduct.AlgebraTensorModule.lTensor A A g) :=
    LinearMap.mem_ker.mpr (hy V hv hlv)
  rw [Module.Flat.ker_lTensor_eq] at hu' hv'
  obtain ⟨u, hxu⟩ := hu'
  obtain ⟨v, hyv⟩ := hv'
  rw [← hxu, ← hyv]
  clear hxu hyv
  induction u using TensorProduct.inductionOn with
  | add a b ha hb => rw [map_add, add_mul, add_mul, ha, hb, zero_add]
  | tmul a r =>
    induction v using TensorProduct.inductionOn with
    | add a b ha hb => rw [map_add, mul_add, ha, hb, zero_add]
    | tmul c t =>
      induction e using TensorProduct.inductionOn with
      | add a b ha hb => rw [mul_add, add_mul, ha, hb, zero_add]
      | tmul k z =>
        rw [TensorProduct.AlgebraTensorModule.lTensor_tmul,
          TensorProduct.AlgebraTensorModule.lTensor_tmul,
          Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul]
        have hr : ordinaryCohomologyPullback ℚ (ContinuousMap.subtypeVal U)
            ((LinearMap.ker f).subtype r) = 0 := r.property
        have hz := ordinaryCohomologyRing_rat_mul_eq_zero_of_cover hu hv hcover
          ((LinearMap.ker f).subtype r * z) ((LinearMap.ker g).subtype t)
          (by rw [map_mul, hr, zero_mul]) t.property
        rw [hz, TensorProduct.tmul_zero]

end HodgeAtoms
