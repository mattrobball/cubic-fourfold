module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.Concepts.EquivariantFirstChernClassChild2
import HodgeAtoms.Nodes.Concepts.EquivariantFirstChernClassChild3
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_public.borelCohomology
public import Mathlib.CategoryTheory.Linear.FunctorCategory
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Mod
public import Mathlib.Algebra.Category.ModuleCat.Algebra
public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.Topology.VectorBundle.Basic

/-!
# The equivariant first Chern class `c₁^T(L)`

Let `T = ℂˣ` act on a space `Y` and let `L` be a `T`-equivariant complex line bundle on `Y`. Its
equivariant first Chern class `c₁^T(L) ∈ H_T²(Y; ℂ)` is the ordinary first Chern class, with complex
coefficients, of the line bundle `E_k ×_T L` over the finite Borel model `E_k ×_T Y`
(`E_k = ℂ^(k+1) ∖ {0}`); we take `k = 2`, which computes `H_T²`.

Source: H. Iritani, *Quantum cohomology of blowups*, arXiv:2307.13555v3, Section 3.
-/

public noncomputable section

open Bundle

namespace HodgeAtoms

/-- **Equivariant first Chern class** (Iritani, arXiv:2307.13555v3, §3). Let `T = ℂˣ` act
continuously on a space `Y` and let `L → Y` be a `T`-equivariant complex line bundle (lifted
action `ρ`, fibrewise complex linear and continuous on the total space). Then
`c₁^T(L) ∈ H_T²(Y; ℂ)` is the ordinary first Chern class with complex coefficients of the line
bundle `E_2 ×_T L` over the finite Borel model `E_2 ×_T Y`, `E_2 = ℂ³ ∖ {0}`. In the TauCeti
convention the Euler class of the complex-orientation Thom class (on the underlying real bundle,
`HodgeAtoms.underlyingRealVectorBundleCore`) is minus the first Chern class of the exponential
sequence, so `c₁^T(L)` is minus that Euler class. -/
@[blueprint "change.1a861918d3d3651cc4e6735f"]
def equivariantFirstChernClass (Y : Type) [TopologicalSpace Y] [MulAction ℂˣ Y]
    [ContinuousSMul ℂˣ Y] (L : Y → Type) [∀ y, AddCommGroup (L y)] [∀ y, Module ℂ (L y)]
    [∀ y, TopologicalSpace (L y)] [TopologicalSpace (TotalSpace ℂ L)] [FiberBundle ℂ L]
    [VectorBundle ℂ ℂ L] (ρ : ∀ (t : ℂˣ) (y : Y), L y →L[ℂ] L (t • y))
    (hρ_one : ∀ (y : Y) (v : L y),
      (⟨(1 : ℂˣ) • y, ρ 1 y v⟩ : TotalSpace ℂ L) = ⟨y, v⟩)
    (hρ_mul : ∀ (s t : ℂˣ) (y : Y) (v : L y),
      (⟨(s * t) • y, ρ (s * t) y v⟩ : TotalSpace ℂ L) = ⟨s • t • y, ρ s (t • y) (ρ t y v)⟩)
    (hρ_cont : Continuous (fun p : ℂˣ × TotalSpace ℂ L =>
      (⟨p.1 • p.2.1, ρ p.1 p.2.1 p.2.2⟩ : TotalSpace ℂ L))) :
    borelCohomology (ModuleCat.of ℂ ℂ) Y 2 :=
  let Z := borelAssociatedLineBundle Y L ρ hρ_one hρ_mul hρ_cont 2
  let u := Classical.choose (complexCoeffOrientationThomClass_exists_unique Z).exists;
  -(Complex.finrank_real_complex ▸
    (TauCeti.eulerClass (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) ℂ
      (HodgeAtoms.underlyingRealVectorBundleCore (E := ℂ) (F := ℂ) Z).Fiber
      (Module.finrank ℝ ℂ)).hom u : borelCohomology (ModuleCat.of ℂ ℂ) Y 2)

end HodgeAtoms
