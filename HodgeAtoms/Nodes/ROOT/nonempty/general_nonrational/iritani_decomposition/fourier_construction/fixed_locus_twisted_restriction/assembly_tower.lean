module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.cycle_pieces
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.tower_functional
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.trivial_push

public noncomputable section
open AlgebraicGeometry AlgebraicTopology.Singular CategoryTheory HodgeAtoms.Stack
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open TauCeti.AlgebraicGeometry
open scoped Classical

namespace HodgeAtoms.BigJAssembly

set_option quotPrecheck false
local notation "S" => Spec (CommRingCat.of ℂ)
local notation "Laur" => LaurentPolynomial ℂ
local notation "OnBase" X:max => StackOver.ofSlice (X).val (X).property.1 (X).property.2
local notation "K₁" => Localization (equivariantChowDenominators.{0} 1)

/-- Parameters read off the actual stable ordered summand. -/
structure Request where
  Y : SmoothProjectiveComplexVariety
  d : effectiveNumericalCurveClasses Y.structureMap
  C : ↥(representedStableMapNumericalFiber Y d) → Type
  selected : ∀ i, C i → Prop
  fixed : ∀ i, C i → Laur
  n : ℕ
  s : ℕ
  free : Finset (Fin s)
  k₀ : Fin s → ℕ
  j : ℕ
  T : Type
  ev : T → (Fin s → ℕ) → Laur
  glue : T → IntegralSingularHomology 2 (ComplexPoint Y.over)
  ok : T → T → Equiv.Perm (Fin n) → Prop

/-- The original matched cycle and all operators on its slice model. -/
structure Tower (r : Request) where
  X : FppfSliceStack S
  hX : IsSeparatedDMFiniteType (OnBase X)
  k : ℤ
  V : rationalChowGroup (OnBase X).X k
  ψ : Fin (r.s+1) → Module.End K₁ (LocalizedEquivariantChow (trivialEquivariantDMStack X hX 1))
  E : Fin r.s → Module.End K₁ (LocalizedEquivariantChow (trivialEquivariantDMStack X hX 1))
  u : Fin r.s → (Module.End K₁ (LocalizedEquivariantChow (trivialEquivariantDMStack X hX 1)))ˣ
  nil : ∀ i ∉ r.free, IsNilpotent (ψ i.castSucc)
  z : rationalChowGroup (OnBase X).X k →+ LocalizedEquivariantChow (trivialEquivariantDMStack X hX 1)
  test : LocalizedEquivariantChow (trivialEquivariantDMStack X hX 1) →+ Laur

variable {r : Request}

/-- The additive functional on the ordered matching cycle. -/
def Tower.value (a : Tower r) : rationalChowGroup (OnBase a.X).X a.k →+ Laur :=
  bigJFixed_towerFunctional r.free r.k₀ r.j a.ψ a.E a.u a.nil a.z a.test

end HodgeAtoms.BigJAssembly
