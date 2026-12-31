module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.assembly_fixed
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.assembly_fixed

public noncomputable section
open AlgebraicGeometry AlgebraicTopology.Singular CategoryTheory CategoryTheory.Limits Opposite HodgeAtoms.Stack
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open scoped Classical Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.BigJAssembly
set_option quotPrecheck false
set_option cleanup.letToHave false
local notation "S" => Spec (CommRingCat.of ℂ)
local notation "Laur" => LaurentPolynomial ℂ
local notation "OnBase" X:max => StackOver.ofSlice (X).val (X).property.1 (X).property.2
local notation "K₁" => Localization (equivariantChowDenominators.{0} 1)
attribute [local instance] smallEtaleHasDerivedCategory

variable {r : Request}

local notation "pt₀" => (⟨schemeStack S, 𝟙 (schemeStack S).toSchPseudofunctor⟩ : StackOver S)
local notation "out(" Z ")" => (StackOver.Hom.mk' (Z).toBase (fun _ _ => rfl) : StackOver.Hom Z pt₀)

variable {R : StackOver S} {c : ConnectedComponents (StackPoints R.X)}

theorem Fixed.V_eq (f : Fixed R c) :
    Fixed.V f =
    behrendFantechiVirtualClass f.hZ f.hA out(f.Z) f.H f.w := by rfl

variable {a : Tower r} {f : Fixed R c} {π : StackOver.Hom (OnBase a.X) R}

variable {p : Part a f π}

theorem Split.classEq_iff (b : Split p) : b.ClassEq ↔
  let B := p.D.toStackOver (OnBase a.X)
  let j := p.D.inclusionOver (OnBase a.X)
  let l := 0 + (f.r₀ : ℤ) - f.r₁
  ∃ hk : a.k = l,
    rationalChowReindex (X := B.X) hk (openChowRestriction p.hB a.hX j p.ho a.k a.V) =
    rationalChowReindex (X := B.X) (Int.add_zero l)
      (rationalChowFlatPullback p.hB f.hZ b.q b.flat 0 b.pure l f.V) := by rfl

end HodgeAtoms.BigJAssembly
