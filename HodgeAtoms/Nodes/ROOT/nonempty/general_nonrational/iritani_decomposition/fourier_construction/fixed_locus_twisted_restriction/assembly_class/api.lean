module
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.assembly_fixed.api

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.assembly_class
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.assembly_class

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
local notation "Index" => ↥(representedStableMapNumericalFiber r.Y r.d)

section
variable {a : Tower r} {R : StackOver S} {c : ConnectedComponents (StackPoints R.X)}
  {f : Fixed R c} {π : StackOver.Hom (OnBase a.X) R} {p : Part a f π}

local notation "pt₀" => (⟨schemeStack S, 𝟙 (schemeStack S).toSchPseudofunctor⟩ : StackOver S)
local notation "out(" Z ")" => (StackOver.Hom.mk' (Z).toBase (fun _ _ => rfl) : StackOver.Hom Z pt₀)

theorem Split.classInput_iff (b : Split p) : b.ClassInput ↔
    letI := b.fin
    BigJFixedCutInput a.hX p.hB (p.D.inclusionOver (OnBase a.X)) p.ho a.V f.hA f.hZ
      out(f.Z) b.q b.I b.b b.et b.surj b.rep b.triv f.H f.w b.flat b.pure ∨
    BigJFixedNocutInput a.hX p.hB (p.D.inclusionOver (OnBase a.X)) p.ho a.V f.hA f.hZ
      out(f.Z) b.q b.I b.b b.et b.surj b.rep b.triv f.H f.w b.flat b.pure := Iff.rfl

theorem Split.classOfInput (b : Split p) (data : b.ClassInput) : b.ClassEq := by
  let := b.fin
  apply b.classEq_iff.mpr
  rw [Fixed.V_eq]
  rcases b.classInput_iff.mp data with h | h
  · exact bigJFixed_cut_input a.hX p.hB (p.D.inclusionOver (OnBase a.X)) p.ho a.V f.hA f.hZ
      out(f.Z) b.q b.I b.b b.et b.surj b.rep b.triv f.H f.w b.flat b.pure h
  · exact bigJFixed_nocut_input a.hX p.hB (p.D.inclusionOver (OnBase a.X)) p.ho a.V f.hA f.hZ
      out(f.Z) b.q b.I b.b b.et b.surj b.rep b.triv f.H f.w b.flat b.pure h

end

end HodgeAtoms.BigJAssembly
