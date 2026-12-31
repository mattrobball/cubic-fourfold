module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.joining_line_map
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import HodgeConjecture.Definitions.AlgebraicGeometry.ProjectiveSpace
public import TauCeti.AlgebraicGeometry.Grassmannian.Points
public import Mathlib.Basic.Complex.Basic
import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Basic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.line_space.incidence_helpers.joining_map_over_base
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.line_space.incidence_helpers.joining_map_chartwise_standard_smooth
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.line_space.incidence_helpers.joining_map_chart_cover

@[expose] public section

open AlgebraicGeometry CategoryTheory Limits MvPolynomial

namespace HodgeAtoms

attribute [local instance] MvPolynomial.gradedAlgebra

/-- The map that sends two distinct projective points to their joining line is smooth of
relative dimension two, and is a morphism over the base field. -/
@[blueprint "line_space_joining_map_smooth_relative_two"]
theorem line_space_joining_map_smooth_relative_two
    {V : Type} [AddCommGroup V] [Module ℂ V]
    (hV : Module.finrank ℂ V = 6)
    (b : Module.Basis (Fin 6) ℂ V) :
    letI : Module.Finite ℂ V := Module.finite_of_finrank_pos (by omega)
    let G := Module.Grassmannian.scheme ℂ V (Module.finrank ℂ V - 2)
    let structureMap := Module.Grassmannian.toSpec ℂ V (Module.finrank ℂ V - 2)
    let P5 : Scheme.{0} := ProjectiveSpace (Fin 6) (AlgebraicGeometry.Spec (CommRingCat.of ℂ))
    let toBaseP5 : P5 ⟶ AlgebraicGeometry.Spec (CommRingCat.of ℂ) :=
      ProjectiveSpace.toBase (Fin 6) (AlgebraicGeometry.Spec (CommRingCat.of ℂ))
    let Prod : Scheme.{0} := CategoryTheory.Limits.pullback toBaseP5 toBaseP5
    let diag : P5 ⟶ Prod := CategoryTheory.Limits.pullback.diagonal toBaseP5
    let Uopen : Prod.Opens := ⟨(Set.range diag)ᶜ,
      isOpen_compl_iff.mpr diag.isClosedEmbedding.isClosed_range⟩
    let Inc : Scheme.{0} := Uopen.toScheme
    let openImm : Inc ⟶ Prod := Uopen.ι
    let structureInc : Inc ⟶ AlgebraicGeometry.Spec (CommRingCat.of ℂ) :=
      openImm ≫ CategoryTheory.Limits.pullback.fst toBaseP5 toBaseP5 ≫ toBaseP5
    ∀ (j : Inc ⟶ G),
      IsJoiningLineMap b (Module.finrank ℂ V - 2) openImm j →
      AlgebraicGeometry.SmoothOfRelativeDimension 2 j ∧
        j ≫ structureMap = structureInc := by
  intro G structureMap P5 toBaseP5 Prod diag Uopen Inc openImm structureInc j hj
  refine ⟨?smooth, ?overBase⟩
  · refine ⟨?_⟩
    intro z
    obtain ⟨i₀, i₁, e, hne, hinj, hmiss, s, t, hs, ht, hzW⟩ :=
      line_space_joining_map_chart_cover hV b j hj z
    obtain ⟨hU, hW, hle, hstd⟩ :=
      line_space_joining_map_chartwise_standard_smooth hV b j hj i₀ i₁ hne e hinj hmiss s t hs ht
    let q := fun k => b (e k)
    let c := Module.Grassmannian.chartι (R := ℂ) q
    let U : G.Opens := ⟨Set.range c.base, c.isOpenEmbedding.isOpen_range⟩
    let p₁ : Inc ⟶ P5 := openImm ≫ CategoryTheory.Limits.pullback.fst toBaseP5 toBaseP5
    let p₂ : Inc ⟶ P5 := openImm ≫ CategoryTheory.Limits.pullback.snd toBaseP5 toBaseP5
    let 𝒜 := homogeneousSubmodule (Fin 6) (ULift ℤ)
    let sndP : P5 ⟶ Proj 𝒜 :=
      CategoryTheory.Limits.pullback.snd (terminal.from (AlgebraicGeometry.Spec (CommRingCat.of ℂ)))
        (terminal.from (Proj 𝒜))
    let Wstd : Inc.Opens :=
      ((p₁ ≫ sndP) ⁻¹ᵁ Proj.basicOpen 𝒜 (X s)) ⊓
        ((p₂ ≫ sndP) ⁻¹ᵁ Proj.basicOpen 𝒜 (X t))
    let W : Inc.Opens := Wstd ⊓ j ⁻¹ᵁ U
    exact ⟨U, hU, W, hW, hzW, hle, hstd⟩
  · exact line_space_joining_map_over_base hV b j hj

end HodgeAtoms
