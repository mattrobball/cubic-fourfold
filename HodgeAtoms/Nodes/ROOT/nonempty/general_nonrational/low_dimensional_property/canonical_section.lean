module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hodge_component.de_rham_class
public import TauCeti.AlgebraicGeometry.Modules.Differentials.Basic
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.ExteriorPower.Pullback
public import TauCeti.AlgebraicGeometry.Morphisms.Smooth.RelativeDimension
public import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.Manifold
public import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.ProjectiveHausdorff
public import TauCeti.Geometry.Manifold.Complex.Analytic
public import Other.AlgebraicGeometry.SmoothProjectiveVariety
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.low_dimensional_property.canonical_section.holomorphic_form_algebraic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.low_dimensional_property.canonical_section.closed_type_form_is_holomorphic
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hodge_component.de_rham_class.api

public section

open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite
open scoped Manifold ContDiff

namespace HodgeAtoms

/-- For a smooth connected projective surface `S` over `ℂ`, if the Hodge component
`H^{2,0}(S(C))` of `H^2(S(C); ℂ)` is nonzero, then the space of global algebraic
sections `H^0(S, ω_S)` of the canonical sheaf `ω_S = Ω²_{S/ℂ}` is nonzero: there is a
nonzero global section of the canonical sheaf. The Hodge component is taken on `S(C)` with
its canonical complex manifold structure, whose charts come from the algebraic surface. -/
@[blueprint "ROOT.nonempty.general_nonrational.low_dimensional_property.canonical_section"]
theorem canonicalSection (V : SmoothProjectiveComplexVariety)
    [SmoothOfRelativeDimension 2 V.structureMap]
    (hH :
      haveI : IsManifold 𝓘(ℝ, Fin 2 → ℂ) ∞ (ComplexPoint V.over) :=
        IsManifold.restrictScalars_of_ne_zero (m := ω) ∞ (by decide)
          (AlgebraicGeometry.ComplexPoint.isManifold_omega V.over 2)
      (HodgeAtoms.deRhamClass (E := Fin 2 → ℂ) (Y := ComplexPoint V.over)).2 2 0 ≠ ⊥) :
    ∃ s : (((SheafOfModules.exteriorPower V.scheme.sheaf 2).obj
        (letI : V.scheme.Over (Spec (CommRingCat.of ℂ)) := ⟨V.structureMap⟩
         V.scheme.relativeDifferentials ℂ)).val.obj
        (op (⊤ : Opens V.scheme))), s ≠ 0 := by
  have : SecondCountableTopology (ComplexPoint V.over) :=
    AlgebraicGeometry.ComplexPoint.secondCountableTopology V.over
  have h1 : ∃ s : (HodgeAtoms.holomorphicFormSheaf 2 2 (ComplexPoint V.over)).val.obj
      (op (⊤ : Opens (ComplexPoint V.over))), s ≠ 0 := by
    have : IsManifold 𝓘(ℝ, Fin 2 → ℂ) ∞ (ComplexPoint V.over) :=
      IsManifold.restrictScalars_of_ne_zero (m := ω) ∞ (by decide)
        (AlgebraicGeometry.ComplexPoint.isManifold_omega V.over 2)
    obtain ⟨x, hx, hx0⟩ := (Submodule.ne_bot_iff _).1 hH
    rw [HodgeAtoms.deRhamClass_snd_eq_map_hodgePiece] at hx
    obtain ⟨c, hc, rfl⟩ := hx
    let J := TauCeti.SmoothAlmostComplexStructure.ofComplexManifold (Fin 2 → ℂ) (ComplexPoint V.over)
    obtain ⟨φ, hφtype, rfl⟩ :=
      (TauCeti.complexDeRhamCohomology.mem_hodgePiece_iff J rfl c).1 hc
    obtain ⟨s, hs⟩ := HodgeAtoms.closedTypeFormIsHolomorphic (ComplexPoint V.over) φ hφtype
    refine ⟨s, fun h0 => hx0 ?_⟩
    have hφ0 : φ = 0 := by
      apply Subtype.ext
      apply Subtype.ext
      funext y
      ext v
      rw [hs ⟨y, trivial⟩ v, h0, HodgeAtoms.holomorphicFormValue_zero]
      rfl
    rw [hφ0, map_zero]
    exact (HodgeAtoms.complexDeRhamComparison 𝓘(ℝ, Fin 2 → ℂ) (ComplexPoint V.over) (2 + 0)).map_zero
  obtain ⟨s, hs⟩ := h1
  exact HodgeAtoms.holomorphicFormAlgebraic V 2 2 s hs

end HodgeAtoms
