module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.Curves.Family
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Invertible.Basic
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.ExteriorPower.Basic
public import TauCeti.AlgebraicGeometry.LineBundle.Basic
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import HodgeAtoms.Nodes.Concepts.GwMarkedSectionCotangentLine
import HodgeAtoms.Nodes.Concepts.GwMarkedSectionCotangentLine.api
import HodgeAtoms.Nodes.Concepts.gw_marked_section_cotangent_line_open_restrict
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_dualizing_line.local_determinant_line_invertible.relative_cotangent_determinant_invertible

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open HodgeAtoms.Nodes.Concepts

universe u

namespace HodgeAtoms

/-- For a family of curves `π : C ⟶ S` of schemes with a section `σ : S ⟶ C` along which `π` is
smooth of relative dimension `1` on an open neighbourhood, the pulled-back relative differential
sheaf `σ^* Ω_{C/S}` is an invertible sheaf of `O_S`-modules. -/
@[blueprint "scheme_section_cotangent_is_invertible"]
theorem schemeSectionCotangent_isInvertible {S C : Scheme.{u}} (π : C ⟶ S) (σ : S ⟶ C)
    (_hfam : FamilyOfCurves π) (_hsec : σ ≫ π = 𝟙 S)
    (_hsmooth : ∃ U : C.Opens, Set.range σ.base ⊆ (U : Set C) ∧
      SmoothOfRelativeDimension 1 (U.ι ≫ π)) :
    TauCeti.SheafOfModules.IsInvertible.{u, u, u} (gwMarkedSectionCotangentLine.{u} π σ) := by
  obtain ⟨U, hU, hp⟩ := _hsmooth
  -- The section lifts through the open immersion `U.ι`.
  obtain ⟨σ', hσ'⟩ : ∃ σ' : S ⟶ U, σ' ≫ U.ι = σ :=
    ⟨IsOpenImmersion.lift U.ι σ (by simpa using hU),
      IsOpenImmersion.lift_fac U.ι σ (by simpa using hU)⟩
  subst hσ'
  -- The cotangent line only sees the open neighbourhood of the section.
  have := hp
  have hdet : TauCeti.SheafOfModules.IsInvertible.{u, u, u}
      (gwMarkedSectionCotangentLine.{u} (U.ι ≫ π) σ') := by
    have hRaw := relativeCotangentDeterminant_invertible (p := U.ι ≫ π) (i := σ') (d := 1)
    rw [gwMarkedSectionCotangentLine_eq (U.ι ≫ π) σ']
    exact (TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible S).prop_of_iso
      (SheafOfModules.exteriorPowerOneIso S.sheaf |>.app _) hRaw
  have := hdet
  obtain ⟨e⟩ := gwMarkedSectionCotangentLine_openRestrictIso π U.ι σ'
  exact TauCeti.SheafOfModules.IsInvertible.of_iso (R := S.ringCatSheaf) e.symm

end HodgeAtoms
