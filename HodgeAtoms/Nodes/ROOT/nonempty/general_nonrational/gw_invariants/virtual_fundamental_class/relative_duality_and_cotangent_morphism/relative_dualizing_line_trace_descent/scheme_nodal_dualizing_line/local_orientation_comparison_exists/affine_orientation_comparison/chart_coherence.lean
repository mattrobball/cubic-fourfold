module
public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.ExteriorPower.Basic
public import TauCeti.AlgebraicGeometry.NormalCone.Basic
public import TauCeti.AlgebraicGeometry.IdealSheaf.Module
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.fixed_source_lifting_obstruction.coefficient_sheaf.smooth_differentials
import TauCeti.Algebra.Category.ModuleCat.Sheaf.ExteriorPower.LocallyFree
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.cubic_small_quantum_matrix.line_exists.chern_nonzero.top_chern_formula.flag_pullback_injective.flag_projection_is_projectivization.incidence_equivalence.flag_moduli_public.HasConstantRank
public import HodgeAtoms.Nodes.change.«6113a417b8fdb56890825452».construction_public.schemeDifferentialPair

@[expose] public section

namespace HodgeAtoms

open CategoryTheory AlgebraicGeometry

universe u

/-- For a smooth morphism `p : P ⟶ S` of constant relative dimension `d` and a closed immersion
`i : W ⟶ P` whose conormal sheaf is finite locally free of constant rank `c`, the pullback
`i*Ω_{P/S}`, the conormal sheaf `I/I²`, and `Λ^d(i*Ω_{P/S})` are quasi-coherent, and
`Λ^c(I/I²)` is finitely presented. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_dualizing_line.local_orientation_comparison_exists.affine_orientation_comparison.chart_coherence"]
theorem affineOrientationComparisonChartCoherence
    {S W P : Scheme.{u}}
    (p : P ⟶ S) (d c : ℕ) [SmoothOfRelativeDimension d p]
    (i : W ⟶ P) [IsClosedImmersion i]
    (hI : HodgeAtoms.FlagModuli.HasConstantRank i.conormal.obj c) :
    let E₀ := (Scheme.Modules.pullback i).obj (HodgeAtoms.schemeDifferentialPair p).1
    let E₁ : Scheme.Modules _ := i.conormal.obj
    E₀.IsQuasicoherent ∧ E₁.IsQuasicoherent ∧
      ((SheafOfModules.exteriorPower W.sheaf d).obj E₀).IsQuasicoherent ∧
      ((SheafOfModules.exteriorPower W.sheaf c).obj E₁).IsFinitePresentation := by
  intro E₀ E₁
  have : Smooth p := SmoothOfRelativeDimension.smooth d p
  have hΩ : Scheme.Modules.isFiniteLocallyFree P (HodgeAtoms.schemeDifferentialPair p).1 :=
    HodgeAtoms.Stack.schemeDifferentialPair_isFiniteLocallyFree p
  have hE₀ : Scheme.Modules.isFiniteLocallyFree W E₀ := by
    have h := ((TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.pullback i).obj ⟨_, hΩ⟩).property
    rwa [TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.pullback_obj_obj] at h
  have hE₁ : Scheme.Modules.isFiniteLocallyFree W E₁ := hI.1
  have hExt₀ : Scheme.Modules.isFiniteLocallyFree W
      ((SheafOfModules.exteriorPower W.sheaf d).obj E₀) :=
    SheafOfModules.isFiniteLocallyFree_exteriorPower (R := W.sheaf) E₀ d hE₀
  have hExt₁ : Scheme.Modules.isFiniteLocallyFree W
      ((SheafOfModules.exteriorPower W.sheaf c).obj E₁) :=
    SheafOfModules.isFiniteLocallyFree_exteriorPower (R := W.sheaf) E₁ c hE₁
  have hqc : ∀ {M : W.Modules}, Scheme.Modules.isFiniteLocallyFree W M → M.IsQuasicoherent :=
    fun {M} hM =>
      let F : SheafOfModules W.ringCatSheaf := M
      have : F.IsLocallyFree := hM.1
      inferInstanceAs F.IsQuasicoherent
  exact ⟨hqc hE₀, hqc hE₁, hqc hExt₀, hExt₁.2⟩

end HodgeAtoms
