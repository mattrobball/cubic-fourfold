module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.Fiber
public import Mathlib.AlgebraicGeometry.Morphisms.FinitePresentation
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import TauCeti.AlgebraicGeometry.Cohomology.Basic
public import TauCeti.AlgebraicGeometry.Modules.Pushforward.BaseChange
public import TauCeti.AlgebraicGeometry.VectorBundle.FiniteLocallyFree

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.perfect_amplitude.acyclic_pushforward_base_change.acyclic_flat_pushforward_comparison
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.perfect_amplitude.acyclic_pushforward_base_change.finite_projective_complex_acyclic_fibres
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.perfect_amplitude.acyclic_pushforward_base_change.proper_flat_affine_cohomology_model
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.perfect_amplitude.acyclic_pushforward_base_change.proper_flat_affine_cohomology_model.finite_locally_free_flat_over_flat_base
import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.Pushforward.QuasiSeparated
import TauCeti.AlgebraicGeometry.VectorBundle.Affine.Basic

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open TauCeti.AlgebraicGeometry

namespace HodgeAtoms

universe u

/-- A finite locally free sheaf on a proper flat scheme of finite presentation with
acyclic fibres has finite locally free direct image and no positive cohomology over
affine opens of the base. These vanishings persist after arbitrary base change, and
the canonical base-change morphism for the direct image is an isomorphism. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.perfect_amplitude.acyclic_pushforward_base_change"]
theorem acyclicPushforwardBaseChange {C S : Scheme.{u}} (π : C ⟶ S)
    [IsProper π] [Flat π] [LocallyOfFinitePresentation π]
    (E : C.Modules) (hE : Scheme.Modules.isFiniteLocallyFree C E)
    (hFibre : ∀ (s : S) (i : ℕ), 1 ≤ i →
      Subsingleton (Scheme.Modules.Cohomology
        ((Scheme.Modules.pullback (π.fiberι s)).obj E) i)) :
    Scheme.Modules.isFiniteLocallyFree S ((Scheme.Modules.pushforward π).obj E) ∧
    (∀ (U : S.Opens), IsAffineOpen U → ∀ (i : ℕ), 1 ≤ i →
      Subsingleton (Scheme.Modules.cohomologyOn E i (π ⁻¹ᵁ U))) ∧
    ∀ {T : Scheme.{u}} (g : T ⟶ S),
      let πT := pullback.fst g π
      let g' := pullback.snd g π
      let w : CommSq g' πT π g := ⟨(pullback.condition (f := g) (g := π)).symm⟩
      IsIso ((Scheme.Modules.pushforwardBaseChange w).app E) ∧
      ∀ (U : T.Opens), IsAffineOpen U → ∀ (i : ℕ), 1 ≤ i →
        Subsingleton (Scheme.Modules.cohomologyOn
          ((Scheme.Modules.pullback g').obj E) i (πT ⁻¹ᵁ U)) := by
  have : E.IsQuasicoherent := by
    let F : SheafOfModules C.ringCatSheaf := E
    have : F.IsLocallyFree := hE.1
    exact inferInstanceAs F.IsQuasicoherent
  let M := (Scheme.Modules.pushforward π).obj E
  have hEfp : E.IsFinitePresentation := hE.2
  have hEflat := finiteLocallyFreeFlatOverFlatBase π E hE
  have hAffine (U : S.Opens) (hU : IsAffineOpen U) :
      (Module.Finite Γ(S, U) Γ(M, U) ∧ Module.Projective Γ(S, U) Γ(M, U)) ∧
        ∀ (i : ℕ), 1 ≤ i → Subsingleton (Scheme.Modules.cohomologyOn E i (π ⁻¹ᵁ U)) := by
    obtain ⟨P, b, hLower, hUpper, hTerms, ⟨eSections⟩, hCohomology,
      ⟨_, hFibres⟩⟩ :=
      properFlatAffineCohomologyModel π E hEfp hEflat U hU
    obtain ⟨hFinite, hProjective, hPositive⟩ :=
      finiteProjectiveComplexAcyclicFibres P b hLower hUpper hTerms (fun p i hi ↦ by
        have := hFibre (hU.fromSpec p) i hi
        obtain ⟨e⟩ := hFibres p i
        exact e.injective.subsingleton)
    have := hFinite
    have := hProjective
    refine ⟨⟨Module.Finite.equiv eSections, Module.Projective.of_equiv eSections⟩, ?_⟩
    intro i hi
    have := hPositive i hi
    obtain ⟨e⟩ := hCohomology i
    exact e.symm.injective.subsingleton
  have hAcyclic (U : S.Opens) (hU : IsAffineOpen U) := (hAffine U hU).2
  refine ⟨(M.isFiniteLocallyFree_iff_forall_isAffineOpen).2
    (fun U hU ↦ (hAffine U hU).1), hAcyclic, ?_⟩
  intro T g
  have hDiag : IsAffineHom (pullback.diagonal π) := by
    have hSeparated : IsSeparated π := inferInstance
    letI : IsClosedImmersion (pullback.diagonal π) :=
      hSeparated.isClosedImmersion_diagonal
    infer_instance
  have hRelativeFlat : ∀ (U : S.Opens) (hU : IsAffineOpen U)
      (V : C.Opens) (hV : IsAffineOpen V) (hVU : V ≤ π ⁻¹ᵁ U),
      letI : Module Γ(S, U) Γ(E, V) :=
        Module.compHom _ (π.appLE U V hVU).hom
      Module.Flat Γ(S, U) Γ(E, V) := by
    intro U hU V hV hVU
    letI : Algebra Γ(S, U) Γ(C, V) := (π.appLE U V hVU).hom.toAlgebra
    letI : Module Γ(S, U) Γ(E, V) :=
      Module.compHom _ (π.appLE U V hVU).hom
    have hScalar : IsScalarTower Γ(S, U) Γ(C, V) Γ(E, V) :=
      IsScalarTower.of_compHom _ _ _
    have hBase : Module.Flat Γ(S, U) Γ(C, V) :=
      π.flat_appLE hU hV hVU
    have hSections : Module.Finite Γ(C, V) Γ(E, V) ∧
        Module.Projective Γ(C, V) Γ(E, V) :=
      (Scheme.Modules.isFiniteLocallyFree_iff_forall_isAffineOpen E).mp hE V hV
    letI : Module.Projective Γ(C, V) Γ(E, V) := hSections.2
    have hCoefficients : Module.Flat Γ(C, V) Γ(E, V) := inferInstance
    exact Module.Flat.trans Γ(S, U) Γ(C, V) Γ(E, V)
  exact acyclicFlatPushforwardComparison (IsPullback.of_hasPullback g π).flip
    hDiag E hRelativeFlat hAcyclic

end HodgeAtoms
