module

public import HodgeAtoms.Nodes.«def».analytic_line_linearization
public import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.Manifold
public import Mathlib.Geometry.Manifold.MFDeriv.Basic
public import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Invertible
public import TauCeti.AlgebraicGeometry.LineBundle.Dual
public import TauCeti.AlgebraicGeometry.Modules.Pullback.Monoidal.Basic
public import TauCeti.CategoryTheory.Monoidal.Closed.Functor
import HodgeAtoms.Nodes.«def».general_analytic_line_bundle_of_invertible_sheaf
import HodgeAtoms.Nodes.«def».general_analytic_line_bundle_of_invertible_sheaf.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.algebraic_line_bundle_first_chern_class
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.algebraic_line_bundle_first_chern_class.algebraic_line_bundle_core_is_holomorphic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.blowup_hs_isomorphism.underlying_q_bijection.exceptional_gysin_self_intersection.normal_euler_class.divisor_section
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.blowup_hs_isomorphism.underlying_q_bijection.exceptional_gysin_self_intersection.normal_euler_class.dual_section
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.finite_slice_basis.actual_slice_family.exceptional_stage_normal_class.linearized_section
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.finite_slice_basis.actual_slice_family.exceptional_stage_normal_class.stage_gysin_pullback
import TauCeti.AlgebraicGeometry.VectorBundle.InternalHom.Pullback

/-!
# The invariant section of the line bundle of an invariant divisor
-/

public section

open AlgebraicGeometry CategoryTheory MonoidalCategory CartesianMonoidalCategory
open TauCeti.AlgebraicGeometry Bundle Opposite
open scoped MonObj Manifold ContDiff

namespace HodgeAtoms

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T" => Grp.X (TauCeti.SplitTorus.groupScheme ℂ (Fin 1))

/-- The canonical section of `O(D)` for a smooth effective Cartier divisor, in the topological line
bundle on complex points: its values in the preferred frames, its zeros and its coordinates. -/
private theorem exists_topological_divisorSection {Y : Scheme} (f : Y ⟶ S) (d e : ℕ)
    [SmoothOfRelativeDimension d (Over.mk f).hom] (I : Y.IdealSheafData)
    (hI : I.IsEffectiveCartier) [SmoothOfRelativeDimension e (I.subschemeι ≫ (Over.mk f).hom)] :
    let frames := TauCeti.SheafOfModules.LocalTrivializations.ofIsInvertible
      hI.toInvertibleSheaf.dual.obj
    let core := topologicalLineBundleOnPoints (Over.mk f) hI.toInvertibleSheaf.dual.obj frames
    ∃ (σ : Γ(hI.toInvertibleSheaf.dual.obj, ⊤)) (s : ∀ y, core.Fiber y),
      (Scheme.Modules.unitHomEquivTop hI.toInvertibleSheaf.dual.obj).symm σ ≫
          eqToHom (InvertibleSheaf.dual_obj hI.toInvertibleSheaf) =
        MonoidalClosed.curry ((ρ_ hI.toInvertibleSheaf.obj).hom ≫
          eqToHom hI.toInvertibleSheaf_obj ≫ I.sheafι) ∧
      (∀ y, (s y : ℂ) = Point.evaluate (frames.X (core.indexAt y))
        (Scheme.Modules.trivializationCoordinate hI.toInvertibleSheaf.dual.obj
          (frames.iso (core.indexAt y)) (𝟙 _)
          (hI.toInvertibleSheaf.dual.obj.presheaf.map (homOfLE le_top).op σ)) y) ∧
      (∀ y, s y = 0 ↔ y ∈ Set.range (Point.map
        (Over.homMk I.subschemeι rfl : Over.mk (I.subschemeι ≫ f) ⟶ Over.mk f))) ∧
      ∀ y₀, ContMDiffOn 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ) ω
          (fun z ↦ (trivializationAt ℂ core.Fiber y₀ ⟨z, s z⟩).2)
          (trivializationAt ℂ core.Fiber y₀).baseSet ∧
        ∀ z ∈ (trivializationAt ℂ core.Fiber y₀).baseSet, s z = 0 →
          mfderiv 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ)
            (fun z ↦ (trivializationAt ℂ core.Fiber y₀ ⟨z, s z⟩).2) z ≠ 0 := by
  intro frames core
  obtain ⟨σ, s, hσ, hs, hframe, hzero, hreg⟩ := exists_divisorSection (Over.mk f) d e I hI
  have hcore : generalAnalyticLineBundle (Over.mk f) hI.toInvertibleSheaf.dual = core :=
    generalAnalyticLineBundle_eq (Over.mk f) hI.toInvertibleSheaf.dual
  have hhol : (generalAnalyticLineBundle (Over.mk f) hI.toInvertibleSheaf.dual).IsContMDiff
      𝓘(ℂ, Fin d → ℂ) ω :=
    (algebraicLineBundleCore_isHolomorphic (Over.mk f) hI.toInvertibleSheaf.dual).1 d
  refine ⟨σ, ?_⟩
  revert s
  rw [hcore] at hhol ⊢
  intro s hs hframe hzero hreg
  refine ⟨s, hσ, fun y ↦ ?_, hzero, section_coordinates_regular core.Fiber s hs hreg⟩
  refine Eq.trans ?_ (hframe (core.indexAt y) y (core.mem_baseSet_at y))
  exact (congrArg Prod.snd (core.localTrivAt_apply (⟨y, s y⟩ : core.TotalSpace))).symm

/-- The comparison of the pullback of a sheaf of modules `N`, equal to the dual of `L`, with the
dual of the pullback of `L` is a monomorphism when internal homomorphisms from `L` commute with the
pullback. -/
private theorem mono_dual_comparison {X X' : Scheme} (q : X' ⟶ X) (L N : X.Modules)
    (h : N = (ihom L).obj (𝟙_ X.Modules))
    [hq : IsIso ((Scheme.Modules.pullback q).ihomComparison L)] :
    Mono ((Scheme.Modules.pullback q).map (eqToHom h) ≫
      ((Scheme.Modules.pullback q).ihomComparison L).app (𝟙_ X.Modules) ≫
      (ihom ((Scheme.Modules.pullback q).obj L)).map
        (Scheme.Modules.pullbackObjUnitIso q).hom) := by
  subst h
  have h₁ : IsIso ((Scheme.Modules.pullback q).map
      (eqToHom (rfl : (ihom L).obj (𝟙_ X.Modules) = (ihom L).obj (𝟙_ X.Modules)))) :=
    Functor.map_isIso _ _
  have h₂ : IsIso (((Scheme.Modules.pullback q).ihomComparison L).app (𝟙_ X.Modules)) :=
    NatIso.isIso_app_of_isIso ((Scheme.Modules.pullback q).ihomComparison L) _
  have h₃ : IsIso ((ihom ((Scheme.Modules.pullback q).obj L)).map
      (Scheme.Modules.pullbackObjUnitIso q).hom) := Functor.map_isIso _ _
  have h₂₃ := @IsIso.comp_isIso _ _ _ _ _ _ _ h₂ h₃
  have h₁₂₃ := @IsIso.comp_isIso _ _ _ _ _ _ _ h₁ h₂₃
  exact @IsIso.mono_of_iso _ _ _ _ _ h₁₂₃

/-- **The invariant section of the line bundle of an invariant divisor.** Let `D` be an effective
Cartier divisor, smooth over the complex numbers, in a smooth complex scheme `Y` with an action of
the torus. Suppose that the ideal sheaf of `D` is linearized compatibly with its inclusion in the
structure sheaf, and `O(D)` by the dual linearization. Then the topological line bundle of `O(D)`
has a section which is invariant, vanishes exactly on `D`, and has holomorphic coordinates with
nonzero derivative at each zero. -/
theorem exists_invariant_divisorSection {Y : Scheme} (f : Y ⟶ S) (d e : ℕ)
    [SmoothOfRelativeDimension d (Over.mk f).hom] (act : ModObj T (Over.mk f))
    (I : Y.IdealSheafData) (hI : I.IsEffectiveCartier)
    [SmoothOfRelativeDimension e (I.subschemeι ≫ (Over.mk f).hom)]
    (linI : @CoherentLinearizationGeneral S T inferInstance Y f act hI.toInvertibleSheaf.obj)
    (hincl : letI := act
      let a := (ModObj.smul (M := T) (X := Over.mk f)).left
      let q := (snd T (Over.mk f)).left
      let i : hI.toInvertibleSheaf.obj ⟶ 𝟙_ Y.Modules :=
        eqToHom hI.toInvertibleSheaf_obj ≫ I.sheafι
      linI.pullbackIso.hom ≫ (Scheme.Modules.pullback q).map i ≫
          (Scheme.Modules.pullbackObjUnitIso q).hom =
        (Scheme.Modules.pullback a).map i ≫ (Scheme.Modules.pullbackObjUnitIso a).hom)
    (linD : @CoherentLinearizationGeneral S T inferInstance Y f act hI.toInvertibleSheaf.dual.obj)
    (hdual : letI := act
      let a := (ModObj.smul (M := T) (X := Over.mk f)).left
      let q := (snd T (Over.mk f)).left
      let L := hI.toInvertibleSheaf
      let dualAt (b : (T ⊗ Over.mk f).left ⟶ Y) :=
        (Scheme.Modules.pullback b).map (eqToHom (InvertibleSheaf.dual_obj L)) ≫
          ((Scheme.Modules.pullback b).ihomComparison L.obj).app (𝟙_ Y.Modules) ≫
          (ihom ((Scheme.Modules.pullback b).obj L.obj)).map
            (Scheme.Modules.pullbackObjUnitIso b).hom
      dualAt a ≫ (MonoidalClosed.pre linI.pullbackIso.inv).app (𝟙_ (T ⊗ Over.mk f).left.Modules) =
        linD.pullbackIso.hom ≫ dualAt q)
    (A : AnalyticLineLinearization f act hI.toInvertibleSheaf.dual linD) :
    letI := act
    letI : MulAction (𝟙_ (Over S) ⟶ T) (ComplexPoint (Over.mk f)) :=
      CategoryTheory.Hom.mulAction (𝟙_ (Over S))
    letI : MulAction ℂˣ (ComplexPoint (Over.mk f)) :=
      MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
    let core := topologicalLineBundleOnPoints (Over.mk f) hI.toInvertibleSheaf.dual.obj
      (TauCeti.SheafOfModules.LocalTrivializations.ofIsInvertible hI.toInvertibleSheaf.dual.obj)
    ∃ s : ∀ y, core.Fiber y,
      (∀ (t : ℂˣ) (y : ComplexPoint (Over.mk f)), A.lift t y (s y) = s (t • y)) ∧
      (∀ y, s y = 0 ↔ y ∈ Set.range (Point.map
        (Over.homMk I.subschemeι rfl : Over.mk (I.subschemeι ≫ f) ⟶ Over.mk f))) ∧
      ∀ y₀, ContMDiffOn 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ) ω
          (fun z ↦ (trivializationAt ℂ core.Fiber y₀ ⟨z, s z⟩).2)
          (trivializationAt ℂ core.Fiber y₀).baseSet ∧
        ∀ z ∈ (trivializationAt ℂ core.Fiber y₀).baseSet, s z = 0 →
          mfderiv 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ)
            (fun z ↦ (trivializationAt ℂ core.Fiber y₀ ⟨z, s z⟩).2) z ≠ 0 := by
  obtain ⟨σ, s, hσ, hs, hzero, hcoord⟩ := exists_topological_divisorSection f d e I hI
  refine ⟨s, ?_, hzero, hcoord⟩
  let _ := act
  let q := (snd T (Over.mk f)).left
  have : IsIso ((Scheme.Modules.pullback q).ihomComparison hI.toInvertibleSheaf.obj) :=
    FiniteLocallyFreeSheaf.isIso_pullback_ihomComparison
      ((InvertibleSheaf.toFiniteLocallyFree Y).obj hI.toInvertibleSheaf) q
  have := mono_dual_comparison q hI.toInvertibleSheaf.obj hI.toInvertibleSheaf.dual.obj
    (InvertibleSheaf.dual_obj hI.toInvertibleSheaf)
  have hinv := app_pullbackSections_eq_of_dual (ModObj.smul (M := T) (X := Over.mk f)).left q
    hI.toInvertibleSheaf.obj hI.toInvertibleSheaf.dual.obj
    (eqToHom hI.toInvertibleSheaf_obj ≫ I.sheafι)
    (eqToHom (InvertibleSheaf.dual_obj hI.toInvertibleSheaf)) _ hσ linI.pullbackIso hincl
    linD.pullbackIso.hom hdual
  rw [Equiv.apply_symm_apply] at hinv
  exact A.lift_section f act hI.toInvertibleSheaf.dual linD σ hinv s hs

end HodgeAtoms
