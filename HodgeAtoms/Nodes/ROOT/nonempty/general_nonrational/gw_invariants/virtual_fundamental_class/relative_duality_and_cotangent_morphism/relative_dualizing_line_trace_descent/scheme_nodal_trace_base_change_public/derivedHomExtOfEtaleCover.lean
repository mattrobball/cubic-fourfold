module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_dualizing_line_base_change
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.is_projective_nodal_trace
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_derived_flat_base_change_comparison
public import Mathlib.Algebra.Homology.DerivedCategory.FullyFaithful
public import Mathlib.Algebra.Homology.DerivedCategory.TStructure
public import Mathlib.CategoryTheory.Triangulated.TStructure.TruncLTGE
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_trace_base_change
public import HodgeAtoms.Nodes.«def».SchemeModuleDerivedPullbackComposition_public.derivedPullbackComp
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_trace_base_change_public.homologyDerivedPullbackFlat
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_trace_base_change_public.etaleCoverHelpers
import StacksFrontier.AlgebraicGeometry.Descent.FpqcEffective023T

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open TauCeti.SymmetricAlgebra (homogeneousSubmodule projToSpec)
open _root_.AlgebraicGeometry.Scheme.Modules (derivedPushforwardBaseChange derivedPullbackComp
  derivedStructureSheaf derivedPullbackStructureSheafIso pullback)

namespace HodgeAtoms

universe u

attribute [local instance] HasDerivedCategory.standard
attribute [local instance] _root_.HodgeAtoms.nodalTracePullbackHasLeftDerivedFunctor

local notation "L[" f "]" => Functor.totalLeftDerived
  (Functor.mapHomologicalComplex (Scheme.Modules.pullback f) (ComplexShape.up ℤ) ⋙
    DerivedCategory.Q) DerivedCategory.Q (HomologicalComplex.quasiIso _ (ComplexShape.up ℤ))
local notation "α[" f "]" => Functor.totalLeftDerivedCounit
  (Functor.mapHomologicalComplex (Scheme.Modules.pullback f) (ComplexShape.up ℤ) ⋙
    DerivedCategory.Q) DerivedCategory.Q (HomologicalComplex.quasiIso _ (ComplexShape.up ℤ))
set_option quotPrecheck false
local notation "R[" f "]" => Stacks.Duality.derivedPushforward f
local notation "OneTerm[" C "]" => CochainComplex.singleFunctor (Scheme.Modules C) (-1)
local notation "DualizingLine[" f "]" => schemeNodalDualizingLine (𝟙 _) f f (Category.comp_id f)
/-- `E[C, f]`: the direct image of the nodal line placed in degree `-1`. -/
local notation "E[" C ", " f "]" =>
  (R[f]).obj ((DerivedCategory.singleFunctor (Scheme.Modules C) (-1)).obj DualizingLine[f])
local notation "can[" g "]" => Iso.hom (derivedPullbackStructureSheafIso g)

/-- Two maps from an object in degrees at most zero to the structure sheaf agree if their derived
pullbacks agree on an étale cover by affine schemes. -/
theorem derivedHom_ext_of_etale_cover {S : Scheme.{u}} (E : DerivedCategory S.Modules) [E.IsLE 0]
    (hE : ((DerivedCategory.homologyFunctor S.Modules 0).obj E).IsQuasicoherent)
    (τ υ : E ⟶ derivedStructureSheaf S)
    (h : ∀ s : S, ∃ (R : CommRingCat.{u}) (q : Spec R ⟶ S) (v : Spec R), Etale q ∧ q v = s ∧
      L[q].map τ = L[q].map υ) : τ = υ := by
  obtain ⟨β, -⟩ := exists_homology_derivedPullback_flat.{u} 0
  choose R q v het hv hq using h
  have hflat : ∀ s, Flat (q s) := fun s =>
    have := het s
    (Etale.iff_flat_and_formallyUnramified.mp (het s)).1
  have hN : ((DerivedCategory.homologyFunctor S.Modules 0).obj
      (derivedStructureSheaf S)).IsQuasicoherent :=
    (SheafOfModules.isQuasicoherent S.ringCatSheaf).prop_of_iso
      ((DerivedCategory.singleFunctorCompHomologyFunctorIso S.Modules 0).app
        (SheafOfModules.unit S.ringCatSheaf)).symm
      (show SheafOfModules.IsQuasicoherent (SheafOfModules.unit S.ringCatSheaf) from inferInstance)
  have hcov := etaleCover_mem_fpqcPrecoverage q het fun y => ⟨y, v y, hv y⟩
  have hGE : (derivedStructureSheaf S).IsGE 0 := (singleFunctor_isGE_isLE _).1
  have hLE : (derivedStructureSheaf S).IsLE 0 := (singleFunctor_isGE_isLE _).2
  apply derivedHom_ext_homologyZero
  refine Stacks.Descent.hom_ext_of_pullback_map_eq_fpqc (fun i : ULift.{u + 1} S => q i.down) hcov
    fun i => ?_
  obtain ⟨s⟩ := i
  have := hflat s
  exact functor_map_eq_of_iso (β (q s)) (congrArg
    (DerivedCategory.homologyFunctor (Scheme.Modules (Spec (R s))) 0).map (hq s))

end HodgeAtoms
