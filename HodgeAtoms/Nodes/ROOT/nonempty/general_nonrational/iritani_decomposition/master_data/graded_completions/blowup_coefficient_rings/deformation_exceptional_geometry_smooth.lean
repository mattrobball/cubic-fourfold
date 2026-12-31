module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.master_blowup
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry_public.degenerationGeometry
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_dualizing_line.nodal_lci_chart_exists.conormal_free_over_regular_sequence_open
import HodgeAtoms.Nodes.«def».projective_bundle_hyperplane_line_bundle.projective_bundle_free_smooth
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle.stack_projective_bundle_test_cartesian_square
import TauCeti.Algebra.Category.ModuleCat.Sheaf.Quasicoherent.Biprod
import TauCeti.AlgebraicGeometry.Modules.Pullback.Basic
import StacksFrontier.AlgebraicGeometry.Stacks.SmoothLocusChangeOfBase
import StacksFrontier.Topology.Sheaves.Cohomology.StrictlyPerfect.LocallyStrictlyPerfectGradedDual
import StacksFrontier.AlgebraicGeometry.Modules.QuasicoherentOverEquiv
import Mathlib.Algebra.Category.ModuleCat.Sheaf.Abelian
import Mathlib.Algebra.Category.ModuleCat.Sheaf.Limits
import Mathlib.CategoryTheory.Preadditive.Biproducts
import StacksFrontier.AlgebraicGeometry.IdealPowerHomColimit.Extension
import StacksFrontier.AlgebraicGeometry.ProjectiveBundle.LocallyFreeSmooth
import TauCeti.Algebra.Category.ModuleCat.Sheaf.Restriction
import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.GradedForgetColimits
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory
open TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open scoped AlgebraicGeometry

namespace HodgeAtoms.BlowupCoefficientRings

set_option quotPrecheck false

local notation "S[" K "]" => Spec (CommRingCat.of K)
local notation "Pline[" S "]" => Over.mk (ProjectiveSpace.toBase (Fin 2) S)
local notation "C[" X "," I "]" => masterBlowupCentre X I

/-- The deformation exceptional divisor is smooth over `K`: under
`g.deformationExceptional` it is a projective bundle over the smooth centre `Z`, locally
free of positive rank on the regular-sequence charts of `g.centerRegular`. -/
@[blueprint "deformation_exceptional_geometry_smooth"]
theorem deformationExceptionalGeometrySmooth
    {K : Type} [Field K]
    (X : Over S[K])
    (I : X.left.IdealSheafData)
    [Smooth (I.subschemeι ≫ X.hom)]
    (model : Σ T : Grp (Over S[K]), ModObj T.X Pline[S[K]] :=
      standardProjectiveLineScalingAction S[K])
    (g : degenerationGeometry X I model) :
    Smooth (C[X,I].exceptionalDivisor.subschemeι ≫ C[X,I].blowUpπ ≫
      (X ⊗ Pline[S[K]]).hom) := by
  classical
  let Fmod : I.subscheme.Modules :=
    @CategoryTheory.Limits.biprod I.subscheme.Modules _ _
      ((Scheme.Hom.conormal I.subschemeι).obj : I.subscheme.Modules) (𝟙_ I.subscheme.Modules)
      (CategoryTheory.Limits.HasBinaryBiproducts.has_binary_biproduct _ _)
  haveI : Fmod.IsQuasicoherent := g.sumQC
  -- Smoothness of the projective bundle projection, locally on the centre.
  have hloc : ∀ z : I.subscheme, ∃ U : I.subscheme.Opens, z ∈ U ∧
      Smooth (pullback.snd
        ((Fmod : I.subscheme.Modules).projectiveBundleπ) U.ι) := by
    intro z
    obtain ⟨A, hzA, rs, hrs_reg, hrs_ker⟩ := g.centerRegular.2 z
    set W : I.subscheme.Opens := I.subschemeι ⁻¹ᵁ (A : X.left.Opens) with hWdef
    have hzW : z ∈ W := hzA
    obtain ⟨hCfree⟩ := HodgeAtoms.conormal_free_over_regular_sequence_open
      I.subschemeι A rs hrs_reg.toIsWeaklyRegular hrs_ker
    have eC : (Scheme.Modules.restrictFunctor W.ι).obj
          (Scheme.Hom.conormal I.subschemeι).obj ≅
        SheafOfModules.free (ULift.{0} (Fin rs.length)) :=
      (Stacks.Modules.overEquivObjOverIso W _).symm ≪≫
        (Scheme.Modules.overEquiv W).functor.mapIso hCfree.symm ≪≫
        (Scheme.Modules.overEquivFunctorObjFreeIso W _)
    have eU : (Scheme.Modules.restrictFunctor W.ι).obj (𝟙_ I.subscheme.Modules) ≅
        SheafOfModules.free PUnit.{1} :=
      ((Scheme.Modules.restrictFunctorIsoPullback W.ι).app _) ≪≫
        (Scheme.Modules.pullbackObjUnitIso W.ι) ≪≫
        (TauCeti.SheafOfModules.freePUnitIsoUnit _).symm
    have eidx : (ULift.{0} (Fin rs.length) ⊕ PUnit.{1}) ≃
        ULift.{0} (Fin (rs.length + 1)) :=
      (Equiv.sumCongr Equiv.ulift (Equiv.ofUnique _ _)).trans
        (finSumFinEquiv.trans Equiv.ulift.symm)
    have eG : (Scheme.Modules.restrictFunctor W.ι).obj
          (Fmod) ≅
        SheafOfModules.free (ULift.{0} (Fin (rs.length + 1))) :=
      (@CategoryTheory.Functor.mapBiprod _ _ _ _ _ _ (Scheme.Modules.restrictFunctor W.ι)
        ((Scheme.Hom.conormal I.subschemeι).obj : I.subscheme.Modules) (𝟙_ I.subscheme.Modules)
        (CategoryTheory.Limits.HasBinaryBiproducts.has_binary_biproduct _ _) _
        (Stacks.AlgebraicGeometry.IdealPowerHomColimit.preservesBinaryBiproduct_restrictFunctor W _ _)) ≪≫
        (@CategoryTheory.Limits.biprod.mapIso _ _ _ _ _ _ _
          (CategoryTheory.Limits.HasBinaryBiproducts.has_binary_biproduct _ _)
          (CategoryTheory.Limits.HasBinaryBiproducts.has_binary_biproduct _ _) eC eU) ≪≫
        (TauCeti.SheafOfModules.freeBiprodIso _ _) ≪≫
        (Stacks.SheafOfModules.freeIsoOfEquiv eidx)
    have hGsm : Smooth ((Scheme.Modules.restrictFunctor W.ι).obj
          (Fmod) : W.toScheme.Modules).projectiveBundleπ := by
      haveI := HodgeAtoms.projectiveBundle_free_smooth
        ((Scheme.Modules.restrictFunctor W.ι).obj
          (Fmod))
        (rs.length + 1) (Nat.succ_le_succ (Nat.zero_le _)) ⟨eG⟩
      exact AlgebraicGeometry.SmoothOfRelativeDimension.smooth (rs.length + 1 - 1) _
    have hs := HodgeAtoms.Stack.projectiveBundleMap_ofIso_isPullback W.ι
      (Fmod) _
      ((Scheme.Modules.restrictFunctorIsoPullback W.ι).app _).symm
    have hpull : Smooth (pullback.snd
        ((Fmod : I.subscheme.Modules).projectiveBundleπ) W.ι) := by
      have hcomp : Smooth (hs.isoPullback.hom ≫ pullback.snd
          ((Fmod : I.subscheme.Modules).projectiveBundleπ) W.ι) := by
        rw [hs.isoPullback_hom_snd]
        exact hGsm
      exact (Stacks.AlgebraicGeometry.Stack.smooth_iso_comp_iff hs.isoPullback.hom _).mp hcomp
    exact ⟨W, hzW, hpull⟩
  have hFsm : Smooth ((Fmod : I.subscheme.Modules).projectiveBundleπ) := by
    choose U hzU hU using hloc
    have hcover : TopologicalSpace.IsOpenCover U :=
      TopologicalSpace.IsOpenCover.mk (by
        apply le_antisymm le_top
        intro x _
        rw [TopologicalSpace.Opens.mem_iSup]
        exact ⟨x, hzU x⟩)
    let 𝒰 := Scheme.openCoverOfIsOpenCover I.subscheme U hcover
    haveI : IsZariskiLocalAtTarget (@AlgebraicGeometry.Smooth) := Stacks.isZariskiLocalAtTarget_smooth
    apply (IsZariskiLocalAtTarget.iff_of_openCover 𝒰).mpr
    intro i
    exact hU i
  -- Transport along `g.deformationExceptional` to a map `Ê → Z`.
  have hEZ : Smooth ((masterExceptionalProj (X ⊗ Pline[S[K]]) C[X,I]).left ≫
      g.centerIso.hom) := by
    rw [← g.deformationExceptional_over]
    exact (Stacks.AlgebraicGeometry.Stack.smooth_iso_comp_iff g.deformationExceptional.hom _).mpr hFsm
  -- Factor the structure map of `Ê` through `Z`.
  have heq : ((masterExceptionalProj (X ⊗ Pline[S[K]]) C[X,I]).left ≫
        g.centerIso.hom) ≫ (I.subschemeι ≫ X.hom) =
      C[X,I].exceptionalDivisor.subschemeι ≫ C[X,I].blowUpπ ≫
        (X ⊗ Pline[S[K]]).hom := by
    have hπ := Over.w (masterExceptionalProj (X ⊗ Pline[S[K]]) C[X,I])
    have hslice : (CartesianMonoidalCategory.lift (𝟙 X)
          (toUnit X ≫ scalingActionEndpoint (B := S[K]) (0 : Fin 2))).left ≫
        (X ⊗ Pline[S[K]]).hom = X.hom :=
      Over.w _
    have hcent := g.centerIso_over
    have step1 : ((masterExceptionalProj (X ⊗ Pline[S[K]]) C[X,I]).left ≫
          g.centerIso.hom) ≫ (I.subschemeι ≫ X.hom) =
        (masterExceptionalProj (X ⊗ Pline[S[K]]) C[X,I]).left ≫
          ((g.centerIso.hom ≫ I.subschemeι ≫
            (CartesianMonoidalCategory.lift (𝟙 X)
              (toUnit X ≫ scalingActionEndpoint (B := S[K]) (0 : Fin 2))).left) ≫
            (X ⊗ Pline[S[K]]).hom) := by
      rw [← hslice]
      simp only [CategoryTheory.Category.assoc]
    calc ((masterExceptionalProj (X ⊗ Pline[S[K]]) C[X,I]).left ≫
            g.centerIso.hom) ≫ (I.subschemeι ≫ X.hom)
        = (masterExceptionalProj (X ⊗ Pline[S[K]]) C[X,I]).left ≫
            ((g.centerIso.hom ≫ I.subschemeι ≫
              (CartesianMonoidalCategory.lift (𝟙 X)
                (toUnit X ≫ scalingActionEndpoint (B := S[K]) (0 : Fin 2))).left) ≫
              (X ⊗ Pline[S[K]]).hom) := step1
      _ = (masterExceptionalProj (X ⊗ Pline[S[K]]) C[X,I]).left ≫
            (C[X,I].subschemeι ≫ (X ⊗ Pline[S[K]]).hom) := by rw [hcent]
      _ = C[X,I].exceptionalDivisor.subschemeι ≫
            (C[X,I].blowUpπ ≫ (X ⊗ Pline[S[K]]).hom) := hπ
      _ = C[X,I].exceptionalDivisor.subschemeι ≫ C[X,I].blowUpπ ≫
            (X ⊗ Pline[S[K]]).hom := (CategoryTheory.Category.assoc _ _ _).symm
  rw [← heq]
  haveI := hEZ
  infer_instance

end HodgeAtoms.BlowupCoefficientRings
