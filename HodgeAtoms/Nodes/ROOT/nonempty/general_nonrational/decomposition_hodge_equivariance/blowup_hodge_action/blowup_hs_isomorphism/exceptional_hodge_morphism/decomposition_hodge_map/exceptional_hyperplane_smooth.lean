module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.def.projective_bundle_hyperplane_line_bundle
public import TauCeti.AlgebraicGeometry.NormalCone.Basic
public import TauCeti.AlgebraicGeometry.IdealSheaf.Module
public import HodgeConjecture.Definitions.AlgebraicGeometry.ProjectiveSpace
public import Mathlib.Basic.Complex.Basic
public import TauCeti.Topology.PureDimension
import HodgeConjecture.Lemmas.AlgebraicGeometry.Smooth.Equidimensional
import HodgeConjecture.Lemmas.AlgebraicGeometry.Cycle.Component.Dimension
import HodgeAtoms.Nodes.def.projective_bundle_hyperplane_line_bundle.projective_bundle_smooth_of_relative_dimension
import TauCeti.Topology.KrullDimension.ClosedCover
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth


@[expose] public section

open AlgebraicGeometry CategoryTheory

namespace HodgeAtoms

/-- If `Z` has complex dimension `dimZ` and codimension `r` in `X`, the projective bundle
of its normal bundle is smooth of relative dimension `dimZ + r - 1` over `Spec ℂ`. -/
@[blueprint "ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.blowup_hs_isomorphism.exceptional_hodge_morphism.decomposition_hodge_map.exceptional_hyperplane_smooth"]
theorem exceptional_hyperplane_smooth
    (X Z : Scheme.{0}) (i : Z ⟶ X) (dimZ r : ℕ)
    (fX : X ⟶ Spec (CommRingCat.of ℂ)) (fZ : Z ⟶ Spec (CommRingCat.of ℂ))
    (hcomp : i ≫ fX = fZ)
    [AlgebraicGeometry.IsIntegral X] [AlgebraicGeometry.IsIntegral Z] [Smooth fX] [IsProjective fX]
    [Smooth fZ] [IsClosedImmersion i]
    (hr : 2 ≤ r) (hXdim : TauCeti.IsPureDimensional (dimZ + r) X)
    (hZdim : TauCeti.IsPureDimensional dimZ Z)
    (hN : Scheme.Modules.isFiniteLocallyFree Z (SheafOfModules.dual i.conormal.obj))
    (hRank : ∀ z : Z, ∃ U : Z.Opens, z ∈ U ∧
      Nonempty ((Scheme.Modules.restrictFunctor (Scheme.Opens.ι U)).obj (SheafOfModules.dual i.conormal.obj) ≅ SheafOfModules.free (Fin r))) :
    let bundle := projectiveBundleOfLines Z (SheafOfModules.dual i.conormal.obj) hN r (by omega)
      (fun z => by
        obtain ⟨U, hzU, hIso⟩ := hRank z
        exact ⟨U, hzU, hIso.map fun e => e ≪≫ SheafOfModules.freeCongr Equiv.ulift.symm⟩)
    let D := Over.mk (bundle.1.hom ≫ fZ)
    let d := dimZ + r - 1
    SmoothOfRelativeDimension d D.hom := by
  let bundle := projectiveBundleOfLines Z (SheafOfModules.dual i.conormal.obj) hN r (by omega)
    (fun z => by
      obtain ⟨U, hzU, hIso⟩ := hRank z
      exact ⟨U, hzU, hIso.map fun e => e ≪≫ SheafOfModules.freeCongr Equiv.ulift.symm⟩)
  let E : Z.Modules := SheafOfModules.dual i.conormal.obj
  let D := HodgeAtoms.Stack.dualQuasicoherent (⟨E, hN⟩ : TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf Z)
  letI F : Scheme.Modules _ := D.obj
  letI : F.IsQuasicoherent := D.property
  have hDualRank : ∀ z : Z, ∃ U : Z.Opens, z ∈ U ∧
      Nonempty ((Scheme.Modules.restrictFunctor U.ι).obj F ≅
        SheafOfModules.free (ULift (Fin r))) := by
    intro z
    obtain ⟨U, hzU, hIso⟩ := hRank z
    obtain ⟨hIso⟩ := hIso
    refine ⟨U, hzU, ?_⟩
    refine ⟨?_⟩
    let Efl : TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf Z := ⟨E, hN⟩
    let alphaE := (Scheme.Modules.restrictFunctorIsoPullback U.ι).app E
    let alphaF := (Scheme.Modules.restrictFunctorIsoPullback U.ι).app F
    have hF : F = Efl.dual.obj := by rfl
    have hRight : ((TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.pullback U.ι).obj Efl).dual.obj =
        SheafOfModules.dual ((Scheme.Modules.pullback U.ι).obj E) := by
      rw [TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.dual_obj]
      exact congrArg (fun M => SheafOfModules.dual M)
        (TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.pullback_obj_obj U.ι Efl)
    have hPullDualMid : ((TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.pullback U.ι).obj Efl.dual).obj ≅
        SheafOfModules.dual ((Scheme.Modules.pullback U.ι).obj E) :=
      (asIso (TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.pullbackDualIso U.ι Efl).hom.hom).trans
        (eqToIso hRight)
    have hPullDualFirst : (Scheme.Modules.pullback U.ι).obj F ≅
        ((TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.pullback U.ι).obj Efl.dual).obj :=
      eqToIso (congrArg (fun M : Z.Modules => (Scheme.Modules.pullback U.ι).obj M) hF) ≪≫
        eqToIso (TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.pullback_obj_obj
          U.ι Efl.dual).symm
    have hPullDual : (Scheme.Modules.pullback U.ι).obj F ≅
        SheafOfModules.dual ((Scheme.Modules.pullback U.ι).obj E) :=
      hPullDualFirst.trans hPullDualMid
    exact (alphaF ≪≫ hPullDual ≪≫
      (SheafOfModules.dualIso alphaE.symm) ≪≫
      (SheafOfModules.dualIso hIso) ≪≫
      (TauCeti.SheafOfModules.dualFreeIso (I := Fin r)) ≪≫
      (SheafOfModules.freeCongr Equiv.ulift.symm))
  have hBundle' : SmoothOfRelativeDimension (r - 1) F.projectiveBundleπ :=
    HodgeAtoms.projectiveBundle_smoothOfRelativeDimension F r (by omega) hDualRank
  have hBundle : SmoothOfRelativeDimension (r - 1) bundle.1.hom := by
    dsimp [bundle, projectiveBundleOfLines]
    exact hBundle'
  have hBase : SmoothOfRelativeDimension dimZ fZ := by
    have hUniv : (Set.univ : Set Z) ∈ irreducibleComponents Z := by
      rw [irreducibleComponents_eq_singleton]
      simp
    have hCompDim : topologicalKrullDim (Set.univ : Set Z) = dimZ := by
      exact (TauCeti.isPureDimensional_iff.mp hZdim) Set.univ hUniv
    have hKDim : topologicalKrullDim Z = dimZ := by
      rw [TauCeti.topologicalKrullDim_eq_iSup_irreducibleComponents,
        irreducibleComponents_eq_singleton]
      simpa [hCompDim]
    have horder : Order.krullDim Z = (dimZ : WithBot ℕ∞) := by
      rw [← Scheme.topologicalKrullDim_eq_orderKrullDim]
      exact hKDim
    have hDim : TopologicalSpace.dim Z = dimZ := by
      rw [TopologicalSpace.dim_eq_krullDim, horder]
      simp
    rw [← hDim]
    infer_instance
  letI : SmoothOfRelativeDimension (r - 1) bundle.1.hom := hBundle
  letI : SmoothOfRelativeDimension dimZ fZ := hBase
  have hComp : SmoothOfRelativeDimension ((r - 1) + dimZ) (bundle.1.hom ≫ fZ) :=
    AlgebraicGeometry.smoothOfRelativeDimension_comp (r - 1) dimZ bundle.1.hom fZ
  change SmoothOfRelativeDimension (dimZ + r - 1) (bundle.1.hom ≫ fZ)
  convert hComp using 1 <;> omega

end HodgeAtoms
