module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.Curves.Prestable
public import TauCeti.AlgebraicGeometry.NormalCone.Basic
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Free
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
import HodgeAtoms.Nodes.def.stack_layer.users.degree_substack.syntomic_relative_dimension_bridge
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_dualizing_line.smooth_locus_identity_chart
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.section_expansion_any_base.etale_charts
import StacksFrontier.AlgebraicGeometry.MoreMorphisms.RelativeRegularImmersion.SyntomicIntoSmooth
import StacksFrontier.AlgebraicGeometry.MoreMorphisms.LocalCompleteIntersection.Syntomic
import StacksFrontier.AlgebraicGeometry.Chow.BivariantLemmas.RegularImmersionGysinComposition
import StacksFrontier.AlgebraicGeometry.Chow.BivariantLemmas.VirtualNormalBundleOpenFactor
import StacksFrontier.AlgebraicGeometry.Chow.RelativeCycles.EffectiveSupportClosed
import StacksFrontier.AlgebraicGeometry.Conormal.SmoothRank
import StacksFrontier.AlgebraicGeometry.Conormal.OpenFactorization
import StacksFrontier.AlgebraicGeometry.Conormal.IdealSheafDataComparison
import StacksFrontier.AlgebraicGeometry.SheafPushforward.Basic
import StacksFrontier.AlgebraicGeometry.Modules.IdealSheafDataSubmodule
import StacksFrontier.AlgebraicGeometry.Modules.SubmoduleKernel
import StacksFrontier.AlgebraicGeometry.ConormalComparison.IdealSheafComparison
import StacksFrontier.AlgebraicGeometry.ProjectiveBundleConormal.BaseChange
import StacksFrontier.AlgebraicGeometry.ProjectiveBundleConormal.SectionsClause
import StacksFrontier.AlgebraicGeometry.Thickenings.OpenRestriction
import StacksFrontier.AlgebraicGeometry.FiberRank.Basic
import StacksFrontier.AlgebraicGeometry.FiberRank.ConstantRank
import StacksFrontier.AlgebraicGeometry.FiberRank.ConstantStalkRank
import StacksFrontier.AlgebraicGeometry.Flatness.Flattening.GenericFibreRankConstantOverOpen
import StacksFrontier.AlgebraicGeometry.FiniteLocallyFree.RankSliceSite
import StacksFrontier.AlgebraicGeometry.FormalGeometry.AlgebraizationCoherentFormal.NonAlgebraizableLevelEpi
import StacksFrontier.AlgebraicGeometry.NodalContraction.SmoothAt
import StacksFrontier.AlgebraicGeometry.SmoothAtJacobian.StalkCriterion
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.Locus.Dense
import TauCeti.AlgebraicGeometry.Curves.Node.Reduced

public section

open CategoryTheory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry

namespace HodgeAtoms

universe u

/-- The conormal sheaf of a closed immersion of a prestable family over an arbitrary
commutative ring into a smooth proper scheme of relative dimension `d` is locally free of
rank `d - 1`. This is the Noetherian-free form of the projective chart conormal rank. -/
theorem projectiveChart_conormal_finiteLocallyFreeOfRank_general
    {R : Type u} [CommRing R]
    {C P : Scheme.{u}} (f : C ⟶ Spec (CommRingCat.of R))
    [TauCeti.AlgebraicGeometry.PrestableFamily f]
    (p : P ⟶ Spec (CommRingCat.of R)) (d : ℕ)
    (hp : SmoothOfRelativeDimension d p) [IsProper p]
    (i : C ⟶ P) [IsClosedImmersion i] (hi : i ≫ p = f) (hpos : 1 ≤ d) :
    ∀ w : C, ∃ U : C.Opens, w ∈ U ∧
      Nonempty
        (SheafOfModules.free (R := C.ringCatSheaf.over U) (ULift.{u} (Fin (d - 1))) ≅
          ((@Scheme.Hom.conormal _ _ i
            (@IsImmersion.instOfIsClosedImmersion _ _ _
              (inferInstance : IsClosedImmersion i))).obj).over U) := by
  classical
  haveI hFlat : AlgebraicGeometry.Flat f :=
    TauCeti.AlgebraicGeometry.FamilyOfCurves.toFlat
  haveI : SmoothOfRelativeDimension d p := hp
  haveI : Smooth p := SmoothOfRelativeDimension.smooth d p
  have hsynT : TauCeti.AlgebraicGeometry.SyntomicOfRelativeDimension 1 f := inferInstance
  have hsynSt : Stacks.AlgebraicGeometry.SyntomicOfRelativeDimension 1 f :=
    (HodgeAtoms.Stack.syntomic_relative_dimension_bridge f 1).mp hsynT
  have hsyn : Stacks.AlgebraicGeometry.Syntomic (i ≫ p) := by
    rw [hi]
    exact hsynSt.1
  have hregSt : Stacks.AlgebraicGeometry.RegularIdealSheaf.IsRegularImmersion i :=
    Stacks.AlgebraicGeometry.isRegularImmersion_of_syntomic_of_smooth i p hsyn
  let E : C.Modules := Stacks.Chow.conormalModule i
  have e_conormal : i.conormal.obj ≅ E := by
    have hsub : i.ker.submodule =
        Stacks.AlgebraicGeometry.Scheme.IdealSheafData.unitSubmodule i.ker := by
      apply Stacks.AlgebraicGeometry.PushforwardIdealSubsheaf.submodule_ext_affineOpens
      intro U
      have h1 : (i.ker.submodule).toSubmodule.obj (op U.val) = i.ker.ideal U := by
        rw [← Scheme.IdealSheafData.sections_eq_ideal]
        rw [Scheme.IdealSheafData.submodule_obj]
      have h2 :=
        Stacks.AlgebraicGeometry.Scheme.IdealSheafData.unitSubmodule_obj_affine i.ker U
      exact h1.trans h2.symm
    let N : (SheafOfModules.unit P.ringCatSheaf).Submodule :=
      Stacks.AlgebraicGeometry.Scheme.IdealSheafData.unitSubmodule i.ker
    have hobj : ∀ U : P.Opens, N.toSubmodule.obj (op U) = i.ker.sections U := by
      intro U
      rw [show N = i.ker.submodule from hsub.symm]
      exact i.ker.submodule_obj (op U)
    have hmem2 : ∀ (U : (P.Opens)ᵒᵖ) (s : i.ker.sheaf.val.obj U),
        i.ker.sheafι.val.app U s ∈ N.toSubmodule.obj U := by
      intro U s
      have h := i.ker.sheafι_app_mem U.unop s
      exact (hobj U.unop).symm ▸ h
    have hinj : ∀ U : (P.Opens)ᵒᵖ, Function.Injective (i.ker.sheafι.val.app U) := by
      intro U
      exact i.ker.sheafι_app_injective U.unop
    have hsurj : ∀ (U : (P.Opens)ᵒᵖ), ∀ s ∈ N.toSubmodule.obj U,
        ∃ t, i.ker.sheafι.val.app U t = s := by
      intro U s hs
      have hs' : s ∈ i.ker.sections U.unop := (hobj U.unop) ▸ hs
      refine ⟨i.ker.sectionMk s hs', ?_⟩
      exact i.ker.sheafι_app_sectionMk s hs'
    let b : i.ker.sheaf ⟶ Stacks.AlgebraicGeometry.SheafOfModules.Submodule.asModules N :=
      N.lift i.ker.sheafι hmem2
    haveI : IsIso b := N.isIso_lift i.ker.sheafι hmem2 hinj hsurj
    have e_ker_sheaf : i.ker.sheaf ≅
        Stacks.AlgebraicGeometry.SheafOfModules.Submodule.asModules N := asIso b
    let e1 := (Scheme.Modules.pullback i).mapIso e_ker_sheaf
    let e2 :=
      Stacks.AlgebraicGeometry.Scheme.IdealSheafData.modulePullbackKerUnitSubmoduleIsoConormalSheaf i
    exact i.conormalObjIsoPullbackKer ≪≫ e1 ≪≫ e2
  have hIsFLF : Stacks.AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFree E :=
    Stacks.Chow.isFiniteLocallyFree_conormalModule i hregSt
  haveI := hIsFLF
  have hlocConst : IsLocallyConstant
      (Stacks.AlgebraicGeometry.Scheme.Modules.fiberRank E) :=
    Stacks.AlgebraicGeometry.Scheme.Modules.isLocallyConstant_fiberRank E
  let V : C.Opens := f.smoothLocus
  have hVsmooth : SmoothOfRelativeDimension 1 (V.ι ≫ f) :=
    (smoothLocus_identityChartData f).1
  -- The open in `P` corresponding to the smooth locus `V` of `C`.
  obtain ⟨U, hUV⟩ := HodgeAtoms.Stack.exists_open_preimage_eq_of_isClosedImmersion i V
  let i' : V.toScheme ⟶ U.toScheme := i.resLE U V hUV.ge
  have hi'_closed : IsClosedImmersion i' :=
    Stacks.AlgebraicGeometry.Scheme.Hom.isClosedImmersion_resLE i hUV
  haveI : IsClosedImmersion i' := hi'_closed
  have hsq : IsPullback i' V.ι U.ι i :=
    Stacks.Thickenings.isPullback_resLE_of_preimage_eq i hUV
  let iV : V.toScheme ⟶ P := i' ≫ U.ι
  haveI : IsImmersion iV := inferInstance
  have hiV_comp : iV ≫ p = V.ι ≫ f := by
    calc iV ≫ p = (i' ≫ U.ι) ≫ p := by rw [show iV = i' ≫ U.ι from rfl]
      _ = (V.ι ≫ i) ≫ p := by rw [hsq.w]
      _ = V.ι ≫ (i ≫ p) := Category.assoc _ _ _
      _ = V.ι ≫ f := by rw [hi]
  haveI : SmoothOfRelativeDimension 1 (iV ≫ p) := by
    rw [hiV_comp]
    exact hVsmooth
  -- The conormal sheaf of `iV` has rank `d - 1` by the smooth conormal rank theorem.
  have hrankV : Stacks.AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFreeOfRank
      (R := V.toScheme.ringCatSheaf)
      (Stacks.Conormal.conormalSheaf iV : V.toScheme.Modules) (d - 1) :=
    Stacks.Conormal.isFiniteLocallyFreeOfRank_conormalSheaf_of_smoothOfRelativeDimension
      iV p d 1
  -- Restriction of the conormal sheaf to the open source `V`.
  have hbaseIso : IsIso (Stacks.Conormal.conormalBaseChangeMap hsq.w) := by
    rw [Stacks.Conormal.conormalBaseChangeMap_eq_immersionConormalSheafMap]
    exact Stacks.Immersion.isIso_immersionConormalSheafMap_of_flat i' i V.ι U.ι hsq
  haveI : IsIso (Stacks.Conormal.conormalBaseChangeMap hsq.w) := hbaseIso
  let e_restrict : (Scheme.Modules.pullback V.ι).obj E ≅ Stacks.Chow.conormalModule iV :=
    asIso (Stacks.Conormal.conormalBaseChangeMap hsq.w) ≪≫
      (Stacks.Chow.immersionConormalSheafFactorIso U i'
        (rfl : i' ≫ U.ι = iV)).symm
  have hrank_all : ∀ w : C,
      Stacks.AlgebraicGeometry.Scheme.Modules.fiberRank E w = d - 1 := by
    intro w
    let S : Scheme.{u} := Spec (CommRingCat.of R)
    let s : S := f w
    let g : f.fiber s ⟶ Spec (S.residueField s) := f.fiberToSpecResidueField s
    haveI hPre : TauCeti.AlgebraicGeometry.PrestableFamily g := inferInstance
    haveI hgSyn : TauCeti.AlgebraicGeometry.SyntomicOfRelativeDimension 1 g :=
      TauCeti.AlgebraicGeometry.PrestableFamily.syntomic g
    haveI hglfp : LocallyOfFinitePresentation g :=
      TauCeti.AlgebraicGeometry.SyntomicOfRelativeDimension.locallyOfFinitePresentation 1 g
    have hgeo : AlgebraicGeometry.GeometricallyReduced g :=
      TauCeti.AlgebraicGeometry.AtWorstNodalOfRelativeDimensionOne.geometricallyReduced
        (TauCeti.AlgebraicGeometry.PrestableFamily.atWorstNodalOfRelativeDimensionOne (f := g))
    have hdense : Dense (g.smoothLocus : Set (f.fiber s)) :=
      @AlgebraicGeometry.Scheme.Hom.dense_smoothLocus_of_geometricallyReduced
        ((S.residueField s : Type u)) _ (f.fiber s) g hglfp hgeo
    haveI : Nonempty (f.fiber s) := ⟨f.asFiber w⟩
    obtain ⟨y, hy⟩ := hdense.nonempty
    have hySmooth : Stacks.InfinitesimalLifting.SmoothAt g y :=
      (Stacks.SmoothAtJacobian.condition1_iff_mem_smoothLocus g y).mpr hy
    let x : C := f.fiberι s y
    have hxbase : f x = s := Stacks.Chow.fiberι_apply_base f s y
    -- The fibre point `f.asFiber x` is the same point as `y`.
    have hcast : hxbase ▸ f.asFiber x = y :=
      Stacks.AlgebraicGeometry.Scheme.Hom.cast_asFiber_fiberι f s y hxbase
    have htrans : Stacks.InfinitesimalLifting.SmoothAt
        (f.fiberToSpecResidueField (f x)) (f.asFiber x) := by
      have hiff : ∀ {t : S} (h : s = t) (z : f.fiber s),
          Stacks.InfinitesimalLifting.SmoothAt (f.fiberToSpecResidueField t) (h ▸ z) ↔
          Stacks.InfinitesimalLifting.SmoothAt (f.fiberToSpecResidueField s) z := by
        intro t h z
        cases h
        rfl
      have h' := (hiff hxbase.symm y).mpr hySmooth
      have hcast' : hxbase.symm ▸ y = f.asFiber x := by
        have cast_cancel : ∀ {a b : S} (h : a = b) (z : f.fiber a),
            h.symm ▸ (h ▸ z) = z := by
          intro a b h z
          cases h
          rfl
        have hc := congrArg (fun z : f.fiber s => hxbase.symm ▸ z) hcast
        rw [cast_cancel hxbase (f.asFiber x)] at hc
        exact hc.symm
      simpa [hcast'] using h'
    have hxSm : Stacks.InfinitesimalLifting.SmoothAt f x :=
      Stacks.AlgebraicGeometry.smoothAt_of_flat_of_smoothAt_fiber f hFlat x htrans
    have hxV : x ∈ V :=
      (Stacks.SmoothAtJacobian.condition1_iff_mem_smoothLocus f x).mp hxSm
    let xV : V.toScheme := ⟨x, hxV⟩
    haveI : ConnectedSpace (f.fiber s) := inferInstance
    have hpre : _root_.IsPreconnected (Set.range (f.fiberι s).base) := by
      have himg : _root_.IsPreconnected ((f.fiberι s).base '' (Set.univ : Set (f.fiber s))) :=
        _root_.IsPreconnected.image PreconnectedSpace.isPreconnected_univ _
          (f.fiberι s).continuous.continuousOn
      simpa [Set.image_univ] using himg
    have hwmem : w ∈ Set.range (f.fiberι s).base := by
      refine ⟨f.asFiber w, ?_⟩
      exact AlgebraicGeometry.Scheme.Hom.fiberι_asFiber f w
    have hxmem : x ∈ Set.range (f.fiberι s).base := ⟨y, rfl⟩
    have hconst_wx : Stacks.AlgebraicGeometry.Scheme.Modules.fiberRank E w =
        Stacks.AlgebraicGeometry.Scheme.Modules.fiberRank E x :=
      hlocConst.apply_eq_of_isPreconnected hpre hwmem hxmem
    have hIsoRank : Stacks.AlgebraicGeometry.Scheme.Modules.fiberRank E x =
        Stacks.AlgebraicGeometry.Scheme.Modules.fiberRank (Stacks.Chow.conormalModule iV) xV := by
      calc Stacks.AlgebraicGeometry.Scheme.Modules.fiberRank E x
          = Stacks.AlgebraicGeometry.Scheme.Modules.fiberRank E (V.ι xV) := rfl
        _ = Stacks.AlgebraicGeometry.Scheme.Modules.fiberRank
              ((Scheme.Modules.pullback V.ι).obj E) xV :=
            (Stacks.AlgebraicGeometry.Scheme.Modules.fiberRank_pullback_ι V E xV).symm
        _ = Stacks.AlgebraicGeometry.Scheme.Modules.fiberRank
              (Stacks.Chow.conormalModule iV) xV :=
            Stacks.AlgebraicGeometry.Scheme.Modules.fiberRank_eq_of_iso e_restrict xV
    have hrankV' : Stacks.AlgebraicGeometry.Scheme.Modules.fiberRank
        (Stacks.Chow.conormalModule iV) xV = d - 1 := by
      haveI : Stacks.AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFreeOfRank
          (Stacks.Chow.conormalModule iV) (d - 1) := hrankV
      exact Stacks.AlgebraicGeometry.Scheme.Modules.fiberRank_eq_of_isFiniteLocallyFreeOfRank
        (Stacks.Chow.conormalModule iV) (d - 1) xV
    exact hconst_wx.trans (hIsoRank.trans hrankV')
  have hrankFLF : Stacks.AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFreeOfRank E (d - 1) :=
    Stacks.AlgebraicGeometry.Scheme.Modules.isFiniteLocallyFreeOfRank_of_forall_fiberRank_eq
      E (d - 1) hrank_all
  intro w
  haveI : Stacks.AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFreeOfRank E (d - 1) := hrankFLF
  haveI hrankE : Stacks.AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFreeOfRank
      ((Stacks.Chow.conormalModule i).over (⊤ : C.Opens)) (d - 1) :=
    Stacks.AlgebraicGeometry.Scheme.Modules.isFiniteLocallyFreeOfRank_over E ⊤ (d - 1)
  obtain ⟨W, hwW, I, ⟨eI⟩, ⟨eFree⟩⟩ :=
    Stacks.AlgebraicGeometry.Scheme.Modules.exists_freeIso_of_isFiniteLocallyFreeOfRank_over
      E ⊤ (d - 1) (by trivial : w ∈ (⊤ : C.Opens))
  let eIdx : ULift.{u} (Fin (d - 1)) ≃ I := Equiv.ulift.trans eI.symm
  have hfreeUL : SheafOfModules.free (R := C.ringCatSheaf.over W)
        (ULift.{u} (Fin (d - 1))) ≅
      SheafOfModules.free (R := C.ringCatSheaf.over W) I :=
    (SheafOfModules.freeFunctor (R := C.ringCatSheaf.over W)).mapIso eIdx.toIso
  let overIso : (Stacks.Chow.conormalModule i).over W ≅ (i.conormal.obj).over W :=
    (SheafOfModules.overFunctor (R := C.ringCatSheaf) W).mapIso e_conormal.symm
  exact ⟨W, hwW, ⟨hfreeUL ≪≫ eFree ≪≫ overIso⟩⟩

end HodgeAtoms

end
