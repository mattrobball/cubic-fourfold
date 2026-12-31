module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.PullbackContinuous
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Quasicoherent
public import Mathlib.CategoryTheory.Sites.Continuous
import StacksFrontier.AlgebraicGeometry.Topologies.QuasicoherentSiteEquivalenceExtensions
import StacksFrontier.AlgebraicGeometry.Topologies.QuasicoherentOnSiteOfPresentation
import StacksFrontier.AlgebraicGeometry.Topologies.QuasicoherentRestrictScalars
import StacksFrontier.AlgebraicGeometry.Topologies.QuasicoherentCokernels
import StacksFrontier.CategoryTheory.Sites.Modules.Colimits
import StacksFrontier.AlgebraicGeometry.Descent.AssociatedModule.GlobalGenerators
import StacksFrontier.AlgebraicGeometry.Spaces.SpacesEtaleModelEtaleModulesComparison
import StacksFrontier.Cotangent.SheavesOfRings.RingedToposTransitivityTriangleDerived

@[expose] public section

namespace HodgeAtoms.Stack

open CategoryTheory

universe u₁ u₂ u₃ u₄ w

set_option backward.isDefEq.respectTransparency false in
/-- Reflection of quasi-coherence along the module pullback of an equivalence of ringed
sites: the site equivalence and its inverse are continuous and the structure ring sheaves
are identified. -/
@[blueprint "dm_etale_slice_qcoh_reflects"]
theorem dmEtaleSlice_qcoh_reflects
    {C : Type u₁} [Category.{u₂} C] {J : GrothendieckTopology C}
    {D : Type u₃} [Category.{u₄} D] {K : GrothendieckTopology D}
    (e : C ≌ D)
    (hE : Functor.IsContinuous e.functor J K)
    (hEInv : Functor.IsContinuous e.inverse K J)
    {S : Sheaf J RingCat.{w}} {R : Sheaf K RingCat.{w}}
    [∀ X : D, HasWeakSheafify (K.over X) AddCommGrpCat.{w}]
    [∀ X : C, HasWeakSheafify (J.over X) AddCommGrpCat.{w}]
    [∀ X : D, (K.over X).WEqualsLocallyBijective AddCommGrpCat.{w}]
    [∀ X : C, (J.over X).WEqualsLocallyBijective AddCommGrpCat.{w}]
    (φ : S ⟶ (e.functor.sheafPushforwardContinuous RingCat.{w} J K).obj R)
    (hφ : IsIso φ) (hadj : (SheafOfModules.pushforward.{w} φ).IsRightAdjoint)
    (M : SheafOfModules.{w} S)
    (h : SheafOfModules.isQuasicoherent R ((SheafOfModules.pullback.{w} φ).obj M)) :
    M.IsQuasicoherent := by
  haveI : e.functor.IsContinuous J K := hE
  haveI : e.inverse.IsContinuous K J := hEInv
  haveI : IsIso φ := hφ
  haveI : (SheafOfModules.pushforward.{w} φ).IsRightAdjoint := hadj
  haveI : ∀ X : C, HasSheafify (J.over X) AddCommGrpCat.{w} := fun X =>
    Stacks.AlgebraicGeometry.SheafOfModules.hasSheafify_of_locallyBijective
  haveI : ∀ X : D, HasSheafify (K.over X) AddCommGrpCat.{w} := fun X =>
    Stacks.AlgebraicGeometry.SheafOfModules.hasSheafify_of_locallyBijective
  haveI : e.functor.IsCocontinuous J K := by
    rw [e.toAdjunction.isCocontinuous_iff_coverPreserving]
    exact Functor.isContinuous_iff_coverPreserving.mp hEInv
  haveI : e.inverse.IsCocontinuous K J :=
    (e.symm.toAdjunction.isCocontinuous_iff_coverPreserving K J).mpr
      (Functor.isContinuous_iff_coverPreserving.mp hE)
  haveI : e.functor.IsDenseSubsite J K :=
    CategoryTheory.Equivalence.isDenseSubsite_functor_of_isCocontinuous J K e
  haveI : e.symm.functor.IsContinuous K J := hEInv
  haveI : e.symm.inverse.IsContinuous J K := hE
  let adj := e.toAdjunction
  let shAdj := adj.sheafPushforwardContinuous (E := RingCat.{w}) J K
  let ψ : R ⟶ (e.inverse.sheafPushforwardContinuous RingCat.{w} K J).obj S :=
    shAdj.unit.app R ≫ (e.inverse.sheafPushforwardContinuous RingCat.{w} K J).map (inv φ)
  haveI : IsIso ψ := by
    haveI : IsIso (shAdj.unit.app R) := by infer_instance
    infer_instance
  have H₁ : Functor.whiskerRight (NatTrans.op e.counit) R.obj =
      ψ.hom ≫ e.inverse.op.whiskerLeft φ.hom := by
    ext U : 2
    simp [ψ, shAdj, adj,
      Adjunction.sheafPushforwardContinuous_unit_app_hom_app]
  have H₂ : φ.hom ≫ e.functor.op.whiskerLeft ψ.hom ≫
      Functor.whiskerRight (NatTrans.op e.unit) S.obj = 𝟙 S.obj := by
    ext U : 2
    have hn := (inv φ).hom.naturality
    simp only [ObjectProperty.hom_inv, NatIso.isIso_inv_app,
      Functor.sheafPushforwardContinuous_obj_obj_obj, IsIso.eq_inv_comp] at hn
    have htri : e.functor.map (e.unit.app (Opposite.unop U)) ≫
        adj.counit.app (e.functor.obj (Opposite.unop U)) = 𝟙 _ :=
      adj.left_triangle_components _
    simp [ψ, shAdj, ← hn, ← Functor.map_comp_assoc, ← op_comp, htri]
  let Eqmods := SheafOfModules.pushforwardPushforwardEquivalence e φ ψ H₁ H₂
  have hpull : SheafOfModules.pullback.{w} φ ≅ SheafOfModules.pushforward.{w} ψ :=
    Adjunction.leftAdjointUniq (SheafOfModules.pullbackPushforwardAdjunction φ)
      Eqmods.symm.toAdjunction
  have hN : (Stacks.SheafOfModules.IsQuasicoherentOnSite ((SheafOfModules.pullback.{w} φ).obj M)) := by
    haveI := h
    exact Stacks.SheafOfModules.isQuasicoherentOnSite_of_isQuasicoherent _
  have hN' : (Stacks.SheafOfModules.IsQuasicoherentOnSite ((SheafOfModules.restrictScalars (inv ψ)).obj
      ((SheafOfModules.pullback.{w} φ).obj M))) :=
    Stacks.SheafOfModules.isQuasicoherentOnSite_restrictScalars_of_isIso (inv ψ) _ hN
  have hB : (Stacks.SheafOfModules.IsQuasicoherentOnSite ((SheafOfModules.pushforward.{w}
      (𝟙 (Stacks.SheafOfModules.reindexRing K e.symm S))).obj M)) := by
    have hiso : (SheafOfModules.restrictScalars (inv ψ)).obj
        ((SheafOfModules.pullback.{w} φ).obj M) ≅
        (SheafOfModules.pushforward.{w}
          (𝟙 (Stacks.SheafOfModules.reindexRing K e.symm S))).obj M := by
      refine (SheafOfModules.restrictScalars (inv ψ)).mapIso (hpull.app M) ≪≫ ?_
      refine (Stacks.SheafOfModules.pushforwardCompRestrictScalarsIso (inv ψ) (𝟙 S) ψ (𝟙 _) ?_).app M ≪≫ ?_
      · simp
      · exact (SheafOfModules.pushforward.{w}
          (𝟙 (Stacks.SheafOfModules.reindexRing K e.symm S))).mapIso
          (Stacks.SheafOfModules.restrictScalarsIdIso (𝟙 S) rfl M)
    exact Stacks.SheafOfModules.IsQuasicoherentOnSite.of_iso hiso hN'
  have hMOn : (Stacks.SheafOfModules.IsQuasicoherentOnSite M) := by
    haveI : e.symm.functor.IsContinuous K J := hEInv
    haveI : e.symm.inverse.IsContinuous J K := hE
    haveI : e.symm.inverse.IsDenseSubsite J K := ‹e.functor.IsDenseSubsite J K›
    exact Stacks.SheafOfModules.isQuasicoherentOnSite_of_reindex_ofUniv e.symm S M hB
  obtain ⟨I, U, hU, hP⟩ :=
    (Stacks.SheafOfModules.isQuasicoherentOnSite_iff_exists_cover_hasGlobalPresentation M).mp hMOn
  refine SheafOfModules.QuasicoherentData.isQuasicoherent
    { I := I, X := U, coversTop := hU, presentation := fun i => ?_ }
  haveI : ∀ N : SheafOfModules.{w} (S.over (U i)), Small.{w} N.sections := fun N =>
    Stacks.SheafOfModules.small_sections_of_isTerminal Over.mkIdTerminal N
  exact (hP i).nonempty_presentation_of_small_sections.some

end HodgeAtoms.Stack
