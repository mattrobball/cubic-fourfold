module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Geometry.Manifold.Complex
public import TauCeti.Analysis.Normed.Module.Alternating.Dual
public import TauCeti.LinearAlgebra.ExteriorPower.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.FiniteRank.ExteriorPower
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hodge_component.dolbeault_cohomology.holomorphic_exterior_bundle.cotangent_exterior_transition_laws
public import Mathlib.Algebra.Homology.ComplexShape
public import Mathlib.CategoryTheory.Abelian.FunctorCategory
public import Mathlib.CategoryTheory.Countable
public import Mathlib.CategoryTheory.Extensive
public import Mathlib.CategoryTheory.Limits.Sifted
public import Mathlib.Order.SuccPred.Fin
public import Mathlib.Topology.Compactness.Paracompact
public import TauCeti.Topology.VectorBundle.Core.Congr
public import Mathlib.Geometry.Manifold.VectorField.Pullback

@[expose] public section

open Bundle Set
open scoped Bundle Manifold

universe u v

namespace HodgeAtoms.ExteriorPower

/-- The exterior power of a finite-dimensional space carries the norm pulled back from its
finite coordinate space along the chosen Mathlib basis. -/
noncomputable scoped instance normedAddCommGroup
    {𝕜 F : Type*} [NontriviallyNormedField 𝕜] [AddCommGroup F] [Module 𝕜 F]
    [FiniteDimensional 𝕜 F] (p : ℕ) : NormedAddCommGroup (⋀[𝕜]^p F) :=
  let b := Module.finBasis 𝕜 (⋀[𝕜]^p F)
  NormedAddCommGroup.induced _ _ b.equivFun b.equivFun.injective

/-- Scalar multiplication is compatible with the coordinate norm on the exterior power. -/
noncomputable scoped instance normedSpace
    {𝕜 F : Type*} [NontriviallyNormedField 𝕜] [AddCommGroup F] [Module 𝕜 F]
    [FiniteDimensional 𝕜 F] (p : ℕ) : NormedSpace 𝕜 (⋀[𝕜]^p F) :=
  NormedSpace.induced 𝕜 _ _ (Module.finBasis 𝕜 (⋀[𝕜]^p F)).equivFun

end HodgeAtoms.ExteriorPower

open scoped HodgeAtoms.ExteriorPower

/-- The exterior pairing, used to read an exterior cotangent vector as an alternating form.
Defined by its construction: transport along the continuous-to-linear dual identification,
then along the exterior pairing with the identity, then read the resulting alternating
linear map as continuous. -/
noncomputable def HodgeAtoms.exteriorCotangentToAlternating
    (p : ℕ) {𝕜 E : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [FiniteDimensional 𝕜 E] :
    (⋀[𝕜]^p (E →L[𝕜] 𝕜)) ≃ₗ[𝕜] (E [⋀^Fin p]→L[𝕜] 𝕜) :=
  let d : (E →L[𝕜] 𝕜) ≃ₗ[𝕜] (E →ₗ[𝕜] 𝕜) := LinearMap.toContinuousLinearMap.symm
  let hf : Function.Bijective (exteriorPower.map p d.toLinearMap) := by
    constructor
    · exact exteriorPower.map_injective d.symm.toLinearMap (by ext; simp [d])
    · exact exteriorPower.map_surjective d.surjective
  (LinearEquiv.ofBijective (exteriorPower.map p d.toLinearMap) hf).trans
    ((LinearEquiv.ofBijective (exteriorPower.pairingDual 𝕜 E p)
      (exteriorPower.bijective_pairingDual 𝕜 E p)).trans
      (exteriorPower.continuousAlternatingMapLinearEquiv 𝕜 E p 𝕜).symm)

/-- The pairing formula for `HodgeAtoms.exteriorCotangentToAlternating` on decomposable
exterior cotangent vectors. -/
theorem HodgeAtoms.exteriorCotangentToAlternating_ιMulti_apply
    (p : ℕ) {𝕜 E : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [FiniteDimensional 𝕜 E]
    (φ : Fin p → E →L[𝕜] 𝕜) (v : Fin p → E) :
    HodgeAtoms.exteriorCotangentToAlternating p
        (exteriorPower.ιMulti 𝕜 p φ) v =
      exteriorPower.pairingDual 𝕜 E p
        (exteriorPower.ιMulti 𝕜 p (fun i => (φ i).toLinearMap))
        (exteriorPower.ιMulti 𝕜 p v) := by
  simp [HodgeAtoms.exteriorCotangentToAlternating, exteriorPower.map_apply_ιMulti]

@[blueprint "def.def.ROOT.nonempty.noether_lefschetz_general.hodge_component.dolbeault_cohomology.holomorphic_exterior_bundle.concept_holomorphic_exterior_cotangent_bundle.finite_dimensional_exterior_dual_alternating_equivalence"]
theorem HodgeAtoms.finiteDimensionalExteriorDualAlternatingEquivalence
    (p : ℕ) {𝕜 E : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    [FiniteDimensional 𝕜 E] :
    ∃ e : (⋀[𝕜]^p (E →L[𝕜] 𝕜)) ≃ₗ[𝕜] (E [⋀^Fin p]→L[𝕜] 𝕜),
      ∀ (φ : Fin p → E →L[𝕜] 𝕜) (v : Fin p → E),
        e (exteriorPower.ιMulti 𝕜 p φ) v =
          exteriorPower.pairingDual 𝕜 E p
            (exteriorPower.ιMulti 𝕜 p (fun i => (φ i).toLinearMap))
            (exteriorPower.ιMulti 𝕜 p v) :=
  ⟨HodgeAtoms.exteriorCotangentToAlternating p,
    HodgeAtoms.exteriorCotangentToAlternating_ιMulti_apply p⟩




/-- The preferred cotangent pretrivialization has identity fibre coordinate at its centre,
so the transition from it to any chart is that chart's fibre coordinate. -/
theorem HodgeAtoms.cotangentCoordChangeFromPreferred
    {E : Type u} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (Y : Type v) [TopologicalSpace Y] [ChartedSpace E Y]
    [IsManifold (modelWithCornersSelf ℂ E) ⊤ Y] :
    let I : ModelWithCorners ℂ E E := modelWithCornersSelf ℂ E
    let C : Y → Type _ := fun _ => ℂ
    let P := Bundle.ContinuousLinearMap.vectorPrebundle (RingHom.id ℂ) E
      (TangentSpace I : Y → Type _) ℂ C
    let F := E →L[ℂ] ℂ
    let ι := {i : Pretrivialization F
      (π F (fun y : Y => TangentSpace I y →L[ℂ] ℂ)) //
        i ∈ P.pretrivializationAtlas}
    ∀ (i : ι) (y : Y) (hy : y ∈ i.1.baseSet),
      letI : i.1.IsLinear ℂ := P.pretrivialization_linear' i.1 i.2
      (P.coordChange (P.pretrivialization_mem_atlas y) i.2 y).toLinearMap =
        (i.1.linearEquivAt ℂ y hy).toLinearMap := by
  intro I C P F ι i y hy
  let t := trivializationAt E (TangentSpace I : Y → Type _) y
  let c := Bundle.Trivial.trivialization Y ℂ
  have ht : t.continuousLinearMapAt ℂ y = ContinuousLinearMap.id ℂ E := by
    rw [TangentBundle.continuousLinearMapAt_trivializationAt (mem_chart_source E y),
      mfderiv_extChartAt_self]
    rfl
  have hsymm (φ : F) : (P.pretrivializationAt y).symm y φ = φ := by
    change (Pretrivialization.continuousLinearMap (RingHom.id ℂ) t c).symm y φ = φ
    have hm : y ∈ t.baseSet ∩ c.baseSet := P.mem_base_pretrivializationAt y
    rw [Pretrivialization.continuousLinearMap_symm_apply' _ _ _ hm, ht,
      show c.symmL ℂ y = ContinuousLinearMap.id ℂ ℂ from
        Bundle.Trivial.symmL_trivialization ℂ Y ℂ y]
    ext x
    rfl
  apply LinearMap.ext
  intro φ
  change P.coordChange (P.pretrivialization_mem_atlas y) i.2 y φ = _
  rw [P.coordChange_apply _ _ ⟨P.mem_base_pretrivializationAt y, hy⟩, hsymm]
  rfl

/-- The finite-rank point-indexed coordinate core of the cotangent bundle of a manifold modeled
on `E`, obtained by transporting `TauCeti.pointIndexedCore` along a coordinate equivalence
`eF : (E →L[𝕜] 𝕜) ≃L[𝕜] (Fin n → 𝕜)`. -/
noncomputable def HodgeAtoms.cotangentFiniteRankCore
    {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    {E : Type u} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    {n : ℕ} (eF : (E →L[𝕜] 𝕜) ≃L[𝕜] (Fin n → 𝕜))
    (Y : Type v) [TopologicalSpace Y] [ChartedSpace E Y]
    [IsManifold (modelWithCornersSelf 𝕜 E) ⊤ Y] :
    TauCeti.FiniteRankBundleCore 𝕜 Y where
  rank := n
  core := (TauCeti.pointIndexedCore 𝕜 (E →L[𝕜] 𝕜)
    (fun y : Y => TangentSpace (modelWithCornersSelf 𝕜 E) y →L[𝕜] 𝕜)).congrModel eF
  indexAt_eq := fun x => by
    rw [VectorBundleCore.indexAt_congrModel]
    exact TauCeti.pointIndexedCore_indexAt 𝕜 (E →L[𝕜] 𝕜)
      (fun y : Y => TangentSpace (modelWithCornersSelf 𝕜 E) y →L[𝕜] 𝕜) x

/-- The finite-rank cotangent core inherits `C^⊤` transition maps from Mathlib's `ContMDiffVectorBundle`
structure on the continuous-linear-map bundle `TangentSpace →L[𝕜] 𝕜`. -/
theorem HodgeAtoms.cotangentFiniteRankCore_isContMDiff
    {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    {E : Type u} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    {n : ℕ} (eF : (E →L[𝕜] 𝕜) ≃L[𝕜] (Fin n → 𝕜))
    (Y : Type v) [TopologicalSpace Y] [ChartedSpace E Y]
    [IsManifold (modelWithCornersSelf 𝕜 E) ⊤ Y] :
    (HodgeAtoms.cotangentFiniteRankCore eF Y).core.IsContMDiff (modelWithCornersSelf 𝕜 E) ⊤ := by
  let I : ModelWithCorners 𝕜 E E := modelWithCornersSelf 𝕜 E
  let F := E →L[𝕜] 𝕜
  let pt := TauCeti.pointIndexedCore 𝕜 F (fun y : Y => TangentSpace I y →L[𝕜] 𝕜)
  have hpt : pt.IsContMDiff I ⊤ := ⟨fun x₁ x₂ => by
    have hb (x : Y) : pt.baseSet x =
        (trivializationAt F (fun y : Y => TangentSpace I y →L[𝕜] 𝕜) x).baseSet := by
      change (pt.localTriv x).baseSet = _
      exact TauCeti.pointIndexedCore_localTriv_baseSet 𝕜 F
        (fun y : Y => TangentSpace I y →L[𝕜] 𝕜) x
    rw [hb x₁, hb x₂]
    refine (contMDiffOn_coordChangeL (IB := I) (n := ⊤)
      (trivializationAt F (fun y : Y => TangentSpace I y →L[𝕜] 𝕜) x₁)
      (trivializationAt F (fun y : Y => TangentSpace I y →L[𝕜] 𝕜) x₂)).congr ?_
    intro y _
    exact TauCeti.pointIndexedCore_coordChange 𝕜 F
      (fun y : Y => TangentSpace I y →L[𝕜] 𝕜) x₁ x₂ y⟩
  refine ⟨fun x₁ x₂ => ?_⟩
  show ContMDiffOn (modelWithCornersSelf 𝕜 E)
    (𝓘(𝕜, (Fin n → 𝕜) →L[𝕜] Fin n → 𝕜)) ⊤
    (((TauCeti.pointIndexedCore 𝕜 (E →L[𝕜] 𝕜)
      (fun y : Y => TangentSpace (modelWithCornersSelf 𝕜 E) y →L[𝕜] 𝕜)).congrModel eF).coordChange x₁ x₂)
    (((TauCeti.pointIndexedCore 𝕜 (E →L[𝕜] 𝕜)
      (fun y : Y => TangentSpace (modelWithCornersSelf 𝕜 E) y →L[𝕜] 𝕜)).congrModel eF).baseSet x₁ ∩
     ((TauCeti.pointIndexedCore 𝕜 (E →L[𝕜] 𝕜)
      (fun y : Y => TangentSpace (modelWithCornersSelf 𝕜 E) y →L[𝕜] 𝕜)).congrModel eF).baseSet x₂)
  have h : ContMDiffOn (modelWithCornersSelf 𝕜 E)
      (𝓘(𝕜, (Fin n → 𝕜) →L[𝕜] Fin n → 𝕜)) ⊤
      (fun x => eF.toContinuousLinearMap.comp
        ((pt.coordChange x₁ x₂ x).comp eF.symm.toContinuousLinearMap))
      (pt.baseSet x₁ ∩ pt.baseSet x₂) :=
    contMDiffOn_const.clm_comp ((hpt.contMDiffOn_coordChange x₁ x₂).clm_comp contMDiffOn_const)
  rw [VectorBundleCore.baseSet_congrModel, VectorBundleCore.baseSet_congrModel]
  refine h.congr ?_
  intro x _
  apply ContinuousLinearMap.ext
  intro v
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.coe_coe,
    VectorBundleCore.coordChange_congrModel_apply]

/-- On overlaps of preferred charts, transporting `TauCeti.FiniteRankBundleCore.exteriorPower`
of `HodgeAtoms.cotangentFiniteRankCore` back to `⋀[𝕜]^p (E →L[𝕜] 𝕜)` recovers the `p`-th
exterior power of the cotangent prebundle transition maps. -/
theorem HodgeAtoms.cotangentExteriorCore_coordChange
    {𝕜 : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
    (p : ℕ) {E : Type u} [NormedAddCommGroup E] [NormedSpace 𝕜 E] [FiniteDimensional 𝕜 E]
    {n : ℕ} (eF : (E →L[𝕜] 𝕜) ≃L[𝕜] (Fin n → 𝕜))
    (Y : Type v) [TopologicalSpace Y] [ChartedSpace E Y]
    [IsManifold (modelWithCornersSelf 𝕜 E) ⊤ Y] :
    let I : ModelWithCorners 𝕜 E E := modelWithCornersSelf 𝕜 E
    let C : Y → Type _ := fun _ => 𝕜
    let P := Bundle.ContinuousLinearMap.vectorPrebundle (RingHom.id 𝕜) E
      (TangentSpace I : Y → Type _) 𝕜 C
    let F := E →L[𝕜] 𝕜
    let W := ⋀[𝕜]^p F
    let eW : W ≃L[𝕜] (Fin (n.choose p) → 𝕜) :=
      ((eF.toLinearEquiv.exteriorPower p).trans
        (exteriorPower.piEquiv 𝕜 n p)).toContinuousLinearEquiv
    let Z : VectorBundleCore 𝕜 Y W Y :=
      ((TauCeti.FiniteRankBundleCore.exteriorPower 𝕜 Y p).obj
        (HodgeAtoms.cotangentFiniteRankCore eF Y)).core.congrModel eW.symm
    ∀ (x₁ x₂ y : Y),
      y ∈ Z.baseSet x₁ ∩ Z.baseSet x₂ →
      Z.coordChange x₁ x₂ y =
        (show W →ₗ[𝕜] W from exteriorPower.map p
          (P.coordChange (P.pretrivialization_mem_atlas x₁)
            (P.pretrivialization_mem_atlas x₂) y).toLinearMap).toContinuousLinearMap := by
  intro I C P F W eW Z x₁ x₂ y hy
  let pt := TauCeti.pointIndexedCore 𝕜 F (fun y : Y => TangentSpace I y →L[𝕜] 𝕜)
  have hZbase (x : Y) : Z.baseSet x = (P.pretrivializationAt x).baseSet := by
    calc Z.baseSet x = (Z.localTriv x).baseSet := VectorBundleCore.baseSet_at Z x
      _ = (((TauCeti.FiniteRankBundleCore.exteriorPower 𝕜 Y p).obj
            (HodgeAtoms.cotangentFiniteRankCore eF Y)).core.localTriv x).baseSet :=
        VectorBundleCore.localTriv_baseSet_congrModel _ _ _
      _ = ((HodgeAtoms.cotangentFiniteRankCore eF Y).core.baseSet x) :=
        TauCeti.FiniteRankBundleCore.localTriv_baseSet_exteriorPower_obj p _ _
      _ = (((HodgeAtoms.cotangentFiniteRankCore eF Y).core).localTriv x).baseSet :=
        VectorBundleCore.baseSet_at _ _
      _ = (pt.localTriv x).baseSet := VectorBundleCore.localTriv_baseSet_congrModel _ _ _
      _ = (P.pretrivializationAt x).baseSet :=
        TauCeti.pointIndexedCore_localTriv_baseSet 𝕜 F _ _
  have hyP : y ∈ (P.pretrivializationAt x₁).baseSet ∩ (P.pretrivializationAt x₂).baseSet := by
    simpa only [hZbase] using hy
  have hptCoord : pt.coordChange x₁ x₂ y =
      P.coordChange (P.pretrivialization_mem_atlas x₁)
        (P.pretrivialization_mem_atlas x₂) y := by
    apply ContinuousLinearMap.ext
    intro φ
    rw [TauCeti.pointIndexedCore_coordChange]
    change ((trivializationAt F (fun y : Y => TangentSpace I y →L[𝕜] 𝕜) x₁).coordChangeL 𝕜
      (trivializationAt F (fun y : Y => TangentSpace I y →L[𝕜] 𝕜) x₂) y) φ = _
    have hyT : y ∈ (trivializationAt F (fun y : Y => TangentSpace I y →L[𝕜] 𝕜) x₁).baseSet ∩
        (trivializationAt F (fun y : Y => TangentSpace I y →L[𝕜] 𝕜) x₂).baseSet := hyP
    rw [Trivialization.coordChangeL_apply _ _ hyT, P.coordChange_apply _ _ hyP]
    rfl
  have hlin_alg : ∀ (M : Type _) [AddCommGroup M] [Module 𝕜 M] [TopologicalSpace M]
      [FiniteDimensional 𝕜 M] (eM : M ≃L[𝕜] (Fin n → 𝕜)) (g : M →L[𝕜] M),
      let eP : (⋀[𝕜]^p M) ≃L[𝕜] (Fin (n.choose p) → 𝕜) :=
        ((eM.toLinearEquiv.exteriorPower p).trans
          (exteriorPower.piEquiv 𝕜 n p)).toContinuousLinearEquiv
      eP.symm.toContinuousLinearMap.comp
          (((eM.toContinuousLinearMap.comp
              (g.comp eM.symm.toContinuousLinearMap)).exteriorPowerCoords p).comp
            eP.toContinuousLinearMap) =
        (exteriorPower.map p g.toLinearMap).toContinuousLinearMap := by
    intro M _ _ _ _ eM g eP
    apply ContinuousLinearMap.ext
    intro w
    apply eP.injective
    have h_app : (eP.symm.toContinuousLinearMap.comp
          (((eM.toContinuousLinearMap.comp
              (g.comp eM.symm.toContinuousLinearMap)).exteriorPowerCoords p).comp
            eP.toContinuousLinearMap)) w =
        eP.symm ((eM.toContinuousLinearMap.comp
          (g.comp eM.symm.toContinuousLinearMap)).exteriorPowerCoords p (eP w)) := rfl
    rw [h_app, LinearMap.coe_toContinuousLinearMap']
    refine (eP.apply_symm_apply _).trans ?_
    rw [ContinuousLinearMap.exteriorPowerCoords_apply]
    have heP (u : ⋀[𝕜]^p M) : eP u = exteriorPower.piEquiv 𝕜 n p (exteriorPower.map p eM.toLinearMap u) := by
      rw [show eP u = ((eM.toLinearEquiv.exteriorPower p).trans (exteriorPower.piEquiv 𝕜 n p)) u from
        congrFun (LinearEquiv.coe_toContinuousLinearEquiv' _) u]
      rfl
    rw [heP, heP, LinearMap.exteriorPowerCoords_piEquiv]
    refine congrArg (exteriorPower.piEquiv 𝕜 n p) ?_
    have hcomp : (eM.toContinuousLinearMap.comp
        (g.comp eM.symm.toContinuousLinearMap)).toLinearMap ∘ₗ eM.toLinearMap =
        eM.toLinearMap ∘ₗ g.toLinearMap := by
      apply LinearMap.ext
      intro φ
      change eM (g (eM.symm (eM φ))) = eM (g φ)
      rw [eM.symm_apply_apply]
    have hL := (LinearMap.congr_fun
      (exteriorPower.map_comp (n := p) eM.toLinearMap
        (eM.toContinuousLinearMap.comp (g.comp eM.symm.toContinuousLinearMap)).toLinearMap) w).symm
    have hR := (LinearMap.congr_fun
      (exteriorPower.map_comp (n := p) g.toLinearMap eM.toLinearMap) w).symm
    exact hL.trans ((LinearMap.congr_fun (congrArg (exteriorPower.map p) hcomp) w).trans hR.symm)
  have hmain := hlin_alg F eF (pt.coordChange x₁ x₂ y)
  have hbridge : Z.coordChange x₁ x₂ y =
      eW.symm.toContinuousLinearMap.comp
        (((eF.toContinuousLinearMap.comp
            (pt.coordChange x₁ x₂ y |>.comp eF.symm.toContinuousLinearMap)).exteriorPowerCoords p).comp
          eW.toContinuousLinearMap) := by
    apply ContinuousLinearMap.ext
    intro w
    have happ := VectorBundleCore.coordChange_congrModel_apply
      (((TauCeti.FiniteRankBundleCore.exteriorPower 𝕜 Y p).obj
        (HodgeAtoms.cotangentFiniteRankCore eF Y)).core) eW.symm x₁ x₂ y w
    have h2 := congrArg (fun V => V (eW w))
      (TauCeti.FiniteRankBundleCore.coordChange_exteriorPower_obj p
        (HodgeAtoms.cotangentFiniteRankCore eF Y) x₁ x₂ y)
    have h3 := congrArg (fun T => ((T.exteriorPowerCoords p)) (eW w))
      (VectorBundleCore.coordChange_congrModel
        (TauCeti.pointIndexedCore 𝕜 (E →L[𝕜] 𝕜)
          (fun y : Y => TangentSpace (modelWithCornersSelf 𝕜 E) y →L[𝕜] 𝕜)) eF x₁ x₂ y)
    exact happ.trans ((congrArg eW.symm h2).trans (congrArg eW.symm h3))
  exact hbridge.trans
    (hmain.trans
      (congrArg (fun g : F →L[𝕜] F => (show W →ₗ[𝕜] W from exteriorPower.map p g.toLinearMap).toContinuousLinearMap)
        hptCoord))

@[blueprint "def.def.ROOT.nonempty.noether_lefschetz_general.hodge_component.dolbeault_cohomology.holomorphic_exterior_bundle.concept_holomorphic_exterior_cotangent_bundle", no_expose]
noncomputable def HodgeAtoms.holomorphicExteriorCotangentBundle
    (n p : ℕ) {E : Type u} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E] (hn : Module.finrank ℂ E = n)
    (Y : Type v) [TopologicalSpace Y] [ChartedSpace E Y]
    [IsManifold (modelWithCornersSelf ℂ E) ⊤ Y] :
    let I : ModelWithCorners ℂ E E := modelWithCornersSelf ℂ E
    let C : Y → Type _ := fun _ => ℂ
    let P := Bundle.ContinuousLinearMap.vectorPrebundle (RingHom.id ℂ) E
      (TangentSpace I : Y → Type _) ℂ C
    let F := E →L[ℂ] ℂ
    let W := ⋀[ℂ]^p F
    let B : Y → Type _ := fun y => ⋀[ℂ]^p (TangentSpace I y →L[ℂ] ℂ)
    let ι := {e : Pretrivialization F
      (π F (fun y : Y => TangentSpace I y →L[ℂ] ℂ)) //
        e ∈ P.pretrivializationAtlas}
    let κ : (i : ι) → (y : Y) → (hy : y ∈ i.1.baseSet) → B y →ₗ[ℂ] W :=
      fun i y hy =>
        letI : i.1.IsLinear ℂ := P.pretrivialization_linear' i.1 i.2
        exteriorPower.map p (i.1.linearEquivAt ℂ y hy).toLinearMap
    let G : ι → ι → Y → W →L[ℂ] W := fun i j y =>
      (exteriorPower.map p (P.coordChange i.2 j.2 y).toLinearMap).toContinuousLinearMap
    {Z : VectorBundleCore ℂ Y W Y //
      (∀ (x₁ x₂ : Y),
        ContMDiffOn I (𝓘(ℂ, W →L[ℂ] W)) ⊤
          (Z.coordChange x₁ x₂) (Z.baseSet x₁ ∩ Z.baseSet x₂)) ∧
      (n < p → ∀ f : W, f = 0) ∧
      (p = 0 → Nonempty (W ≃ₗ[ℂ] ℂ) ∧
        ∀ (x₁ x₂ y : Y), y ∈ Z.baseSet x₁ ∩ Z.baseSet x₂ →
          Z.coordChange x₁ x₂ y = ContinuousLinearMap.id ℂ W) ∧
      (∀ i y hy, ∃ κinv : W →ₗ[ℂ] B y,
        κinv ∘ₗ κ i y hy = LinearMap.id ∧ κ i y hy ∘ₗ κinv = LinearMap.id) ∧
      (∃ e : (⋀[ℂ]^p (E →L[ℂ] ℂ)) ≃ₗ[ℂ] (E [⋀^Fin p]→L[ℂ] ℂ),
        ∀ (φ : Fin p → E →L[ℂ] ℂ) (v : Fin p → E),
          e (exteriorPower.ιMulti ℂ p φ) v =
            exteriorPower.pairingDual ℂ E p
              (exteriorPower.ιMulti ℂ p (fun i => (φ i).toLinearMap))
              (exteriorPower.ιMulti ℂ p v)) ∧
      (∀ y, Z.Fiber y = B y) ∧
      (∀ x, Z.baseSet x = (P.pretrivializationAt x).baseSet) ∧
      (∀ x₁ x₂ y, y ∈ Z.baseSet x₁ ∩ Z.baseSet x₂ →
        Z.coordChange x₁ x₂ y =
          G ⟨P.pretrivializationAt x₁, P.pretrivialization_mem_atlas x₁⟩
            ⟨P.pretrivializationAt x₂, P.pretrivialization_mem_atlas x₂⟩ y) ∧
      (∀ x y, y ∈ (P.pretrivializationAt x).baseSet → ∀ w : W,
        ((Z.localTrivAt x) ⟨y, w⟩).2 =
          G ⟨P.pretrivializationAt y, P.pretrivialization_mem_atlas y⟩
            ⟨P.pretrivializationAt x, P.pretrivialization_mem_atlas x⟩ y w) ∧
      (∀ (i : ι) (y : Y) (hy : y ∈ i.1.baseSet),
        letI : i.1.IsLinear ℂ := P.pretrivialization_linear' i.1 i.2
        (P.coordChange (P.pretrivialization_mem_atlas y) i.2 y).toLinearMap =
          (i.1.linearEquivAt ℂ y hy).toLinearMap)} :=
  let I : ModelWithCorners ℂ E E := modelWithCornersSelf ℂ E
  let C : Y → Type _ := fun _ => ℂ
  let P := Bundle.ContinuousLinearMap.vectorPrebundle (RingHom.id ℂ) E
    (TangentSpace I : Y → Type _) ℂ C
  let F := E →L[ℂ] ℂ
  let W := ⋀[ℂ]^p F
  let B : Y → Type _ := fun y => ⋀[ℂ]^p (TangentSpace I y →L[ℂ] ℂ)
  let ι := {e : Pretrivialization F
    (π F (fun y : Y => TangentSpace I y →L[ℂ] ℂ)) //
      e ∈ P.pretrivializationAtlas}
  let κ : (i : ι) → (y : Y) → (hy : y ∈ i.1.baseSet) → B y →ₗ[ℂ] W :=
    fun i y hy =>
      letI : i.1.IsLinear ℂ := P.pretrivialization_linear' i.1 i.2
      exteriorPower.map p (i.1.linearEquivAt ℂ y hy).toLinearMap
  let G : ι → ι → Y → W →L[ℂ] W := fun i j y =>
    (exteriorPower.map p (P.coordChange i.2 j.2 y).toLinearMap).toContinuousLinearMap
  have hFn : Module.finrank ℂ F = n := by
    let d : F ≃ₗ[ℂ] Module.Dual ℂ E := LinearMap.toContinuousLinearMap.symm
    rw [d.finrank_eq, Subspace.dual_finrank_eq, hn]
  let eF : F ≃L[ℂ] (Fin n → ℂ) :=
    (Module.finBasisOfFinrankEq ℂ F hFn).equivFun.toContinuousLinearEquiv
  let eW : W ≃L[ℂ] (Fin (n.choose p) → ℂ) :=
    ((eF.toLinearEquiv.exteriorPower p).trans
      (exteriorPower.piEquiv ℂ n p)).toContinuousLinearEquiv
  let cotangentCore : TauCeti.FiniteRankBundleCore ℂ Y :=
    HodgeAtoms.cotangentFiniteRankCore eF Y
  let extCore : TauCeti.FiniteRankBundleCore ℂ Y :=
    (TauCeti.FiniteRankBundleCore.exteriorPower ℂ Y p).obj cotangentCore
  let Z : VectorBundleCore ℂ Y W Y := extCore.core.congrModel eW.symm
  ⟨Z, by
    have hcotangentCont : cotangentCore.core.IsContMDiff I ⊤ :=
      HodgeAtoms.cotangentFiniteRankCore_isContMDiff eF Y
    have hextCont : extCore.core.IsContMDiff I ⊤ :=
      TauCeti.FiniteRankBundleCore.isContMDiff_exteriorPower_obj p cotangentCore
    have hZbase (x : Y) : Z.baseSet x = (P.pretrivializationAt x).baseSet := by
      calc Z.baseSet x = (Z.localTriv x).baseSet := VectorBundleCore.baseSet_at Z x
        _ = (extCore.core.localTriv x).baseSet := VectorBundleCore.localTriv_baseSet_congrModel _ _ _
        _ = (cotangentCore.core.baseSet x) :=
          TauCeti.FiniteRankBundleCore.localTriv_baseSet_exteriorPower_obj p _ _
        _ = ((cotangentCore.core).localTriv x).baseSet := VectorBundleCore.baseSet_at _ _
        _ = ((TauCeti.pointIndexedCore ℂ (E →L[ℂ] ℂ)
            (fun y : Y => TangentSpace I y →L[ℂ] ℂ)) |>.localTriv x).baseSet :=
          VectorBundleCore.localTriv_baseSet_congrModel _ _ _
        _ = (P.pretrivializationAt x).baseSet := TauCeti.pointIndexedCore_localTriv_baseSet ℂ F _ _
    have hZcoord : ∀ (x₁ x₂ y : Y), y ∈ Z.baseSet x₁ ∩ Z.baseSet x₂ →
        Z.coordChange x₁ x₂ y =
          G ⟨P.pretrivializationAt x₁, P.pretrivialization_mem_atlas x₁⟩
            ⟨P.pretrivializationAt x₂, P.pretrivialization_mem_atlas x₂⟩ y :=
      HodgeAtoms.cotangentExteriorCore_coordChange p eF Y
    refine ⟨?_, ?_, ?_, ?_, ?_, fun _ => rfl, hZbase, hZcoord, ?_, ?_⟩
    · intro x₁ x₂
      have hset1 : Z.baseSet x₁ = extCore.core.baseSet x₁ :=
        VectorBundleCore.baseSet_congrModel extCore.core eW.symm x₁
      have hset2 : Z.baseSet x₂ = extCore.core.baseSet x₂ :=
        VectorBundleCore.baseSet_congrModel extCore.core eW.symm x₂
      have h : ContMDiffOn I (𝓘(ℂ, W →L[ℂ] W)) ⊤
          (fun x => eW.symm.toContinuousLinearMap.comp
            ((extCore.core.coordChange x₁ x₂ x).comp eW.toContinuousLinearMap))
          (extCore.core.baseSet x₁ ∩ extCore.core.baseSet x₂) :=
        contMDiffOn_const.clm_comp ((hextCont.contMDiffOn_coordChange x₁ x₂).clm_comp contMDiffOn_const)
      rw [hset1, hset2]
      refine h.congr ?_
      intro x _
      apply ContinuousLinearMap.ext
      intro v
      exact VectorBundleCore.coordChange_congrModel_apply extCore.core eW.symm x₁ x₂ x v
    · intro hnp f
      apply eW.injective
      have hrank : extCore.rank = 0 := by
        rw [TauCeti.FiniteRankBundleCore.rank_exteriorPower_obj]
        exact Nat.choose_eq_zero_of_lt hnp
      ext i
      exact (Fin.cast hrank i).elim0
    · intro hp
      subst p
      refine ⟨?_, ?_⟩
      · exact ⟨eW.toLinearEquiv.trans
          ((exteriorPower.piZeroEquiv (R := ℂ) n).trans (LinearEquiv.funUnique (Fin 1) ℂ ℂ))⟩
      · intro x₁ x₂ y _
        apply ContinuousLinearMap.ext
        intro w
        apply eW.injective
        apply (exteriorPower.piZeroContinuousEquiv ℂ n).injective
        have hcoord0 : (Z.coordChange x₁ x₂ y) w =
            eW.symm (((cotangentCore.core.coordChange x₁ x₂ y).exteriorPowerCoords 0) (eW w)) :=
          (VectorBundleCore.coordChange_congrModel_apply extCore.core eW.symm x₁ x₂ y w).trans
            (congrArg eW.symm
              (congrArg (fun V => V (eW w))
                (TauCeti.FiniteRankBundleCore.coordChange_exteriorPower_obj 0 cotangentCore x₁ x₂ y)))
        rw [hcoord0]
        exact (congrArg (exteriorPower.piZeroContinuousEquiv ℂ n) (eW.apply_symm_apply _)).trans <|
          congrArg (fun T => T (eW w))
            (exteriorPower.piZeroContinuousEquiv_comp_exteriorPowerCoords
              (cotangentCore.core.coordChange x₁ x₂ y))
    · exact (HodgeAtoms.cotangentExteriorTransitionLaws n p hn Y).1
    · exact HodgeAtoms.finiteDimensionalExteriorDualAlternatingEquivalence p
    · intro x y hy w
      have hy' : y ∈ Z.baseSet y ∩ Z.baseSet x := by
        rw [hZbase, hZbase]
        exact ⟨P.mem_base_pretrivializationAt y, hy⟩
      have hidxy : Z.indexAt y = y :=
        (VectorBundleCore.indexAt_congrModel extCore.core eW.symm y).trans (extCore.indexAt_eq y)
      have hidxx : Z.indexAt x = x :=
        (VectorBundleCore.indexAt_congrModel extCore.core eW.symm x).trans (extCore.indexAt_eq x)
      exact (congrArg (fun i => Z.coordChange i (Z.indexAt x) y w) hidxy).trans <|
        (congrArg (fun j => Z.coordChange y j y w) hidxx).trans <|
        congrArg (fun T : W →L[ℂ] W => T w) (hZcoord y x y hy')
    · exact HodgeAtoms.cotangentCoordChangeFromPreferred Y⟩

end
