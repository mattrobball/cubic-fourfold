module

public meta import HodgeAtoms.Blueprint.Attr
public import SymplecticGeometry.Topology.VectorBundle.ProjectiveBundle.Tautological
public import TauCeti.Topology.VectorBundle.Orientation.Complex.FirstChernClass
import SymplecticGeometry.Topology.VectorBundle.ProjectiveBundle.Basic

public noncomputable section

open Bundle CategoryTheory
open scoped BigOperators Classical

namespace HodgeAtoms

/-- **The total map of a line in a pulled-back bundle is continuous.** If nonzero vectors `w x`
of the fibres of `f^* V` are read in all charts by continuous functions `v i j` and the
transition functions of a line bundle `Λ`, then `(x, t) ↦ (f x, t • w x)` is continuous. -/
theorem continuous_line_frames_totalMap
    (B X : Type) [TopologicalSpace B] [TopologicalSpace X]
    (F : Type) [NormedAddCommGroup F] [NormedSpace ℂ F]
    {ι κ : Type*} (Λ : VectorBundleCore ℂ X ℂ ι) (V : VectorBundleCore ℂ B F κ)
    (f : C(X, B)) (v : ι → κ → X → F) (w : X → F)
    (hv : ∀ i j, ContinuousOn (v i j) (Λ.baseSet i ∩ f ⁻¹' V.baseSet j))
    (hw : ∀ i j x, x ∈ Λ.baseSet i → f x ∈ V.baseSet j →
      V.coordChange j (V.indexAt (f x)) (f x) (v i j x) =
        Λ.coordChange i (Λ.indexAt x) x (1 : ℂ) • w x) :
    Continuous fun u : TotalSpace ℂ Λ.Fiber =>
      (⟨f u.proj, (show ℂ from u.snd) • w u.proj⟩ : TotalSpace F V.Fiber) := by
  refine continuous_iff_continuousAt.2 fun u₀ => ?_
  let i := Λ.indexAt u₀.proj
  let j := V.indexAt (f u₀.proj)
  let S : Set (TotalSpace ℂ Λ.Fiber) := TotalSpace.proj ⁻¹' (Λ.baseSet i ∩ f ⁻¹' V.baseSet j)
  have hS : IsOpen S := ((Λ.isOpen_baseSet i).inter
    ((V.isOpen_baseSet j).preimage f.continuous)).preimage (FiberBundle.continuous_proj ℂ Λ.Fiber)
  have hmem : u₀ ∈ S := ⟨Λ.mem_baseSet_at _, V.mem_baseSet_at _⟩
  let g : TotalSpace ℂ Λ.Fiber → B × F := fun u =>
    (f u.proj, (Λ.localTriv i u).2 • v i j u.proj)
  have hg : ContinuousOn g S := by
    have hp : ContinuousOn (fun u : TotalSpace ℂ Λ.Fiber => u.proj) S :=
      (FiberBundle.continuous_proj ℂ Λ.Fiber).continuousOn
    refine (f.continuous.comp_continuousOn hp).prodMk (ContinuousOn.smul ?_ ?_)
    · have h1 : ContinuousOn (Λ.localTriv i) S :=
        (Λ.localTriv i).continuousOn.mono fun u (hu : u ∈ S) => (Λ.localTriv i).mem_source.2 hu.1
      exact h1.snd
    · exact (hv i j).comp hp fun u (hu : u ∈ S) => hu
  have hTg : ∀ u ∈ S, (⟨f u.proj, (show ℂ from u.snd) • w u.proj⟩ : TotalSpace F V.Fiber) =
      (V.localTriv j).toOpenPartialHomeomorph.symm (g u) := by
    intro u hu
    obtain ⟨x, t⟩ := u
    have hu1 : x ∈ Λ.baseSet i := hu.1
    have hu2 : f x ∈ V.baseSet j := hu.2
    change (⟨f x, (show ℂ from t) • w x⟩ : TotalSpace F V.Fiber) =
      ⟨f x, V.coordChange j (V.indexAt (f x)) (f x)
        (Λ.coordChange (Λ.indexAt x) i x t • v i j x)⟩
    congr 1
    rw [map_smul, hw i j x hu1 hu2, smul_smul]
    congr 1
    have h2 : Λ.coordChange i (Λ.indexAt x) x (Λ.coordChange (Λ.indexAt x) i x t) = t :=
      (Λ.coordChange_comp (Λ.indexAt x) i (Λ.indexAt x) x
        ⟨⟨Λ.mem_baseSet_at x, hu1⟩, Λ.mem_baseSet_at x⟩ t).trans
        (Λ.coordChange_self _ _ (Λ.mem_baseSet_at x) t)
    have h3 : ∀ a : ℂ, Λ.coordChange i (Λ.indexAt x) x a =
        a * Λ.coordChange i (Λ.indexAt x) x (1 : ℂ) := by
      intro a
      have := (Λ.coordChange i (Λ.indexAt x) x).map_smul a (1 : ℂ)
      simpa using this
    exact h2.symm.trans (h3 _)
  refine ContinuousOn.continuousAt ?_ (hS.mem_nhds hmem)
  refine ContinuousOn.congr ?_ hTg
  exact (V.localTriv j).toOpenPartialHomeomorph.continuousOn_symm.comp hg
    fun u (hu : u ∈ S) => (V.localTriv j).mem_target.2 hu.2

/-- **A line in a pulled-back bundle is classified by the projective bundle.** Nonzero vectors
`w x` of the fibres of `f^* V` spanning a line isomorphic to `Λ` give a map `g` to the
projective bundle of `V` over `f` with `g^* c₁(O(-1)) = c₁(Λ)`. -/
theorem exists_projectiveBundle_map_of_line
    (B X : Type) [TopologicalSpace B] [TopologicalSpace X]
    (F : Type) [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
    {ι κ : Type*} (Λ : VectorBundleCore ℂ X ℂ ι) (V : VectorBundleCore ℂ B F κ)
    (f : C(X, B)) (w : X → F) (hw0 : ∀ x, w x ≠ 0)
    (hT : Continuous fun u : TotalSpace ℂ Λ.Fiber =>
      (⟨f u.proj, (show ℂ from u.snd) • w u.proj⟩ : TotalSpace F V.Fiber)) :
    ∃ g : C(X, SymplecticGeometry.Bundle.ProjectiveBundle ℂ F V.Fiber),
      (SymplecticGeometry.Bundle.ProjectiveBundle.projection ℂ F V.Fiber).comp g = f ∧
      (TopCat.singularCohomologyMap (R := ModuleCat.of ℤ (ULift.{0} ℤ)) (k := ℤ)
          (M := ModuleCat.of ℤ (ULift.{0} ℤ)) (TopCat.ofHom g) 2).hom
          (TauCeti.lineFirstChernClass ℂ
            (SymplecticGeometry.Bundle.ProjectiveBundle.Tautological ℂ F V.Fiber)
            (Module.finrank_self ℂ)) =
        TauCeti.lineFirstChernClass ℂ Λ.Fiber (Module.finrank_self ℂ) := by
  let F' : X → SymplecticGeometry.Bundle.ProjectiveBundle ℂ F V.Fiber := fun x =>
    ⟨f x, Projectivization.mk ℂ (show V.Fiber (f x) from w x) (hw0 x)⟩
  have hF' : Continuous F' := by
    refine continuous_iff_continuousAt.2 fun x₀ => ?_
    let i := Λ.indexAt x₀
    refine ContinuousOn.continuousAt ?_ ((Λ.isOpen_baseSet i).mem_nhds (Λ.mem_baseSet_at x₀))
    rw [continuousOn_iff_continuous_domRestrict]
    let s : Λ.baseSet i → TotalSpace ℂ Λ.Fiber := fun y =>
      (Λ.localTriv i).toOpenPartialHomeomorph.symm (y.1, (1 : ℂ))
    have hs : Continuous s :=
      (Λ.localTriv i).toOpenPartialHomeomorph.continuousOn_symm.comp_continuous
        (continuous_subtypeVal.prodMk continuous_const) fun y => (Λ.localTriv i).mem_target.2 y.2
    have hsv : ∀ y : Λ.baseSet i, s y =
        ⟨y.1, Λ.coordChange i (Λ.indexAt y.1) y.1 (1 : ℂ)⟩ := fun y => rfl
    have hc : ∀ y : Λ.baseSet i, Λ.coordChange i (Λ.indexAt y.1) y.1 (1 : ℂ) ≠ 0 := by
      intro y h0
      have h2 : Λ.coordChange (Λ.indexAt y.1) i y.1
          (Λ.coordChange i (Λ.indexAt y.1) y.1 (1 : ℂ)) = (1 : ℂ) :=
        (Λ.coordChange_comp i (Λ.indexAt y.1) i y.1
          ⟨⟨y.2, Λ.mem_baseSet_at _⟩, y.2⟩ (1 : ℂ)).trans (Λ.coordChange_self _ _ y.2 _)
      rw [h0, map_zero] at h2
      exact zero_ne_one h2
    have hne : ∀ y : Λ.baseSet i,
        ((⟨f (s y).proj, (show ℂ from (s y).snd) • w (s y).proj⟩ :
          TotalSpace F V.Fiber)).snd ≠ 0 := by
      intro y
      rw [hsv]
      exact smul_ne_zero (hc y) (hw0 _)
    refine (SymplecticGeometry.Bundle.ProjectiveBundle.continuous_mk (𝕜 := ℂ)
      (hT.comp hs) hne).congr fun y => ?_
    refine Eq.trans ?_ (SymplecticGeometry.Bundle.ProjectiveBundle.mk_mk (𝕜 := ℂ) (G := F)
      (E := V.Fiber) (f y.1) (w y.1) (hw0 y.1))
    exact (SymplecticGeometry.Bundle.ProjectiveBundle.mk_eq_mk_iff (𝕜 := ℂ) (G := F)
      (E := V.Fiber) _ (hw0 y.1)).2 ⟨Units.mk0 _ (hc y), rfl⟩
  let g : C(X, SymplecticGeometry.Bundle.ProjectiveBundle ℂ F V.Fiber) := ⟨F', hF'⟩
  refine ⟨g, by ext x; rfl, ?_⟩
  have hℓ : ∀ x, (Projectivization.mk ℂ (w x) (hw0 x)).submodule = Submodule.span ℂ {w x} :=
    fun x => Projectivization.submodule_mk _ _
  let φ0 : ∀ x, ℂ ≃L[ℂ] (Projectivization.mk ℂ (w x) (hw0 x)).submodule := fun x =>
    (Projectivization.toTautological (hw0 x) (hℓ x)).toContinuousLinearEquiv
  let φ : ∀ x, Λ.Fiber x ≃L[ℂ]
      SymplecticGeometry.Bundle.ProjectiveBundle.Tautological ℂ F V.Fiber (g x) := fun x => φ0 x
  have hφ : Continuous fun u : TotalSpace ℂ Λ.Fiber =>
      TotalSpace.mk' ℂ (E := SymplecticGeometry.Bundle.ProjectiveBundle.Tautological ℂ F V.Fiber)
        (g u.proj) (φ u.proj u.snd) := by
    rw [SymplecticGeometry.Bundle.ProjectiveBundle.continuous_totalSpace_tautological_iff]
    refine ⟨hF'.comp (FiberBundle.continuous_proj ℂ Λ.Fiber), hT.congr fun u => ?_⟩
    have h := Projectivization.coe_toTautological_apply (hw0 u.proj) (hℓ u.proj)
      (show ℂ from u.snd)
    exact congrArg (TotalSpace.mk' F (E := V.Fiber) (f u.proj)) h.symm
  change TopCat.singularCohomologyMap (R := ModuleCat.of ℤ (ULift.{0} ℤ)) (k := ℤ)
      (M := ModuleCat.of ℤ (ULift.{0} ℤ)) (TopCat.ofHom g) 2
      (TauCeti.lineFirstChernClass ℂ
        (SymplecticGeometry.Bundle.ProjectiveBundle.Tautological ℂ F V.Fiber)
        (Module.finrank_self ℂ)) =
    TauCeti.lineFirstChernClass ℂ Λ.Fiber (Module.finrank_self ℂ)
  rw [TauCeti.lineFirstChernClass_def, TauCeti.lineFirstChernClass_def]
  symm
  exact TauCeti.complexEulerClass_eq_singularCohomologyMap_of_fiberwise (r := 0)
    (Module.finrank_self ℂ) (Module.finrank_self ℂ) (g := g) (φ := φ) hφ

end HodgeAtoms
