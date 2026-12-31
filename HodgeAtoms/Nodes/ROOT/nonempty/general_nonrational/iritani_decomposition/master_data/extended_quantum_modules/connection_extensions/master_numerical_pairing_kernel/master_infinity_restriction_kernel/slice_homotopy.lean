module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicTopology.Cohomology.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Topology.Compactification.OnePoint.Basic
import TauCeti.AlgebraicTopology.Cohomology.HomotopyInvariance
import TauCeti.Analysis.InnerProductSpace.Sphere.Stereographic
import SymplecticGeometry.AlgebraicTopology.Cohomology.MapComp
import Mathlib.Analysis.Normed.Module.Connected

public section

open CategoryTheory

namespace HodgeAtoms

/-- In a product of a space with the Riemann sphere, a degree-two class vanishing on one slice
vanishes on the complement of that slice. -/
theorem singularCohomology_restrict_compl_slice_eq_zero {M X : Type}
    [TopologicalSpace M] [TopologicalSpace X]
    (e : M ≃ₜ X × OnePoint ℂ) (inf : OnePoint ℂ) (s : C(X, M)) (hs : ∀ x, e (s x) = (x, inf))
    (y : (TopCat.of M).singularCohomology (ModuleCat.of ℤ ℤ) ℤ (ModuleCat.of ℤ ℤ) 2)
    (hy : TopCat.singularCohomologyMap (R := ModuleCat.of ℤ ℤ) (k := ℤ) (M := ModuleCat.of ℤ ℤ)
      (TopCat.ofHom s) 2 y = 0) :
    TopCat.singularCohomologyMap (R := ModuleCat.of ℤ ℤ) (k := ℤ) (M := ModuleCat.of ℤ ℤ)
      (TopCat.ofHom (⟨Subtype.val, continuous_subtypeVal⟩ : C(↥(Set.range s)ᶜ, M))) 2 y = 0 := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 3) := ⟨by simp⟩
  let v₀ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 := ⟨EuclideanSpace.single 0 1, by simp⟩
  obtain ⟨K₁, -, -⟩ := TauCeti.exists_onePoint_homeomorph_sphere_preimage_inner_eq_zero v₀
  obtain ⟨K₂, hK₂, -⟩ :=
    TauCeti.exists_onePoint_homeomorph_sphere_preimage_inner_eq_zero (K₁ inf)
  obtain ⟨K, hK⟩ : ∃ K : OnePoint ℂ ≃ₜ OnePoint ℂ, K OnePoint.infty = inf :=
    ⟨K₂.trans K₁.symm, by simp [hK₂]⟩
  have : PathConnectedSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) := by
    refine isPathConnected_iff_pathConnectedSpace.mp (isPathConnected_sphere ?_ _ zero_le_one)
    rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]
    norm_num
  have : PathConnectedSpace (OnePoint ℂ) := K₁.symm.pathConnectedSpace
  let j : C(X × ℂ, M) := ⟨fun a => e.symm (a.1, K (a.2 : OnePoint ℂ)),
    e.symm.continuous.comp (continuous_fst.prodMk
      (K.continuous.comp (OnePoint.continuous_coe.comp continuous_snd)))⟩
  let c : C(X × ℂ, M) := s.comp ⟨Prod.fst, continuous_fst⟩
  let j₀ : C(X × ℂ, M) := ⟨fun a => e.symm (a.1, K ((0 : ℂ) : OnePoint ℂ)),
    e.symm.continuous.comp (continuous_fst.prodMk continuous_const)⟩
  have H₁ : ContinuousMap.Homotopy j j₀ :=
    { toFun := fun a => e.symm (a.2.1, K (((1 - (a.1 : ℝ)) • a.2.2 : ℂ) : OnePoint ℂ))
      continuous_toFun := by
        refine e.symm.continuous.comp ((continuous_fst.comp continuous_snd).prodMk
          (K.continuous.comp (OnePoint.continuous_coe.comp ?_)))
        fun_prop
      map_zero_left := fun a => by simp [j]
      map_one_left := fun a => by simp [j₀] }
  let γ : Path (K ((0 : ℂ) : OnePoint ℂ)) inf := PathConnectedSpace.somePath _ _
  have H₂ : ContinuousMap.Homotopy j₀ c :=
    { toFun := fun a => e.symm (a.2.1, γ a.1)
      continuous_toFun := e.symm.continuous.comp
        ((continuous_fst.comp continuous_snd).prodMk (γ.continuous.comp continuous_fst))
      map_zero_left := fun a => by simp [j₀]
      map_one_left := fun a => by
        simp only [γ.target, c, ContinuousMap.comp_apply, ContinuousMap.coe_mk]
        rw [e.symm_apply_eq, hs] }
  have hne (u : ↥(Set.range s)ᶜ) :
      K.symm (e u.1).2 ∈ Set.range (fun z : ℂ => (z : OnePoint ℂ)) := by
    refine OnePoint.ne_infty_iff_exists.mp fun h => u.2 ⟨(e u.1).1, e.injective ?_⟩
    have h2 : (e u.1).2 = inf := by rw [← hK, ← h, K.apply_symm_apply]
    rw [hs, ← h2]
  let ε : ℂ ≃ₜ Set.range (fun z : ℂ => (z : OnePoint ℂ)) :=
    OnePoint.isOpenEmbedding_coe.isEmbedding.toHomeomorph
  let h : C(↥(Set.range s)ᶜ, X × ℂ) :=
    ⟨fun u => ((e u.1).1, ε.symm ⟨_, hne u⟩),
      (continuous_fst.comp (e.continuous.comp continuous_subtype_val)).prodMk
        (ε.symm.continuous.comp ((K.symm.continuous.comp (continuous_snd.comp
          (e.continuous.comp continuous_subtype_val))).subtype_mk _))⟩
  have hjh : j.comp h = ⟨Subtype.val, continuous_subtypeVal⟩ := by
    ext u
    have hz : ((ε.symm ⟨_, hne u⟩ : ℂ) : OnePoint ℂ) = K.symm (e u.1).2 :=
      congrArg Subtype.val (ε.apply_symm_apply ⟨_, hne u⟩)
    change e.symm ((e u.1).1, K (ε.symm ⟨_, hne u⟩ : ℂ)) = u.1
    rw [hz, K.apply_symm_apply, Prod.mk.eta, e.symm_apply_apply]
  have H : ContinuousMap.Homotopy (j.comp h) (c.comp h) :=
    (H₁.trans H₂).comp (ContinuousMap.Homotopy.refl h)
  rw [← hjh]
  have hc : c.comp h = s.comp ((⟨Prod.fst, continuous_fst⟩ : C(X × ℂ, X)).comp h) := rfl
  refine (DFunLike.congr_fun (congrArg ModuleCat.Hom.hom
    (TopCat.Homotopy.congr_singularCohomologyMap (f := TopCat.ofHom (j.comp h))
      (g := TopCat.ofHom (c.comp h)) H (ModuleCat.of ℤ ℤ) ℤ (ModuleCat.of ℤ ℤ) 2)) y).trans ?_
  rw [hc, TopCat.ofHom_comp]
  refine (TopCat.singularCohomologyMap_comp_apply (R := ModuleCat.of ℤ ℤ) (k := ℤ)
    (M := ModuleCat.of ℤ ℤ) _ _ 2 y).trans ?_
  rw [hy, map_zero]

end HodgeAtoms
