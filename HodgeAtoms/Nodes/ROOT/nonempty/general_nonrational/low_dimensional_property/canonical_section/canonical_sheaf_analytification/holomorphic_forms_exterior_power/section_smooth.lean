module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeConjecture.Mathlib.Analysis.NormedSpace.WedgeCovectors

public import TauCeti.Algebra.Category.ModuleCat.Sheaf.ExteriorPower.Basic
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hodge_component.dolbeault_cohomology.holomorphic_form_sheaf_public.holomorphicFormSheaf
public import Mathlib.Algebra.Category.Ring.Adjunctions
public import Mathlib.CategoryTheory.FintypeCat
public import Mathlib.CategoryTheory.Triangulated.HomologicalFunctor
public import Mathlib.Topology.Sheaves.Abelian
public import TauCeti.Topology.VectorBundle.Pullback

@[expose] public section
open scoped Manifold ContDiff HodgeAtoms.ExteriorPower
open CategoryTheory TopologicalSpace Opposite Bundle
namespace HodgeAtoms
variable (n p : ℕ) (Y : Type) [TopologicalSpace Y] [T2Space Y]
  [SecondCountableTopology Y] [ChartedSpace (Fin n → ℂ) Y]
  [IsManifold 𝓘(ℂ, Fin n → ℂ) ω Y]
/-- Held proof obligation: the determinant wedge of holomorphic one-form sections
is a holomorphic section of the existing exterior-cotangent bundle. -/
@[blueprint "ROOT.nonempty.general_nonrational.low_dimensional_property.canonical_section.canonical_sheaf_analytification.holomorphic_forms_exterior_power.section_smooth"]
theorem holomorphicWedgeSectionSmooth (V : Opens Y)
    (α : Fin p → (holomorphicFormSheaf n 1 Y).val.obj (op V)) :
  let Z₁ := (holomorphicExteriorCotangentBundle n 1
    (E := Fin n → ℂ) (by simp) Y).1
  let Z := (holomorphicExteriorCotangentBundle n p
    (E := Fin n → ℂ) (by simp) Y).1
  letI : Z.IsContMDiff 𝓘(ℂ, Fin n → ℂ) ω :=
    ⟨(holomorphicExteriorCotangentBundle n p (E := Fin n → ℂ) (by simp) Y).2.1⟩
  let incl : ContMDiffMap 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ, Fin n → ℂ) V Y ω :=
    ⟨Subtype.val, contMDiff_subtype_val⟩
  ContMDiff 𝓘(ℂ, Fin n → ℂ)
    (𝓘(ℂ, Fin n → ℂ).prod 𝓘(ℂ, ⋀[ℂ]^p ((Fin n → ℂ) →L[ℂ] ℂ))) ω
    (fun y : V => (⟨y, (exteriorCotangentToAlternating (E := Fin n → ℂ) p).symm
      (ContinuousAlternatingMap.wedgeCovectors ℂ (Fin n → ℂ) (fun k =>
        (ContinuousAlternatingMap.ofSubsingleton ℂ (Fin n → ℂ) ℂ (0 : Fin 1)).symm
          (exteriorCotangentToAlternating (E := Fin n → ℂ) 1
            (TauCeti.holomorphicSectionSheaf.toFun 𝓘(ℂ, Fin n → ℂ)
              (⋀[ℂ]^1 ((Fin n → ℂ) →L[ℂ] ℂ)) Z₁.Fiber (α k) y))))⟩ :
      Bundle.TotalSpace (⋀[ℂ]^p ((Fin n → ℂ) →L[ℂ] ℂ)) (⇑incl *ᵖ Z.Fiber))) := by
  intro Z₁ Z incl y₀
  let I : ModelWithCorners ℂ (Fin n → ℂ) (Fin n → ℂ) := modelWithCornersSelf ℂ (Fin n → ℂ)
  let C : Y → Type _ := fun _ => ℂ
  let P := Bundle.ContinuousLinearMap.vectorPrebundle (RingHom.id ℂ) (Fin n → ℂ)
    (TangentSpace I : Y → Type _) ℂ C
  let F := (Fin n → ℂ) →L[ℂ] ℂ
  let W₁ := ⋀[ℂ]^1 F
  let W := ⋀[ℂ]^p F
  let B₁ := holomorphicExteriorCotangentBundle n 1 (E := Fin n → ℂ) (by simp) Y
  let Bp := holomorphicExteriorCotangentBundle n p (E := Fin n → ℂ) (by simp) Y
  let _ : Z₁.IsContMDiff I ω := ⟨B₁.2.1⟩
  let _ : Z.IsContMDiff I ω := ⟨Bp.2.1⟩
  let s : Fin p → (y : V) → Z₁.Fiber y.1 := fun k y =>
    TauCeti.holomorphicSectionSheaf.toFun I W₁ Z₁.Fiber (α k) y
  let ofSubSymmLin : ((Fin n → ℂ) [⋀^Fin 1]→L[ℂ] ℂ) →ₗ[ℂ] F :=
    { toFun := (ContinuousAlternatingMap.ofSubsingleton ℂ (Fin n → ℂ) ℂ (0 : Fin 1)).symm
      map_add' := fun a b => by
        apply (ContinuousAlternatingMap.ofSubsingleton ℂ (Fin n → ℂ) ℂ (0 : Fin 1)).injective
        rw [Equiv.apply_symm_apply]
        ext v
        change (a + b) v = _
        have ha := congrFun (congrArg DFunLike.coe
          ((ContinuousAlternatingMap.ofSubsingleton ℂ (Fin n → ℂ) ℂ (0 : Fin 1)).apply_symm_apply a)) v
        have hb := congrFun (congrArg DFunLike.coe
          ((ContinuousAlternatingMap.ofSubsingleton ℂ (Fin n → ℂ) ℂ (0 : Fin 1)).apply_symm_apply b)) v
        change a v + b v = _
        rw [← ha, ← hb]
        rfl
      map_smul' := fun c a => by
        apply (ContinuousAlternatingMap.ofSubsingleton ℂ (Fin n → ℂ) ℂ (0 : Fin 1)).injective
        rw [Equiv.apply_symm_apply]
        ext v
        have ha := congrFun (congrArg DFunLike.coe
          ((ContinuousAlternatingMap.ofSubsingleton ℂ (Fin n → ℂ) ℂ (0 : Fin 1)).apply_symm_apply a)) v
        change c • a v = _
        rw [← ha]
        rfl }
  let ψLin : W₁ →ₗ[ℂ] F :=
    ofSubSymmLin.comp (exteriorCotangentToAlternating (E := Fin n → ℂ) 1).toLinearMap
  let ψ : W₁ →L[ℂ] F := ψLin.toContinuousLinearMap
  have hψ_apply (z : W₁) :
      ψ z = (ContinuousAlternatingMap.ofSubsingleton ℂ (Fin n → ℂ) ℂ (0 : Fin 1)).symm
        (exteriorCotangentToAlternating (E := Fin n → ℂ) 1 z) := rfl
  have he_wedge (q : ℕ) (φ : Fin q → F) :
      exteriorCotangentToAlternating (E := Fin n → ℂ) q (exteriorPower.ιMulti ℂ q φ) =
        ContinuousAlternatingMap.wedgeCovectors ℂ (Fin n → ℂ) φ := by
    ext v
    rw [exteriorCotangentToAlternating_ιMulti_apply q φ v,
      exteriorPower.pairingDual_ιMulti_ιMulti,
      ContinuousAlternatingMap.wedgeCovectors_apply_eq_det,
      ← Matrix.det_transpose]
    rfl
  have hsymm_wedge (q : ℕ) (φ : Fin q → F) :
      (exteriorCotangentToAlternating (E := Fin n → ℂ) q).symm
        (ContinuousAlternatingMap.wedgeCovectors ℂ (Fin n → ℂ) φ) =
        exteriorPower.ιMulti ℂ q φ := by
    rw [← he_wedge q φ, LinearEquiv.symm_apply_apply]
  have hψ_ι (f : F) : ψ (exteriorPower.ιMulti ℂ 1 (fun _ => f)) = f := by
    rw [hψ_apply, he_wedge 1 (fun _ => f)]
    apply (ContinuousAlternatingMap.ofSubsingleton ℂ (Fin n → ℂ) ℂ (0 : Fin 1)).injective
    rw [Equiv.apply_symm_apply]
    ext v
    rw [ContinuousAlternatingMap.wedgeCovectors_apply_eq_det]
    simp [Matrix.det_unique]
  have hψ_inj : Function.Injective ψ := by
    intro a b hab
    exact (exteriorCotangentToAlternating (E := Fin n → ℂ) 1).injective
      ((ContinuousAlternatingMap.ofSubsingleton ℂ (Fin n → ℂ) ℂ (0 : Fin 1)).symm.injective hab)
  have hι_ψ (z : W₁) : exteriorPower.ιMulti ℂ 1 (fun _ => ψ z) = z :=
    hψ_inj (hψ_ι (ψ z))
  have hψ_map (g : F →L[ℂ] F) (z : W₁) :
      ψ (exteriorPower.map 1 g.toLinearMap z) = g (ψ z) := by
    conv_lhs => rw [← hι_ψ z]
    rw [exteriorPower.map_apply_ιMulti]
    exact hψ_ι (g (ψ z))
  have hu (k : Fin p) :
      ContMDiffAt I 𝓘(ℂ, W₁) ω
        (fun y : V => (Z₁.localTrivAt y₀.1 ⟨y.1, s k y⟩).2) y₀ := by
    have hα := TauCeti.holomorphicSectionSheaf.contMDiff (α k) y₀
    exact (Bundle.contMDiffAt_totalSpace_iff.mp hα).2
  refine (Bundle.contMDiffAt_section_iff (E := ⇑incl *ᵖ Z.Fiber) y₀).mpr ?_
  have hnbhd : {y : V | y.1 ∈ (P.pretrivializationAt y₀.1).baseSet} ∈ nhds y₀ :=
    ((P.pretrivializationAt y₀.1).open_baseSet.preimage continuous_subtypeVal).mem_nhds
      (P.mem_base_pretrivializationAt y₀.1)
  have heq :
      (fun y : V => (trivializationAt W (⇑incl *ᵖ Z.Fiber) y₀
        ⟨y, (exteriorCotangentToAlternating (E := Fin n → ℂ) p).symm
          (ContinuousAlternatingMap.wedgeCovectors ℂ (Fin n → ℂ) (fun k => ψ (s k y)))⟩).2)
      =ᶠ[nhds y₀]
      (fun y : V => exteriorPower.ιMulti ℂ p
        (fun k => ψ ((Z₁.localTrivAt y₀.1 ⟨y.1, s k y⟩).2))) := by
    filter_upwards [hnbhd] with y hy
    change (Z.localTrivAt y₀.1
      ⟨y.1, (exteriorCotangentToAlternating (E := Fin n → ℂ) p).symm
        (ContinuousAlternatingMap.wedgeCovectors ℂ (Fin n → ℂ) (fun k => ψ (s k y)))⟩).2 = _
    rw [hsymm_wedge p (fun k => ψ (s k y))]
    have hZtriv := Bp.2.2.2.2.2.2.2.2.2.1 y₀.1 y.1 hy
      (exteriorPower.ιMulti ℂ p (fun k => ψ (s k y)))
    have hZ₁triv (k : Fin p) := B₁.2.2.2.2.2.2.2.2.2.1 y₀.1 y.1 hy (s k y)
    rw [hZtriv]
    change exteriorPower.map p
      (P.coordChange (P.pretrivialization_mem_atlas y.1)
        (P.pretrivialization_mem_atlas y₀.1) y.1).toLinearMap
      (exteriorPower.ιMulti ℂ p (fun k => ψ (s k y))) = _
    rw [exteriorPower.map_apply_ιMulti]
    congr 1
    funext k
    rw [hZ₁triv k]
    exact (hψ_map _ (s k y)).symm
  refine ContMDiffAt.congr_of_eventuallyEq ?_ heq
  have hexpand (φ : Fin p → F) :
      exteriorPower.ιMulti ℂ p φ =
        ∑ I : Fin p → Fin n,
          ∑ σ : Equiv.Perm (Fin p),
            ((((Fintype.card (Fin p)).factorial : ℂ)⁻¹ *
              ((Equiv.Perm.sign σ : ℤ) : ℂ)) *
              ∏ k : Fin p, φ (σ k) (Pi.single (I k) 1)) •
            (exteriorCotangentToAlternating (E := Fin n → ℂ) p).symm
              (ContinuousAlternatingMap.wedgeCovectors ℂ (Fin n → ℂ)
                (fun j => ContinuousLinearMap.proj (I j))) := by
    rw [← hsymm_wedge p φ]
    conv_lhs => rw [ContinuousAlternatingMap.alternating_eq_sum_wedgeCovectors
      (ContinuousAlternatingMap.wedgeCovectors ℂ (Fin n → ℂ) φ)]
    rw [map_sum]
    refine Finset.sum_congr rfl fun I _ => ?_
    rw [map_smul, ContinuousAlternatingMap.wedgeCovectors_apply_eq_det, Matrix.det_apply]
    simp only [Matrix.of_apply, Units.smul_def, zsmul_eq_mul, Finset.mul_sum, Finset.sum_smul]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [mul_assoc]
  have hfun :
      (fun y : V => exteriorPower.ιMulti ℂ p
        (fun k => ψ ((Z₁.localTrivAt y₀.1 ⟨y.1, s k y⟩).2))) =
      fun y : V => ∑ I : Fin p → Fin n,
        ∑ σ : Equiv.Perm (Fin p),
          ((((Fintype.card (Fin p)).factorial : ℂ)⁻¹ *
            ((Equiv.Perm.sign σ : ℤ) : ℂ)) *
            ∏ k : Fin p, ψ ((Z₁.localTrivAt y₀.1 ⟨y.1, s (σ k) y⟩).2) (Pi.single (I k) 1)) •
          (exteriorCotangentToAlternating (E := Fin n → ℂ) p).symm
            (ContinuousAlternatingMap.wedgeCovectors ℂ (Fin n → ℂ)
              (fun j => ContinuousLinearMap.proj (I j))) :=
    funext fun y => hexpand _
  rw [hfun]
  have hsum : ∀ {α : Type} (t : Finset α) (f : α → V → W),
      (∀ a ∈ t, ContMDiffAt I 𝓘(ℂ, W) ω (f a) y₀) →
      ContMDiffAt I 𝓘(ℂ, W) ω (fun y => ∑ a ∈ t, f a y) y₀ := by
    intro α t f hf
    classical
    induction t using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty]
      exact contMDiffAt_const
    | insert a s ha ih =>
      simp only [Finset.sum_insert ha]
      exact (hf a (Finset.mem_insert_self a s)).add
        (ih fun b hb => hf b (Finset.mem_insert_of_mem hb))
  have hprod : ∀ {α : Type} (t : Finset α) (f : α → V → ℂ),
      (∀ a ∈ t, ContMDiffAt I 𝓘(ℂ, ℂ) ω (f a) y₀) →
      ContMDiffAt I 𝓘(ℂ, ℂ) ω (fun y => ∏ a ∈ t, f a y) y₀ := by
    intro α t f hf
    classical
    induction t using Finset.induction_on with
    | empty =>
      simp only [Finset.prod_empty]
      exact contMDiffAt_const
    | insert a s ha ih =>
      simp only [Finset.prod_insert ha]
      exact (hf a (Finset.mem_insert_self a s)).mul
        (ih fun b hb => hf b (Finset.mem_insert_of_mem hb))
  refine hsum Finset.univ _ fun I _ => hsum Finset.univ _ fun σ _ => ?_
  refine (contMDiffAt_const.mul (hprod Finset.univ _ fun k _ => ?_)).smul contMDiffAt_const
  let L : W₁ →L[ℂ] ℂ :=
    (ContinuousLinearMap.apply ℂ ℂ (Pi.single (I k) (1 : ℂ))).comp ψ
  exact L.contMDiff.contMDiffAt.comp y₀ (hu (σ k))
end HodgeAtoms
