module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Submodule
public import Mathlib.AlgebraicGeometry.Modules.Tilde
public import TauCeti.AlgebraicGeometry.Grassmannian.Points
public import TauCeti.AlgebraicGeometry.Modules.Pullback.Sections
public import TauCeti.AlgebraicGeometry.Modules.Stalk
public import TauCeti.AlgebraicGeometry.Scheme.BaseAlgebra
import TauCeti.Algebra.Category.ModuleCat.ChangeOfRings
import TauCeti.AlgebraicGeometry.Modules.Tilde.Basic
import TauCeti.RingTheory.Grassmannian.Chart.Basic
import HodgeAtoms.Nodes.Concepts.TautologicalRankTwoBundleChild1.rational_fiber_image.chart_pullback

public section

universe u

open CategoryTheory AlgebraicGeometry Opposite
open scoped TensorProduct ChangeOfRings

namespace HodgeAtoms.Nodes.Concepts.TautologicalRankTwoBundle

variable (𝕜 : Type u) [Field 𝕜] (V : Type u) [AddCommGroup V] [Module 𝕜 V]
variable (r : ℕ)

set_option quotPrecheck false in
local notation "Gr" => Module.Grassmannian.scheme 𝕜 V r
set_option quotPrecheck false in
local notation "p" => Module.Grassmannian.toSpec 𝕜 V r
set_option quotPrecheck false in
local notation "V₀" => ModuleCat.of (CommRingCat.of 𝕜) V
set_option quotPrecheck false in
local notation "T" => (Scheme.Modules.pullback p).obj (tilde V₀)

/-- On one standard Grassmannian chart, after base change along a `𝕜`-algebra map out
of the chart algebra, the pullback of the tautological inclusion is the sheaf associated
to the inclusion of the base-changed point's submodule, under the ambient
trivialization sending a pulled constant section of `v` to `1 ⊗ v`. -/
@[blueprint "grassmannian_chart_pullback_base_change"]
theorem tautologicalGrassmannian_chart_pullback_baseChange
    (sub : SheafOfModules.Submodule T)
    (stalkMap :
      letI : (Gr).Over (Spec (.of 𝕜)) := ⟨p⟩
      ∀ x : Gr, ((Gr).presheaf.stalk x ⊗[𝕜] V) →ₗ[(Gr).presheaf.stalk x] (T).presheaf.stalk x)
    (hStalkMap :
      letI : (Gr).Over (Spec (.of 𝕜)) := ⟨p⟩
      ∀ (x : Gr) (v : V), stalkMap x (1 ⊗ₜ[𝕜] v) =
        (T).presheaf.germ (p ⁻¹ᵁ ⊤) x trivial
          ((p).pullbackSections (tilde V₀) ⊤ ((tilde.toOpen V₀ ⊤).hom v)))
    (hsub :
      letI : (Gr).Over (Spec (.of 𝕜)) := ⟨p⟩
      ∀ U : (Gr).Opensᵒᵖ, sub.toSubmodule.obj U =
        ⨅ x : U.unop, Submodule.comap ((T).germₗ x)
          ((Submodule.map (stalkMap x.1)
            ((Module.Grassmannian.schemeHomEquiv 𝕜 V r ((Gr).presheaf.stalk x.1)).symm
              ⟨(Gr).fromSpecStalk x.1, (Gr).fromSpecStalk_comp_over (k := 𝕜) x.1⟩).toSubmodule
            ).restrictScalars Γ(Gr, U.unop)))
    (a : Fin r → V)
    {B : Type u} [CommRing B] [Algebra 𝕜 B]
    (f : Module.Grassmannian.ChartAlgebra 𝕜 a →ₐ[𝕜] B) :
    let A := Module.Grassmannian.ChartAlgebra 𝕜 a
    let N_univ := (Module.Grassmannian.chartHomEquiv 𝕜 a A (AlgHom.id 𝕜 A)).val
    let N := Module.Grassmannian.map f N_univ
    let pN := Module.Grassmannian.toSchemeHom N
    ∃ eSub : (Scheme.Modules.pullback pN).obj sub.toSheafOfModules ≅
        tilde (ModuleCat.of (CommRingCat.of B) N.toSubmodule),
      ∃ eT : (Scheme.Modules.pullback pN).obj T ≅
          tilde (ModuleCat.of (CommRingCat.of B) (B ⊗[𝕜] V)),
        eSub.hom ≫ tilde.map (ModuleCat.ofHom N.toSubmodule.subtype) =
            (Scheme.Modules.pullback pN).map sub.ι ≫ eT.hom ∧
          ∀ v : V, eT.hom.app ⊤ (pN.pullbackSectionsLE T (p ⁻¹ᵁ ⊤) ⊤ le_top
              ((p).pullbackSections (tilde V₀) ⊤ ((tilde.toOpen V₀ ⊤).hom v))) =
            (tilde.toOpen (ModuleCat.of (CommRingCat.of B) (B ⊗[𝕜] V)) ⊤).hom
              ((1 : B) ⊗ₜ[𝕜] v) := by
  let : (Gr).Over (Spec (.of 𝕜)) := ⟨p⟩
  dsimp only
  let A := Module.Grassmannian.ChartAlgebra 𝕜 a
  let ι : Spec (CommRingCat.of A) ⟶ Gr := Module.Grassmannian.chartι 𝕜 a
  let fHom : CommRingCat.of A ⟶ CommRingCat.of B := CommRingCat.ofHom (f : A →+* B)
  let q : Spec (CommRingCat.of B) ⟶ Spec (CommRingCat.of A) := Spec.map fHom
  let N_univ_sub : Module.Grassmannian.chart A (fun j => (1 : A) ⊗ₜ[𝕜] a j) :=
    Module.Grassmannian.chartHomEquiv 𝕜 a A (AlgHom.id 𝕜 A)
  let N_univ := N_univ_sub.val
  let N : Module.Grassmannian B (B ⊗[𝕜] V) r := Module.Grassmannian.map f N_univ
  let pN : Spec (CommRingCat.of B) ⟶ Gr := Module.Grassmannian.toSchemeHom N
  have hpN_eq : pN = q ≫ ι :=
    (Module.Grassmannian.toSchemeHom_map f N_univ).trans
      (congrArg (q ≫ ·) (Module.Grassmannian.toSchemeHom_chartHomEquiv_id a))
  -- Step 1: the chart square, from the canonical chart trivialization.
  let M_A : ModuleCat.{u} (CommRingCat.of A) := ModuleCat.of (CommRingCat.of A) (A ⊗[𝕜] V)
  let algHom : CommRingCat.of 𝕜 ⟶ CommRingCat.of A :=
    CommRingCat.ofHom (algebraMap 𝕜 A)
  let eExt : (ModuleCat.extendScalars algHom.hom).obj V₀ ≅ M_A :=
    ModuleCat.extendScalarsAlgebraMapIso (R := 𝕜) (S := A) V₀
  let eT_chart : (Scheme.Modules.pullback ι).obj T ≅ tilde M_A :=
    (Scheme.Modules.pullbackComp ι p).app (tilde V₀) ≪≫
      (Scheme.Modules.pullbackCongr (Module.Grassmannian.chartι_toSpec a)).app (tilde V₀) ≪≫
      (TauCeti.AlgebraicGeometry.tildeFunctorCompPullbackIso algHom).app V₀ ≪≫
      (tilde.functor (CommRingCat.of A)).mapIso eExt
  have heT_apply : ∀ v : V,
      eT_chart.hom.app ⊤ (ι.pullbackSectionsLE T (p ⁻¹ᵁ ⊤) ⊤ le_top
        ((p).pullbackSections (tilde V₀) ⊤ ((tilde.toOpen V₀ ⊤).hom v))) =
      (tilde.toOpen M_A ⊤).hom ((1 : A) ⊗ₜ[𝕜] v) := by
    intro v
    have hstep1 :
        ((Scheme.Modules.pullbackComp ι p).hom.app (tilde V₀)).app ⊤
          (ι.pullbackSectionsLE T (p ⁻¹ᵁ ⊤) ⊤ le_top
            ((p).pullbackSections (tilde V₀) ⊤ ((tilde.toOpen V₀ ⊤).hom v))) =
        (ι ≫ p).pullbackSectionsLE (tilde V₀) ⊤ ⊤ (by simp) ((tilde.toOpen V₀ ⊤).hom v) := by
      rw [← Scheme.Hom.pullbackSectionsLE_self p (tilde V₀) ⊤ ((tilde.toOpen V₀ ⊤).hom v)]
      exact Scheme.Hom.pullbackSectionsLE_comp_hom p (tilde V₀) ⊤ ι (p ⁻¹ᵁ ⊤) le_rfl le_top _
    have hstep2 :
        ((Scheme.Modules.pullbackCongr (Module.Grassmannian.chartι_toSpec a)).hom.app
            (tilde V₀)).app ⊤
          ((ι ≫ p).pullbackSectionsLE (tilde V₀) ⊤ ⊤ (by simp) ((tilde.toOpen V₀ ⊤).hom v)) =
        (Spec.map algHom).pullbackSections (tilde V₀) ⊤ ((tilde.toOpen V₀ ⊤).hom v) :=
      (Scheme.Hom.pullbackSectionsLE_congr (ι ≫ p) (tilde V₀) ⊤ ⊤ (by simp)
        (Module.Grassmannian.chartι_toSpec a) ((tilde.toOpen V₀ ⊤).hom v)).trans
        (Scheme.Hom.pullbackSectionsLE_self (Spec.map algHom) (tilde V₀) ⊤ _)
    have hstep3 :
        ((TauCeti.AlgebraicGeometry.tildeFunctorCompPullbackIso algHom).hom.app V₀).app ⊤
          ((Spec.map algHom).pullbackSections (tilde V₀) ⊤ ((tilde.toOpen V₀ ⊤).hom v)) =
        (tilde.toOpen ((ModuleCat.extendScalars algHom.hom).obj V₀) ⊤).hom
          ((1 : A) ⊗ₜ[𝕜, algHom.hom] v) := by
      erw [Scheme.Hom.pullbackSections_apply]
      exact TauCeti.AlgebraicGeometry.tildeFunctorCompPullbackIso_hom_app_unit_toOpen algHom V₀ v
    have hstep4 :
        (tilde.map eExt.hom).app ⊤
          ((tilde.toOpen ((ModuleCat.extendScalars algHom.hom).obj V₀) ⊤).hom
            ((1 : A) ⊗ₜ[𝕜, algHom.hom] v)) =
        (tilde.toOpen M_A ⊤).hom ((1 : A) ⊗ₜ[𝕜] v) :=
      (TauCeti.AlgebraicGeometry.tilde_map_val_app_toOpen eExt.hom ⊤
        ((1 : A) ⊗ₜ[𝕜, algHom.hom] v)).trans
        (congrArg (tilde.toOpen M_A ⊤).hom (ModuleCat.extendScalarsAlgebraMapIso_hom_tmul V₀ 1 v))
    change (tilde.map eExt.hom).app ⊤
      (((TauCeti.AlgebraicGeometry.tildeFunctorCompPullbackIso algHom).hom.app V₀).app ⊤
        (((Scheme.Modules.pullbackCongr (Module.Grassmannian.chartι_toSpec a)).hom.app
          (tilde V₀)).app ⊤
          (((Scheme.Modules.pullbackComp ι p).hom.app (tilde V₀)).app ⊤
            (ι.pullbackSectionsLE T (p ⁻¹ᵁ ⊤) ⊤ le_top
              ((p).pullbackSections (tilde V₀) ⊤ ((tilde.toOpen V₀ ⊤).hom v)))))) = _
    rw [hstep1, hstep2, hstep3, hstep4]
  obtain ⟨eSub_chart, heSub_chart⟩ :=
    tautologicalGrassmannian_chart_pullback 𝕜 V r sub stalkMap hStalkMap hsub a eT_chart
      heT_apply
  -- Step 2: the split chart projection and its base change along `f`.
  let φ : A ⊗[𝕜] V →ₗ[A] (Fin r → A) :=
    (Module.Grassmannian.chartEquiv A (fun j => (1 : A) ⊗ₜ[𝕜] a j) N_univ_sub).val
  have hφ_ker : LinearMap.ker φ = N_univ.toSubmodule :=
    Module.Grassmannian.ker_chartEquiv_apply _ N_univ_sub
  have hφ_self : ∀ j, φ ((1 : A) ⊗ₜ[𝕜] a j) = Pi.single j 1 :=
    Module.Grassmannian.chartEquiv_apply_apply_self _ N_univ_sub
  let Q_A : ModuleCat.{u} (CommRingCat.of A) := ModuleCat.of (CommRingCat.of A) (Fin r → A)
  let K_A : ModuleCat.{u} (CommRingCat.of A) := ModuleCat.of (CommRingCat.of A) N_univ.toSubmodule
  let κ : K_A ⟶ M_A := ModuleCat.ofHom N_univ.toSubmodule.subtype
  let φ_cat : M_A ⟶ Q_A := ModuleCat.ofHom φ
  let σₗ : (Fin r → A) →ₗ[A] (A ⊗[𝕜] V) :=
    Fintype.linearCombination A (fun j => (1 : A) ⊗ₜ[𝕜] a j)
  have hφσ : φ.comp σₗ = LinearMap.id := by
    refine LinearMap.ext fun f => funext fun j => ?_
    simp [σₗ, Fintype.linearCombination_apply, map_sum, map_smul, hφ_self,
      Finset.sum_apply, Pi.single_apply]
  let ρₗ : (A ⊗[𝕜] V) →ₗ[A] N_univ.toSubmodule :=
    (LinearMap.id - σₗ.comp φ).codRestrict N_univ.toSubmodule fun m => by
      rw [← hφ_ker, LinearMap.mem_ker]
      simp only [LinearMap.sub_apply, LinearMap.id_apply, LinearMap.comp_apply, map_sub]
      have h := LinearMap.congr_fun hφσ (φ m)
      simp only [LinearMap.comp_apply, LinearMap.id_apply] at h
      rw [h, sub_self]
  let σ : Q_A ⟶ M_A := ModuleCat.ofHom σₗ
  let ρ : M_A ⟶ K_A := ModuleCat.ofHom ρₗ
  have hκρ : κ ≫ ρ = 𝟙 K_A := by
    refine ModuleCat.hom_ext <| LinearMap.ext fun ⟨m, hm⟩ => Subtype.ext ?_
    have hφm : φ m = 0 := LinearMap.mem_ker.mp (hφ_ker.symm ▸ hm)
    change m - σₗ (φ m) = m
    rw [hφm, map_zero, sub_zero]
  have hκφ : κ ≫ φ_cat = 0 := by
    refine ModuleCat.hom_ext <| LinearMap.ext fun ⟨m, hm⟩ => ?_
    change φ m = 0
    exact LinearMap.mem_ker.mp (hφ_ker.symm ▸ hm)
  have hsplit : ρ ≫ κ + φ_cat ≫ σ = 𝟙 M_A := by
    refine ModuleCat.hom_ext <| LinearMap.ext fun m => ?_
    change (m - σₗ (φ m)) + σₗ (φ m) = m
    exact sub_add_cancel _ _
  let K_B := (ModuleCat.extendScalars fHom.hom).obj K_A
  let M_B := (ModuleCat.extendScalars fHom.hom).obj M_A
  let Q_B := (ModuleCat.extendScalars fHom.hom).obj Q_A
  let κ_B : K_B ⟶ M_B := (ModuleCat.extendScalars fHom.hom).map κ
  let ρ_B : M_B ⟶ K_B := (ModuleCat.extendScalars fHom.hom).map ρ
  let φ_Bext : M_B ⟶ Q_B := (ModuleCat.extendScalars fHom.hom).map φ_cat
  let σ_B : Q_B ⟶ M_B := (ModuleCat.extendScalars fHom.hom).map σ
  have hκρ_B : κ_B ≫ ρ_B = 𝟙 K_B := by
    rw [← CategoryTheory.Functor.map_comp, hκρ, CategoryTheory.Functor.map_id]
  have hκφ_B : κ_B ≫ φ_Bext = 0 := by
    rw [← CategoryTheory.Functor.map_comp, hκφ, Functor.map_zero]
  have hsplit_B : ρ_B ≫ κ_B + φ_Bext ≫ σ_B = 𝟙 M_B := by
    rw [← CategoryTheory.Functor.map_comp, ← CategoryTheory.Functor.map_comp,
      ← Functor.map_add, hsplit, CategoryTheory.Functor.map_id]
  let : Algebra A B := f.toRingHom.toAlgebra
  have : IsScalarTower 𝕜 A B := IsScalarTower.of_algHom f
  let β_lin : M_B ≃ₗ[B] (B ⊗[𝕜] V) :=
    (ModuleCat.extendScalarsAlgebraMapIso (R := A) (S := B) M_A).toLinearEquiv.trans
      (TensorProduct.AlgebraTensorModule.cancelBaseChange 𝕜 A B B V)
  let α : M_B ≅ ModuleCat.of (CommRingCat.of B) (B ⊗[𝕜] V) := β_lin.toModuleIso
  have hα_tmul : ∀ v : V, α.hom ((1 : B) ⊗ₜ[A, fHom.hom] ((1 : A) ⊗ₜ[𝕜] v)) =
      (1 : B) ⊗ₜ[𝕜] v := by
    intro v
    change TensorProduct.AlgebraTensorModule.cancelBaseChange 𝕜 A B B V
      ((ModuleCat.extendScalarsAlgebraMapIso (R := A) (S := B) M_A).hom
        ((1 : B) ⊗ₜ[A, fHom.hom] ((1 : A) ⊗ₜ[𝕜] v))) = (1 : B) ⊗ₜ[𝕜] v
    erw [ModuleCat.extendScalarsAlgebraMapIso_hom_tmul]
    rw [TensorProduct.AlgebraTensorModule.cancelBaseChange_tmul, one_smul]
  have hκ_inj : Function.Injective κ_B.hom := by
    intro u₁ u₂ hu
    have := congrArg ρ_B.hom hu
    simpa [← ModuleCat.comp_apply, hκρ_B] using this
  have hinj_final : Function.Injective (κ_B ≫ α.hom).hom :=
    β_lin.injective.comp hκ_inj
  have hrange_κ : LinearMap.range κ_B.hom = LinearMap.ker φ_Bext.hom := by
    ext m
    constructor
    · rintro ⟨u, rfl⟩
      rw [LinearMap.mem_ker]
      have := congrArg (fun g : K_B ⟶ Q_B => g u) hκφ_B
      simpa using this
    · intro hm
      refine ⟨ρ_B m, ?_⟩
      have h := congrArg (fun g : M_B ⟶ M_B => g m) hsplit_B
      simp only [ModuleCat.hom_add, ModuleCat.hom_comp, ModuleCat.hom_id,
        LinearMap.add_apply, LinearMap.comp_apply, LinearMap.id_apply,
        LinearMap.mem_ker.mp hm, map_zero, add_zero] at h
      exact h
  have hcomp_range : LinearMap.range (κ_B ≫ α.hom).hom =
      Submodule.map β_lin.toLinearMap (LinearMap.ker φ_Bext.hom) := by
    rw [ModuleCat.hom_comp, LinearMap.range_comp, hrange_κ]
    rfl
  -- The base-changed submodule is the kernel of the base-changed chart map.
  have hN_eq : N = (Module.Grassmannian.chartHomEquiv 𝕜 a B f).val :=
    Module.Grassmannian.toSchemeHom_injective
      (hpN_eq.trans (Module.Grassmannian.toSchemeHom_chartHomEquiv a f).symm)
  let ψ_sub := Module.Grassmannian.chartBaseChangeEquiv 𝕜 A a N_univ_sub
  let φ_base : (B ⊗[𝕜] V) →ₗ[B] (Fin r → B) :=
    (f.toLinearMap.compLeft (Fin r) ∘ₗ ψ_sub.val).liftBaseChange B
  have hN_ker : N.toSubmodule = LinearMap.ker φ_base := by
    have huniv : N_univ = ((Module.Grassmannian.chartBaseChangeEquiv 𝕜 A a).symm ψ_sub).val := by
      simp [ψ_sub, N_univ]
    show (Module.Grassmannian.map f N_univ).toSubmodule = _
    rw [huniv, Module.Grassmannian.map_chartBaseChangeEquiv_symm,
      Module.Grassmannian.toSubmodule_chartBaseChangeEquiv_symm_apply]
  let γ_lin : Q_B ≃ₗ[B] (Fin r → B) :=
    (ModuleCat.extendScalarsAlgebraMapIso (R := A) (S := B) Q_A).toLinearEquiv.trans
      (TensorProduct.piScalarRight A B B (Fin r))
  have hsq : γ_lin.toLinearMap.comp φ_Bext.hom = φ_base.comp β_lin.toLinearMap := by
    refine LinearMap.ext fun m => ?_
    obtain ⟨z, rfl⟩ := β_lin.symm.surjective m
    induction z using TensorProduct.inductionOn with
    | add z₁ z₂ hz₁ hz₂ =>
      rw [map_add, map_add, map_add, hz₁, hz₂]
    | tmul c v =>
      have hβ_symm : β_lin.symm (c ⊗ₜ[𝕜] v) = c ⊗ₜ[A, fHom.hom] ((1 : A) ⊗ₜ[𝕜] v) := by
        apply β_lin.injective
        rw [LinearEquiv.apply_symm_apply]
        symm
        change TensorProduct.AlgebraTensorModule.cancelBaseChange 𝕜 A B B V
          ((ModuleCat.extendScalarsAlgebraMapIso (R := A) (S := B) M_A).hom
            (c ⊗ₜ[A, fHom.hom] ((1 : A) ⊗ₜ[𝕜] v))) = c ⊗ₜ[𝕜] v
        erw [ModuleCat.extendScalarsAlgebraMapIso_hom_tmul]
        rw [TensorProduct.AlgebraTensorModule.cancelBaseChange_tmul, one_smul]
      simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
        LinearEquiv.apply_symm_apply]
      rw [hβ_symm]
      have hφ_tmul : φ_Bext (c ⊗ₜ[A, fHom.hom] ((1 : A) ⊗ₜ[𝕜] v)) =
          c ⊗ₜ[A, fHom.hom] (φ ((1 : A) ⊗ₜ[𝕜] v)) := rfl
      change γ_lin (φ_Bext (c ⊗ₜ[A, fHom.hom] ((1 : A) ⊗ₜ[𝕜] v))) = φ_base (c ⊗ₜ[𝕜] v)
      rw [hφ_tmul]
      funext j
      change (TensorProduct.piScalarRight A B B (Fin r)
        ((ModuleCat.extendScalarsAlgebraMapIso (R := A) (S := B) Q_A).hom
          (c ⊗ₜ[A, fHom.hom] φ ((1 : A) ⊗ₜ[𝕜] v)))) j = (φ_base (c ⊗ₜ[𝕜] v)) j
      erw [ModuleCat.extendScalarsAlgebraMapIso_hom_tmul]
      simp only [TensorProduct.piScalarRight_apply, φ_base, LinearMap.liftBaseChange_tmul,
        LinearMap.comp_apply, ψ_sub,
        Module.Grassmannian.chartBaseChangeEquiv_apply_apply]
      change (φ ((1 : A) ⊗ₜ[𝕜] v) j) • c = c * f (φ ((1 : A) ⊗ₜ[𝕜] v) j)
      rw [Algebra.smul_def, mul_comm]
      rfl
  have hrange_final : LinearMap.range (κ_B ≫ α.hom).hom = N.toSubmodule := by
    rw [hcomp_range, hN_ker]
    have hker_eq : LinearMap.ker φ_Bext.hom =
        Submodule.comap β_lin.toLinearMap (LinearMap.ker φ_base) := by
      rw [← LinearMap.ker_comp, ← hsq, LinearEquiv.ker_comp]
    rw [hker_eq, Submodule.map_comap_eq, LinearEquiv.range, top_inf_eq]
  let β_equiv : K_B ≃ₗ[B] N.toSubmodule :=
    (LinearEquiv.ofInjective (κ_B ≫ α.hom).hom hinj_final).trans
      (LinearEquiv.ofEq _ _ hrange_final)
  let β_cat : K_B ≅ ModuleCat.of (CommRingCat.of B) N.toSubmodule := β_equiv.toModuleIso
  have hβ_compat : β_cat.hom ≫ ModuleCat.ofHom N.toSubmodule.subtype = κ_B ≫ α.hom := by
    refine ModuleCat.hom_ext <| LinearMap.ext fun x => ?_
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply]
    rfl
  -- Step 3: transport the chart isomorphisms along `q`.
  let eF : (Scheme.Modules.pullback pN).obj sub.toSheafOfModules ≅ tilde K_B :=
    (Scheme.Modules.pullbackCongr hpN_eq).app sub.toSheafOfModules ≪≫
      ((Scheme.Modules.pullbackComp q ι).app sub.toSheafOfModules).symm ≪≫
      (Scheme.Modules.pullback q).mapIso eSub_chart ≪≫
      (TauCeti.AlgebraicGeometry.tildeFunctorCompPullbackIso fHom).app K_A
  let eT_raw : (Scheme.Modules.pullback pN).obj T ≅ tilde M_B :=
    (Scheme.Modules.pullbackCongr hpN_eq).app T ≪≫
      ((Scheme.Modules.pullbackComp q ι).app T).symm ≪≫
      (Scheme.Modules.pullback q).mapIso eT_chart ≪≫
      (TauCeti.AlgebraicGeometry.tildeFunctorCompPullbackIso fHom).app M_A
  have hsq_raw : (Scheme.Modules.pullback pN).map sub.ι ≫ eT_raw.hom =
      eF.hom ≫ tilde.map κ_B := by
    have h1 : (Scheme.Modules.pullback pN).map sub.ι ≫
        (Scheme.Modules.pullbackCongr hpN_eq).hom.app T =
        (Scheme.Modules.pullbackCongr hpN_eq).hom.app sub.toSheafOfModules ≫
          (Scheme.Modules.pullback (q ≫ ι)).map sub.ι :=
      (Scheme.Modules.pullbackCongr hpN_eq).hom.naturality sub.ι
    have h2 : (Scheme.Modules.pullback (q ≫ ι)).map sub.ι ≫
        (Scheme.Modules.pullbackComp q ι).inv.app T =
        (Scheme.Modules.pullbackComp q ι).inv.app sub.toSheafOfModules ≫
          (Scheme.Modules.pullback q).map ((Scheme.Modules.pullback ι).map sub.ι) :=
      (Scheme.Modules.pullbackComp q ι).inv.naturality sub.ι
    have h3 : (Scheme.Modules.pullback q).map (tilde.map κ) ≫
        (TauCeti.AlgebraicGeometry.tildeFunctorCompPullbackIso fHom).hom.app M_A =
        (TauCeti.AlgebraicGeometry.tildeFunctorCompPullbackIso fHom).hom.app K_A ≫
          tilde.map κ_B :=
      (TauCeti.AlgebraicGeometry.tildeFunctorCompPullbackIso fHom).hom.naturality κ
    have h3_sub :
        (Scheme.Modules.pullback q).map ((Scheme.Modules.pullback ι).map sub.ι) ≫
          (Scheme.Modules.pullback q).map eT_chart.hom =
        (Scheme.Modules.pullback q).map eSub_chart.hom ≫
          (Scheme.Modules.pullback q).map (tilde.map κ) := by
      rw [← CategoryTheory.Functor.map_comp, ← heSub_chart, CategoryTheory.Functor.map_comp]
    have heT_hom : eT_raw.hom =
        (Scheme.Modules.pullbackCongr hpN_eq).hom.app T ≫
          (Scheme.Modules.pullbackComp q ι).inv.app T ≫
          (Scheme.Modules.pullback q).map eT_chart.hom ≫
          (TauCeti.AlgebraicGeometry.tildeFunctorCompPullbackIso fHom).hom.app M_A := rfl
    have heF_hom : eF.hom =
        (Scheme.Modules.pullbackCongr hpN_eq).hom.app sub.toSheafOfModules ≫
          (Scheme.Modules.pullbackComp q ι).inv.app sub.toSheafOfModules ≫
          (Scheme.Modules.pullback q).map eSub_chart.hom ≫
          (TauCeti.AlgebraicGeometry.tildeFunctorCompPullbackIso fHom).hom.app K_A := rfl
    have comp4_square : ∀ {A₁ A₂ A₃ A₄ A₅ B₁ B₂ B₃ B₄ B₅ :
          (Spec (CommRingCat.of B)).Modules}
        (f₁ : A₁ ⟶ B₁) (f₂ : A₂ ⟶ B₂) (f₃ : A₃ ⟶ B₃) (f₄ : A₄ ⟶ B₄) (f₅ : A₅ ⟶ B₅)
        (a₁ : A₁ ⟶ A₂) (a₂ : A₂ ⟶ A₃) (a₃ : A₃ ⟶ A₄) (a₄ : A₄ ⟶ A₅)
        (b₁ : B₁ ⟶ B₂) (b₂ : B₂ ⟶ B₃) (b₃ : B₃ ⟶ B₄) (b₄ : B₄ ⟶ B₅)
        (h1 : f₁ ≫ b₁ = a₁ ≫ f₂) (h2 : f₂ ≫ b₂ = a₂ ≫ f₃)
        (h3 : f₃ ≫ b₃ = a₃ ≫ f₄) (h4 : f₄ ≫ b₄ = a₄ ≫ f₅),
        f₁ ≫ (b₁ ≫ b₂ ≫ b₃ ≫ b₄) = (a₁ ≫ a₂ ≫ a₃ ≫ a₄) ≫ f₅ := by
      intro A₁ A₂ A₃ A₄ A₅ B₁ B₂ B₃ B₄ B₅ f₁ f₂ f₃ f₄ f₅ a₁ a₂ a₃ a₄ b₁ b₂ b₃ b₄ h1 h2 h3 h4
      rw [reassoc_of% h1, reassoc_of% h2, reassoc_of% h3, h4]
      simp only [Category.assoc]
    exact (congrArg ((Scheme.Modules.pullback pN).map sub.ι ≫ ·) heT_hom).trans
      ((comp4_square _ _ _ _ _ _ _ _ _ _ _ _ _ h1 h2 h3_sub h3).trans
        (congrArg (· ≫ tilde.map κ_B) heF_hom.symm))
  -- Step 4: normalization of the transported ambient isomorphism.
  let eT_B : (Scheme.Modules.pullback pN).obj T ≅
      tilde (ModuleCat.of (CommRingCat.of B) (B ⊗[𝕜] V)) :=
    eT_raw ≪≫ (tilde.functor (CommRingCat.of B)).mapIso α
  have heT_norm : ∀ v : V, eT_B.hom.app ⊤ (pN.pullbackSectionsLE T (p ⁻¹ᵁ ⊤) ⊤ le_top
      ((p).pullbackSections (tilde V₀) ⊤ ((tilde.toOpen V₀ ⊤).hom v))) =
      (tilde.toOpen (ModuleCat.of (CommRingCat.of B) (B ⊗[𝕜] V)) ⊤).hom
        ((1 : B) ⊗ₜ[𝕜] v) := by
    intro v
    let s₀ : Γ(T, p ⁻¹ᵁ ⊤) := (p).pullbackSections (tilde V₀) ⊤ ((tilde.toOpen V₀ ⊤).hom v)
    have h1_congr :
        ((Scheme.Modules.pullbackCongr hpN_eq).hom.app T).app ⊤
          (pN.pullbackSectionsLE T (p ⁻¹ᵁ ⊤) ⊤ le_top s₀) =
        (q ≫ ι).pullbackSectionsLE T (p ⁻¹ᵁ ⊤) ⊤ (by simp) s₀ :=
      Scheme.Hom.pullbackSectionsLE_congr pN T (p ⁻¹ᵁ ⊤) ⊤ le_top hpN_eq s₀
    have h2_comp :
        ((Scheme.Modules.pullbackComp q ι).inv.app T).app ⊤
          ((q ≫ ι).pullbackSectionsLE T (p ⁻¹ᵁ ⊤) ⊤ (by simp) s₀) =
        q.pullbackSectionsLE ((Scheme.Modules.pullback ι).obj T) ⊤ ⊤ le_top
          (ι.pullbackSectionsLE T (p ⁻¹ᵁ ⊤) ⊤ le_top s₀) :=
      Scheme.Hom.pullbackSectionsLE_comp ι T (p ⁻¹ᵁ ⊤) q ⊤ le_top le_top s₀
    have h3_nat :
        ((Scheme.Modules.pullback q).map eT_chart.hom).app ⊤
          (q.pullbackSectionsLE ((Scheme.Modules.pullback ι).obj T) ⊤ ⊤ le_top
            (ι.pullbackSectionsLE T (p ⁻¹ᵁ ⊤) ⊤ le_top s₀)) =
        q.pullbackSections (tilde M_A) ⊤ ((tilde.toOpen M_A ⊤).hom ((1 : A) ⊗ₜ[𝕜] v)) := by
      refine (Scheme.Hom.pullbackSectionsLE_naturality q ((Scheme.Modules.pullback ι).obj T)
        ⊤ ⊤ le_top eT_chart.hom (ι.pullbackSectionsLE T (p ⁻¹ᵁ ⊤) ⊤ le_top s₀)).trans ?_
      rw [heT_apply v]
      exact Scheme.Hom.pullbackSectionsLE_self q (tilde M_A) ⊤ _
    have h4_tilde :
        ((TauCeti.AlgebraicGeometry.tildeFunctorCompPullbackIso fHom).hom.app M_A).app ⊤
          (q.pullbackSections (tilde M_A) ⊤ ((tilde.toOpen M_A ⊤).hom ((1 : A) ⊗ₜ[𝕜] v))) =
        (tilde.toOpen M_B ⊤).hom ((1 : B) ⊗ₜ[A, fHom.hom] ((1 : A) ⊗ₜ[𝕜] v)) := by
      erw [Scheme.Hom.pullbackSections_apply]
      exact TauCeti.AlgebraicGeometry.tildeFunctorCompPullbackIso_hom_app_unit_toOpen fHom M_A
        ((1 : A) ⊗ₜ[𝕜] v)
    have h5_α :
        (tilde.map α.hom).app ⊤
          ((tilde.toOpen M_B ⊤).hom ((1 : B) ⊗ₜ[A, fHom.hom] ((1 : A) ⊗ₜ[𝕜] v))) =
        (tilde.toOpen (ModuleCat.of (CommRingCat.of B) (B ⊗[𝕜] V)) ⊤).hom
          ((1 : B) ⊗ₜ[𝕜] v) :=
      (TauCeti.AlgebraicGeometry.tilde_map_val_app_toOpen α.hom ⊤ _).trans
        (congrArg (tilde.toOpen (ModuleCat.of (CommRingCat.of B) (B ⊗[𝕜] V)) ⊤).hom
          (hα_tmul v))
    have hstep_raw :
        eT_raw.hom.app ⊤ (pN.pullbackSectionsLE T (p ⁻¹ᵁ ⊤) ⊤ le_top s₀) =
        (tilde.toOpen M_B ⊤).hom ((1 : B) ⊗ₜ[A, fHom.hom] ((1 : A) ⊗ₜ[𝕜] v)) := by
      have happ : eT_raw.hom.app ⊤ =
          ((Scheme.Modules.pullbackCongr hpN_eq).hom.app T).app ⊤ ≫
            ((Scheme.Modules.pullbackComp q ι).inv.app T).app ⊤ ≫
            ((Scheme.Modules.pullback q).map eT_chart.hom).app ⊤ ≫
            ((TauCeti.AlgebraicGeometry.tildeFunctorCompPullbackIso fHom).hom.app M_A).app ⊤ :=
        rfl
      rw [happ]
      exact (congrArg (((TauCeti.AlgebraicGeometry.tildeFunctorCompPullbackIso
          fHom).hom.app M_A).app ⊤)
        ((congrArg (((Scheme.Modules.pullback q).map eT_chart.hom).app ⊤)
          ((congrArg (((Scheme.Modules.pullbackComp q ι).inv.app T).app ⊤) h1_congr).trans
            h2_comp)).trans h3_nat)).trans h4_tilde
    have happB : eT_B.hom.app ⊤ =
        eT_raw.hom.app ⊤ ≫ (tilde.map α.hom).app ⊤ := rfl
    rw [happB]
    exact (congrArg ((tilde.map α.hom).app ⊤) hstep_raw).trans h5_α
  -- Step 5: assemble.
  refine ⟨eF ≪≫ (tilde.functor (CommRingCat.of B)).mapIso β_cat, eT_B, ?_, heT_norm⟩
  have hsq1 : ((tilde.functor (CommRingCat.of B)).mapIso β_cat).hom ≫
        tilde.map (ModuleCat.ofHom N.toSubmodule.subtype) =
      tilde.map (κ_B ≫ α.hom) := by
    show tilde.map β_cat.hom ≫ tilde.map (ModuleCat.ofHom N.toSubmodule.subtype) = _
    rw [← tilde.map_comp, hβ_compat]
  calc ((eF ≪≫ (tilde.functor (CommRingCat.of B)).mapIso β_cat).hom ≫
          tilde.map (ModuleCat.ofHom N.toSubmodule.subtype))
      = eF.hom ≫ tilde.map (κ_B ≫ α.hom) := by
        rw [show ((eF ≪≫ (tilde.functor (CommRingCat.of B)).mapIso β_cat).hom ≫
              tilde.map (ModuleCat.ofHom N.toSubmodule.subtype)) =
            eF.hom ≫ (((tilde.functor (CommRingCat.of B)).mapIso β_cat).hom ≫
              tilde.map (ModuleCat.ofHom N.toSubmodule.subtype)) from Category.assoc _ _ _]
        exact congrArg (eF.hom ≫ ·) hsq1
    _ = (eF.hom ≫ tilde.map κ_B) ≫ tilde.map α.hom := by
        rw [tilde.map_comp, Category.assoc]
    _ = ((Scheme.Modules.pullback pN).map sub.ι ≫ eT_raw.hom) ≫ tilde.map α.hom := by
        rw [hsq_raw]
    _ = (Scheme.Modules.pullback pN).map sub.ι ≫ eT_B.hom := by
        show ((Scheme.Modules.pullback pN).map sub.ι ≫ eT_raw.hom) ≫ tilde.map α.hom =
          (Scheme.Modules.pullback pN).map sub.ι ≫ (eT_raw.hom ≫ tilde.map α.hom)
        rw [Category.assoc]

end HodgeAtoms.Nodes.Concepts.TautologicalRankTwoBundle
