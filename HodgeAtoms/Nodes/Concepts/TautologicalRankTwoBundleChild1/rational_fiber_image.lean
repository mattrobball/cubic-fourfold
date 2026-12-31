module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Submodule
public import Mathlib.AlgebraicGeometry.Modules.Tilde
public import TauCeti.AlgebraicGeometry.Grassmannian.Points
public import TauCeti.AlgebraicGeometry.Modules.Pullback.Sections
public import TauCeti.AlgebraicGeometry.Modules.Stalk
public import TauCeti.AlgebraicGeometry.Scheme.BaseAlgebra
import TauCeti.AlgebraicGeometry.Modules.Tilde.Basic
import HodgeAtoms.Nodes.Concepts.TautologicalRankTwoBundleChild1.rational_fiber_image.chart_pullback

public section

universe u

open CategoryTheory AlgebraicGeometry Opposite
open scoped TensorProduct ChangeOfRings

namespace HodgeAtoms.Nodes.Concepts.TautologicalRankTwoBundle

variable (𝕜 : Type u) [Field 𝕜] (V : Type u) [AddCommGroup V] [Module 𝕜 V] [Module.Finite 𝕜 V]
variable (r : ℕ)

set_option quotPrecheck false in
local notation "Gr" => Module.Grassmannian.scheme 𝕜 V r
set_option quotPrecheck false in
local notation "p" => Module.Grassmannian.toSpec 𝕜 V r
set_option quotPrecheck false in
local notation "V₀" => ModuleCat.of (CommRingCat.of 𝕜) V
set_option quotPrecheck false in
local notation "T" => (Scheme.Modules.pullback p).obj (tilde V₀)

private theorem iso_trans4_map_hom {C D : Type*} [Category C] [Category D]
    (F : C ⥤ D) {A B E : D} {X Y : C}
    (e₁ : A ≅ B) (e₂ : B ≅ F.obj X) (e₃ : X ≅ Y) (e₄ : F.obj Y ≅ E) :
    (e₁ ≪≫ e₂ ≪≫ F.mapIso e₃ ≪≫ e₄).hom = e₁.hom ≫ e₂.hom ≫ F.map e₃.hom ≫ e₄.hom := by
  simp only [Iso.trans_hom, Functor.mapIso_hom]

private theorem comp4_square {C : Type*} [Category C]
    {A₁ A₂ A₃ A₄ A₅ B₁ B₂ B₃ B₄ B₅ : C}
    (f₁ : A₁ ⟶ B₁) (f₂ : A₂ ⟶ B₂) (f₃ : A₃ ⟶ B₃) (f₄ : A₄ ⟶ B₄) (f₅ : A₅ ⟶ B₅)
    (a₁ : A₁ ⟶ A₂) (a₂ : A₂ ⟶ A₃) (a₃ : A₃ ⟶ A₄) (a₄ : A₄ ⟶ A₅)
    (b₁ : B₁ ⟶ B₂) (b₂ : B₂ ⟶ B₃) (b₃ : B₃ ⟶ B₄) (b₄ : B₄ ⟶ B₅)
    (h1 : f₁ ≫ b₁ = a₁ ≫ f₂) (h2 : f₂ ≫ b₂ = a₂ ≫ f₃)
    (h3 : f₃ ≫ b₃ = a₃ ≫ f₄) (h4 : f₄ ≫ b₄ = a₄ ≫ f₅) :
    f₁ ≫ (b₁ ≫ b₂ ≫ b₃ ≫ b₄) = (a₁ ≫ a₂ ≫ a₃ ≫ a₄) ≫ f₅ := by
  rw [reassoc_of% h1, reassoc_of% h2, reassoc_of% h3, h4]
  simp only [Category.assoc]

private theorem fiber_incl_eq {R A : CommRingCat.{u}} {X : Scheme.{u}}
    (gHom : A ⟶ R) (ι : Spec A ⟶ X) (x : Spec R ⟶ X) (hx_eq : x = Spec.map gHom ≫ ι)
    {S T₀ : X.Modules} (sub_ι : S ⟶ T₀)
    {K_A M_A : ModuleCat.{u} A} (κ : K_A ⟶ M_A)
    (eT : (Scheme.Modules.pullback ι).obj T₀ ≅ tilde M_A)
    (eSub : (Scheme.Modules.pullback ι).obj S ≅ tilde K_A)
    (heSub_comp : eSub.hom ≫ tilde.map κ = (Scheme.Modules.pullback ι).map sub_ι ≫ eT.hom)
    {W : ModuleCat.{u} R}
    (c : (Scheme.Modules.pullback x).obj T₀ ≅ tilde W)
    (α : (ModuleCat.extendScalars gHom.hom).obj M_A ≅ W)
    (heT_comm :
      ((Scheme.Modules.pullbackCongr hx_eq).app T₀ ≪≫
        ((Scheme.Modules.pullbackComp (Spec.map gHom) ι).app T₀).symm ≪≫
        (Scheme.Modules.pullback (Spec.map gHom)).mapIso eT ≪≫
        (TauCeti.AlgebraicGeometry.tildeFunctorCompPullbackIso gHom).app M_A).hom ≫
        tilde.map α.hom = c.hom) :
    let eF : (Scheme.Modules.pullback x).obj S ≅
        tilde ((ModuleCat.extendScalars gHom.hom).obj K_A) :=
      (Scheme.Modules.pullbackCongr hx_eq).app S ≪≫
        ((Scheme.Modules.pullbackComp (Spec.map gHom) ι).app S).symm ≪≫
        (Scheme.Modules.pullback (Spec.map gHom)).mapIso eSub ≪≫
        (TauCeti.AlgebraicGeometry.tildeFunctorCompPullbackIso gHom).app K_A
    moduleSpecΓFunctor.map ((Scheme.Modules.pullback x).map sub_ι ≫ c.hom) ≫
        (tilde.isoTop W).inv =
      (moduleSpecΓFunctor.map eF.hom ≫
        (tilde.isoTop ((ModuleCat.extendScalars gHom.hom).obj K_A)).inv) ≫
        ((ModuleCat.extendScalars gHom.hom).map κ ≫ α.hom) := by
  dsimp only
  let K_R := (ModuleCat.extendScalars gHom.hom).obj K_A
  let M_R := (ModuleCat.extendScalars gHom.hom).obj M_A
  let κ_R : K_R ⟶ M_R := (ModuleCat.extendScalars gHom.hom).map κ
  let eF : (Scheme.Modules.pullback x).obj S ≅ tilde K_R :=
    (Scheme.Modules.pullbackCongr hx_eq).app S ≪≫
      ((Scheme.Modules.pullbackComp (Spec.map gHom) ι).app S).symm ≪≫
      (Scheme.Modules.pullback (Spec.map gHom)).mapIso eSub ≪≫
      (TauCeti.AlgebraicGeometry.tildeFunctorCompPullbackIso gHom).app K_A
  let eT_R : (Scheme.Modules.pullback x).obj T₀ ≅ tilde M_R :=
    (Scheme.Modules.pullbackCongr hx_eq).app T₀ ≪≫
      ((Scheme.Modules.pullbackComp (Spec.map gHom) ι).app T₀).symm ≪≫
      (Scheme.Modules.pullback (Spec.map gHom)).mapIso eT ≪≫
      (TauCeti.AlgebraicGeometry.tildeFunctorCompPullbackIso gHom).app M_A
  have hnat : (Scheme.Modules.pullback x).map sub_ι ≫ eT_R.hom = eF.hom ≫ tilde.map κ_R := by
    have h1 : (Scheme.Modules.pullback x).map sub_ι ≫ (Scheme.Modules.pullbackCongr hx_eq).hom.app T₀ =
        (Scheme.Modules.pullbackCongr hx_eq).hom.app S ≫
          (Scheme.Modules.pullback (Spec.map gHom ≫ ι)).map sub_ι :=
      (Scheme.Modules.pullbackCongr hx_eq).hom.naturality sub_ι
    have h2 : (Scheme.Modules.pullback (Spec.map gHom ≫ ι)).map sub_ι ≫
        (Scheme.Modules.pullbackComp (Spec.map gHom) ι).inv.app T₀ =
        (Scheme.Modules.pullbackComp (Spec.map gHom) ι).inv.app S ≫
          (Scheme.Modules.pullback (Spec.map gHom)).map ((Scheme.Modules.pullback ι).map sub_ι) :=
      (Scheme.Modules.pullbackComp (Spec.map gHom) ι).inv.naturality sub_ι
    have h3 : (Scheme.Modules.pullback (Spec.map gHom)).map (tilde.map κ) ≫
        (TauCeti.AlgebraicGeometry.tildeFunctorCompPullbackIso gHom).hom.app M_A =
        (TauCeti.AlgebraicGeometry.tildeFunctorCompPullbackIso gHom).hom.app K_A ≫
          tilde.map κ_R :=
      (TauCeti.AlgebraicGeometry.tildeFunctorCompPullbackIso gHom).hom.naturality κ
    have heT_hom : eT_R.hom =
        (Scheme.Modules.pullbackCongr hx_eq).hom.app T₀ ≫
          (Scheme.Modules.pullbackComp (Spec.map gHom) ι).inv.app T₀ ≫
          (Scheme.Modules.pullback (Spec.map gHom)).map eT.hom ≫
          (TauCeti.AlgebraicGeometry.tildeFunctorCompPullbackIso gHom).hom.app M_A :=
      iso_trans4_map_hom (Scheme.Modules.pullback (Spec.map gHom)) _ _ eT _
    have heF_hom : eF.hom =
        (Scheme.Modules.pullbackCongr hx_eq).hom.app S ≫
          (Scheme.Modules.pullbackComp (Spec.map gHom) ι).inv.app S ≫
          (Scheme.Modules.pullback (Spec.map gHom)).map eSub.hom ≫
          (TauCeti.AlgebraicGeometry.tildeFunctorCompPullbackIso gHom).hom.app K_A :=
      iso_trans4_map_hom (Scheme.Modules.pullback (Spec.map gHom)) _ _ eSub _
    have h3_sub :
        (Scheme.Modules.pullback (Spec.map gHom)).map ((Scheme.Modules.pullback ι).map sub_ι) ≫
          (Scheme.Modules.pullback (Spec.map gHom)).map eT.hom =
        (Scheme.Modules.pullback (Spec.map gHom)).map eSub.hom ≫
          (Scheme.Modules.pullback (Spec.map gHom)).map (tilde.map κ) := by
      rw [← CategoryTheory.Functor.map_comp, ← heSub_comp, CategoryTheory.Functor.map_comp]
    exact (congrArg ((Scheme.Modules.pullback x).map sub_ι ≫ ·) heT_hom).trans
      ((comp4_square _ _ _ _ _ _ _ _ _ _ _ _ _ h1 h2 h3_sub h3).trans
        (congrArg (· ≫ tilde.map κ_R) heF_hom.symm))
  have heT_comm' : eT_R.hom ≫ tilde.map α.hom = c.hom := heT_comm
  have hi_eq : (Scheme.Modules.pullback x).map sub_ι ≫ c.hom = eF.hom ≫ tilde.map (κ_R ≫ α.hom) := by
    rw [← heT_comm', ← Category.assoc, hnat, Category.assoc, ← tilde.map_comp]
  have hopen : (tilde.isoTop K_R).hom ≫ moduleSpecΓFunctor.map (tilde.map (κ_R ≫ α.hom)) =
      (κ_R ≫ α.hom) ≫ (tilde.isoTop W).hom :=
    tilde.toOpen_map_app (κ_R ≫ α.hom) ⊤
  have htop : moduleSpecΓFunctor.map (tilde.map (κ_R ≫ α.hom)) ≫ (tilde.isoTop W).inv =
      (tilde.isoTop K_R).inv ≫ (κ_R ≫ α.hom) :=
    (Iso.inv_hom_id_assoc (tilde.isoTop K_R) _).symm.trans
      (congrArg ((tilde.isoTop K_R).inv ≫ ·)
        ((Category.assoc _ _ _).symm.trans
          ((congrArg (· ≫ (tilde.isoTop W).inv) hopen).trans
            ((Category.assoc _ _ _).trans
              ((congrArg ((κ_R ≫ α.hom) ≫ ·) (tilde.isoTop W).hom_inv_id).trans
                (Category.comp_id _))))))
  have hmap : moduleSpecΓFunctor.map ((Scheme.Modules.pullback x).map sub_ι ≫ c.hom) =
      moduleSpecΓFunctor.map eF.hom ≫ moduleSpecΓFunctor.map (tilde.map (κ_R ≫ α.hom)) := by
    rw [hi_eq, CategoryTheory.Functor.map_comp]
  exact (congrArg (· ≫ (tilde.isoTop W).inv) hmap).trans
    ((Category.assoc _ _ _).trans
      ((congrArg (moduleSpecΓFunctor.map eF.hom ≫ ·) htop).trans
        (Category.assoc _ _ _).symm))

omit [Module.Finite 𝕜 V] in
private theorem fiber_range_eq (a : Fin r → V) (N : Module.Grassmannian 𝕜 (𝕜 ⊗[𝕜] V) r)
    (hN : N ∈ Module.Grassmannian.chart 𝕜 (fun j => (1 : 𝕜) ⊗ₜ[𝕜] a j)) :
    let A := Module.Grassmannian.ChartAlgebra 𝕜 a
    let g : A →ₐ[𝕜] 𝕜 := (Module.Grassmannian.chartHomEquiv 𝕜 a 𝕜).symm ⟨N, hN⟩
    let gHom : CommRingCat.of A ⟶ CommRingCat.of 𝕜 := CommRingCat.ofHom (g : A →+* 𝕜)
    let N_univ_sub : Module.Grassmannian.chart A (fun j => (1 : A) ⊗ₜ[𝕜] a j) :=
      Module.Grassmannian.chartHomEquiv 𝕜 a A (AlgHom.id 𝕜 A)
    let N_univ := N_univ_sub.val
    let K_A : ModuleCat.{u} (CommRingCat.of A) := ModuleCat.of (CommRingCat.of A) N_univ.toSubmodule
    let M_A : ModuleCat.{u} (CommRingCat.of A) := ModuleCat.of (CommRingCat.of A) (A ⊗[𝕜] V)
    let κ : K_A ⟶ M_A := ModuleCat.ofHom N_univ.toSubmodule.subtype
    let K_𝕜 := (ModuleCat.extendScalars gHom.hom).obj K_A
    let M_𝕜 := (ModuleCat.extendScalars gHom.hom).obj M_A
    let : Algebra A 𝕜 := g.toRingHom.toAlgebra
    let : IsScalarTower 𝕜 A 𝕜 := IsScalarTower.of_algHom g
    let β_lin : M_𝕜 ≃ₗ[𝕜] (𝕜 ⊗[𝕜] V) :=
      (ModuleCat.extendScalarsAlgebraMapIso (R := A) (S := 𝕜) M_A).toLinearEquiv.trans
        (TensorProduct.AlgebraTensorModule.cancelBaseChange 𝕜 A 𝕜 𝕜 V)
    let α_lin : M_𝕜 ≃ₗ[𝕜] V := β_lin.trans (TensorProduct.lid 𝕜 V)
    let α : M_𝕜 ≅ V₀ := α_lin.toModuleIso
    let κ_𝕜 : K_𝕜 ⟶ M_𝕜 := (ModuleCat.extendScalars gHom.hom).map κ
    Function.Injective (κ_𝕜 ≫ α.hom).hom ∧
      LinearMap.range (κ_𝕜 ≫ α.hom).hom =
        Submodule.map (TensorProduct.lid 𝕜 V).toLinearMap N.toSubmodule := by
  dsimp only
  let A := Module.Grassmannian.ChartAlgebra 𝕜 a
  let g : A →ₐ[𝕜] 𝕜 := (Module.Grassmannian.chartHomEquiv 𝕜 a 𝕜).symm ⟨N, hN⟩
  let gHom : CommRingCat.of A ⟶ CommRingCat.of 𝕜 := CommRingCat.ofHom (g : A →+* 𝕜)
  let N_univ_sub : Module.Grassmannian.chart A (fun j => (1 : A) ⊗ₜ[𝕜] a j) :=
    Module.Grassmannian.chartHomEquiv 𝕜 a A (AlgHom.id 𝕜 A)
  let N_univ := N_univ_sub.val
  let φ : A ⊗[𝕜] V →ₗ[A] (Fin r → A) :=
    (Module.Grassmannian.chartEquiv A (fun j => (1 : A) ⊗ₜ[𝕜] a j) N_univ_sub).val
  have hφ_ker : LinearMap.ker φ = N_univ.toSubmodule :=
    Module.Grassmannian.ker_chartEquiv_apply _ N_univ_sub
  have hφ_self : ∀ j, φ ((1 : A) ⊗ₜ[𝕜] a j) = Pi.single j 1 :=
    Module.Grassmannian.chartEquiv_apply_apply_self _ N_univ_sub
  let M_A : ModuleCat.{u} (CommRingCat.of A) := ModuleCat.of (CommRingCat.of A) (A ⊗[𝕜] V)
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
  let K_𝕜 := (ModuleCat.extendScalars gHom.hom).obj K_A
  let M_𝕜 := (ModuleCat.extendScalars gHom.hom).obj M_A
  let Q_𝕜 := (ModuleCat.extendScalars gHom.hom).obj Q_A
  let κ_𝕜 : K_𝕜 ⟶ M_𝕜 := (ModuleCat.extendScalars gHom.hom).map κ
  let ρ_𝕜 : M_𝕜 ⟶ K_𝕜 := (ModuleCat.extendScalars gHom.hom).map ρ
  let φ_𝕜 : M_𝕜 ⟶ Q_𝕜 := (ModuleCat.extendScalars gHom.hom).map φ_cat
  let σ_𝕜 : Q_𝕜 ⟶ M_𝕜 := (ModuleCat.extendScalars gHom.hom).map σ
  have hκρ_𝕜 : κ_𝕜 ≫ ρ_𝕜 = 𝟙 K_𝕜 := by
    rw [← CategoryTheory.Functor.map_comp, hκρ, CategoryTheory.Functor.map_id]
  have hκφ_𝕜 : κ_𝕜 ≫ φ_𝕜 = 0 := by
    rw [← CategoryTheory.Functor.map_comp, hκφ, Functor.map_zero]
  have hsplit_𝕜 : ρ_𝕜 ≫ κ_𝕜 + φ_𝕜 ≫ σ_𝕜 = 𝟙 M_𝕜 := by
    rw [← CategoryTheory.Functor.map_comp, ← CategoryTheory.Functor.map_comp,
      ← Functor.map_add, hsplit, CategoryTheory.Functor.map_id]
  let : Algebra A 𝕜 := g.toRingHom.toAlgebra
  have : IsScalarTower 𝕜 A 𝕜 := IsScalarTower.of_algHom g
  let β_lin : M_𝕜 ≃ₗ[𝕜] (𝕜 ⊗[𝕜] V) :=
    (ModuleCat.extendScalarsAlgebraMapIso (R := A) (S := 𝕜) M_A).toLinearEquiv.trans
      (TensorProduct.AlgebraTensorModule.cancelBaseChange 𝕜 A 𝕜 𝕜 V)
  let α_lin : M_𝕜 ≃ₗ[𝕜] V := β_lin.trans (TensorProduct.lid 𝕜 V)
  let α : M_𝕜 ≅ V₀ := α_lin.toModuleIso
  constructor
  · have hκ_inj : Function.Injective κ_𝕜.hom := by
      intro u₁ u₂ hu
      have := congrArg ρ_𝕜.hom hu
      simpa [← ModuleCat.comp_apply, hκρ_𝕜] using this
    exact α_lin.injective.comp hκ_inj
  · have hrange_κ : LinearMap.range κ_𝕜.hom = LinearMap.ker φ_𝕜.hom := by
      ext m
      constructor
      · rintro ⟨u, rfl⟩
        rw [LinearMap.mem_ker]
        have := congrArg (fun f : K_𝕜 ⟶ Q_𝕜 => f u) hκφ_𝕜
        simpa using this
      · intro hm
        refine ⟨ρ_𝕜 m, ?_⟩
        have h := congrArg (fun f : M_𝕜 ⟶ M_𝕜 => f m) hsplit_𝕜
        simp only [ModuleCat.hom_add, ModuleCat.hom_comp, ModuleCat.hom_id,
          LinearMap.add_apply, LinearMap.comp_apply, LinearMap.id_apply,
          LinearMap.mem_ker.mp hm, map_zero, add_zero] at h
        exact h
    have hcomp_range : LinearMap.range (κ_𝕜 ≫ α.hom).hom =
        Submodule.map α_lin.toLinearMap (LinearMap.ker φ_𝕜.hom) := by
      rw [ModuleCat.hom_comp, LinearMap.range_comp, hrange_κ]
      rfl
    rw [hcomp_range]
    change Submodule.map ((TensorProduct.lid 𝕜 V).toLinearMap.comp β_lin.toLinearMap)
      (LinearMap.ker φ_𝕜.hom) = _
    rw [Submodule.map_comp]
    congr 1
    let ψ_sub := Module.Grassmannian.chartBaseChangeEquiv 𝕜 A a N_univ_sub
    have hN_map : Module.Grassmannian.map g N_univ = N := by
      have h1 := Module.Grassmannian.chartHomEquiv_comp a g (AlgHom.id 𝕜 A)
      rw [AlgHom.comp_id] at h1
      have h2 : (Module.Grassmannian.chartHomEquiv 𝕜 a 𝕜 g).val = N := by simp [g]
      exact h1.symm.trans h2
    have hN_univ_eq : N_univ = ((Module.Grassmannian.chartBaseChangeEquiv 𝕜 A a).symm ψ_sub).val := by
      simp [ψ_sub, N_univ]
    have hN_ker : N.toSubmodule =
        LinearMap.ker ((g.toLinearMap.compLeft (Fin r) ∘ₗ ψ_sub.val).liftBaseChange 𝕜) := by
      rw [← hN_map, hN_univ_eq, Module.Grassmannian.map_chartBaseChangeEquiv_symm,
        Module.Grassmannian.toSubmodule_chartBaseChangeEquiv_symm_apply]
    let φ_base : (𝕜 ⊗[𝕜] V) →ₗ[𝕜] (Fin r → 𝕜) :=
      (g.toLinearMap.compLeft (Fin r) ∘ₗ ψ_sub.val).liftBaseChange 𝕜
    let γ_lin : Q_𝕜 ≃ₗ[𝕜] (Fin r → 𝕜) :=
      (ModuleCat.extendScalarsAlgebraMapIso (R := A) (S := 𝕜) Q_A).toLinearEquiv.trans
        (TensorProduct.piScalarRight A 𝕜 𝕜 (Fin r))
    have hsq : γ_lin.toLinearMap.comp φ_𝕜.hom = φ_base.comp β_lin.toLinearMap := by
      refine LinearMap.ext fun m => ?_
      obtain ⟨z, rfl⟩ := β_lin.symm.surjective m
      induction z using TensorProduct.inductionOn with
      | add z₁ z₂ hz₁ hz₂ =>
        rw [map_add, map_add, map_add, hz₁, hz₂]
      | tmul c v =>
        have hβ_symm : β_lin.symm (c ⊗ₜ[𝕜] v) = c ⊗ₜ[A, gHom.hom] ((1 : A) ⊗ₜ[𝕜] v) := by
          apply β_lin.injective
          rw [LinearEquiv.apply_symm_apply]
          symm
          change TensorProduct.AlgebraTensorModule.cancelBaseChange 𝕜 A 𝕜 𝕜 V
            ((ModuleCat.extendScalarsAlgebraMapIso (R := A) (S := 𝕜) M_A).hom
              (c ⊗ₜ[A, gHom.hom] ((1 : A) ⊗ₜ[𝕜] v))) = c ⊗ₜ[𝕜] v
          erw [ModuleCat.extendScalarsAlgebraMapIso_hom_tmul]
          rw [TensorProduct.AlgebraTensorModule.cancelBaseChange_tmul, one_smul]
        simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply]
        rw [hβ_symm]
        have hφ_𝕜_tmul : φ_𝕜 (c ⊗ₜ[A, gHom.hom] ((1 : A) ⊗ₜ[𝕜] v)) =
            c ⊗ₜ[A, gHom.hom] (φ ((1 : A) ⊗ₜ[𝕜] v)) := rfl
        change γ_lin (φ_𝕜 (c ⊗ₜ[A, gHom.hom] ((1 : A) ⊗ₜ[𝕜] v))) = φ_base (c ⊗ₜ[𝕜] v)
        rw [hφ_𝕜_tmul]
        funext j
        change (TensorProduct.piScalarRight A 𝕜 𝕜 (Fin r)
          ((ModuleCat.extendScalarsAlgebraMapIso (R := A) (S := 𝕜) Q_A).hom
            (c ⊗ₜ[A, gHom.hom] φ ((1 : A) ⊗ₜ[𝕜] v)))) j = (φ_base (c ⊗ₜ[𝕜] v)) j
        erw [ModuleCat.extendScalarsAlgebraMapIso_hom_tmul]
        simp only [TensorProduct.piScalarRight_apply, φ_base, LinearMap.liftBaseChange_tmul,
          LinearMap.comp_apply, ψ_sub,
          Module.Grassmannian.chartBaseChangeEquiv_apply_apply]
        change (φ ((1 : A) ⊗ₜ[𝕜] v) j) • c = c * g (φ ((1 : A) ⊗ₜ[𝕜] v) j)
        rw [Algebra.smul_def, mul_comm]
        rfl
    rw [hN_ker]
    have hker_eq : LinearMap.ker φ_𝕜.hom = Submodule.comap β_lin.toLinearMap (LinearMap.ker φ_base) := by
      rw [← LinearMap.ker_comp, ← hsq, LinearEquiv.ker_comp]
    rw [hker_eq, Submodule.map_comap_eq, LinearEquiv.range, top_inf_eq]

omit [Module.Finite 𝕜 V] in
private theorem chart_trivialization_apply (a : Fin r → V) :
    let A := Module.Grassmannian.ChartAlgebra 𝕜 a
    let ι := Module.Grassmannian.chartι 𝕜 a
    let M_A := ModuleCat.of (CommRingCat.of A) (A ⊗[𝕜] V)
    let algHom : CommRingCat.of 𝕜 ⟶ CommRingCat.of A := CommRingCat.ofHom (algebraMap 𝕜 A)
    let eExt : (ModuleCat.extendScalars algHom.hom).obj V₀ ≅ M_A :=
      ModuleCat.extendScalarsAlgebraMapIso (R := 𝕜) (S := A) V₀
    let eT : (Scheme.Modules.pullback ι).obj T ≅ tilde M_A :=
      (Scheme.Modules.pullbackComp ι p).app (tilde V₀) ≪≫
        (Scheme.Modules.pullbackCongr (Module.Grassmannian.chartι_toSpec a)).app (tilde V₀) ≪≫
        (TauCeti.AlgebraicGeometry.tildeFunctorCompPullbackIso algHom).app V₀ ≪≫
        (tilde.functor (CommRingCat.of A)).mapIso eExt
    ∀ v : V,
      eT.hom.app ⊤ (ι.pullbackSectionsLE T (p ⁻¹ᵁ ⊤) ⊤ le_top
        ((p).pullbackSections (tilde V₀) ⊤ ((tilde.toOpen V₀ ⊤).hom v))) =
      (tilde.toOpen M_A ⊤).hom ((1 : A) ⊗ₜ[𝕜] v) := by
  dsimp only
  intro v
  let A := Module.Grassmannian.ChartAlgebra 𝕜 a
  let ι := Module.Grassmannian.chartι 𝕜 a
  let M_A := ModuleCat.of (CommRingCat.of A) (A ⊗[𝕜] V)
  let algHom : CommRingCat.of 𝕜 ⟶ CommRingCat.of A := CommRingCat.ofHom (algebraMap 𝕜 A)
  let eExt : (ModuleCat.extendScalars algHom.hom).obj V₀ ≅ M_A :=
    ModuleCat.extendScalarsAlgebraMapIso (R := 𝕜) (S := A) V₀
  have hstep1 :
      ((Scheme.Modules.pullbackComp ι p).hom.app (tilde V₀)).app ⊤
        (ι.pullbackSectionsLE T (p ⁻¹ᵁ ⊤) ⊤ le_top
          ((p).pullbackSections (tilde V₀) ⊤ ((tilde.toOpen V₀ ⊤).hom v))) =
      (ι ≫ p).pullbackSectionsLE (tilde V₀) ⊤ ⊤ (by simp) ((tilde.toOpen V₀ ⊤).hom v) := by
    rw [← Scheme.Hom.pullbackSectionsLE_self p (tilde V₀) ⊤ ((tilde.toOpen V₀ ⊤).hom v)]
    exact Scheme.Hom.pullbackSectionsLE_comp_hom p (tilde V₀) ⊤ ι (p ⁻¹ᵁ ⊤) le_rfl le_top _
  have hstep2 :
      ((Scheme.Modules.pullbackCongr (Module.Grassmannian.chartι_toSpec a)).hom.app (tilde V₀)).app ⊤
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

omit [Module.Finite 𝕜 V] in
private theorem fiber_trivialization_comm (a : Fin r → V)
    (g : Module.Grassmannian.ChartAlgebra 𝕜 a →ₐ[𝕜] 𝕜)
    (x : Spec (.of 𝕜) ⟶ Gr) (hx : x ≫ p = 𝟙 (Spec (.of 𝕜)))
    (hx_eq : x = Spec.map (CommRingCat.ofHom (g : Module.Grassmannian.ChartAlgebra 𝕜 a →+* 𝕜)) ≫
      Module.Grassmannian.chartι 𝕜 a)
    (eT : (Scheme.Modules.pullback (Module.Grassmannian.chartι 𝕜 a)).obj T ≅
      tilde (ModuleCat.of (CommRingCat.of (Module.Grassmannian.ChartAlgebra 𝕜 a))
        (Module.Grassmannian.ChartAlgebra 𝕜 a ⊗[𝕜] V)))
    (heT_apply : ∀ v : V,
      eT.hom.app ⊤ ((Module.Grassmannian.chartι 𝕜 a).pullbackSectionsLE T (p ⁻¹ᵁ ⊤) ⊤ le_top
        ((p).pullbackSections (tilde V₀) ⊤ ((tilde.toOpen V₀ ⊤).hom v))) =
      (tilde.toOpen (ModuleCat.of (CommRingCat.of (Module.Grassmannian.ChartAlgebra 𝕜 a))
        (Module.Grassmannian.ChartAlgebra 𝕜 a ⊗[𝕜] V)) ⊤).hom ((1 : Module.Grassmannian.ChartAlgebra 𝕜 a) ⊗ₜ[𝕜] v))
    (α : (ModuleCat.extendScalars (CommRingCat.ofHom (g : Module.Grassmannian.ChartAlgebra 𝕜 a →+* 𝕜)).hom).obj
      (ModuleCat.of (CommRingCat.of (Module.Grassmannian.ChartAlgebra 𝕜 a))
        (Module.Grassmannian.ChartAlgebra 𝕜 a ⊗[𝕜] V)) ≅ V₀)
    (hα_tmul : ∀ v : V, α.hom ((1 : 𝕜) ⊗ₜ[Module.Grassmannian.ChartAlgebra 𝕜 a,
      (CommRingCat.ofHom (g : Module.Grassmannian.ChartAlgebra 𝕜 a →+* 𝕜)).hom]
        ((1 : Module.Grassmannian.ChartAlgebra 𝕜 a) ⊗ₜ[𝕜] v)) = v) :
    let A := Module.Grassmannian.ChartAlgebra 𝕜 a
    let ι := Module.Grassmannian.chartι 𝕜 a
    let gHom : CommRingCat.of A ⟶ CommRingCat.of 𝕜 := CommRingCat.ofHom (g : A →+* 𝕜)
    let xA : Spec (.of 𝕜) ⟶ Spec (.of A) := Spec.map gHom
    let M_A := ModuleCat.of (CommRingCat.of A) (A ⊗[𝕜] V)
    let c : (Scheme.Modules.pullback x).obj T ≅ tilde V₀ :=
      (Scheme.Modules.pullbackComp x p).app (tilde V₀) ≪≫
        (Scheme.Modules.pullbackCongr hx).app (tilde V₀) ≪≫
        (Scheme.Modules.pullbackId (Spec (.of 𝕜))).app (tilde V₀)
    let eT_𝕜 :=
      (Scheme.Modules.pullbackCongr hx_eq).app T ≪≫
        ((Scheme.Modules.pullbackComp xA ι).app T).symm ≪≫
        (Scheme.Modules.pullback xA).mapIso eT ≪≫
        (TauCeti.AlgebraicGeometry.tildeFunctorCompPullbackIso gHom).app M_A
    eT_𝕜.hom ≫ tilde.map α.hom = c.hom := by
  dsimp only
  let A := Module.Grassmannian.ChartAlgebra 𝕜 a
  let ι := Module.Grassmannian.chartι 𝕜 a
  let gHom : CommRingCat.of A ⟶ CommRingCat.of 𝕜 := CommRingCat.ofHom (g : A →+* 𝕜)
  let xA : Spec (.of 𝕜) ⟶ Spec (.of A) := Spec.map gHom
  let M_A := ModuleCat.of (CommRingCat.of A) (A ⊗[𝕜] V)
  let M_𝕜 := (ModuleCat.extendScalars gHom.hom).obj M_A
  let c : (Scheme.Modules.pullback x).obj T ≅ tilde V₀ :=
    (Scheme.Modules.pullbackComp x p).app (tilde V₀) ≪≫
      (Scheme.Modules.pullbackCongr hx).app (tilde V₀) ≪≫
      (Scheme.Modules.pullbackId (Spec (.of 𝕜))).app (tilde V₀)
  let eT_𝕜 : (Scheme.Modules.pullback x).obj T ≅ tilde M_𝕜 :=
    (Scheme.Modules.pullbackCongr hx_eq).app T ≪≫
      ((Scheme.Modules.pullbackComp xA ι).app T).symm ≪≫
      (Scheme.Modules.pullback xA).mapIso eT ≪≫
      (TauCeti.AlgebraicGeometry.tildeFunctorCompPullbackIso gHom).app M_A
  apply (cancel_epi c.inv).mp
  rw [Iso.inv_hom_id]
  refine TauCeti.AlgebraicGeometry.tilde_hom_ext fun v => ?_
  have hpull_c : c.inv.app ⊤ ((tilde.toOpen V₀ ⊤).hom v) =
      x.pullbackSectionsLE T (p ⁻¹ᵁ ⊤) ⊤ le_top
        ((p).pullbackSections (tilde V₀) ⊤ ((tilde.toOpen V₀ ⊤).hom v)) := by
    have h := congrArg (fun f => Scheme.Modules.Hom.app f ⊤ ((tilde.toOpen V₀ ⊤).hom v))
      (Scheme.Modules.unit_comp_pushforwardToPullback_app hx (tilde V₀))
    have hCongr : (Scheme.Modules.pullbackCongr hx.symm).hom =
        (Scheme.Modules.pullbackCongr hx).inv := by
      simp [Scheme.Modules.pullbackCongr]
    rw [hCongr] at h
    simp only [Scheme.Modules.pushforwardToPullback_app, Scheme.Modules.Hom.comp_app,
      Scheme.Modules.pushforward_map_app, Scheme.Modules.pushforwardComp_hom_app_app,
      Scheme.Modules.pushforwardCongr_hom_app_app, Scheme.Modules.pushforwardId_hom_app_app] at h
    let j₀ : (⊤ : (Spec (.of 𝕜)).Opens) ⟶ x ⁻¹ᵁ (p ⁻¹ᵁ ⊤) := eqToHom (by simp)
    have hj₀ : j₀ = homOfLE le_top := Subsingleton.elim _ _
    change (((Scheme.Modules.pullback x).obj T).presheaf.map j₀.op
      (((Scheme.Modules.pullbackPushforwardAdjunction x).unit.app T).app (p ⁻¹ᵁ ⊤)
        (((Scheme.Modules.pullbackPushforwardAdjunction p).unit.app (tilde V₀)).app ⊤
          ((tilde.toOpen V₀ ⊤).hom v)))) = _ at h
    rw [hj₀] at h
    erw [Scheme.Hom.pullbackSectionsLE_apply, Scheme.Hom.pullbackSections_apply,
      Scheme.Hom.pullbackSections_apply]
    simp only [c, Iso.trans_inv, Iso.app_inv, Scheme.Modules.Hom.comp_app]
    exact h.symm
  let s₀ : Γ(T, p ⁻¹ᵁ ⊤) := (p).pullbackSections (tilde V₀) ⊤ ((tilde.toOpen V₀ ⊤).hom v)
  have h1_congr :
      ((Scheme.Modules.pullbackCongr hx_eq).hom.app T).app ⊤
        (x.pullbackSectionsLE T (p ⁻¹ᵁ ⊤) ⊤ le_top s₀) =
      (xA ≫ ι).pullbackSectionsLE T (p ⁻¹ᵁ ⊤) ⊤ (by simp) s₀ :=
    Scheme.Hom.pullbackSectionsLE_congr x T (p ⁻¹ᵁ ⊤) ⊤ le_top hx_eq s₀
  have h2_comp :
      ((Scheme.Modules.pullbackComp xA ι).inv.app T).app ⊤
        ((xA ≫ ι).pullbackSectionsLE T (p ⁻¹ᵁ ⊤) ⊤ (by simp) s₀) =
      xA.pullbackSectionsLE ((Scheme.Modules.pullback ι).obj T) ⊤ ⊤ le_top
        (ι.pullbackSectionsLE T (p ⁻¹ᵁ ⊤) ⊤ le_top s₀) :=
    Scheme.Hom.pullbackSectionsLE_comp ι T (p ⁻¹ᵁ ⊤) xA ⊤ le_top le_top s₀
  have h3_nat :
      ((Scheme.Modules.pullback xA).map eT.hom).app ⊤
        (xA.pullbackSectionsLE ((Scheme.Modules.pullback ι).obj T) ⊤ ⊤ le_top
          (ι.pullbackSectionsLE T (p ⁻¹ᵁ ⊤) ⊤ le_top s₀)) =
      xA.pullbackSections (tilde M_A) ⊤ ((tilde.toOpen M_A ⊤).hom ((1 : A) ⊗ₜ[𝕜] v)) := by
    refine (Scheme.Hom.pullbackSectionsLE_naturality xA ((Scheme.Modules.pullback ι).obj T) ⊤ ⊤
      le_top eT.hom (ι.pullbackSectionsLE T (p ⁻¹ᵁ ⊤) ⊤ le_top s₀)).trans ?_
    rw [heT_apply v]
    exact Scheme.Hom.pullbackSectionsLE_self xA (tilde M_A) ⊤ _
  have h4_tilde :
      ((TauCeti.AlgebraicGeometry.tildeFunctorCompPullbackIso gHom).hom.app M_A).app ⊤
        (xA.pullbackSections (tilde M_A) ⊤ ((tilde.toOpen M_A ⊤).hom ((1 : A) ⊗ₜ[𝕜] v))) =
      (tilde.toOpen M_𝕜 ⊤).hom ((1 : 𝕜) ⊗ₜ[A, gHom.hom] ((1 : A) ⊗ₜ[𝕜] v)) := by
    erw [Scheme.Hom.pullbackSections_apply]
    exact TauCeti.AlgebraicGeometry.tildeFunctorCompPullbackIso_hom_app_unit_toOpen gHom M_A
      ((1 : A) ⊗ₜ[𝕜] v)
  have h5_α :
      (tilde.map α.hom).app ⊤
        ((tilde.toOpen M_𝕜 ⊤).hom ((1 : 𝕜) ⊗ₜ[A, gHom.hom] ((1 : A) ⊗ₜ[𝕜] v))) =
      (tilde.toOpen V₀ ⊤).hom v :=
    (TauCeti.AlgebraicGeometry.tilde_map_val_app_toOpen α.hom ⊤ _).trans
      (congrArg (tilde.toOpen V₀ ⊤).hom (hα_tmul v))
  have hstep_eT :
      eT_𝕜.hom.app ⊤ (x.pullbackSectionsLE T (p ⁻¹ᵁ ⊤) ⊤ le_top s₀) =
      (tilde.toOpen M_𝕜 ⊤).hom ((1 : 𝕜) ⊗ₜ[A, gHom.hom] ((1 : A) ⊗ₜ[𝕜] v)) := by
    have happ : eT_𝕜.hom.app ⊤ =
        ((Scheme.Modules.pullbackCongr hx_eq).hom.app T).app ⊤ ≫
          ((Scheme.Modules.pullbackComp xA ι).inv.app T).app ⊤ ≫
          ((Scheme.Modules.pullback xA).map eT.hom).app ⊤ ≫
          ((TauCeti.AlgebraicGeometry.tildeFunctorCompPullbackIso gHom).hom.app M_A).app ⊤ := rfl
    rw [happ]
    exact (congrArg (((TauCeti.AlgebraicGeometry.tildeFunctorCompPullbackIso gHom).hom.app M_A).app ⊤)
      ((congrArg (((Scheme.Modules.pullback xA).map eT.hom).app ⊤)
        ((congrArg (((Scheme.Modules.pullbackComp xA ι).inv.app T).app ⊤) h1_congr).trans
          h2_comp)).trans h3_nat)).trans h4_tilde
  have hlhs : ((c.inv ≫ eT_𝕜.hom ≫ tilde.map α.hom).val.app (.op ⊤))
      ((tilde.toOpen V₀ ⊤).hom v) =
      (tilde.map α.hom).app ⊤ (eT_𝕜.hom.app ⊤ (c.inv.app ⊤ ((tilde.toOpen V₀ ⊤).hom v))) := rfl
  have hrhs : ((SheafOfModules.Hom.val (𝟙 (tilde V₀))).app (.op ⊤))
      ((tilde.toOpen V₀ ⊤).hom v) = (tilde.toOpen V₀ ⊤).hom v := rfl
  exact hlhs.trans ((congrArg (fun t => (tilde.map α.hom).app ⊤ (eT_𝕜.hom.app ⊤ t)) hpull_c).trans
    ((congrArg ((tilde.map α.hom).app ⊤) hstep_eT).trans (h5_α.trans hrhs.symm)))

/-- The pulled-back tautological inclusion at a rational point is injective and has image the
subspace corresponding to the point. -/
@[blueprint "grassmannian_rational_fiber_image"]
theorem tautologicalGrassmannian_rational_fiber_image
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
    (N : Module.Grassmannian 𝕜 (𝕜 ⊗[𝕜] V) r) :
    let x := (Module.Grassmannian.schemeHomEquiv 𝕜 V r 𝕜 N).1
    let hx : x ≫ p = 𝟙 (Spec (.of 𝕜)) :=
      ((Module.Grassmannian.schemeHomEquiv 𝕜 V r 𝕜 N).2).trans (Spec.map_id (CommRingCat.of 𝕜))
    let F := (Scheme.Modules.pullback x).obj sub.toSheafOfModules
    letI : Module 𝕜 Γ(F, ⊤) := (moduleSpecΓFunctor.obj F).isModule
    let i : F ⟶ tilde V₀ :=
      (Scheme.Modules.pullback x).map sub.ι ≫
        (Scheme.Modules.pullbackComp x p).hom.app (tilde V₀) ≫
        (Scheme.Modules.pullbackCongr hx).hom.app (tilde V₀) ≫
        (Scheme.Modules.pullbackId (Spec (.of 𝕜))).hom.app (tilde V₀)
    let i₀ : Γ(F, ⊤) →ₗ[𝕜] V := (moduleSpecΓFunctor.map i ≫ (tilde.isoTop V₀).inv).hom
    Function.Injective i₀ ∧
      LinearMap.range i₀ = Submodule.map (TensorProduct.lid 𝕜 V).toLinearMap N.toSubmodule := by
  have _ := ‹Module.Finite 𝕜 V›
  let : (Gr).Over (Spec (.of 𝕜)) := ⟨p⟩
  dsimp only
  set x : Spec (.of 𝕜) ⟶ Gr := (Module.Grassmannian.schemeHomEquiv 𝕜 V r 𝕜 N).1
  have hx : x ≫ p = 𝟙 (Spec (.of 𝕜)) :=
    ((Module.Grassmannian.schemeHomEquiv 𝕜 V r 𝕜 N).2).trans (Spec.map_id (CommRingCat.of 𝕜))
  set F : (Spec (.of 𝕜)).Modules := (Scheme.Modules.pullback x).obj sub.toSheafOfModules
  let : Module 𝕜 Γ(F, ⊤) := (moduleSpecΓFunctor.obj F).isModule
  set c : (Scheme.Modules.pullback x).obj T ≅ tilde V₀ :=
    (Scheme.Modules.pullbackComp x p).app (tilde V₀) ≪≫
      (Scheme.Modules.pullbackCongr hx).app (tilde V₀) ≪≫
      (Scheme.Modules.pullbackId (Spec (.of 𝕜))).app (tilde V₀)
  set i : F ⟶ tilde V₀ := (Scheme.Modules.pullback x).map sub.ι ≫ c.hom
  set i₀ : Γ(F, ⊤) →ₗ[𝕜] V := (moduleSpecΓFunctor.map i ≫ (tilde.isoTop V₀).inv).hom
  -- Step 1: Choose a standard chart containing `N`.
  have hchart : ∃ a : Fin r → V, N ∈ Module.Grassmannian.chart 𝕜 (fun j => (1 : 𝕜) ⊗ₜ[𝕜] a j) := by
    let bQ := Module.finBasisOfFinrankEq 𝕜 ((𝕜 ⊗[𝕜] V) ⧸ N.toSubmodule) N.finrank_quotient
    have hsurj : Function.Surjective (N.toSubmodule.mkQ ∘ₗ (TensorProduct.lid 𝕜 V).symm.toLinearMap) :=
      N.toSubmodule.mkQ_surjective.comp (TensorProduct.lid 𝕜 V).symm.surjective
    choose a ha using fun j : Fin r => hsurj (bQ j)
    refine ⟨a, ?_⟩
    rw [Module.Grassmannian.mem_chart_iff_sup_eq_top, eq_top_iff]
    intro z _
    have hq : N.toSubmodule.mkQ z ∈ Submodule.map N.toSubmodule.mkQ
        (Submodule.span 𝕜 (Set.range (fun j : Fin r => (1 : 𝕜) ⊗ₜ[𝕜] a j))) := by
      rw [Submodule.map_span, ← Set.range_comp]
      have hrange : (⇑N.toSubmodule.mkQ ∘ fun j : Fin r => (1 : 𝕜) ⊗ₜ[𝕜] a j) = bQ :=
        funext ha
      rw [hrange, bQ.span_eq]
      trivial
    obtain ⟨w, hw, hzw⟩ := hq
    have hsub_mem : z - w ∈ N.toSubmodule := (Submodule.Quotient.eq _).mp hzw.symm
    have : z = (z - w) + w := by abel
    rw [this]
    exact Submodule.add_mem_sup hsub_mem hw
  obtain ⟨a, hN⟩ := hchart
  let A := Module.Grassmannian.ChartAlgebra 𝕜 a
  let ι : Spec (.of A) ⟶ Gr := Module.Grassmannian.chartι 𝕜 a
  let g : A →ₐ[𝕜] 𝕜 := (Module.Grassmannian.chartHomEquiv 𝕜 a 𝕜).symm ⟨N, hN⟩
  let gHom : CommRingCat.of A ⟶ CommRingCat.of 𝕜 := CommRingCat.ofHom (g : A →+* 𝕜)
  let xA : Spec (.of 𝕜) ⟶ Spec (.of A) := Spec.map gHom
  have hx_eq : x = xA ≫ ι := by
    have h1 : (Module.Grassmannian.chartHomEquiv 𝕜 a 𝕜 g).val = N := by
      simp [g]
    have h2 : x = Module.Grassmannian.toSchemeHom N :=
      Module.Grassmannian.coe_schemeHomEquiv_apply N
    rw [h2, ← h1, Module.Grassmannian.toSchemeHom_chartHomEquiv]
  -- Step 2: Set up the universal submodule `N_univ` on `Spec A`.
  let N_univ_sub : Module.Grassmannian.chart A (fun j => (1 : A) ⊗ₜ[𝕜] a j) :=
    Module.Grassmannian.chartHomEquiv 𝕜 a A (AlgHom.id 𝕜 A)
  let N_univ := N_univ_sub.val
  let M_A : ModuleCat.{u} (CommRingCat.of A) := ModuleCat.of (CommRingCat.of A) (A ⊗[𝕜] V)
  let K_A : ModuleCat.{u} (CommRingCat.of A) := ModuleCat.of (CommRingCat.of A) N_univ.toSubmodule
  let κ : K_A ⟶ M_A := ModuleCat.ofHom N_univ.toSubmodule.subtype
  -- Step 3: Identify `ι^* T ≅ tilde M_A`.
  let algHom : CommRingCat.of 𝕜 ⟶ CommRingCat.of A := CommRingCat.ofHom (algebraMap 𝕜 A)
  let eExt : (ModuleCat.extendScalars algHom.hom).obj V₀ ≅ M_A :=
    ModuleCat.extendScalarsAlgebraMapIso (R := 𝕜) (S := A) V₀
  let eT : (Scheme.Modules.pullback ι).obj T ≅ tilde M_A :=
    (Scheme.Modules.pullbackComp ι p).app (tilde V₀) ≪≫
      (Scheme.Modules.pullbackCongr (Module.Grassmannian.chartι_toSpec a)).app (tilde V₀) ≪≫
      (TauCeti.AlgebraicGeometry.tildeFunctorCompPullbackIso algHom).app V₀ ≪≫
      (tilde.functor (CommRingCat.of A)).mapIso eExt
  have heT_apply : ∀ v : V,
      eT.hom.app ⊤ (ι.pullbackSectionsLE T (p ⁻¹ᵁ ⊤) ⊤ le_top
        ((p).pullbackSections (tilde V₀) ⊤ ((tilde.toOpen V₀ ⊤).hom v))) =
      (tilde.toOpen M_A ⊤).hom ((1 : A) ⊗ₜ[𝕜] v) :=
    chart_trivialization_apply 𝕜 V r a
  -- Step 4 & 5: Identify `ι^* sub ≅ tilde K_A` on the chart `Spec A`.
  obtain ⟨eSub_raw, heSub_comp_raw⟩ :=
    tautologicalGrassmannian_chart_pullback 𝕜 V r sub stalkMap hStalkMap hsub a eT heT_apply
  let eSub : (Scheme.Modules.pullback ι).obj sub.toSheafOfModules ≅ tilde K_A := eSub_raw
  have heSub_comp : eSub.hom ≫ tilde.map κ = (Scheme.Modules.pullback ι).map sub.ι ≫ eT.hom :=
    heSub_comp_raw
  -- Step 6: Pull back along `xA` to `Spec 𝕜` and read off injectivity and range.
  let K_𝕜 := (ModuleCat.extendScalars gHom.hom).obj K_A
  let M_𝕜 := (ModuleCat.extendScalars gHom.hom).obj M_A
  let eF : F ≅ tilde K_𝕜 :=
    (Scheme.Modules.pullbackCongr hx_eq).app sub.toSheafOfModules ≪≫
      ((Scheme.Modules.pullbackComp xA ι).app sub.toSheafOfModules).symm ≪≫
      (Scheme.Modules.pullback xA).mapIso eSub ≪≫
      (TauCeti.AlgebraicGeometry.tildeFunctorCompPullbackIso gHom).app K_A
  let : Algebra A 𝕜 := g.toRingHom.toAlgebra
  have : IsScalarTower 𝕜 A 𝕜 := ⟨fun c x y => by
    change g (c • x) * y = c * (g x * y)
    rw [map_smul, smul_eq_mul, mul_assoc]⟩
  let β_lin : M_𝕜 ≃ₗ[𝕜] (𝕜 ⊗[𝕜] V) :=
    (ModuleCat.extendScalarsAlgebraMapIso (R := A) (S := 𝕜) M_A).toLinearEquiv.trans
      (TensorProduct.AlgebraTensorModule.cancelBaseChange 𝕜 A 𝕜 𝕜 V)
  let α_lin : M_𝕜 ≃ₗ[𝕜] V := β_lin.trans (TensorProduct.lid 𝕜 V)
  let α : M_𝕜 ≅ V₀ := α_lin.toModuleIso
  have hα_tmul : ∀ v : V, α.hom ((1 : 𝕜) ⊗ₜ[A, gHom.hom] ((1 : A) ⊗ₜ[𝕜] v)) = v := by
    intro v
    change TensorProduct.lid 𝕜 V (TensorProduct.AlgebraTensorModule.cancelBaseChange 𝕜 A 𝕜 𝕜 V
      ((ModuleCat.extendScalarsAlgebraMapIso (R := A) (S := 𝕜) M_A).hom
        ((1 : 𝕜) ⊗ₜ[A, gHom.hom] ((1 : A) ⊗ₜ[𝕜] v)))) = v
    erw [ModuleCat.extendScalarsAlgebraMapIso_hom_tmul]
    rw [TensorProduct.AlgebraTensorModule.cancelBaseChange_tmul, one_smul,
      TensorProduct.lid_tmul, one_smul]
  have heT_𝕜_comm :=
    fiber_trivialization_comm 𝕜 V r a g x hx hx_eq eT heT_apply α hα_tmul
  let κ_𝕜 : K_𝕜 ⟶ M_𝕜 := (ModuleCat.extendScalars gHom.hom).map κ
  have hcat :=
    fiber_incl_eq gHom ι x hx_eq sub.ι κ eT eSub heSub_comp c α heT_𝕜_comm
  let eΓF : Γ(F, ⊤) ≃ₗ[𝕜] K_𝕜 :=
    ((moduleSpecΓFunctor (R := CommRingCat.of 𝕜)).mapIso eF ≪≫
      (tilde.isoTop K_𝕜).symm).toLinearEquiv
  have hi₀_eq : i₀ = (κ_𝕜 ≫ α.hom).hom.comp eΓF.toLinearMap :=
    congrArg ModuleCat.Hom.hom hcat
  obtain ⟨hinj, hrange⟩ := fiber_range_eq 𝕜 V r a N hN
  have hres : Function.Injective i₀ ∧
      LinearMap.range i₀ = Submodule.map (TensorProduct.lid 𝕜 V).toLinearMap N.toSubmodule := by
    refine ⟨?_, ?_⟩
    · rw [hi₀_eq]
      exact hinj.comp eΓF.injective
    · rw [hi₀_eq, LinearMap.range_comp, LinearEquiv.range, Submodule.map_top]
      exact hrange
  exact hres

end HodgeAtoms.Nodes.Concepts.TautologicalRankTwoBundle
