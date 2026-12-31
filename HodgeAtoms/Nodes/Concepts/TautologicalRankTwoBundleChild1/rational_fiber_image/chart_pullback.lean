module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Submodule
public import Mathlib.AlgebraicGeometry.Modules.Tilde
public import TauCeti.AlgebraicGeometry.Grassmannian.Points
public import TauCeti.AlgebraicGeometry.Modules.Pullback.Sections
public import TauCeti.AlgebraicGeometry.Modules.Stalk
public import TauCeti.AlgebraicGeometry.Scheme.BaseAlgebra
import TauCeti.AlgebraicGeometry.Modules.Tilde.Basic
import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.Stalk
import TauCeti.AlgebraicGeometry.Modules.Restriction.Basic
import TauCeti.Algebra.Category.ModuleCat.Presheaf.Stalk
import Mathlib.Topology.Sheaves.Stalks

public section

universe u

open CategoryTheory AlgebraicGeometry Opposite
open scoped TensorProduct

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

private theorem tilde_map_split_iso {R : CommRingCat.{u}}
    {K M Q : ModuleCat.{u} R} (κ : K ⟶ M) (ρ : M ⟶ K) (φ : M ⟶ Q) (σ : Q ⟶ M)
    (hκρ : κ ≫ ρ = 𝟙 K) (hκφ : κ ≫ φ = 0)
    (hsplit : ∀ m : M, κ (ρ m) + σ (φ m) = m)
    {F : (Spec R).Modules} (j : F ⟶ tilde M)
    (hj_char : ∀ W : (Spec R).Opens,
      Function.Injective (j.app W) ∧
      ∀ s : Γ(tilde M, W), s ∈ Set.range (j.app W) ↔ (tilde.map φ).app W s = 0) :
    ∃ e : F ≅ tilde K, e.hom ≫ tilde.map κ = j := by
  have hsum : tilde.map ρ ≫ tilde.map κ + tilde.map φ ≫ tilde.map σ = 𝟙 (tilde M) := by
    refine TauCeti.AlgebraicGeometry.tilde_hom_ext fun m => ?_
    have h1 : ((tilde.map ρ ≫ tilde.map κ).val.app (.op ⊤)) (tilde.toOpen M ⊤ m) =
        tilde.toOpen M ⊤ (κ (ρ m)) := by
      rw [← tilde.map_comp]
      exact TauCeti.AlgebraicGeometry.tilde_map_val_app_toOpen (ρ ≫ κ) ⊤ m
    have h2 : ((tilde.map φ ≫ tilde.map σ).val.app (.op ⊤)) (tilde.toOpen M ⊤ m) =
        tilde.toOpen M ⊤ (σ (φ m)) := by
      rw [← tilde.map_comp]
      exact TauCeti.AlgebraicGeometry.tilde_map_val_app_toOpen (φ ≫ σ) ⊤ m
    have hsum_m : ((tilde.map ρ ≫ tilde.map κ + tilde.map φ ≫ tilde.map σ).val.app (.op ⊤))
        (tilde.toOpen M ⊤ m) =
        tilde.toOpen M ⊤ (κ (ρ m)) + tilde.toOpen M ⊤ (σ (φ m)) :=
      congrArg₂ (· + ·) h1 h2
    have hma : (tilde.toOpen M ⊤).hom (κ (ρ m) + σ (φ m)) =
        (tilde.toOpen M ⊤).hom (κ (ρ m)) + (tilde.toOpen M ⊤).hom (σ (φ m)) :=
      (tilde.toOpen M ⊤).hom.map_add (κ (ρ m)) (σ (φ m))
    have hid : ((SheafOfModules.Hom.val (𝟙 (tilde M))).app (.op ⊤)) (tilde.toOpen M ⊤ m) =
        (tilde.toOpen M ⊤).hom m := rfl
    exact hsum_m.trans (hma.symm.trans ((congrArg (tilde.toOpen M ⊤).hom (hsplit m)).trans hid.symm))
  have hκφ_tilde : tilde.map κ ≫ tilde.map φ = 0 := by
    rw [← tilde.map_comp, hκφ]
    refine TauCeti.AlgebraicGeometry.tilde_hom_ext fun m => ?_
    have h1 := TauCeti.AlgebraicGeometry.tilde_map_val_app_toOpen (0 : K ⟶ Q) ⊤ m
    have h2 : (0 : K ⟶ Q) m = 0 := rfl
    have h3 : (tilde.toOpen Q ⊤).hom 0 = 0 := map_zero (tilde.toOpen Q ⊤).hom
    have h4 : ((0 : tilde K ⟶ tilde Q).val.app (.op ⊤)) (tilde.toOpen K ⊤ m) = 0 := rfl
    exact h1.trans ((congrArg (tilde.toOpen Q ⊤).hom h2).trans (h3.trans h4.symm))
  have hκρ_tilde : tilde.map κ ≫ tilde.map ρ = 𝟙 (tilde K) := by
    rw [← tilde.map_comp, hκρ, tilde.map_id]
  let eSub_hom : F ⟶ tilde K := j ≫ tilde.map ρ
  have hjφ : j ≫ tilde.map φ = 0 := by
    refine Scheme.Modules.hom_ext _ _ fun W => ?_
    refine AddCommGrpCat.hom_ext <| AddMonoidHom.ext fun t => ?_
    exact ((hj_char W).2 (j.app W t)).mp ⟨t, rfl⟩
  have heSub_comp : eSub_hom ≫ tilde.map κ = j := by
    calc eSub_hom ≫ tilde.map κ
        = j ≫ (tilde.map ρ ≫ tilde.map κ) := Category.assoc _ _ _
      _ = j ≫ (tilde.map ρ ≫ tilde.map κ + tilde.map φ ≫ tilde.map σ) := by
          rw [Preadditive.comp_add, ← Category.assoc j (tilde.map φ), hjφ,
            Limits.zero_comp, add_zero]
      _ = j ≫ 𝟙 (tilde M) := by rw [hsum]
      _ = j := Category.comp_id j
  have heSub_iso : IsIso eSub_hom := by
    have hval_app (W : (Spec R).Opensᵒᵖ) : IsIso (eSub_hom.val.app W) := by
      rw [ConcreteCategory.isIso_iff_bijective]
      refine ⟨fun t₁ t₂ ht => (hj_char W.unop).1 ?_, fun u => ?_⟩
      · have h1 := ConcreteCategory.congr_hom
          (congrArg (fun f : F ⟶ tilde M => f.app W.unop) heSub_comp) t₁
        have h2 := ConcreteCategory.congr_hom
          (congrArg (fun f : F ⟶ tilde M => f.app W.unop) heSub_comp) t₂
        simp only [Scheme.Modules.Hom.comp_app] at h1 h2
        exact h1.symm.trans ((congrArg ((tilde.map κ).app W.unop) ht).trans h2)
      · have hzero : (tilde.map φ).app W.unop ((tilde.map κ).app W.unop u) = 0 := by
          have h := ConcreteCategory.congr_hom
            (congrArg (fun f : tilde K ⟶ tilde Q => f.app W.unop) hκφ_tilde) u
          rw [Scheme.Modules.Hom.comp_app, Scheme.Modules.Hom.zero_app] at h
          exact h
        obtain ⟨t, ht⟩ := ((hj_char W.unop).2 ((tilde.map κ).app W.unop u)).mpr hzero
        refine ⟨t, ?_⟩
        have hu := ConcreteCategory.congr_hom
          (congrArg (fun f : tilde K ⟶ tilde K => f.app W.unop) hκρ_tilde) u
        rw [Scheme.Modules.Hom.comp_app, Scheme.Modules.Hom.id_app] at hu
        have heq : eSub_hom.val.app W t = (tilde.map ρ).app W.unop (j.app W.unop t) := rfl
        rw [heq, ht]
        exact hu
    let eVal : F.val ≅ (tilde K).val :=
      PresheafOfModules.isoMk (fun W => asIso (eSub_hom.val.app W))
        fun _ _ f => eSub_hom.val.naturality f
    exact
      ({ hom := eSub_hom
         inv := ⟨eVal.inv⟩
         hom_inv_id := SheafOfModules.hom_ext eVal.hom_inv_id
         inv_hom_id := SheafOfModules.hom_ext eVal.inv_hom_id } : F ≅ tilde K).isIso_hom
  exact ⟨asIso eSub_hom, heSub_comp⟩

private theorem chart_stalk_iff
    (stalkMap :
      letI : (Gr).Over (Spec (.of 𝕜)) := ⟨p⟩
      ∀ x : Gr, ((Gr).presheaf.stalk x ⊗[𝕜] V) →ₗ[(Gr).presheaf.stalk x] (T).presheaf.stalk x)
    (hStalkMap :
      letI : (Gr).Over (Spec (.of 𝕜)) := ⟨p⟩
      ∀ (x : Gr) (v : V), stalkMap x (1 ⊗ₜ[𝕜] v) =
        (T).presheaf.germ (p ⁻¹ᵁ ⊤) x trivial
          ((p).pullbackSections (tilde V₀) ⊤ ((tilde.toOpen V₀ ⊤).hom v)))
    (a : Fin r → V)
    (eT :
      let A := Module.Grassmannian.ChartAlgebra 𝕜 a
      (Scheme.Modules.pullback (Module.Grassmannian.chartι 𝕜 a)).obj T ≅
        tilde (ModuleCat.of (CommRingCat.of A) (A ⊗[𝕜] V)))
    (heT_apply :
      let A := Module.Grassmannian.ChartAlgebra 𝕜 a
      let ι := Module.Grassmannian.chartι 𝕜 a
      let M_A := ModuleCat.of (CommRingCat.of A) (A ⊗[𝕜] V)
      ∀ v : V,
        eT.hom.app ⊤ (ι.pullbackSectionsLE T (p ⁻¹ᵁ ⊤) ⊤ le_top
          ((p).pullbackSections (tilde V₀) ⊤ ((tilde.toOpen V₀ ⊤).hom v))) =
        (tilde.toOpen M_A ⊤).hom ((1 : A) ⊗ₜ[𝕜] v)) :
    letI : (Gr).Over (Spec (.of 𝕜)) := ⟨p⟩
    let A := Module.Grassmannian.ChartAlgebra 𝕜 a
    let ι : Spec (CommRingCat.of A) ⟶ Gr := Module.Grassmannian.chartι 𝕜 a
    let T₀ : (Gr).Modules := T
    let N_univ_sub : Module.Grassmannian.chart A (fun j => (1 : A) ⊗ₜ[𝕜] a j) :=
      Module.Grassmannian.chartHomEquiv 𝕜 a A (AlgHom.id 𝕜 A)
    let φ : A ⊗[𝕜] V →ₗ[A] (Fin r → A) :=
      (Module.Grassmannian.chartEquiv A (fun j => (1 : A) ⊗ₜ[𝕜] a j) N_univ_sub).val
    let M_A : ModuleCat.{u} (CommRingCat.of A) := ModuleCat.of (CommRingCat.of A) (A ⊗[𝕜] V)
    let Q_A : ModuleCat.{u} (CommRingCat.of A) := ModuleCat.of (CommRingCat.of A) (Fin r → A)
    let φ_cat : M_A ⟶ Q_A := ModuleCat.ofHom φ
    let eT_res : T₀.restrict ι ≅ tilde M_A :=
      (Scheme.Modules.restrictFunctorIsoPullback ι).app T₀ ≪≫ eT
    ∀ (W : (Spec (CommRingCat.of A)).Opens) (y : W) (s : Γ(tilde M_A, W)),
      T₀.germₗ ⟨ι y.1, Set.mem_image_of_mem ι.base y.2⟩
        ((T₀.restrictAppIso ι W).hom (eT_res.inv.app W s)) ∈
        Submodule.map (stalkMap (ι y.1))
          ((Module.Grassmannian.schemeHomEquiv 𝕜 V r ((Gr).presheaf.stalk (ι y.1))).symm
            ⟨(Gr).fromSpecStalk (ι y.1), (Gr).fromSpecStalk_comp_over (k := 𝕜) (ι y.1)⟩).toSubmodule ↔
      (tilde Q_A).presheaf.germ W y.1 y.2 ((tilde.map φ_cat).app W s) = 0 := by
  let : (Gr).Over (Spec (.of 𝕜)) := ⟨p⟩
  dsimp only
  let A := Module.Grassmannian.ChartAlgebra 𝕜 a
  let ι : Spec (CommRingCat.of A) ⟶ Gr := Module.Grassmannian.chartι 𝕜 a
  let T₀ : (Gr).Modules := T
  let N_univ_sub : Module.Grassmannian.chart A (fun j => (1 : A) ⊗ₜ[𝕜] a j) :=
    Module.Grassmannian.chartHomEquiv 𝕜 a A (AlgHom.id 𝕜 A)
  let N_univ := N_univ_sub.val
  let φ : A ⊗[𝕜] V →ₗ[A] (Fin r → A) :=
    (Module.Grassmannian.chartEquiv A (fun j => (1 : A) ⊗ₜ[𝕜] a j) N_univ_sub).val
  let M_A : ModuleCat.{u} (CommRingCat.of A) := ModuleCat.of (CommRingCat.of A) (A ⊗[𝕜] V)
  let Q_A : ModuleCat.{u} (CommRingCat.of A) := ModuleCat.of (CommRingCat.of A) (Fin r → A)
  let φ_cat : M_A ⟶ Q_A := ModuleCat.ofHom φ
  let eT_res : T₀.restrict ι ≅ tilde M_A :=
    (Scheme.Modules.restrictFunctorIsoPullback ι).app T₀ ≪≫ eT
  let eT_W (W : (Spec (CommRingCat.of A)).Opens) : Γ(T₀, ι ''ᵁ W) ≅ Γ(tilde M_A, W) :=
    (T₀.restrictAppIso ι W).symm ≪≫
      { hom := eT_res.hom.app W
        inv := eT_res.inv.app W
        hom_inv_id := by
          rw [← Scheme.Modules.Hom.comp_app, eT_res.hom_inv_id, Scheme.Modules.Hom.id_app]
        inv_hom_id := by
          rw [← Scheme.Modules.Hom.comp_app, eT_res.inv_hom_id, Scheme.Modules.Hom.id_app] }
  have heT_W_nat {W₁ W₂ : (Spec (CommRingCat.of A)).Opens} (hW : W₁ ⟶ W₂)
      (t : Γ(T₀, ι ''ᵁ W₂)) :
      (tilde M_A).presheaf.map hW.op ((eT_W W₂).hom t) =
        (eT_W W₁).hom (T₀.presheaf.map (ι.opensFunctor.map hW).op t) := by
    have h1 : (tilde M_A).presheaf.map hW.op (eT_res.hom.app W₂ ((T₀.restrictAppIso ι W₂).inv t)) =
        eT_res.hom.app W₁ ((T₀.restrict ι).presheaf.map hW.op ((T₀.restrictAppIso ι W₂).inv t)) :=
      (PresheafOfModules.naturality_apply eT_res.hom.val hW.op _).symm
    have h2 : (T₀.restrict ι).presheaf.map hW.op ((T₀.restrictAppIso ι W₂).inv t) =
        (T₀.restrictAppIso ι W₁).inv (T₀.presheaf.map (ι.opensFunctor.map hW).op t) := by
      apply (ConcreteCategory.bijective_of_isIso (T₀.restrictAppIso ι W₁).hom).1
      have hr : (T₀.restrictAppIso ι W₁).hom
          ((T₀.restrictAppIso ι W₁).inv (T₀.presheaf.map (ι.opensFunctor.map hW).op t)) =
          T₀.presheaf.map (ι.opensFunctor.map hW).op t := by
        rw [← ConcreteCategory.comp_apply, Iso.inv_hom_id, ConcreteCategory.id_apply]
      rw [hr]
      rfl
    exact h1.trans (congrArg (eT_res.hom.app W₁) h2)
  have heT_W_pullback (W : (Spec (CommRingCat.of A)).Opens) (t : Γ(T₀, ι ''ᵁ W)) :
      (eT_W W).hom t =
        eT.hom.app W (ι.pullbackSectionsLE T₀ (ι ''ᵁ W) W (Set.subset_preimage_image ι.base W) t) := by
    have hle : W ≤ ι ⁻¹ᵁ (ι ''ᵁ W) := Set.subset_preimage_image ι.base W
    have hu : (Scheme.Modules.restrictAdjunction ι).unit.app T₀ ≫
        (Scheme.Modules.pushforward ι).map ((Scheme.Modules.restrictFunctorIsoPullback ι).hom.app T₀) =
        (Scheme.Modules.pullbackPushforwardAdjunction ι).unit.app T₀ :=
      Adjunction.unit_leftAdjointUniq_hom_app (Scheme.Modules.restrictAdjunction ι)
        (Scheme.Modules.pullbackPushforwardAdjunction ι) T₀
    have he := congrArg (fun a => a.app (ι ''ᵁ W) t) hu
    simp only [Scheme.Modules.Hom.comp_app, Scheme.Modules.pushforward_map_app,
      Scheme.Modules.restrictAdjunction_unit_app_app] at he
    have hn := PresheafOfModules.naturality_apply
      ((Scheme.Modules.restrictFunctorIsoPullback ι).hom.app T₀).val
      (homOfLE hle).op
      (((Scheme.Modules.restrictAdjunction ι).unit.app T₀).app (ι ''ᵁ W) t)
    have hs : (T₀.restrictAppIso ι W).inv t =
        (T₀.restrict ι).presheaf.map (homOfLE hle).op
          (((Scheme.Modules.restrictAdjunction ι).unit.app T₀).app (ι ''ᵁ W) t) := by
      apply (ConcreteCategory.bijective_of_isIso (T₀.restrictAppIso ι W).hom).1
      rw [← ConcreteCategory.comp_apply, Iso.inv_hom_id, ConcreteCategory.id_apply]
      change t = T₀.presheaf.map (ι.opensFunctor.map (homOfLE hle)).op
        (T₀.presheaf.map (homOfLE (ι.image_preimage_le (ι ''ᵁ W))).op t)
      rw [← T₀.presheaf.map_comp_apply, ← op_comp]
      have hid : ι.opensFunctor.map (homOfLE hle) ≫
          homOfLE (ι.image_preimage_le (ι ''ᵁ W)) = 𝟙 (ι ''ᵁ W) := Subsingleton.elim _ _
      rw [hid, op_id, T₀.presheaf.map_id, ConcreteCategory.id_apply]
    change eT.hom.app W (((Scheme.Modules.restrictFunctorIsoPullback ι).hom.app T₀).app W
      ((T₀.restrictAppIso ι W).inv t)) = _
    rw [hs]
    refine congrArg (eT.hom.app W) (hn.trans ?_)
    erw [Scheme.Hom.pullbackSectionsLE_apply, Scheme.Hom.pullbackSections_apply]
    exact congrArg (((Scheme.Modules.pullback ι).obj T₀).presheaf.map (homOfLE hle).op) he
  -- Stalkwise comparison at every point `y : Spec A`.
  intro W y s
  change T₀.germₗ ⟨ι y.1, Set.mem_image_of_mem ι.base y.2⟩ ((eT_W W).inv s) ∈ _ ↔ _
  let R_y := (Gr).presheaf.stalk (ι y.1)
  let A_y := (Spec (CommRingCat.of A)).presheaf.stalk y.1
  let : Module R_y ((tilde M_A).presheaf.stalk y.1) :=
    Module.compHom _ (ι.stalkMap y.1).hom
  let : Module R_y ((tilde Q_A).presheaf.stalk y.1) :=
    Module.compHom _ (ι.stalkMap y.1).hom
  -- Build the stalk comparison `θ : T_{ι y} →ₗ[R_y] (tilde M_A)_y`.
  let θ_sec (U : (Gr).Opens) (hyU : ι y.1 ∈ U) : Γ(T₀, U) →+ (tilde M_A).presheaf.stalk y.1 :=
    ((tilde M_A).presheaf.germ (ι ⁻¹ᵁ U) y.1 (show y.1 ∈ ι ⁻¹ᵁ U from hyU)).hom.comp
      ((eT.hom.app (ι ⁻¹ᵁ U)).hom.comp (ι.pullbackSections T₀ U).toAddMonoidHom)
  have hθ_res {U₁ U₂ : (Gr).Opens} (hU : U₁ ⟶ U₂) (hyU : ι y.1 ∈ U₁) (m : Γ(T₀, U₂)) :
      θ_sec U₁ hyU (T₀.presheaf.map hU.op m) = θ_sec U₂ (hU.le hyU) m := by
    dsimp only [θ_sec, AddMonoidHom.comp_apply, LinearMap.toAddMonoidHom_coe]
    rw [← Scheme.Hom.pullbackSections_restrict ι T₀ U₂ hU m]
    have hn := PresheafOfModules.naturality_apply eT.hom.val
      ((TopologicalSpace.Opens.map ι.base).map hU).op (ι.pullbackSections T₀ U₂ m)
    have h1 : (tilde M_A).presheaf.germ (ι ⁻¹ᵁ U₁) y.1 (show y.1 ∈ ι ⁻¹ᵁ U₁ from hyU)
        (eT.hom.app (ι ⁻¹ᵁ U₁) (((Scheme.Modules.pullback ι).obj T₀).presheaf.map
          ((TopologicalSpace.Opens.map ι.base).map hU).op (ι.pullbackSections T₀ U₂ m))) =
        (tilde M_A).presheaf.germ (ι ⁻¹ᵁ U₁) y.1 (show y.1 ∈ ι ⁻¹ᵁ U₁ from hyU)
          ((tilde M_A).presheaf.map ((TopologicalSpace.Opens.map ι.base).map hU).op
            (eT.hom.app (ι ⁻¹ᵁ U₂) (ι.pullbackSections T₀ U₂ m))) :=
      congrArg ((tilde M_A).presheaf.germ (ι ⁻¹ᵁ U₁) y.1 (show y.1 ∈ ι ⁻¹ᵁ U₁ from hyU)) hn
    exact h1.trans ((tilde M_A).presheaf.germ_res_apply
      ((TopologicalSpace.Opens.map ι.base).map hU) y.1 (show y.1 ∈ ι ⁻¹ᵁ U₁ from hyU) _)
  have hθ_smul (U : (Gr).Opens) (hyU : ι y.1 ∈ U) (c : Γ(Gr, U)) (m : Γ(T₀, U)) :
      θ_sec U hyU (c • m) = (Gr).presheaf.germ U (ι y.1) hyU c • θ_sec U hyU m := by
    dsimp only [θ_sec, AddMonoidHom.comp_apply, LinearMap.toAddMonoidHom_coe]
    rw [map_smulₛₗ]
    have hm := (eT.hom.val.app (op (ι ⁻¹ᵁ U))).hom.map_smul (ι.app U c)
      (ι.pullbackSections T₀ U m)
    have h1 : eT.hom.app (ι ⁻¹ᵁ U) (ι.app U c • ι.pullbackSections T₀ U m) =
        ι.app U c • eT.hom.app (ι ⁻¹ᵁ U) (ι.pullbackSections T₀ U m) := hm
    have h2 := Scheme.Modules.germ_smul (tilde M_A) y.1 (ι ⁻¹ᵁ U) (show y.1 ∈ ι ⁻¹ᵁ U from hyU)
      (ι.app U c) (eT.hom.app (ι ⁻¹ᵁ U) (ι.pullbackSections T₀ U m))
    have h3 : (tilde M_A).presheaf.germ (ι ⁻¹ᵁ U) y.1 (show y.1 ∈ ι ⁻¹ᵁ U from hyU)
        (eT.hom.app (ι ⁻¹ᵁ U) (ι.app U c • ι.pullbackSections T₀ U m)) =
        (Spec (CommRingCat.of A)).presheaf.germ (ι ⁻¹ᵁ U) y.1 (show y.1 ∈ ι ⁻¹ᵁ U from hyU)
          (ι.app U c) •
          (tilde M_A).presheaf.germ (ι ⁻¹ᵁ U) y.1 (show y.1 ∈ ι ⁻¹ᵁ U from hyU)
            (eT.hom.app (ι ⁻¹ᵁ U) (ι.pullbackSections T₀ U m)) :=
      (congrArg ((tilde M_A).presheaf.germ (ι ⁻¹ᵁ U) y.1 (show y.1 ∈ ι ⁻¹ᵁ U from hyU)) h1).trans h2
    refine h3.trans ?_
    have hg : (Spec (CommRingCat.of A)).presheaf.germ (ι ⁻¹ᵁ U) y.1
        (show y.1 ∈ ι ⁻¹ᵁ U from hyU) (ι.app U c) =
        (ι.stalkMap y.1).hom ((Gr).presheaf.germ U (ι y.1) hyU c) :=
      (DFunLike.congr_fun (congrArg CommRingCat.Hom.hom (Scheme.Hom.germ_stalkMap ι U y.1 hyU)) c).symm
    rw [hg]
    rfl
  let θ : T₀.presheaf.stalk (ι y.1) →ₗ[R_y] (tilde M_A).presheaf.stalk y.1 :=
    T₀.val.stalkLiftCommRing (S := (Gr).presheaf) (ι y.1) θ_sec hθ_res hθ_smul
  have hθ_germ (U : (Gr).Opens) (hyU : ι y.1 ∈ U) (m : Γ(T₀, U)) :
      θ (T₀.presheaf.germ U (ι y.1) hyU m) =
        (tilde M_A).presheaf.germ (ι ⁻¹ᵁ U) y.1 (show y.1 ∈ ι ⁻¹ᵁ U from hyU)
          (eT.hom.app (ι ⁻¹ᵁ U) (ι.pullbackSections T₀ U m)) :=
    T₀.val.stalkLiftCommRing_germ (S := (Gr).presheaf) (ι y.1) θ_sec hθ_res hθ_smul U hyU m
  have hθ_eTW (W' : (Spec (CommRingCat.of A)).Opens) (hyW' : y.1 ∈ W') (t : Γ(T₀, ι ''ᵁ W')) :
      θ (T₀.presheaf.germ (ι ''ᵁ W') (ι y.1) (Set.mem_image_of_mem ι.base hyW') t) =
        (tilde M_A).presheaf.germ W' y.1 hyW' ((eT_W W').hom t) := by
    have hle : W' ≤ ι ⁻¹ᵁ (ι ''ᵁ W') := Set.subset_preimage_image ι.base W'
    refine (hθ_germ (ι ''ᵁ W') (Set.mem_image_of_mem ι.base hyW') t).trans ?_
    rw [heT_W_pullback]
    erw [Scheme.Hom.pullbackSectionsLE_apply]
    have hn := PresheafOfModules.naturality_apply eT.hom.val
      (homOfLE hle).op (ι.pullbackSections T₀ (ι ''ᵁ W') t)
    rw [← (tilde M_A).presheaf.germ_res_apply (homOfLE hle) y.1 hyW']
    exact (congrArg ((tilde M_A).presheaf.germ W' y.1 hyW') hn).symm
  have hθ_inj : Function.Injective θ := by
    rw [injective_iff_map_eq_zero]
    intro z hz
    obtain ⟨U, hyU, t, rfl⟩ := T₀.presheaf.exists_germ_eq z
    let W₀ : (Spec (CommRingCat.of A)).Opens := ι ⁻¹ᵁ U
    have hyW₀ : y.1 ∈ W₀ := hyU
    let t' : Γ(T₀, ι ''ᵁ W₀) := T₀.presheaf.map (homOfLE (ι.image_preimage_le U)).op t
    have hz_eq : T₀.presheaf.germ (ι ''ᵁ W₀) (ι y.1) (Set.mem_image_of_mem ι.base hyW₀) t' =
        T₀.presheaf.germ U (ι y.1) hyU t :=
      T₀.presheaf.germ_res_apply (homOfLE (ι.image_preimage_le U)) (ι y.1)
        (Set.mem_image_of_mem ι.base hyW₀) t
    rw [← hz_eq] at hz ⊢
    rw [hθ_eTW W₀ hyW₀ t'] at hz
    have hzero : (tilde M_A).presheaf.germ W₀ y.1 hyW₀ ((eT_W W₀).hom t') =
        (tilde M_A).presheaf.germ W₀ y.1 hyW₀ 0 := hz.trans (map_zero _).symm
    obtain ⟨W₁, hyW₁, i₁, i₂, hres⟩ := (tilde M_A).presheaf.germ_eq y.1 hyW₀ hyW₀ _ 0 hzero
    rw [map_zero, heT_W_nat i₁ t'] at hres
    have ht₁ : T₀.presheaf.map (ι.opensFunctor.map i₁).op t' = 0 :=
      (ConcreteCategory.bijective_of_isIso (eT_W W₁).hom).1 (hres.trans (map_zero _).symm)
    rw [← T₀.presheaf.germ_res_apply (ι.opensFunctor.map i₁) (ι y.1)
      (Set.mem_image_of_mem ι.base hyW₁) t', ht₁, map_zero]
  have hθ_stalkMap (v : V) :
      θ (stalkMap (ι y.1) (1 ⊗ₜ[𝕜] v)) =
        (tilde M_A).presheaf.germ ⊤ y.1 trivial ((tilde.toOpen M_A ⊤).hom ((1 : A) ⊗ₜ[𝕜] v)) := by
    have h1 : θ (stalkMap (ι y.1) (1 ⊗ₜ[𝕜] v)) =
        (tilde M_A).presheaf.germ (ι ⁻¹ᵁ (p ⁻¹ᵁ ⊤)) y.1 (show y.1 ∈ ι ⁻¹ᵁ (p ⁻¹ᵁ ⊤) from trivial)
          (eT.hom.app (ι ⁻¹ᵁ (p ⁻¹ᵁ ⊤)) (ι.pullbackSections T₀ (p ⁻¹ᵁ ⊤)
            ((p).pullbackSections (tilde V₀) ⊤ ((tilde.toOpen V₀ ⊤).hom v)))) :=
      (congrArg θ (hStalkMap (ι y.1) v)).trans
        (hθ_germ (p ⁻¹ᵁ ⊤) (show ι y.1 ∈ p ⁻¹ᵁ ⊤ from trivial) _)
    refine h1.trans ?_
    rw [← heT_apply v]
    erw [Scheme.Hom.pullbackSectionsLE_apply]
    have hn := PresheafOfModules.naturality_apply eT.hom.val
      (homOfLE (le_top : (⊤ : (Spec (CommRingCat.of A)).Opens) ≤ ι ⁻¹ᵁ (p ⁻¹ᵁ ⊤))).op
      (ι.pullbackSections T₀ (p ⁻¹ᵁ ⊤) ((p).pullbackSections (tilde V₀) ⊤
        ((tilde.toOpen V₀ ⊤).hom v)))
    rw [← (tilde M_A).presheaf.germ_res_apply
      (homOfLE (le_top : (⊤ : (Spec (CommRingCat.of A)).Opens) ≤ ι ⁻¹ᵁ (p ⁻¹ᵁ ⊤)))
      y.1 (show y.1 ∈ (⊤ : (Spec (CommRingCat.of A)).Opens) from trivial)]
    exact (congrArg ((tilde M_A).presheaf.germ ⊤ y.1
      (show y.1 ∈ (⊤ : (Spec (CommRingCat.of A)).Opens) from trivial)) hn).symm
  -- Identify the point classified by `Gr.fromSpecStalk (ι y)` via the chart algebra map `α_y`.
  have : IsIso (ι.stalkMap y.1) := inferInstance
  let eStalk : R_y ≃+* A_y := (asIso (ι.stalkMap y.1)).commRingCatIsoToRingEquiv
  let α_ring : CommRingCat.of A ⟶ R_y :=
    ((Scheme.ΓSpecIso (CommRingCat.of A)).inv ≫
      (Spec (CommRingCat.of A)).presheaf.germ ⊤ y.1 (show y.1 ∈ (⊤ : (Spec (CommRingCat.of A)).Opens) from trivial)) ≫
      inv (ι.stalkMap y.1)
  have hSpec_α : Spec.map α_ring ≫ ι = (Gr).fromSpecStalk (ι y.1) := by
    dsimp only [α_ring]
    rw [Spec.map_comp, Category.assoc, ← Spec.fromSpecStalk_eq]
    rw [← Scheme.SpecMap_stalkMap_fromSpecStalk ι (x := y.1)]
    rw [← Category.assoc, ← Spec.map_comp, IsIso.hom_inv_id, Spec.map_id, Category.id_comp]
  have hα_comm : CommRingCat.ofHom (algebraMap 𝕜 A) ≫ α_ring =
      CommRingCat.ofHom (algebraMap 𝕜 R_y) := by
    apply Spec.map_injective
    rw [Spec.map_comp, ← Module.Grassmannian.chartι_toSpec a, ← Category.assoc, hSpec_α]
    exact (Gr).fromSpecStalk_comp_over (k := 𝕜) (ι y.1)
  let α_y : A →ₐ[𝕜] R_y :=
    { α_ring.hom with
      commutes' := fun c => DFunLike.congr_fun (congrArg CommRingCat.Hom.hom hα_comm) c }
  have hN_y :
      (Module.Grassmannian.schemeHomEquiv 𝕜 V r R_y).symm
        ⟨(Gr).fromSpecStalk (ι y.1), (Gr).fromSpecStalk_comp_over (k := 𝕜) (ι y.1)⟩ =
      (Module.Grassmannian.chartHomEquiv 𝕜 a R_y α_y).val := by
    apply Module.Grassmannian.toSchemeHom_injective
    have h1 : Module.Grassmannian.toSchemeHom
        ((Module.Grassmannian.schemeHomEquiv 𝕜 V r R_y).symm
          ⟨(Gr).fromSpecStalk (ι y.1), (Gr).fromSpecStalk_comp_over (k := 𝕜) (ι y.1)⟩) =
        (Gr).fromSpecStalk (ι y.1) :=
      Module.Grassmannian.toSchemeHom_schemeHomEquiv_symm_apply _
    have h2 : Module.Grassmannian.toSchemeHom (Module.Grassmannian.chartHomEquiv 𝕜 a R_y α_y).val =
        Spec.map α_ring ≫ ι := by
      have hring : CommRingCat.ofHom (α_y : A →+* R_y) = α_ring := CommRingCat.ofHom_hom α_ring
      rw [← hring]
      exact Module.Grassmannian.toSchemeHom_chartHomEquiv a α_y
    exact h1.trans (hSpec_α.symm.trans h2.symm)
  let ψ_sub := Module.Grassmannian.chartBaseChangeEquiv 𝕜 A a N_univ_sub
  have hN_y_ker :
      ((Module.Grassmannian.schemeHomEquiv 𝕜 V r R_y).symm
        ⟨(Gr).fromSpecStalk (ι y.1), (Gr).fromSpecStalk_comp_over (k := 𝕜) (ι y.1)⟩).toSubmodule =
      LinearMap.ker ((α_y.toLinearMap.compLeft (Fin r) ∘ₗ ψ_sub.val).liftBaseChange R_y) := by
    rw [hN_y]
    have h1 : (Module.Grassmannian.chartHomEquiv 𝕜 a R_y α_y).val =
        Module.Grassmannian.map α_y N_univ := by
      have h := Module.Grassmannian.chartHomEquiv_comp a α_y (AlgHom.id 𝕜 A)
      rw [AlgHom.comp_id] at h
      exact h
    have h2 : N_univ = ((Module.Grassmannian.chartBaseChangeEquiv 𝕜 A a).symm ψ_sub).val := by
      simp [ψ_sub, N_univ]
    rw [h1, h2, Module.Grassmannian.map_chartBaseChangeEquiv_symm,
      Module.Grassmannian.toSubmodule_chartBaseChangeEquiv_symm_apply]
  let φ_y : (R_y ⊗[𝕜] V) →ₗ[R_y] (Fin r → R_y) :=
    (α_y.toLinearMap.compLeft (Fin r) ∘ₗ ψ_sub.val).liftBaseChange R_y
  -- Base change identification `R_y ⊗[A] M ≃ₗ[R_y] (tilde M)_y` for any `A`-module `M`.
  let : Algebra A R_y := α_y.toRingHom.toAlgebra
  have : IsScalarTower 𝕜 A R_y := IsScalarTower.of_algebraMap_eq fun c => (α_y.commutes c).symm
  have heStalk_α (c : A) :
      eStalk (α_y c) =
        (Spec (CommRingCat.of A)).presheaf.germ ⊤ y.1 trivial
          ((Scheme.ΓSpecIso (CommRingCat.of A)).inv c) :=
    ConcreteCategory.congr_hom (IsIso.inv_hom_id (ι.stalkMap y.1)) _
  let yP : PrimeSpectrum A := y.1
  have : yP.asIdeal.IsPrime := yP.isPrime
  let : Algebra A ((structurePresheafInCommRingCat A).stalk yP) :=
    StructureSheaf.stalkAlgebra A yP
  have hIsLoc_Ry : IsLocalization.AtPrime R_y yP.asIdeal := by
    let eLoc : Localization.AtPrime yP.asIdeal ≃+* R_y :=
      (StructureSheaf.stalkIso A yP).toRingEquiv.trans eStalk.symm
    have heLoc_comm (c : A) : eLoc (algebraMap A (Localization.AtPrime yP.asIdeal) c) =
        algebraMap A R_y c := by
      apply eStalk.injective
      have h1 : eStalk (eLoc (algebraMap A (Localization.AtPrime yP.asIdeal) c)) =
          (StructureSheaf.stalkIso A yP)
            (algebraMap A (Localization.AtPrime yP.asIdeal) c) :=
        eStalk.apply_symm_apply _
      refine h1.trans ?_
      rw [(StructureSheaf.stalkIso A yP).commutes c]
      have h2 : algebraMap A ((structurePresheafInCommRingCat A).stalk yP) c =
          StructureSheaf.toStalk A yP c := StructureSheaf.stalkAlgebra_map A yP c
      rw [h2]
      exact (heStalk_α c).symm
    let eLocAlg : Localization.AtPrime yP.asIdeal ≃ₐ[A] R_y :=
      AlgEquiv.ofRingEquiv (e := eLoc) heLoc_comm
    exact IsLocalization.isLocalization_of_algEquiv yP.asIdeal.primeCompl eLocAlg
  have tilde_stalk_equiv : ∀ (M : ModuleCat.{u} (CommRingCat.of A)),
      let : Module R_y ((tilde M).presheaf.stalk y.1) := Module.compHom _ (ι.stalkMap y.1).hom
      ∃ e : (R_y ⊗[A] M) ≃ₗ[R_y] (tilde M).presheaf.stalk y.1,
        ∀ m : M, e (1 ⊗ₜ[A] m) =
          (tilde M).presheaf.germ ⊤ y.1
            (show y.1 ∈ (⊤ : (Spec (CommRingCat.of A)).Opens) from trivial)
            ((tilde.toOpen M ⊤).hom m) := by
    intro M
    let gM := StructureSheaf.toStalkₗ A M yP
    have hLocStd : IsLocalizedModule yP.asIdeal.primeCompl gM := inferInstance
    let mStd : Module A ↑(TopCat.Presheaf.stalk (moduleStructurePresheaf A M).presheaf yP) :=
      inferInstance
    let : Module R_y ((tilde M).presheaf.stalk y.1) := Module.compHom _ (ι.stalkMap y.1).hom
    let : Module A ((tilde M).presheaf.stalk y.1) := Module.compHom _ α_y.toRingHom
    have : IsScalarTower A R_y ((tilde M).presheaf.stalk y.1) := IsScalarTower.of_compHom _ _ _
    let sM : M → Γ(tilde M, ⊤) := fun m => (tilde.toOpen M ⊤).hom m
    let fM : M →ₗ[A] (tilde M).presheaf.stalk y.1 :=
      { toFun := fun m => (tilde M).presheaf.germ ⊤ y.1
          (show y.1 ∈ (⊤ : (Spec (CommRingCat.of A)).Opens) from trivial) (sM m)
        map_add' := fun m₁ m₂ => by
          have h1 : sM (m₁ + m₂) = sM m₁ + sM m₂ := (tilde.toOpen M ⊤).hom.map_add m₁ m₂
          exact (congrArg ((tilde M).presheaf.germ ⊤ y.1
            (show y.1 ∈ (⊤ : (Spec (CommRingCat.of A)).Opens) from trivial)) h1).trans
            (((tilde M).presheaf.germ ⊤ y.1
              (show y.1 ∈ (⊤ : (Spec (CommRingCat.of A)).Opens) from trivial)).hom.map_add _ _)
        map_smul' := fun c m => by
          have hsmul : sM (c • m) =
              (Scheme.ΓSpecIso (CommRingCat.of A)).inv c • sM m := by
            have h : sM (c • m) =
                ((Spec (CommRingCat.of A)).presheaf.map
                  (⊤ : (Spec (CommRingCat.of A)).Opens).leTop.op
                    ((Scheme.ΓSpecIso (CommRingCat.of A)).inv c)) • sM m :=
              (tilde.toOpen M ⊤).hom.map_smul c m
            exact h.trans (congrArg (· • sM m) (by
              rw [Subsingleton.elim (⊤ : (Spec (CommRingCat.of A)).Opens).leTop.op (𝟙 _),
                (Spec (CommRingCat.of A)).presheaf.map_id, ConcreteCategory.id_apply]))
          have h2 := Scheme.Modules.germ_smul (tilde M) y.1 ⊤
            (show y.1 ∈ (⊤ : (Spec (CommRingCat.of A)).Opens) from trivial)
            ((Scheme.ΓSpecIso (CommRingCat.of A)).inv c) (sM m)
          refine (congrArg ((tilde M).presheaf.germ ⊤ y.1
            (show y.1 ∈ (⊤ : (Spec (CommRingCat.of A)).Opens) from trivial)) hsmul).trans
            (h2.trans ?_)
          rw [RingHom.id_apply]
          have h3 : (Spec (CommRingCat.of A)).presheaf.germ ⊤ y.1
              (show y.1 ∈ (⊤ : (Spec (CommRingCat.of A)).Opens) from trivial)
              ((Scheme.ΓSpecIso (CommRingCat.of A)).inv c) = eStalk (α_y c) :=
            (heStalk_α c).symm
          rw [h3]
          rfl }
    have hfM_eq (m : M) : fM m = gM m := rfl
    have hsmul_eq (c : A) (z : (tilde M).presheaf.stalk y.1) :
        (Module.compHom _ α_y.toRingHom).smul c z = mStd.smul c z := by
      change eStalk (α_y c) • z =
        ((Spec (CommRingCat.of A)).presheaf.germ ⊤ y.1
          (show y.1 ∈ (⊤ : (Spec (CommRingCat.of A)).Opens) from trivial)
          ((Scheme.ΓSpecIso (CommRingCat.of A)).inv c)) • z
      exact congrArg (· • z) (heStalk_α c)
    have hIsLocM : IsLocalizedModule yP.asIdeal.primeCompl fM :=
      { map_units := fun s =>
          (isLocalizedModule_id yP.asIdeal.primeCompl ((tilde M).presheaf.stalk y.1) R_y).map_units s
        surj := fun z => by
          obtain ⟨⟨m, s⟩, hms⟩ := hLocStd.surj z
          exact ⟨⟨m, s⟩, (hsmul_eq s z).trans (hms.trans (hfM_eq m).symm)⟩
        exists_of_eq := fun {m₁ m₂} h => hLocStd.exists_of_eq h }
    have hbcM : IsBaseChange R_y fM :=
      IsLocalizedModule.isBaseChange yP.asIdeal.primeCompl R_y fM
    refine ⟨hbcM.equiv, fun m => ?_⟩
    exact (hbcM.equiv_tmul 1 m).trans (by rw [one_smul]; rfl)
  obtain ⟨eM, heM⟩ := tilde_stalk_equiv M_A
  obtain ⟨eQ, heQ⟩ := tilde_stalk_equiv Q_A
  let bM : (R_y ⊗[𝕜] V) ≃ₗ[R_y] (tilde M_A).presheaf.stalk y.1 :=
    (TensorProduct.AlgebraTensorModule.cancelBaseChange 𝕜 A R_y R_y V).symm.trans eM
  let bQ : (Fin r → R_y) ≃ₗ[R_y] (tilde Q_A).presheaf.stalk y.1 :=
    (TensorProduct.piScalarRight A R_y R_y (Fin r)).symm.trans eQ
  have hbM (v : V) : bM (1 ⊗ₜ[𝕜] v) =
      (tilde M_A).presheaf.germ ⊤ y.1
        (show y.1 ∈ (⊤ : (Spec (CommRingCat.of A)).Opens) from trivial)
        ((tilde.toOpen M_A ⊤).hom ((1 : A) ⊗ₜ[𝕜] v)) := by
    change eM ((1 : R_y) ⊗ₜ[A] ((1 : A) ⊗ₜ[𝕜] v)) = _
    exact heM ((1 : A) ⊗ₜ[𝕜] v)
  have hsq (z : R_y ⊗[𝕜] V) :
      PresheafOfModules.stalkMapCommRing y.1 (tilde.map φ_cat).val (bM z) = bQ (φ_y z) := by
    induction z using TensorProduct.inductionOn with
    | add z₁ z₂ hz₁ hz₂ =>
      refine (congrArg (PresheafOfModules.stalkMapCommRing y.1 (tilde.map φ_cat).val)
        (bM.map_add z₁ z₂)).trans ?_
      refine ((PresheafOfModules.stalkMapCommRing y.1 (tilde.map φ_cat).val).map_add
        (bM z₁) (bM z₂)).trans ?_
      rw [hz₁, hz₂, map_add, map_add]
      rfl
    | tmul c v =>
      rw [show c ⊗ₜ[𝕜] v = c • ((1 : R_y) ⊗ₜ[𝕜] v) by
        rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]]
      rw [bM.map_smul, φ_y.map_smul, bQ.map_smul]
      have hsmul_stalk : PresheafOfModules.stalkMapCommRing y.1 (tilde.map φ_cat).val
          (c • bM (1 ⊗ₜ[𝕜] v)) =
          (eStalk c) • (PresheafOfModules.stalkMapCommRing y.1 (tilde.map φ_cat).val
            (bM (1 ⊗ₜ[𝕜] v)) : (tilde Q_A).presheaf.stalk y.1) :=
        (PresheafOfModules.stalkMapCommRing y.1 (tilde.map φ_cat).val).map_smul (eStalk c) _
      have hc_smul : c • bQ (φ_y (1 ⊗ₜ[𝕜] v)) = (eStalk c) • bQ (φ_y (1 ⊗ₜ[𝕜] v)) := rfl
      rw [hsmul_stalk, hc_smul]
      congr 1
      refine (congrArg (PresheafOfModules.stalkMapCommRing y.1 (tilde.map φ_cat).val)
        (hbM v)).trans ?_
      refine (PresheafOfModules.stalkMapCommRing_germ y.1 (tilde.map φ_cat).val ⊤
        (show y.1 ∈ (⊤ : (Spec (CommRingCat.of A)).Opens) from trivial)
        ((tilde.toOpen M_A ⊤).hom ((1 : A) ⊗ₜ[𝕜] v))).trans ?_
      have hmap : ((tilde.map φ_cat).val.app (.op ⊤)) ((tilde.toOpen M_A ⊤).hom ((1 : A) ⊗ₜ[𝕜] v)) =
          (tilde.toOpen Q_A ⊤).hom (φ ((1 : A) ⊗ₜ[𝕜] v)) :=
        TauCeti.AlgebraicGeometry.tilde_map_val_app_toOpen φ_cat ⊤ ((1 : A) ⊗ₜ[𝕜] v)
      rw [hmap]
      have hpi : (TensorProduct.piScalarRight A R_y R_y (Fin r))
          ((1 : R_y) ⊗ₜ[A] φ ((1 : A) ⊗ₜ[𝕜] v)) = φ_y (1 ⊗ₜ[𝕜] v) := by
        funext j
        simp only [TensorProduct.piScalarRight_apply, φ_y, LinearMap.liftBaseChange_tmul,
          LinearMap.comp_apply, LinearMap.compLeft_apply, ψ_sub,
          Module.Grassmannian.chartBaseChangeEquiv_apply_apply, one_smul]
        change (φ ((1 : A) ⊗ₜ[𝕜] v) j) • (1 : R_y) = α_y (φ ((1 : A) ⊗ₜ[𝕜] v) j)
        rw [Algebra.smul_def, mul_one]
        rfl
      have hpi' : (TensorProduct.piScalarRight A R_y R_y (Fin r)).symm (φ_y (1 ⊗ₜ[𝕜] v)) =
          (1 : R_y) ⊗ₜ[A] φ ((1 : A) ⊗ₜ[𝕜] v) := by
        rw [← hpi, LinearEquiv.symm_apply_apply]
      change _ = eQ ((TensorProduct.piScalarRight A R_y R_y (Fin r)).symm (φ_y (1 ⊗ₜ[𝕜] v)))
      rw [hpi', heQ]
      rfl
  have hθ_eq_bM : θ.comp (stalkMap (ι y.1)) = bM.toLinearMap := by
    apply LinearMap.ext
    intro z
    induction z using TensorProduct.inductionOn with
    | add x₁ x₂ hx₁ hx₂ =>
      rw [map_add, map_add, hx₁, hx₂]
    | tmul c v =>
      rw [show c ⊗ₜ[𝕜] v = c • ((1 : R_y) ⊗ₜ[𝕜] v) by
        rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]]
      rw [map_smul, map_smul, LinearMap.comp_apply, LinearEquiv.coe_coe, hθ_stalkMap v, hbM v]
  rw [hN_y_ker, Scheme.Modules.germₗ_apply]
  change T₀.presheaf.germ (ι ''ᵁ W) (ι y.1) (Set.mem_image_of_mem ι.base y.2) ((eT_W W).inv s) ∈
      Submodule.map (stalkMap (ι y.1)) (LinearMap.ker φ_y) ↔ _
  have heTW_inv : (eT_W W).hom ((eT_W W).inv s) = s := Iso.inv_hom_id_apply (eT_W W) s
  constructor
  · rintro ⟨u, hu, htu⟩
    have h1 := congrArg θ htu
    rw [hθ_eTW W y.2 ((eT_W W).inv s), heTW_inv] at h1
    have h2 : TopCat.Presheaf.germ (tilde M_A).val.presheaf W y.1 y.2 s = bM u :=
      h1.symm.trans (LinearMap.congr_fun hθ_eq_bM u)
    have h3 := PresheafOfModules.stalkMapCommRing_germ y.1 (tilde.map φ_cat).val W y.2 s
    refine h3.symm.trans ((congrArg (PresheafOfModules.stalkMapCommRing y.1 (tilde.map φ_cat).val) h2).trans ?_)
    rw [hsq u, LinearMap.mem_ker.mp hu, map_zero]
  · intro hgerm0
    let u : R_y ⊗[𝕜] V := bM.symm ((tilde M_A).presheaf.germ W y.1 y.2 s)
    have hu_ker : u ∈ LinearMap.ker φ_y := by
      rw [LinearMap.mem_ker]
      apply bQ.injective
      rw [map_zero, ← hsq u, LinearEquiv.apply_symm_apply]
      exact (PresheafOfModules.stalkMapCommRing_germ y.1 (tilde.map φ_cat).val W y.2 s).trans
        hgerm0
    refine ⟨u, hu_ker, hθ_inj ?_⟩
    rw [hθ_eTW W y.2 ((eT_W W).inv s), heTW_inv]
    exact (LinearMap.congr_fun hθ_eq_bM u).trans (bM.apply_symm_apply _)

/-- On each standard affine chart `Spec A ⟶ Gr`, the pullback of the stalkwise tautological
subsheaf `sub` is isomorphic to the sheaf associated to the universal submodule `N_univ`,
compatibly with the ambient trivialization `eT`. -/
@[blueprint "grassmannian_tautological_chart_pullback"]
theorem tautologicalGrassmannian_chart_pullback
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
    (eT :
      let A := Module.Grassmannian.ChartAlgebra 𝕜 a
      (Scheme.Modules.pullback (Module.Grassmannian.chartι 𝕜 a)).obj T ≅
        tilde (ModuleCat.of (CommRingCat.of A) (A ⊗[𝕜] V)))
    (heT_apply :
      let A := Module.Grassmannian.ChartAlgebra 𝕜 a
      let ι := Module.Grassmannian.chartι 𝕜 a
      let M_A := ModuleCat.of (CommRingCat.of A) (A ⊗[𝕜] V)
      ∀ v : V,
        eT.hom.app ⊤ (ι.pullbackSectionsLE T (p ⁻¹ᵁ ⊤) ⊤ le_top
          ((p).pullbackSections (tilde V₀) ⊤ ((tilde.toOpen V₀ ⊤).hom v))) =
        (tilde.toOpen M_A ⊤).hom ((1 : A) ⊗ₜ[𝕜] v)) :
    let A := Module.Grassmannian.ChartAlgebra 𝕜 a
    let ι := Module.Grassmannian.chartι 𝕜 a
    let N_univ := (Module.Grassmannian.chartHomEquiv 𝕜 a A (AlgHom.id 𝕜 A)).val
    let K_A : ModuleCat.{u} (CommRingCat.of A) := ModuleCat.of (CommRingCat.of A) N_univ.toSubmodule
    let M_A : ModuleCat.{u} (CommRingCat.of A) := ModuleCat.of (CommRingCat.of A) (A ⊗[𝕜] V)
    let κ : K_A ⟶ M_A := ModuleCat.ofHom N_univ.toSubmodule.subtype
    ∃ eSub : (Scheme.Modules.pullback ι).obj sub.toSheafOfModules ≅ tilde K_A,
      eSub.hom ≫ tilde.map κ = (Scheme.Modules.pullback ι).map sub.ι ≫ eT.hom := by
  let : (Gr).Over (Spec (.of 𝕜)) := ⟨p⟩
  dsimp only
  let A := Module.Grassmannian.ChartAlgebra 𝕜 a
  let ι : Spec (CommRingCat.of A) ⟶ Gr := Module.Grassmannian.chartι 𝕜 a
  let S : (Gr).Modules := sub.toSheafOfModules
  let T₀ : (Gr).Modules := T
  let ιSub : S ⟶ T₀ := sub.ι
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
  let j : (Scheme.Modules.pullback ι).obj S ⟶ tilde M_A :=
    (Scheme.Modules.pullback ι).map ιSub ≫ eT.hom
  let eT_res : T₀.restrict ι ≅ tilde M_A :=
    (Scheme.Modules.restrictFunctorIsoPullback ι).app T₀ ≪≫ eT
  let eS_res : S.restrict ι ≅ (Scheme.Modules.pullback ι).obj S :=
    (Scheme.Modules.restrictFunctorIsoPullback ι).app S
  let eT_W (W : (Spec (CommRingCat.of A)).Opens) : Γ(T₀, ι ''ᵁ W) ≅ Γ(tilde M_A, W) :=
    (T₀.restrictAppIso ι W).symm ≪≫
      { hom := eT_res.hom.app W
        inv := eT_res.inv.app W
        hom_inv_id := by
          rw [← Scheme.Modules.Hom.comp_app, eT_res.hom_inv_id, Scheme.Modules.Hom.id_app]
        inv_hom_id := by
          rw [← Scheme.Modules.Hom.comp_app, eT_res.inv_hom_id, Scheme.Modules.Hom.id_app] }
  let eS_W (W : (Spec (CommRingCat.of A)).Opens) :
      Γ(S, ι ''ᵁ W) ≅ Γ((Scheme.Modules.pullback ι).obj S, W) :=
    (S.restrictAppIso ι W).symm ≪≫
      { hom := eS_res.hom.app W
        inv := eS_res.inv.app W
        hom_inv_id := by
          rw [← Scheme.Modules.Hom.comp_app, eS_res.hom_inv_id, Scheme.Modules.Hom.id_app]
        inv_hom_id := by
          rw [← Scheme.Modules.Hom.comp_app, eS_res.inv_hom_id, Scheme.Modules.Hom.id_app] }
  have hj_sq (W : (Spec (CommRingCat.of A)).Opens) :
      (eS_W W).hom ≫ j.app W = ιSub.app (ι ''ᵁ W) ≫ (eT_W W).hom := by
    have hnat : eS_res.hom ≫ (Scheme.Modules.pullback ι).map ιSub =
        (Scheme.Modules.restrictFunctor ι).map ιSub ≫
          (Scheme.Modules.restrictFunctorIsoPullback ι).hom.app T₀ :=
      ((Scheme.Modules.restrictFunctorIsoPullback ι).hom.naturality ιSub).symm
    have happ := congrArg (fun α => Scheme.Modules.Hom.app α W ≫ eT.hom.app W) hnat
    simp only [Scheme.Modules.Hom.comp_app, Category.assoc] at happ
    have hres : (S.restrictAppIso ι W).inv ≫
        ((Scheme.Modules.restrictFunctor ι).map ιSub).app W =
        ιSub.app (ι ''ᵁ W) ≫ (T₀.restrictAppIso ι W).inv := by
      rw [Iso.inv_comp_eq, ← Category.assoc, Iso.eq_comp_inv]
      exact (Scheme.Modules.restrictFunctor_map_app_restrictAppIso_hom ι ιSub W).symm
    change (S.restrictAppIso ι W).inv ≫ eS_res.hom.app W ≫ j.app W =
      ιSub.app (ι ''ᵁ W) ≫ (T₀.restrictAppIso ι W).inv ≫ eT_res.hom.app W
    simp only [j, eT_res, Iso.trans_hom, Scheme.Modules.Hom.comp_app]
    rw [← Category.assoc (eS_res.hom.app W), Category.assoc (eS_res.hom.app W), happ,
      ← Category.assoc, hres, Category.assoc]
    rfl
  have hstalk_iff := chart_stalk_iff 𝕜 V r stalkMap hStalkMap a eT heT_apply
  -- Characterize `j.app W` via `hstalk_iff` and `TopCat.Presheaf.section_ext`.
  have hj_char (W : (Spec (CommRingCat.of A)).Opens) :
      Function.Injective (j.app W) ∧
      ∀ s : Γ(tilde M_A, W), s ∈ Set.range (j.app W) ↔ (tilde.map φ_cat).app W s = 0 := by
    have hinj_sub : Function.Injective (ιSub.app (ι ''ᵁ W)) := Subtype.val_injective
    have hinj : Function.Injective (j.app W) := by
      have hbijS := ConcreteCategory.bijective_of_isIso (eS_W W).hom
      have hbijT := ConcreteCategory.bijective_of_isIso (eT_W W).hom
      intro t₁ t₂ ht
      obtain ⟨u₁, rfl⟩ := hbijS.2 t₁
      obtain ⟨u₂, rfl⟩ := hbijS.2 t₂
      have h1 := ConcreteCategory.congr_hom (hj_sq W) u₁
      have h2 := ConcreteCategory.congr_hom (hj_sq W) u₂
      simp only [ConcreteCategory.comp_apply] at h1 h2
      have h3 : (eT_W W).hom (ιSub.app (ι ''ᵁ W) u₁) = (eT_W W).hom (ιSub.app (ι ''ᵁ W) u₂) :=
        h1.symm.trans (ht.trans h2)
      exact congrArg (eS_W W).hom (hinj_sub (hbijT.1 h3))
    refine ⟨hinj, fun s => ?_⟩
    have hrange_iff : s ∈ Set.range (j.app W) ↔
        (eT_W W).inv s ∈ sub.toSubmodule.obj (op (ι ''ᵁ W)) := by
      have hbijS := ConcreteCategory.bijective_of_isIso (eS_W W).hom
      constructor
      · rintro ⟨t, rfl⟩
        obtain ⟨u, rfl⟩ := hbijS.2 t
        have h1 := ConcreteCategory.congr_hom (hj_sq W) u
        simp only [ConcreteCategory.comp_apply] at h1
        rw [h1, ← ConcreteCategory.comp_apply, Iso.hom_inv_id, ConcreteCategory.id_apply]
        exact u.property
      · intro hmem
        refine ⟨(eS_W W).hom ⟨(eT_W W).inv s, hmem⟩, ?_⟩
        have h1 := ConcreteCategory.congr_hom (hj_sq W) ⟨(eT_W W).inv s, hmem⟩
        exact h1.trans (Iso.inv_hom_id_apply (eT_W W) s)
    rw [hrange_iff, hsub (op (ι ''ᵁ W))]
    constructor
    · intro hmem
      refine TopCat.Presheaf.section_ext
        (⟨(tilde Q_A).presheaf, (tilde Q_A).isSheaf⟩ :
          TopCat.Sheaf AddCommGrpCat (Spec (CommRingCat.of A))) W
        ((tilde.map φ_cat).app W s) 0 fun y hy => ?_
      rw [map_zero]
      have hx := (Submodule.mem_iInf (R := Γ(Gr, ι ''ᵁ W)) (M := Γ(T₀, ι ''ᵁ W)) _).mp hmem
        ⟨ι y, Set.mem_image_of_mem ι.base hy⟩
      exact (hstalk_iff W ⟨y, hy⟩ s).mp hx
    · intro hzero
      refine (Submodule.mem_iInf (R := Γ(Gr, ι ''ᵁ W)) (M := Γ(T₀, ι ''ᵁ W)) _).mpr fun z => ?_
      obtain ⟨y, hy, hyz⟩ := z.2
      have hz_eq : z = ⟨ι y, Set.mem_image_of_mem ι.base hy⟩ := Subtype.ext hyz.symm
      rw [hz_eq]
      exact (hstalk_iff W ⟨y, hy⟩ s).mpr (by rw [hzero, map_zero])
  -- Step 5: Construct `eSub : ι^* sub ≅ tilde K_A` with `eSub.hom ≫ tilde.map κ = j`.
  exact tilde_map_split_iso κ ρ φ_cat σ
    (by
      refine ModuleCat.hom_ext <| LinearMap.ext fun ⟨m, hm⟩ => Subtype.ext ?_
      have hφm : φ m = 0 := LinearMap.mem_ker.mp (hφ_ker.symm ▸ hm)
      change m - σₗ (φ m) = m
      rw [hφm, map_zero, sub_zero])
    (by
      refine ModuleCat.hom_ext <| LinearMap.ext fun ⟨m, hm⟩ => ?_
      change φ m = 0
      exact LinearMap.mem_ker.mp (hφ_ker.symm ▸ hm))
    (fun m => sub_add_cancel m (σₗ (φ m)))
    j hj_char

end HodgeAtoms.Nodes.Concepts.TautologicalRankTwoBundle
