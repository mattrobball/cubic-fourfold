module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.finite_borel_complex_gysin
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_public.borelApproximationMap
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_tilde.finite_model_inclusion
public import Mathlib.Geometry.Manifold.SmoothEmbedding
public import TauCeti.Geometry.Manifold.Immersion.NormalSpace.Basic
import HodgeAtoms.Nodes.«def».iritani.finite_borel_complex_gysin.stage_hNormal
import HodgeAtoms.Nodes.«def».iritani.finite_borel_complex_gysin.stage_incl_contMDiff
import HodgeAtoms.Nodes.«def».iritani.finite_borel_complex_gysin.stage_affine_section
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_public.borelApproximationMap.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_tilde.finite_model_inclusion.api
import TauCeti.Geometry.Manifold.Immersion.Differential
import Mathlib.Geometry.Manifold.LocalDiffeomorph
import Mathlib.Geometry.Manifold.ImmersionDiff

public section

open CategoryTheory Manifold MonoidalCategory
open scoped Manifold ContDiff

namespace HodgeAtoms

set_option quotPrecheck false

section Geometry
open Bundle Topology
local notation "affineSection" => fun (Y : Type) [TopologicalSpace Y] [MulAction ℂˣ Y]
    [ContinuousSMul ℂˣ Y] (s : ℕ) (i : Fin (s + 1)) (p : (Fin s → ℂ) × Y) =>
  let v : Fin (s + 1) → ℂ := i.insertNth 1 p.1
  (TauCeti.BalancedProduct.mk ℂˣ (E := {v : Fin (s + 1) → ℂ // v ≠ 0})
    ⟨v, by
      change v ≠ 0
      intro h
      have hz := congrFun h i
      simp [v] at hz⟩ p.2 : borelApproximation Y s)

-- B3a (pure linear algebra)
theorem normal_square_bijective {s t d e a₁ a₂ b₁ b₂ : ℕ}
    (pad : (Fin s → ℂ) →L[ℂ] (Fin t → ℂ)) (φ : (Fin d → ℂ) →L[ℂ] (Fin e → ℂ))
    (hφ : Function.Surjective φ)
    (A' : (Fin a₁ → ℂ) →L[ℂ] (Fin a₂ → ℂ)) (B' : (Fin a₂ → ℂ) →L[ℂ] (Fin b₂ → ℂ))
    (C' : (Fin b₁ → ℂ) →L[ℂ] (Fin b₂ → ℂ))
    (α : ((Fin s → ℂ) × (Fin d → ℂ)) ≃L[ℂ] (Fin a₁ → ℂ))
    (β : ((Fin t → ℂ) × (Fin d → ℂ)) ≃L[ℂ] (Fin a₂ → ℂ))
    (g : ((Fin t → ℂ) × (Fin e → ℂ)) ≃L[ℂ] (Fin b₂ → ℂ))
    (δ : ((Fin s → ℂ) × (Fin e → ℂ)) ≃L[ℂ] (Fin b₁ → ℂ))
    (h1 : β.toContinuousLinearMap.comp (pad.prodMap (ContinuousLinearMap.id ℂ _)) =
      A'.comp α.toContinuousLinearMap)
    (h2 : g.toContinuousLinearMap.comp ((ContinuousLinearMap.id ℂ _).prodMap φ) =
      B'.comp β.toContinuousLinearMap)
    (h3 : g.toContinuousLinearMap.comp (pad.prodMap (ContinuousLinearMap.id ℂ _)) =
      C'.comp δ.toContinuousLinearMap) :
    ∃ h' : LinearMap.range A'.toLinearMap ≤
        (LinearMap.range C'.toLinearMap).comap B'.toLinearMap,
      Function.Bijective ((LinearMap.range A'.toLinearMap).mapQ
        (LinearMap.range C'.toLinearMap) B'.toLinearMap h') := by
  have h : LinearMap.range (pad.prodMap (ContinuousLinearMap.id ℂ (Fin d → ℂ))).toLinearMap ≤
      (LinearMap.range (pad.prodMap (ContinuousLinearMap.id ℂ (Fin e → ℂ))).toLinearMap).comap
        ((ContinuousLinearMap.id ℂ (Fin t → ℂ)).prodMap φ).toLinearMap := by
    rintro _ ⟨⟨v, y⟩, rfl⟩
    exact ⟨(v, φ y), rfl⟩
  obtain ⟨h', hiff⟩ := bijective_mapQ_conj_stage _ _ _ A' B' C' α β g δ h1 h2 h3 h
  refine ⟨h', hiff.mpr ((bijective_mapQ_iff_stage _ _ _ h).mpr ⟨?_, ?_⟩)⟩
  · rintro ⟨v1, v2⟩ ⟨⟨u, z⟩, hu⟩
    exact ⟨(u, v2), Prod.ext (Prod.ext_iff.mp hu).1 rfl⟩
  · rintro ⟨w1, w2⟩
    obtain ⟨v2, rfl⟩ := hφ w2
    refine ⟨(w1, v2), (0, 0), ?_⟩
    exact Prod.ext (by simp) (by simp)

-- B2
theorem finiteModelInclusion_isSmoothEmbedding_stage
    {F : Type} [TopologicalSpace F] [MulAction ℂˣ F] [ContinuousSMul ℂˣ F]
    {e : ℕ} [ChartedSpace (Fin e → ℂ) F] [IsManifold 𝓘(ℂ, Fin e → ℂ) ω F]
    (hF : BorelStageComplexManifolds F e) {s t : ℕ} (hst : s ≤ t) :
    letI := (hF s).choose_spec.choose_spec.choose
    letI := (hF t).choose_spec.choose_spec.choose
    IsSmoothEmbedding 𝓘(ℂ, Fin (e + s) → ℂ) 𝓘(ℂ, Fin (e + t) → ℂ) ω
      (finiteModelInclusion F s t hst) := by
  letI := (hF s).choose
  letI := (hF s).choose_spec.choose
  letI := (hF s).choose_spec.choose_spec.choose
  letI := (hF s).choose_spec.choose_spec.choose_spec.1
  letI := (hF t).choose
  letI := (hF t).choose_spec.choose
  letI := (hF t).choose_spec.choose_spec.choose
  letI := (hF t).choose_spec.choose_spec.choose_spec.1
  have hn0 : (ω : ℕ∞ω) ≠ 0 := by simp
  have htrivF := (hF s).choose_spec.choose_spec.choose_spec.2
  have htrivT := (hF t).choose_spec.choose_spec.choose_spec.2
  have hcont : ContMDiff 𝓘(ℂ, Fin (e + s) → ℂ) 𝓘(ℂ, Fin (e + t) → ℂ) ω
      (finiteModelInclusion F s t hst) := contMDiff_finiteModelInclusion_stage hF hst
  let pad : (Fin s → ℂ) →L[ℂ] (Fin t → ℂ) :=
    Function.ExtendByZero.continuousLinearMap ℂ ℂ (Fin.castLE hst)
  have hpadinj : Function.Injective pad :=
    (Function.ExtendByZero.leftInverse_compRightL_continuousLinearMap
      ℂ ℂ _ (Fin.castLE_injective hst)).injective
  have hinj_stage : Function.Injective (finiteModelInclusion F s t hst) := by
    intro z z' hzz
    obtain ⟨⟨e1, a⟩, rfl⟩ := Quotient.exists_rep z
    obtain ⟨⟨e2, a'⟩, rfl⟩ := Quotient.exists_rep z'
    have hzz' := (finiteModelInclusion_mk F s t hst e1 a).symm.trans
      (hzz.trans (finiteModelInclusion_mk F s t hst e2 a'))
    obtain ⟨u, hu1, hu2⟩ := TauCeti.BalancedProduct.mk_eq_mk_iff.mp hzz'
    refine TauCeti.BalancedProduct.mk_eq_mk_iff.mpr ⟨u, Subtype.ext ?_, hu2⟩
    apply (Function.ExtendByZero.leftInverse_compRightL_continuousLinearMap
      ℂ ℂ _ (Fin.castLE_injective (Nat.add_le_add_right hst 1))).injective
    exact (map_smul (Function.ExtendByZero.continuousLinearMap ℂ ℂ
      (Fin.castLE (Nat.add_le_add_right hst 1))) (u : ℂ) e2.val).trans (congrArg Subtype.val hu1)
  have hinj_mfderiv : ∀ x : borelApproximation F s,
      Function.Injective (mfderiv 𝓘(ℂ, Fin (e + s) → ℂ) 𝓘(ℂ, Fin (e + t) → ℂ)
        (finiteModelInclusion F s t hst) x) := by
    intro x
    obtain ⟨i, p, hp⟩ := exists_borelAffineSection_eq F s x
    obtain ⟨w, y⟩ := p
    let sy : (Fin s → ℂ) × F → borelApproximation F s := affineSection F s i
    let sz : (Fin t → ℂ) × F → borelApproximation F t :=
      affineSection F t (Fin.castLE (Nat.add_le_add_right hst 1) i)
    have hp' : sy (w, y) = x := hp
    have hfun : (finiteModelInclusion F s t hst) ∘ sy = sz ∘ Prod.map pad (id : F → F) := by
      funext ⟨w, y⟩
      exact finiteModelInclusion_affineSection hst i w y
    have hsy_cont : ContMDiff (𝓘(ℂ, Fin s → ℂ).prod 𝓘(ℂ, Fin e → ℂ))
        𝓘(ℂ, Fin (e + s) → ℂ) ω sy := (htrivF i).contMDiff
    have hsz_cont : ContMDiff (𝓘(ℂ, Fin t → ℂ).prod 𝓘(ℂ, Fin e → ℂ))
        𝓘(ℂ, Fin (e + t) → ℂ) ω sz := (htrivT _).contMDiff
    obtain ⟨α, hα⟩ : ∃ q : TangentSpace (𝓘(ℂ, Fin s → ℂ).prod 𝓘(ℂ, Fin e → ℂ)) (w, y) ≃L[ℂ]
        TangentSpace 𝓘(ℂ, Fin (e + s) → ℂ) x, q.toContinuousLinearMap =
          mfderiv (𝓘(ℂ, Fin s → ℂ).prod 𝓘(ℂ, Fin e → ℂ)) 𝓘(ℂ, Fin (e + s) → ℂ) sy (w, y) :=
      exists_mfderiv_equiv_of_isLocalDiffeomorphAt (htrivF i (w, y))
    have hinj_sz : Function.Injective (mfderiv
        (𝓘(ℂ, Fin t → ℂ).prod 𝓘(ℂ, Fin e → ℂ)) 𝓘(ℂ, Fin (e + t) → ℂ) sz (pad w, y)) :=
      ((htrivT _ (pad w, y)).isDiffImmersionAt hn0).mfderiv_injective
    have hinj_prod : Function.Injective (mfderiv
        (𝓘(ℂ, Fin s → ℂ).prod 𝓘(ℂ, Fin e → ℂ)) (𝓘(ℂ, Fin t → ℂ).prod 𝓘(ℂ, Fin e → ℂ))
        (Prod.map pad (id : F → F)) (w, y)) := by
      rw [mfderiv_prodMap_pad_id_eq (e := e) pad pad.contMDiff w y]
      intro u u' h
      have h2 := Prod.ext_iff.mp h
      exact Prod.ext (hpadinj h2.1) h2.2
    have hconj := mfderiv_comp_conj_stage hsy_cont hsz_cont hcont
      (ContMDiff.prodMap pad.contMDiff contMDiff_id) hfun w y
    rw [hp', ← hα] at hconj
    intro u u' h
    obtain ⟨a, rfl⟩ := α.surjective u
    obtain ⟨a', rfl⟩ := α.surjective u'
    have ca := DFunLike.congr_fun hconj a
    have ca' := DFunLike.congr_fun hconj a'
    exact congrArg α ((hinj_sz.comp hinj_prod) (ca.trans (h.trans ca'.symm)))
  refine ⟨hcont.isImmersion_of_injective_mfderiv (by norm_num) hinj_mfderiv, ?_⟩
  have hclosed : IsClosedMap (finiteModelInclusion F s t hst) := by
    intro c hc
    exact (hc.isCompact.image hcont.continuous).isClosed
  exact (Topology.IsClosedEmbedding.of_continuous_injective_isClosedMap
    hcont.continuous hinj_stage hclosed).isEmbedding

-- B3
theorem finiteModelInclusion_mapQ_bijective_stage
    {F F' : Type} [TopologicalSpace F] [MulAction ℂˣ F] [ContinuousSMul ℂˣ F]
    [TopologicalSpace F'] [MulAction ℂˣ F'] [ContinuousSMul ℂˣ F']
    {d e : ℕ} [ChartedSpace (Fin d → ℂ) F] [ChartedSpace (Fin e → ℂ) F']
    [IsManifold 𝓘(ℂ, Fin d → ℂ) ω F] [IsManifold 𝓘(ℂ, Fin e → ℂ) ω F']
    (f : C(F, F')) (hf : ∀ (t : ℂˣ) (y : F), f (t • y) = t • f y)
    (hfC : ContMDiff 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ, Fin e → ℂ) ω f)
    (hsurj : ∀ y, Function.Surjective (mfderiv 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ, Fin e → ℂ) f y))
    (hF : BorelStageComplexManifolds F d) (hF' : BorelStageComplexManifolds F' e)
    {s t : ℕ} (hst : s ≤ t) (p : borelApproximation F s) :
    letI := (hF s).choose_spec.choose_spec.choose
    letI := (hF t).choose_spec.choose_spec.choose
    letI := (hF' s).choose_spec.choose_spec.choose
    letI := (hF' t).choose_spec.choose_spec.choose
    ∃ hcarry : LinearMap.range (mfderiv 𝓘(ℂ, Fin (d + s) → ℂ) 𝓘(ℂ, Fin (d + t) → ℂ)
        (finiteModelInclusion F s t hst) p).toLinearMap ≤
      (LinearMap.range (mfderiv 𝓘(ℂ, Fin (e + s) → ℂ) 𝓘(ℂ, Fin (e + t) → ℂ)
        (finiteModelInclusion F' s t hst) (borelApproximationMap f hf s p)).toLinearMap).comap
        (mfderiv 𝓘(ℂ, Fin (d + t) → ℂ) 𝓘(ℂ, Fin (e + t) → ℂ)
          (borelApproximationMap f hf t) (finiteModelInclusion F s t hst p)).toLinearMap,
    Function.Bijective ((LinearMap.range (mfderiv 𝓘(ℂ, Fin (d + s) → ℂ) 𝓘(ℂ, Fin (d + t) → ℂ)
        (finiteModelInclusion F s t hst) p).toLinearMap).mapQ
      (LinearMap.range (mfderiv 𝓘(ℂ, Fin (e + s) → ℂ) 𝓘(ℂ, Fin (e + t) → ℂ)
        (finiteModelInclusion F' s t hst) (borelApproximationMap f hf s p)).toLinearMap)
      (mfderiv 𝓘(ℂ, Fin (d + t) → ℂ) 𝓘(ℂ, Fin (e + t) → ℂ)
          (borelApproximationMap f hf t) (finiteModelInclusion F s t hst p)).toLinearMap
      hcarry) := by
  letI := (hF s).choose_spec.choose_spec.choose
  letI := (hF t).choose_spec.choose_spec.choose
  letI := (hF' s).choose_spec.choose_spec.choose
  letI := (hF' t).choose_spec.choose_spec.choose
  letI := (hF s).choose_spec.choose_spec.choose_spec.1
  letI := (hF t).choose_spec.choose_spec.choose_spec.1
  letI := (hF' s).choose_spec.choose_spec.choose_spec.1
  letI := (hF' t).choose_spec.choose_spec.choose_spec.1
  have hn0 : (ω : ℕ∞ω) ≠ 0 := by simp
  have htriv_s_F := (hF s).choose_spec.choose_spec.choose_spec.2
  have htriv_t_F := (hF t).choose_spec.choose_spec.choose_spec.2
  have htriv_s_F' := (hF' s).choose_spec.choose_spec.choose_spec.2
  have htriv_t_F' := (hF' t).choose_spec.choose_spec.choose_spec.2
  obtain ⟨i, pp, hp⟩ := exists_borelAffineSection_eq F s p
  obtain ⟨w, y⟩ := pp
  let sy_s : (Fin s → ℂ) × F → borelApproximation F s := affineSection F s i
  let sy_t : (Fin t → ℂ) × F → borelApproximation F t :=
    affineSection F t (Fin.castLE (Nat.add_le_add_right hst 1) i)
  let sy_s' : (Fin s → ℂ) × F' → borelApproximation F' s := affineSection F' s i
  let sy_t' : (Fin t → ℂ) × F' → borelApproximation F' t :=
    affineSection F' t (Fin.castLE (Nat.add_le_add_right hst 1) i)
  have hp' : sy_s (w, y) = p := hp
  let hpad : (Fin s → ℂ) →L[ℂ] (Fin t → ℂ) :=
    Function.ExtendByZero.continuousLinearMap ℂ ℂ (Fin.castLE hst)
  have hstage_s_fun : (borelApproximationMap f hf s) ∘ sy_s =
      sy_s' ∘ Prod.map (id : (Fin s → ℂ) → (Fin s → ℂ)) f := by
    funext ⟨w, y⟩
    show borelApproximationMap f hf s (affineSection F s i (w, y)) =
      affineSection F' s i (w, f y)
    dsimp only
    exact borelApproximationMap_mk f hf s _ y
  have hstage_t_fun : (borelApproximationMap f hf t) ∘ sy_t =
      sy_t' ∘ Prod.map (id : (Fin t → ℂ) → (Fin t → ℂ)) f := by
    funext ⟨w, y⟩
    show borelApproximationMap f hf t
        (affineSection F t (Fin.castLE (Nat.add_le_add_right hst 1) i) (w, y)) =
      affineSection F' t (Fin.castLE (Nat.add_le_add_right hst 1) i) (w, f y)
    dsimp only
    exact borelApproximationMap_mk f hf t _ y
  have hincl_F_fun : (finiteModelInclusion F s t hst) ∘ sy_s =
      sy_t ∘ Prod.map hpad (id : F → F) := by
    funext ⟨w, y⟩
    show finiteModelInclusion F s t hst (affineSection F s i (w, y)) =
      affineSection F t (Fin.castLE (Nat.add_le_add_right hst 1) i) (hpad w, y)
    exact finiteModelInclusion_affineSection hst i w y
  have hincl_F'_fun : (finiteModelInclusion F' s t hst) ∘ sy_s' =
      sy_t' ∘ Prod.map hpad (id : F' → F') := by
    funext ⟨w, y⟩
    show finiteModelInclusion F' s t hst (affineSection F' s i (w, y)) =
      affineSection F' t (Fin.castLE (Nat.add_le_add_right hst 1) i) (hpad w, y)
    exact finiteModelInclusion_affineSection hst i w y
  have hpt_s : (borelApproximationMap f hf s) p = sy_s' (w, f y) := by
    rw [← hp']
    exact congrFun hstage_s_fun (w, y)
  have hpt_incl : finiteModelInclusion F s t hst p = sy_t (hpad w, y) := by
    rw [← hp']
    exact congrFun hincl_F_fun (w, y)
  have hpt_t : (borelApproximationMap f hf t) (finiteModelInclusion F s t hst p) =
      sy_t' (hpad w, f y) := by
    rw [hpt_incl]
    exact congrFun hstage_t_fun (hpad w, y)
  have hpt_incl' : (finiteModelInclusion F' s t hst) (borelApproximationMap f hf s p) =
      sy_t' (hpad w, f y) := by
    rw [hpt_s]
    exact congrFun hincl_F'_fun (w, f y)
  have hcont_s : ContMDiff 𝓘(ℂ, Fin (d + s) → ℂ) 𝓘(ℂ, Fin (e + s) → ℂ) ω
      (borelApproximationMap f hf s) :=
    contMDiff_borelApproximationMap_stage_of_contMDiff f hf hfC s
      htriv_s_F htriv_s_F'
  have hcont_t : ContMDiff 𝓘(ℂ, Fin (d + t) → ℂ) 𝓘(ℂ, Fin (e + t) → ℂ) ω
      (borelApproximationMap f hf t) :=
    contMDiff_borelApproximationMap_stage_of_contMDiff f hf hfC t
      htriv_t_F htriv_t_F'
  have hincl_cont : ContMDiff 𝓘(ℂ, Fin (e + s) → ℂ) 𝓘(ℂ, Fin (e + t) → ℂ) ω
      (finiteModelInclusion F' s t hst) :=
    contMDiff_finiteModelInclusion_stage hF' hst
  have hsy_s_cont : ContMDiff (𝓘(ℂ, Fin s → ℂ).prod 𝓘(ℂ, Fin d → ℂ))
      𝓘(ℂ, Fin (d + s) → ℂ) ω sy_s := (htriv_s_F i).contMDiff
  have hsy_t_cont : ContMDiff (𝓘(ℂ, Fin t → ℂ).prod 𝓘(ℂ, Fin d → ℂ))
      𝓘(ℂ, Fin (d + t) → ℂ) ω sy_t := (htriv_t_F _).contMDiff
  have hsy_s'_cont : ContMDiff (𝓘(ℂ, Fin s → ℂ).prod 𝓘(ℂ, Fin e → ℂ))
      𝓘(ℂ, Fin (e + s) → ℂ) ω sy_s' := (htriv_s_F' i).contMDiff
  have hsy_t'_cont : ContMDiff (𝓘(ℂ, Fin t → ℂ).prod 𝓘(ℂ, Fin e → ℂ))
      𝓘(ℂ, Fin (e + t) → ℂ) ω sy_t' := (htriv_t_F' _).contMDiff
  have hincl_cont_F : ContMDiff 𝓘(ℂ, Fin (d + s) → ℂ) 𝓘(ℂ, Fin (d + t) → ℂ) ω
      (finiteModelInclusion F s t hst) := contMDiff_finiteModelInclusion_stage hF hst
  have hpad_cont_F : ContMDiff (𝓘(ℂ, Fin s → ℂ).prod 𝓘(ℂ, Fin d → ℂ))
      (𝓘(ℂ, Fin t → ℂ).prod 𝓘(ℂ, Fin d → ℂ)) ω (Prod.map hpad (id : F → F)) :=
    ContMDiff.prodMap hpad.contMDiff contMDiff_id
  have hpad_cont : ContMDiff (𝓘(ℂ, Fin s → ℂ).prod 𝓘(ℂ, Fin e → ℂ))
      (𝓘(ℂ, Fin t → ℂ).prod 𝓘(ℂ, Fin e → ℂ)) ω (Prod.map hpad (id : F' → F')) :=
    ContMDiff.prodMap hpad.contMDiff contMDiff_id
  obtain ⟨αs, hαs⟩ : ∃ equiv : TangentSpace (𝓘(ℂ, Fin s → ℂ).prod 𝓘(ℂ, Fin d → ℂ)) (w, y) ≃L[ℂ]
      TangentSpace 𝓘(ℂ, Fin (d + s) → ℂ) p,
      equiv.toContinuousLinearMap =
        mfderiv (𝓘(ℂ, Fin s → ℂ).prod 𝓘(ℂ, Fin d → ℂ)) 𝓘(ℂ, Fin (d + s) → ℂ) sy_s (w, y) :=
    exists_mfderiv_equiv_of_isLocalDiffeomorphAt (htriv_s_F i (w, y))
  obtain ⟨βs, hβs⟩ : ∃ equiv : TangentSpace (𝓘(ℂ, Fin s → ℂ).prod 𝓘(ℂ, Fin e → ℂ)) (w, f y) ≃L[ℂ]
      TangentSpace 𝓘(ℂ, Fin (e + s) → ℂ) (borelApproximationMap f hf s p),
      equiv.toContinuousLinearMap =
        mfderiv (𝓘(ℂ, Fin s → ℂ).prod 𝓘(ℂ, Fin e → ℂ)) 𝓘(ℂ, Fin (e + s) → ℂ) sy_s' (w, f y) :=
    exists_mfderiv_equiv_of_isLocalDiffeomorphAt (htriv_s_F' i (w, f y))
  obtain ⟨αt, hαt⟩ : ∃ equiv : TangentSpace (𝓘(ℂ, Fin t → ℂ).prod 𝓘(ℂ, Fin d → ℂ)) (hpad w, y) ≃L[ℂ]
      TangentSpace 𝓘(ℂ, Fin (d + t) → ℂ) (finiteModelInclusion F s t hst p),
      equiv.toContinuousLinearMap =
        mfderiv (𝓘(ℂ, Fin t → ℂ).prod 𝓘(ℂ, Fin d → ℂ)) 𝓘(ℂ, Fin (d + t) → ℂ) sy_t (hpad w, y) :=
    exists_mfderiv_equiv_of_isLocalDiffeomorphAt (htriv_t_F _ (hpad w, y))
  obtain ⟨βt, hβt⟩ : ∃ equiv : TangentSpace (𝓘(ℂ, Fin t → ℂ).prod 𝓘(ℂ, Fin e → ℂ)) (hpad w, f y) ≃L[ℂ]
      TangentSpace 𝓘(ℂ, Fin (e + t) → ℂ)
        (finiteModelInclusion F' s t hst (borelApproximationMap f hf s p)),
      equiv.toContinuousLinearMap =
        mfderiv (𝓘(ℂ, Fin t → ℂ).prod 𝓘(ℂ, Fin e → ℂ)) 𝓘(ℂ, Fin (e + t) → ℂ) sy_t' (hpad w, f y) :=
    exists_mfderiv_equiv_of_isLocalDiffeomorphAt (htriv_t_F' _ (hpad w, f y))
  have h1eq : αt.toContinuousLinearMap.comp
        (mfderiv (𝓘(ℂ, Fin s → ℂ).prod 𝓘(ℂ, Fin d → ℂ))
          (𝓘(ℂ, Fin t → ℂ).prod 𝓘(ℂ, Fin d → ℂ)) (Prod.map hpad (id : F → F)) (w, y)) =
      (mfderiv 𝓘(ℂ, Fin (d + s) → ℂ) 𝓘(ℂ, Fin (d + t) → ℂ)
        (finiteModelInclusion F s t hst) p).comp αs.toContinuousLinearMap := by
    rw [hαt, hαs]
    have hconj := mfderiv_comp_conj_stage hsy_s_cont hsy_t_cont hincl_cont_F
      hpad_cont_F hincl_F_fun w y
    rw [hp'] at hconj
    exact hconj
  have h2eq : βt.toContinuousLinearMap.comp
        (mfderiv (𝓘(ℂ, Fin s → ℂ).prod 𝓘(ℂ, Fin e → ℂ))
          (𝓘(ℂ, Fin t → ℂ).prod 𝓘(ℂ, Fin e → ℂ)) (Prod.map hpad (id : F' → F')) (w, f y)) =
      (mfderiv 𝓘(ℂ, Fin (e + s) → ℂ) 𝓘(ℂ, Fin (e + t) → ℂ)
        (finiteModelInclusion F' s t hst) (borelApproximationMap f hf s p)).comp
        βs.toContinuousLinearMap := by
    rw [hβt, hβs]
    have hconj := mfderiv_comp_conj_stage hsy_s'_cont hsy_t'_cont hincl_cont
      hpad_cont hincl_F'_fun w (f y)
    rw [← hpt_s] at hconj
    exact hconj
  have h3eq : βt.toContinuousLinearMap.comp
        (mfderiv (𝓘(ℂ, Fin t → ℂ).prod 𝓘(ℂ, Fin d → ℂ))
          (𝓘(ℂ, Fin t → ℂ).prod 𝓘(ℂ, Fin e → ℂ))
          (Prod.map (id : (Fin t → ℂ) → (Fin t → ℂ)) f) (hpad w, y)) =
      (mfderiv 𝓘(ℂ, Fin (d + t) → ℂ) 𝓘(ℂ, Fin (e + t) → ℂ)
        (borelApproximationMap f hf t) (finiteModelInclusion F s t hst p)).comp
        αt.toContinuousLinearMap := by
    rw [hβt, hαt]
    have hconj := mfderiv_comp_conj_stage hsy_t_cont hsy_t'_cont hcont_t
      (ContMDiff.prodMap contMDiff_id hfC) hstage_t_fun (hpad w) y
    rw [← hpt_incl] at hconj
    exact hconj
  have eA := mfderiv_prodMap_pad_id_eq (e := d) hpad hpad.contMDiff w y
  have eB := mfderiv_prodMap_id_eq f hfC (hpad w) y
  have eC := mfderiv_prodMap_pad_id_eq (e := e) hpad hpad.contMDiff w (f y)
  exact normal_square_bijective hpad
    (mfderiv 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ, Fin e → ℂ) f y) (hsurj y)
    _ _ _ αs αt βt βs (eA ▸ h1eq) (eB ▸ h3eq) (eC ▸ h2eq)


end Geometry

end HodgeAtoms
