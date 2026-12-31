module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.finite_borel_complex_gysin
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_public.borelApproximationMap
public import Mathlib.Geometry.Manifold.SmoothEmbedding
import HodgeAtoms.Nodes.«def».iritani.finite_borel_complex_gysin.stage_affine_section
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_public.borelApproximationMap.api
import TauCeti.Geometry.Manifold.Immersion.Differential
import TauCeti.Geometry.Manifold.Immersion.NormalSpace.Basic
import Mathlib.Geometry.Manifold.ImmersionDiff

public section

open CategoryTheory Manifold Bundle
open scoped Manifold ContDiff Topology

namespace HodgeAtoms

set_option quotPrecheck false

local notation "affineSection" => fun (Y : Type) [TopologicalSpace Y] [MulAction ℂˣ Y]
    [ContinuousSMul ℂˣ Y] (s : ℕ) (i : Fin (s + 1)) (p : (Fin s → ℂ) × Y) =>
  let v : Fin (s + 1) → ℂ := i.insertNth 1 p.1
  (TauCeti.BalancedProduct.mk ℂˣ (E := {v : Fin (s + 1) → ℂ // v ≠ 0})
    ⟨v, by
      change v ≠ 0
      intro h
      have hz := congrFun h i
      simp [v] at hz⟩ p.2 : borelApproximation Y s)

/-- The stage map induced by a holomorphic smooth embedding which is equivariant is a
holomorphic smooth embedding for any finite Borel stage complex manifold structures on
source and target (the trivializations in those structures are local biholomorphisms from
the product manifolds). -/
theorem borelApproximationMap_isSmoothEmbedding_stage
    {F F' : Type} [TopologicalSpace F] [MulAction ℂˣ F] [ContinuousSMul ℂˣ F]
    [TopologicalSpace F'] [MulAction ℂˣ F'] [ContinuousSMul ℂˣ F']
    {d e : ℕ} [ChartedSpace (Fin d → ℂ) F] [ChartedSpace (Fin e → ℂ) F']
    [IsManifold 𝓘(ℂ, Fin d → ℂ) ω F] [IsManifold 𝓘(ℂ, Fin e → ℂ) ω F']
    (f : C(F, F')) (hf : ∀ (t : ℂˣ) (y : F), f (t • y) = t • f y)
    (hfemb : Manifold.IsSmoothEmbedding 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ, Fin e → ℂ) ω f)
    (hF : BorelStageComplexManifolds F d) (hF' : BorelStageComplexManifolds F' e)
    (s : ℕ) :
    letI := (hF s).choose
    letI := (hF s).choose_spec.choose
    letI := (hF s).choose_spec.choose_spec.choose
    letI := (hF s).choose_spec.choose_spec.choose_spec.1
    letI := (hF' s).choose
    letI := (hF' s).choose_spec.choose
    letI := (hF' s).choose_spec.choose_spec.choose
    letI := (hF' s).choose_spec.choose_spec.choose_spec.1
    Manifold.IsSmoothEmbedding 𝓘(ℂ, Fin (d + s) → ℂ) 𝓘(ℂ, Fin (e + s) → ℂ) ω
      (borelApproximationMap f hf s) := by
  letI := (hF s).choose
  letI := (hF s).choose_spec.choose
  letI := (hF s).choose_spec.choose_spec.choose
  letI := (hF s).choose_spec.choose_spec.choose_spec.1
  letI := (hF' s).choose
  letI := (hF' s).choose_spec.choose
  letI := (hF' s).choose_spec.choose_spec.choose
  letI := (hF' s).choose_spec.choose_spec.choose_spec.1
  have hn0 : (ω : ℕ∞ω) ≠ 0 := by simp
  have htrivF := (hF s).choose_spec.choose_spec.choose_spec.2
  have htrivF' := (hF' s).choose_spec.choose_spec.choose_spec.2
  have hcont : ContMDiff 𝓘(ℂ, Fin (d + s) → ℂ) 𝓘(ℂ, Fin (e + s) → ℂ) ω
      (borelApproximationMap f hf s) :=
    contMDiff_borelApproximationMap_stage_of_contMDiff f hf hfemb.contMDiff s htrivF htrivF'
  have hinj_stage : Function.Injective (borelApproximationMap f hf s) := by
    intro z z' hzz
    obtain ⟨⟨e1, a⟩, rfl⟩ := Quotient.exists_rep z
    obtain ⟨⟨e2, a'⟩, rfl⟩ := Quotient.exists_rep z'
    rw [borelApproximationMap_mk, borelApproximationMap_mk] at hzz
    obtain ⟨t, ht1, ht2⟩ := TauCeti.BalancedProduct.mk_eq_mk_iff.mp hzz
    have hta : t • a' = a :=
      hfemb.isEmbedding.injective (by rw [hf t a', ht2])
    exact TauCeti.BalancedProduct.mk_eq_mk_iff.mpr ⟨t, ht1, hta⟩
  have hinj_mfderiv : ∀ x : borelApproximation F s,
      Function.Injective (mfderiv 𝓘(ℂ, Fin (d + s) → ℂ) 𝓘(ℂ, Fin (e + s) → ℂ)
        (borelApproximationMap f hf s) x) := by
    intro x
    obtain ⟨i, p, hp⟩ := exists_borelAffineSection_eq F s x
    obtain ⟨w, y⟩ := p
    let sy : (Fin s → ℂ) × F → borelApproximation F s := affineSection F s i
    let sz : (Fin s → ℂ) × F' → borelApproximation F' s := affineSection F' s i
    have hp' : sy (w, y) = x := hp
    have hfun : (borelApproximationMap f hf s) ∘ sy =
        sz ∘ Prod.map (id : (Fin s → ℂ) → (Fin s → ℂ)) f := by
      funext ⟨w, y⟩
      show borelApproximationMap f hf s (affineSection F s i (w, y)) =
        affineSection F' s i (w, f y)
      dsimp only
      exact borelApproximationMap_mk f hf s _ y
    have hsy_cont : ContMDiff (𝓘(ℂ, Fin s → ℂ).prod 𝓘(ℂ, Fin d → ℂ))
        𝓘(ℂ, Fin (d + s) → ℂ) ω sy := (htrivF i).contMDiff
    have hsz_cont : ContMDiff (𝓘(ℂ, Fin s → ℂ).prod 𝓘(ℂ, Fin e → ℂ))
        𝓘(ℂ, Fin (e + s) → ℂ) ω sz := (htrivF' i).contMDiff
    have e1 := mfderiv_comp (w, y) (hcont.mdifferentiableAt hn0)
      (hsy_cont.mdifferentiableAt hn0)
    have e2 := mfderiv_comp (w, y) (hsz_cont.mdifferentiableAt hn0)
      (MDifferentiableAt.prodMap mdifferentiableAt_id (hfemb.contMDiff.mdifferentiableAt hn0))
    rw [hfun] at e1
    have hy_at : IsLocalDiffeomorphAt (𝓘(ℂ, Fin s → ℂ).prod 𝓘(ℂ, Fin d → ℂ))
        𝓘(ℂ, Fin (d + s) → ℂ) ω sy (w, y) := htrivF i (w, y)
    have hinv_cont : ContMDiffAt 𝓘(ℂ, Fin (d + s) → ℂ)
        (𝓘(ℂ, Fin s → ℂ).prod 𝓘(ℂ, Fin d → ℂ)) ω hy_at.localInverse x := by
      have h := hy_at.contMDiffAt_localInverse
      rwa [hp'] at h
    have heq_right : (sy ∘ hy_at.localInverse) =ᶠ[𝓝 x] id := by
      have h := hy_at.localInverse_eventuallyEq_right
      rwa [hp'] at h
    have hinv_x : hy_at.localInverse x = (w, y) := by
      have h2 := hy_at.localInverse_eventuallyEq_left.eq_of_nhds
      simp only [Function.comp_apply, id_eq] at h2
      rw [hp'] at h2
      exact h2
    have hcomp_id : (mfderiv (𝓘(ℂ, Fin s → ℂ).prod 𝓘(ℂ, Fin d → ℂ))
          𝓘(ℂ, Fin (d + s) → ℂ) sy (w, y)).comp
        (mfderiv 𝓘(ℂ, Fin (d + s) → ℂ)
          (𝓘(ℂ, Fin s → ℂ).prod 𝓘(ℂ, Fin d → ℂ)) hy_at.localInverse x) =
      ContinuousLinearMap.id ℂ (TangentSpace 𝓘(ℂ, Fin (d + s) → ℂ) x) := by
      have h1 := mfderiv_comp x (hsy_cont.mdifferentiableAt hn0)
        (hinv_cont.mdifferentiableAt hn0)
      rw [hinv_x, heq_right.mfderiv_eq, mfderiv_id] at h1
      exact h1.symm
    have hsurj : Function.Surjective (mfderiv (𝓘(ℂ, Fin s → ℂ).prod 𝓘(ℂ, Fin d → ℂ))
        𝓘(ℂ, Fin (d + s) → ℂ) sy (w, y)) := by
      intro v
      refine ⟨mfderiv 𝓘(ℂ, Fin (d + s) → ℂ)
        (𝓘(ℂ, Fin s → ℂ).prod 𝓘(ℂ, Fin d → ℂ)) hy_at.localInverse x v, ?_⟩
      have h := DFunLike.congr_fun hcomp_id v
      rw [hp'] at h
      exact h
    have hinj_sz : Function.Injective (mfderiv
        (𝓘(ℂ, Fin s → ℂ).prod 𝓘(ℂ, Fin e → ℂ)) 𝓘(ℂ, Fin (e + s) → ℂ) sz (w, f y)) :=
      ((htrivF' i (w, f y)).isDiffImmersionAt hn0).mfderiv_injective
    have hinj_prod : Function.Injective (mfderiv
        (𝓘(ℂ, Fin s → ℂ).prod 𝓘(ℂ, Fin d → ℂ))
        (𝓘(ℂ, Fin s → ℂ).prod 𝓘(ℂ, Fin e → ℂ))
        (Prod.map (id : (Fin s → ℂ) → (Fin s → ℂ)) f) (w, y)) := by
      have hprod : mfderiv (𝓘(ℂ, Fin s → ℂ).prod 𝓘(ℂ, Fin d → ℂ))
            (𝓘(ℂ, Fin s → ℂ).prod 𝓘(ℂ, Fin e → ℂ))
            (Prod.map (id : (Fin s → ℂ) → (Fin s → ℂ)) f) (w, y) =
          (ContinuousLinearMap.id ℂ (TangentSpace 𝓘(ℂ, Fin s → ℂ) w)).prodMap
            (mfderiv 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ, Fin e → ℂ) f y) := by
        rw [mfderiv_prodMap mdifferentiableAt_id (hfemb.contMDiff.mdifferentiableAt hn0),
          mfderiv_id]
      rw [hprod]
      intro u u' h
      obtain ⟨a, b⟩ := u
      obtain ⟨a', b'⟩ := u'
      have h2 := Prod.ext_iff.mp h
      exact Prod.ext h2.1 (hfemb.isImmersion.mfderiv_injective hn0 y h2.2)
    intro u u' h
    obtain ⟨a, rfl⟩ := hsurj u
    obtain ⟨a', rfl⟩ := hsurj u'
    have h2 : mfderiv (𝓘(ℂ, Fin s → ℂ).prod 𝓘(ℂ, Fin e → ℂ)) 𝓘(ℂ, Fin (e + s) → ℂ)
          sz (w, f y)
          (mfderiv (𝓘(ℂ, Fin s → ℂ).prod 𝓘(ℂ, Fin d → ℂ))
            (𝓘(ℂ, Fin s → ℂ).prod 𝓘(ℂ, Fin e → ℂ))
            (Prod.map (id : (Fin s → ℂ) → (Fin s → ℂ)) f) (w, y) a) =
      mfderiv (𝓘(ℂ, Fin s → ℂ).prod 𝓘(ℂ, Fin e → ℂ)) 𝓘(ℂ, Fin (e + s) → ℂ)
          sz (w, f y)
          (mfderiv (𝓘(ℂ, Fin s → ℂ).prod 𝓘(ℂ, Fin d → ℂ))
            (𝓘(ℂ, Fin s → ℂ).prod 𝓘(ℂ, Fin e → ℂ))
            (Prod.map (id : (Fin s → ℂ) → (Fin s → ℂ)) f) (w, y) a') := by
      have ca := DFunLike.congr_fun (e1.symm.trans e2) a
      have ca' := DFunLike.congr_fun (e1.symm.trans e2) a'
      simp only [ContinuousLinearMap.comp_apply, Prod.map_apply] at ca ca'
      rw [hp'] at ca ca'
      exact ca.symm.trans (h.trans ca')
    have haa : a = a' := (hinj_sz.comp hinj_prod) h2
    rw [haa]
  refine ⟨hcont.isImmersion_of_injective_mfderiv (by norm_num) hinj_mfderiv, ?_⟩
  have hclosed : IsClosedMap (borelApproximationMap f hf s) := by
    intro t ht
    exact (ht.isCompact.image hcont.continuous).isClosed
  exact (Topology.IsClosedEmbedding.of_continuous_injective_isClosedMap
    hcont.continuous hinj_stage hclosed).isEmbedding

end HodgeAtoms
