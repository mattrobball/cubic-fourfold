module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Geometry.Manifold.Diffeomorph
public import Mathlib.Geometry.Manifold.VectorBundle.Tangent
public import Mathlib.Geometry.Manifold.MFDeriv.Basic
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions
import SymplecticGeometry.Geometry.Manifold.Submersion.ParallelTransport.Smooth
import HodgeAtoms.Nodes.ROOT.nonempty.general_exists.transport.graph_connection

public section

open TauCeti Set
open scoped Manifold ContDiff Topology

namespace HodgeAtoms

variable {E EM HM M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup EM] [NormedSpace ℝ EM] [FiniteDimensional ℝ EM] [TopologicalSpace HM]
  {I : ModelWithCorners ℝ EM HM} [I.Boundaryless] [TopologicalSpace M] [ChartedSpace HM M]
  [IsManifold I ∞ M] [IsManifold I 1 M] [T2Space M] [CompactSpace M]

/-- **Transport along segments.** Let `M` be a compact manifold and `A (e, p) : E → T_p M` linear
maps such that `(e, p) ↦ A (e, p) v` is a smooth map to the tangent bundle for every `v`. There
are a smooth map `Φ : E × M → M` and a ball around `a₀` such that for `a` in this ball `Φ (a, ·)` is
a diffeomorphism, and `Φ (a, p)` is the value at time `1` of a curve `c` that starts at `p` and has
velocity `A (a₀ + s (a - a₀), c s) (a - a₀)` at every time `s`. Moreover the derivative of
`t ↦ Φ (a₀ + t v, p)` at `0` is `A (a₀, p) v`. -/
@[blueprint "nl_transport_family"]
theorem exists_transport_family (A : (q : E × M) → E →ₗ[ℝ] TangentSpace I q.2)
    (hA : ∀ v : E, ContMDiff (𝓘(ℝ, E).prod I) I.tangent ∞
      (fun q : E × M => (⟨q.2, A q v⟩ : TangentBundle I M))) (a₀ : E) :
    ∃ Φ : E × M → M, ContMDiff (𝓘(ℝ, E).prod I) I ∞ Φ ∧
      (∀ (v : E) (p : M), mfderiv 𝓘(ℝ, ℝ) I (fun t : ℝ => Φ (a₀ + t • v, p)) 0 (1 : ℝ) =
        A (a₀, p) v) ∧
      (∀ p : M, Φ (a₀, p) = p) ∧
      ∃ r > 0, ∀ a ∈ Metric.ball a₀ r,
        (∃ Ψ : M ≃ₘ^∞⟮I, I⟯ M, ∀ p, Ψ p = Φ (a, p)) ∧
        ∀ p : M, ∃ c : ℝ → M, ContMDiff 𝓘(ℝ, ℝ) I ∞ c ∧ c 0 = p ∧ c 1 = Φ (a, p) ∧
          ∀ s : ℝ, mfderiv 𝓘(ℝ, ℝ) I c s (1 : ℝ) = A (a₀ + s • (a - a₀), c s) (a - a₀) := by
  have hD := isEhresmannConnection_graph A hA
  have hf : ContMDiff (𝓘(ℝ, E).prod I) 𝓘(ℝ, E) ((⊤ : ℕ∞) + 1) (Prod.fst : E × M → E) :=
    contMDiff_fst
  have hf2 : ContMDiff (𝓘(ℝ, E).prod I) 𝓘(ℝ, E) 2 (Prod.fst : E × M → E) := contMDiff_fst
  have hfp : IsProperMap (Prod.fst : E × M → E) := isProperMap_fst_of_compactSpace
  have hline (v : E) {n : WithTop ℕ∞} : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, E) n (fun u : ℝ => a₀ + u • v) :=
    contMDiff_const.add (contMDiff_id.smul contMDiff_const)
  -- horizontal curves over the lines through `a₀`, and the transport along all shorter segments
  have hcurve (v : E) (p : M) : ∃ c : ℝ → M, ContMDiff 𝓘(ℝ, ℝ) I ∞ c ∧ c 0 = p ∧
      (∀ s : ℝ, mfderiv 𝓘(ℝ, ℝ) I c s (1 : ℝ) = A (a₀ + s • v, c s) v) ∧
      ∀ t : ℝ, hD.parallelTransport (fun u : ℝ => a₀ + u • (t • v)) 0 1 (a₀, p) =
        (a₀ + t • v, c t) := by
    obtain ⟨c, hc, hh, hγ, h0⟩ := hD.exists_isHorizontalMap_lift (n := ⊤) le_top hf hfp
      (hline v) (s := 0) (x := (a₀, p)) (by simp)
    have hcd : MDifferentiable 𝓘(ℝ, ℝ) (𝓘(ℝ, E).prod I) c := hc.mdifferentiable (by simp)
    have h1 (s : ℝ) : (c s).1 = a₀ + s • v := congrFun hγ s
    have hcs (s : ℝ) : c s = (a₀ + s • v, (c s).2) := Prod.ext (h1 s) rfl
    refine ⟨fun s => (c s).2, contMDiff_snd.comp hc, congrArg Prod.snd h0, fun s => ?_, fun t => ?_⟩
    · have hmem : mfderiv 𝓘(ℝ, ℝ) (𝓘(ℝ, E).prod I) c s (1 : ℝ) ∈ (A (c s)).graph :=
        hh.mfderiv_mem s (1 : ℝ)
      have hfst : (mfderiv 𝓘(ℝ, ℝ) (𝓘(ℝ, E).prod I) c s (1 : ℝ)).1 = v := by
        have hcomp : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (Prod.fst ∘ c) s =
            (mfderiv (𝓘(ℝ, E).prod I) 𝓘(ℝ, E) Prod.fst (c s)).comp
              (mfderiv 𝓘(ℝ, ℝ) (𝓘(ℝ, E).prod I) c s) :=
          mfderiv_comp s mdifferentiableAt_fst (hcd s)
        rw [mfderiv_fst, hγ, mfderiv_eq_fderiv] at hcomp
        have hd : HasDerivAt (fun u : ℝ => a₀ + u • v) v s := by
          simpa using ((hasDerivAt_id s).smul_const v).const_add a₀
        have h6 : fderiv ℝ (fun u : ℝ => a₀ + u • v) s (1 : ℝ) = v :=
          fderiv_apply_one_eq_deriv.trans hd.deriv
        exact (congrArg (fun L => L (1 : ℝ)) hcomp).symm.trans h6
      have hsnd : mfderiv 𝓘(ℝ, ℝ) I (fun s => (c s).2) s (1 : ℝ) =
          (mfderiv 𝓘(ℝ, ℝ) (𝓘(ℝ, E).prod I) c s (1 : ℝ)).2 := by
        have hcomp : mfderiv 𝓘(ℝ, ℝ) I (Prod.snd ∘ c) s =
            (mfderiv (𝓘(ℝ, E).prod I) I Prod.snd (c s)).comp
              (mfderiv 𝓘(ℝ, ℝ) (𝓘(ℝ, E).prod I) c s) :=
          mfderiv_comp s mdifferentiableAt_snd (hcd s)
        rw [mfderiv_snd] at hcomp
        exact congrArg (fun L => L (1 : ℝ)) hcomp
      have hg := (LinearMap.mem_graph_iff (A (c s)) _).mp hmem
      rw [hsnd, hg, hfst, ← hcs s]
    · have hm : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ (fun u : ℝ => u * t) :=
        contMDiff_id.mul contMDiff_const
      have hh' := hh.comp (g := fun u : ℝ => u * t) (K := 𝓘(ℝ, ℝ))
        (fun u => hm.mdifferentiable (by simp) u) (fun u => hcd _)
      have key := hD.parallelTransport_eq_of_comp_eq (by simp) hf2 (hline (t • v))
        ((hc.comp hm).mdifferentiable (by simp)) hh' (by
          funext u
          simp only [Function.comp_apply]
          rw [h1, mul_smul]) 0 1
      simp only [Function.comp_apply, zero_mul, one_mul, h0] at key
      rw [key]
      exact hcs t
  let Γ : E × ℝ → E := fun q => a₀ + q.2 • (q.1 - a₀)
  have hΓ : ContMDiff (𝓘(ℝ, E).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, E) ((⊤ : ℕ∞) + 1) Γ :=
    contMDiff_const.add (contMDiff_snd.smul (contMDiff_fst.sub contMDiff_const))
  obtain ⟨U, hU, Ψ, hΨ, hEq⟩ :=
    hD.exists_contMDiff_parallelTransport_param (n := ⊤) le_top hf hfp hΓ 0 1 a₀
  have hΦ (a : E) (ha : a ∈ U) (p : M) : Ψ (a, (a₀, p)) =
      hD.parallelTransport (fun u : ℝ => a₀ + u • (a - a₀)) 0 1 (a₀, p) :=
    hEq a ha (by simp [Γ])
  refine ⟨fun q => (Ψ (q.1, (a₀, q.2))).2, contMDiff_snd.comp (hΨ.comp
    (contMDiff_fst.prodMk (contMDiff_const.prodMk contMDiff_snd))), fun v p => ?_, fun p => ?_, ?_⟩
  · obtain ⟨c, hc, h0, hd, ht⟩ := hcurve v p
    have hev : (fun t : ℝ => (Ψ (a₀ + t • v, (a₀, p))).2) =ᶠ[𝓝 0] c := by
      have hcont : ContinuousAt (fun t : ℝ => a₀ + t • v) 0 := by fun_prop
      filter_upwards [hcont.preimage_mem_nhds (by simpa using hU)] with t htU
      rw [hΦ _ htU]
      simp only [add_sub_cancel_left, ht]
    have h2 := hd 0
    have h3 : ((a₀ + (0 : ℝ) • v, c 0) : E × M) = (a₀, p) := by rw [h0]; simp
    rw [h3] at h2
    rw [hev.mfderiv_eq]
    exact h2
  · obtain ⟨c, hc, h0, hd, ht⟩ := hcurve 0 p
    have h1 := ht 0
    change (Ψ (a₀, (a₀, p))).2 = p
    rw [hΦ a₀ (mem_of_mem_nhds hU), sub_self]
    simp only [smul_zero, add_zero] at h1 ⊢
    rw [h1, h0]
  · obtain ⟨r, hr, hrU⟩ := Metric.mem_nhds_iff.mp hU
    refine ⟨r, hr, fun a ha => ⟨?_, fun p => ?_⟩⟩
    · obtain ⟨Θ, hΘ, hΘi⟩ := hD.exists_diffeomorph_eqOn_parallelTransport (n := ⊤) le_top hf hfp
        (hline (a - a₀)) 0 1
      have hfib (p : M) : (Θ (a₀, p)).1 = a := by
        have : Θ (a₀, p) ∈ Prod.fst ⁻¹' {a₀ + (1 : ℝ) • (a - a₀)} :=
          hΘi ▸ Set.mem_image_of_mem _ (by simp)
        simpa using this
      have hfib' (p : M) : (Θ.symm (a, p)).1 = a₀ := by
        have : ((a, p) : E × M) ∈ Prod.fst ⁻¹' {a₀ + (1 : ℝ) • (a - a₀)} := by simp
        rw [← hΘi] at this
        obtain ⟨q, hq, hqe⟩ := this
        rw [← hqe, Diffeomorph.symm_apply_apply]
        simpa using hq
      refine ⟨{ toFun := fun p => (Θ (a₀, p)).2
                invFun := fun p => (Θ.symm (a, p)).2
                left_inv := fun p => ?_
                right_inv := fun p => ?_
                contMDiff_toFun := contMDiff_snd.comp
                  (Θ.contMDiff.comp (contMDiff_const.prodMk contMDiff_id))
                contMDiff_invFun := contMDiff_snd.comp
                  (Θ.symm.contMDiff.comp (contMDiff_const.prodMk contMDiff_id)) }, fun p => ?_⟩
      · have : ((a, (Θ (a₀, p)).2) : E × M) = Θ (a₀, p) := Prod.ext (hfib p).symm rfl
        simp only [this, Diffeomorph.symm_apply_apply]
      · have : ((a₀, (Θ.symm (a, p)).2) : E × M) = Θ.symm (a, p) := Prod.ext (hfib' p).symm rfl
        simp only [this, Diffeomorph.apply_symm_apply]
      · change (Θ (a₀, p)).2 = (Ψ (a, (a₀, p))).2
        rw [hΦ a (hrU ha), hΘ (by simp)]
    · obtain ⟨c, hc, h0, hd, ht⟩ := hcurve (a - a₀) p
      refine ⟨c, hc, h0, ?_, hd⟩
      have h1 := ht 1
      simp only [one_smul] at h1
      change c 1 = (Ψ (a, (a₀, p))).2
      rw [hΦ a (hrU ha), h1]

end HodgeAtoms
