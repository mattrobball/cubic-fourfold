module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.exponential_chern_class.local_frame
public import Mathlib.Topology.Sets.OpenCover
import Mathlib.Geometry.Manifold.VectorBundle.Pullback
import Mathlib.Geometry.Manifold.Algebra.LieGroup
import Mathlib.Geometry.Manifold.Algebra.Structures
import TauCeti.Topology.FiberBundle.Pullback

@[expose] public section

open Bundle TopologicalSpace Filter
open scoped ContDiff Manifold Topology

namespace HodgeAtoms

/-- A family of fibrewise continuous complex-linear equivalences carrying pulled-back local frames
to local frames on a cover induces mutually inverse holomorphic maps of total spaces. -/
@[blueprint "holomorphicity_of_frame_preserving_equivalences"]
theorem holomorphicity_of_frame_preserving_equivalences
    {d e : ℕ} {X Y : Type}
    [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin d → ℂ) ω X]
    [TopologicalSpace Y] [ChartedSpace (Fin e → ℂ) Y]
    [IsManifold 𝓘(ℂ, Fin e → ℂ) ω Y]
    (f : C^ω⟮𝓘(ℂ, Fin d → ℂ), X; 𝓘(ℂ, Fin e → ℂ), Y⟯)
    (E : Y → Type) [∀ y, AddCommMonoid (E y)] [∀ y, Module ℂ (E y)]
    [∀ y, TopologicalSpace (E y)] [TopologicalSpace (TotalSpace ℂ E)]
    [FiberBundle ℂ E] [VectorBundle ℂ ℂ E] [ContMDiffVectorBundle ω ℂ E 𝓘(ℂ, Fin e → ℂ)]
    (F : X → Type) [∀ x, AddCommMonoid (F x)] [∀ x, Module ℂ (F x)]
    [∀ x, TopologicalSpace (F x)] [TopologicalSpace (TotalSpace ℂ F)]
    [FiberBundle ℂ F] [VectorBundle ℂ ℂ F] [ContMDiffVectorBundle ω ℂ F 𝓘(ℂ, Fin d → ℂ)]
    {ι : Type} (U : ι → Opens X) (V : ι → Opens Y) (hU : IsOpenCover U)
    (hUV : ∀ i (x : U i), f x.1 ∈ V i)
    (s : ∀ i, LocalFrame e Y E (V i)) (t : ∀ i, LocalFrame d X F (U i))
    (ψ : ∀ x : X, Bundle.Pullback (f : X → Y) E x ≃L[ℂ] F x)
    (hψ : ∀ i (x : U i), ψ x.1 ((s i).toSection ⟨f x.1, hUV i x⟩) = (t i).toSection x) :
    ContMDiff (𝓘(ℂ, Fin d → ℂ).prod 𝓘(ℂ, ℂ)) (𝓘(ℂ, Fin d → ℂ).prod 𝓘(ℂ, ℂ)) ω
      (fun p : TotalSpace ℂ (Bundle.Pullback (f : X → Y) E) =>
        TotalSpace.mk' ℂ p.1 (ψ p.1 p.2)) ∧
    ContMDiff (𝓘(ℂ, Fin d → ℂ).prod 𝓘(ℂ, ℂ)) (𝓘(ℂ, Fin d → ℂ).prod 𝓘(ℂ, ℂ)) ω
      (fun p : TotalSpace ℂ F => TotalSpace.mk' ℂ p.1 ((ψ p.1).symm p.2)) := by
  classical
  letI : ∀ y, AddCommGroup (E y) := fun _ => Module.addCommMonoidToAddCommGroup ℂ
  letI : ∀ x, AddCommGroup (F x) := fun _ => Module.addCommMonoidToAddCommGroup ℂ
  have hfC : ContMDiff 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ, Fin e → ℂ) ω (f : X → Y) := f.contMDiff
  -- Frame vectors are nonzero, from the basis at a point of the frame's domain.
  have hsyNe : ∀ (i : ι) (y : Y) (hy : y ∈ V i), (s i).toSection ⟨y, hy⟩ ≠ 0 := by
    intro i y hy
    have h := ((s i).isLocalFrameOn.toBasisAt hy).ne_zero ()
    rw [IsLocalFrameOn.toBasisAt_coe] at h
    simpa [hy] using h
  have htyNe : ∀ (i : ι) (x : X) (hx : x ∈ U i), (t i).toSection ⟨x, hx⟩ ≠ 0 := by
    intro i x hx
    have h := ((t i).isLocalFrameOn.toBasisAt hx).ne_zero ()
    rw [IsLocalFrameOn.toBasisAt_coe] at h
    simpa [hx] using h
  -- The `E`-frame coordinate of `s i` along `f`, in the trivialisation at `f x0`, is holomorphic.
  have haSmooth : ∀ (i : ι) (x0 : X), x0 ∈ U i →
      ContMDiffAt 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ, ℂ) ω
        (fun x => (trivializationAt ℂ E (f x0)
          ⟨f x, if hy : f x ∈ V i then (s i).toSection ⟨f x, hy⟩ else 0⟩).2) x0 := by
    intro i x0 hx0
    have hx0V : f x0 ∈ V i := hUV i ⟨x0, hx0⟩
    have hsec : ContMDiffAt 𝓘(ℂ, Fin e → ℂ) (𝓘(ℂ, Fin e → ℂ).prod 𝓘(ℂ, ℂ)) ω
        (fun y => TotalSpace.mk' ℂ y
          (if hy : y ∈ V i then (s i).toSection ⟨y, hy⟩ else 0)) (f x0) :=
      (s i).isLocalFrameOn.contMDiffAt (V i).isOpen hx0V ()
    have hcoord := (contMDiffAt_section_iff (f x0)).mp hsec
    exact hcoord.comp x0 (hfC x0)
  -- The `F`-frame coordinate of `t i`, in the trivialisation at `x0`, is holomorphic.
  have hbSmooth : ∀ (i : ι) (x0 : X), x0 ∈ U i →
      ContMDiffAt 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ, ℂ) ω
        (fun x => (trivializationAt ℂ F x0
          ⟨x, if hx : x ∈ U i then (t i).toSection ⟨x, hx⟩ else 0⟩).2) x0 := by
    intro i x0 hx0
    have hsec : ContMDiffAt 𝓘(ℂ, Fin d → ℂ) (𝓘(ℂ, Fin d → ℂ).prod 𝓘(ℂ, ℂ)) ω
        (fun x => TotalSpace.mk' ℂ x
          (if hx : x ∈ U i then (t i).toSection ⟨x, hx⟩ else 0)) x0 :=
      (t i).isLocalFrameOn.contMDiffAt (U i).isOpen hx0 ()
    exact (contMDiffAt_section_iff x0).mp hsec
  -- Denominators: the frame coordinates are nonzero where defined.
  have haNe : ∀ (i : ι) (x0 x : X) (hxV : f x ∈ V i)
      (hxE : f x ∈ (trivializationAt ℂ E (f x0)).baseSet),
      (trivializationAt ℂ E (f x0)
        ⟨f x, if hy : f x ∈ V i then (s i).toSection ⟨f x, hy⟩ else 0⟩).2 ≠ 0 := by
    intro i x0 x hxV hxE
    have hcoord : (trivializationAt ℂ E (f x0)
        ⟨f x, if hy : f x ∈ V i then (s i).toSection ⟨f x, hy⟩ else 0⟩).2
        = (trivializationAt ℂ E (f x0)).linearEquivAt ℂ (f x) hxE
            ((s i).toSection ⟨f x, hxV⟩) := by
      rw [Bundle.Trivialization.linearEquivAt_apply, dite_eq_left hxV]
    rw [hcoord]
    intro h0
    apply hsyNe i (f x) hxV
    have hinj := LinearEquiv.injective
      ((trivializationAt ℂ E (f x0)).linearEquivAt ℂ (f x) hxE)
    apply hinj
    rw [h0, map_zero]
  have hbNe : ∀ (i : ι) (x0 x : X) (hxU : x ∈ U i)
      (hxF : x ∈ (trivializationAt ℂ F x0).baseSet),
      (trivializationAt ℂ F x0
        ⟨x, if hx : x ∈ U i then (t i).toSection ⟨x, hx⟩ else 0⟩).2 ≠ 0 := by
    intro i x0 x hxU hxF
    have hcoord : (trivializationAt ℂ F x0
        ⟨x, if hx : x ∈ U i then (t i).toSection ⟨x, hx⟩ else 0⟩).2
        = (trivializationAt ℂ F x0).linearEquivAt ℂ x hxF
            ((t i).toSection ⟨x, hxU⟩) := by
      rw [Bundle.Trivialization.linearEquivAt_apply, dite_eq_left hxU]
    rw [hcoord]
    intro h0
    apply htyNe i x hxU
    have hinj := LinearEquiv.injective
      ((trivializationAt ℂ F x0).linearEquivAt ℂ x hxF)
    apply hinj
    rw [h0, map_zero]
  -- In a line, a vector is its coordinate divided by the frame coordinate, times the frame.
  have repOfCoord : ∀ {W : Type} [AddCommGroup W] [Module ℂ W] (L : W ≃ₗ[ℂ] ℂ)
      (w : W) (hw : w ≠ 0) (v : W), v = (L v / L w) • w := by
    intro W _ _ L w hw v
    have ha : L w ≠ 0 := by
      intro h0
      apply hw
      have hinj := LinearEquiv.injective L
      apply hinj
      rw [h0, map_zero]
    apply LinearEquiv.injective L
    simp [map_smul, smul_eq_mul, div_mul_cancel₀ _ ha]
  constructor
  · -- The forward map.
    intro p
    obtain ⟨i, hi⟩ := hU.exists_mem p.proj
    have hx0V : f p.proj ∈ V i := hUV i ⟨p.proj, hi⟩
    have hproj : ContMDiffAt (𝓘(ℂ, Fin d → ℂ).prod 𝓘(ℂ, ℂ)) 𝓘(ℂ, Fin d → ℂ) ω
        (π ℂ (Bundle.Pullback (f : X → Y) E)) p :=
      Bundle.contMDiffAt_proj _
    refine Bundle.contMDiffAt_totalSpace_iff.mpr ⟨?_, ?_⟩
    · exact hproj
    · -- Coordinate in the `F`-trivialisation at `p.proj`.
      have hz : ContMDiffAt (𝓘(ℂ, Fin d → ℂ).prod 𝓘(ℂ, ℂ)) 𝓘(ℂ, ℂ) ω
          (fun q => (trivializationAt ℂ (Bundle.Pullback (f : X → Y) E) p.proj q).2) p := by
        have hId : ContMDiffAt (𝓘(ℂ, Fin d → ℂ).prod 𝓘(ℂ, ℂ))
            (𝓘(ℂ, Fin d → ℂ).prod 𝓘(ℂ, ℂ)) ω
            (id : TotalSpace ℂ (Bundle.Pullback (f : X → Y) E) →
              TotalSpace ℂ (Bundle.Pullback (f : X → Y) E)) p := contMDiffAt_id
        have h := (Bundle.contMDiffAt_totalSpace_iff.mp hId).2
        exact h
      have haComp : ContMDiffAt (𝓘(ℂ, Fin d → ℂ).prod 𝓘(ℂ, ℂ)) 𝓘(ℂ, ℂ) ω
          (fun q => (trivializationAt ℂ E (f p.proj)
            ⟨f q.proj, if hy : f q.proj ∈ V i then (s i).toSection ⟨f q.proj, hy⟩ else 0⟩).2) p :=
        (haSmooth i p.proj hi).comp p hproj
      have hbComp : ContMDiffAt (𝓘(ℂ, Fin d → ℂ).prod 𝓘(ℂ, ℂ)) 𝓘(ℂ, ℂ) ω
          (fun q => (trivializationAt ℂ F p.proj
            ⟨q.proj, if hx : q.proj ∈ U i then (t i).toSection ⟨q.proj, hx⟩ else 0⟩).2) p := by
        have hprojF : ContMDiffAt (𝓘(ℂ, Fin d → ℂ).prod 𝓘(ℂ, ℂ)) 𝓘(ℂ, Fin d → ℂ) ω
            (π ℂ (Bundle.Pullback (f : X → Y) E)) p := hproj
        exact (hbSmooth i p.proj hi).comp p hprojF
      have ha0 : (trivializationAt ℂ E (f p.proj)
            ⟨f p.proj, if hy : f p.proj ∈ V i then (s i).toSection ⟨f p.proj, hy⟩ else 0⟩).2 ≠ 0 :=
        haNe i p.proj p.proj hx0V (FiberBundle.mem_baseSet_trivializationAt ℂ E (f p.proj))
      have hRHS : ContMDiffAt (𝓘(ℂ, Fin d → ℂ).prod 𝓘(ℂ, ℂ)) 𝓘(ℂ, ℂ) ω
          (fun q => (trivializationAt ℂ (Bundle.Pullback (f : X → Y) E) p.proj q).2
            / (trivializationAt ℂ E (f p.proj)
                ⟨f q.proj, if hy : f q.proj ∈ V i then (s i).toSection ⟨f q.proj, hy⟩ else 0⟩).2
            * (trivializationAt ℂ F p.proj
                ⟨q.proj, if hx : q.proj ∈ U i then (t i).toSection ⟨q.proj, hx⟩ else 0⟩).2) p := by
        have hdiv := (hz.div₀ haComp ha0).mul hbComp
        simpa [Pi.div_def, Pi.mul_def] using hdiv
      refine hRHS.congr_of_eventuallyEq ?_
      have hUevent : ∀ᶠ q in 𝓝 p, q.proj ∈ (U i : Set X) :=
        hproj.continuousAt.eventually ((U i).isOpen.mem_nhds hi)
      have hEevent : ∀ᶠ q in 𝓝 p, f q.proj ∈ (trivializationAt ℂ E (f p.proj)).baseSet := by
        have hcont : ContinuousAt (fun q => f q.proj) p :=
          (hfC p.proj).continuousAt.comp hproj.continuousAt
        exact hcont.eventually
          ((trivializationAt ℂ E (f p.proj)).open_baseSet.mem_nhds
            (FiberBundle.mem_baseSet_trivializationAt ℂ E (f p.proj)))
      have hFevent : ∀ᶠ q in 𝓝 p, q.proj ∈ (trivializationAt ℂ F p.proj).baseSet :=
        hproj.continuousAt.eventually
          ((trivializationAt ℂ F p.proj).open_baseSet.mem_nhds
            (FiberBundle.mem_baseSet_trivializationAt ℂ F p.proj))
      filter_upwards [hUevent, hEevent, hFevent] with q hqU hqE hqF
      have hqU' : q.proj ∈ U i := hqU
      have hyV : f q.proj ∈ V i := hUV i ⟨q.proj, hqU'⟩
      have hzq : (trivializationAt ℂ (Bundle.Pullback (f : X → Y) E) p.proj q).2
          = (trivializationAt ℂ E (f p.proj)).linearEquivAt ℂ (f q.proj) hqE q.2 := by
        rw [Bundle.Pullback.trivializationAt_snd f p.proj q]
        show (trivializationAt ℂ E (f p.proj) ⟨f q.proj, q.2⟩).2
          = (trivializationAt ℂ E (f p.proj)).linearEquivAt ℂ (f q.proj) hqE q.2
        exact (Bundle.Trivialization.linearEquivAt_apply
          (trivializationAt ℂ E (f p.proj)) (f q.proj) hqE q.2).symm
      have haq : (trivializationAt ℂ E (f p.proj)
            ⟨f q.proj, if hy : f q.proj ∈ V i then (s i).toSection ⟨f q.proj, hy⟩ else 0⟩).2
          = (trivializationAt ℂ E (f p.proj)).linearEquivAt ℂ (f q.proj) hqE
              ((s i).toSection ⟨f q.proj, hyV⟩) := by
        rw [Bundle.Trivialization.linearEquivAt_apply, dite_eq_left hyV]
      have hbq : (trivializationAt ℂ F p.proj
            ⟨q.proj, if hx : q.proj ∈ U i then (t i).toSection ⟨q.proj, hx⟩ else 0⟩).2
          = (trivializationAt ℂ F p.proj).linearEquivAt ℂ q.proj hqF
              ((t i).toSection ⟨q.proj, hqU'⟩) := by
        rw [Bundle.Trivialization.linearEquivAt_apply, dite_eq_left hqU']
      have hrep : q.2 = ((trivializationAt ℂ (Bundle.Pullback (f : X → Y) E) p.proj q).2
            / (trivializationAt ℂ E (f p.proj)
                ⟨f q.proj, if hy : f q.proj ∈ V i then (s i).toSection ⟨f q.proj, hy⟩ else 0⟩).2)
          • ((s i).toSection ⟨f q.proj, hyV⟩) := by
        have h := repOfCoord
          ((trivializationAt ℂ E (f p.proj)).linearEquivAt ℂ (f q.proj) hqE)
          ((s i).toSection ⟨f q.proj, hyV⟩) (hsyNe i (f q.proj) hyV) q.2
        rw [← hzq, ← haq] at h
        exact h
      have hψsy : ψ q.proj ((s i).toSection ⟨f q.proj, hyV⟩)
          = (t i).toSection ⟨q.proj, hqU'⟩ := hψ i ⟨q.proj, hqU'⟩
      have hψrep : ψ q.proj q.2
          = ((trivializationAt ℂ (Bundle.Pullback (f : X → Y) E) p.proj q).2
            / (trivializationAt ℂ E (f p.proj)
                ⟨f q.proj, if hy : f q.proj ∈ V i then (s i).toSection ⟨f q.proj, hy⟩ else 0⟩).2)
          • ((t i).toSection ⟨q.proj, hqU'⟩) := by
        calc ψ q.proj q.2
            = ψ q.proj (((trivializationAt ℂ (Bundle.Pullback (f : X → Y) E) p.proj q).2
                / (trivializationAt ℂ E (f p.proj)
                    ⟨f q.proj, if hy : f q.proj ∈ V i then (s i).toSection ⟨f q.proj, hy⟩
                      else 0⟩).2)
              • ((s i).toSection ⟨f q.proj, hyV⟩)) := congrArg _ hrep
          _ = ((trivializationAt ℂ (Bundle.Pullback (f : X → Y) E) p.proj q).2
                / (trivializationAt ℂ E (f p.proj)
                    ⟨f q.proj, if hy : f q.proj ∈ V i then (s i).toSection ⟨f q.proj, hy⟩
                      else 0⟩).2)
              • ψ q.proj ((s i).toSection ⟨f q.proj, hyV⟩) :=
              ContinuousLinearEquiv.map_smul _ _ _
          _ = ((trivializationAt ℂ (Bundle.Pullback (f : X → Y) E) p.proj q).2
                / (trivializationAt ℂ E (f p.proj)
                    ⟨f q.proj, if hy : f q.proj ∈ V i then (s i).toSection ⟨f q.proj, hy⟩
                      else 0⟩).2)
              • ((t i).toSection ⟨q.proj, hqU'⟩) := by rw [hψsy]
      have htarget : (trivializationAt ℂ F p.proj
            (TotalSpace.mk' ℂ q.proj (ψ q.proj q.2))).2
          = (trivializationAt ℂ (Bundle.Pullback (f : X → Y) E) p.proj q).2
            / (trivializationAt ℂ E (f p.proj)
                ⟨f q.proj, if hy : f q.proj ∈ V i then (s i).toSection ⟨f q.proj, hy⟩ else 0⟩).2
            * (trivializationAt ℂ F p.proj
                ⟨q.proj, if hx : q.proj ∈ U i then (t i).toSection ⟨q.proj, hx⟩ else 0⟩).2 := by
        have h1 : (trivializationAt ℂ F p.proj
              (TotalSpace.mk' ℂ q.proj (ψ q.proj q.2))).2
            = (trivializationAt ℂ F p.proj).linearEquivAt ℂ q.proj hqF (ψ q.proj q.2) := by
          simp [Bundle.Trivialization.linearEquivAt_apply]
        rw [h1, hψrep, map_smul, ← hbq, smul_eq_mul]
      exact htarget
  · -- The inverse map.
    intro p
    obtain ⟨i, hi⟩ := hU.exists_mem p.proj
    have hx0V : f p.proj ∈ V i := hUV i ⟨p.proj, hi⟩
    have hproj : ContMDiffAt (𝓘(ℂ, Fin d → ℂ).prod 𝓘(ℂ, ℂ)) 𝓘(ℂ, Fin d → ℂ) ω
        (π ℂ F) p :=
      Bundle.contMDiffAt_proj _
    refine Bundle.contMDiffAt_totalSpace_iff.mpr ⟨?_, ?_⟩
    · exact hproj
    · -- Coordinate in the pullback trivialisation at `p.proj`.
      have hz : ContMDiffAt (𝓘(ℂ, Fin d → ℂ).prod 𝓘(ℂ, ℂ)) 𝓘(ℂ, ℂ) ω
          (fun q => (trivializationAt ℂ F p.proj q).2) p := by
        have hId : ContMDiffAt (𝓘(ℂ, Fin d → ℂ).prod 𝓘(ℂ, ℂ))
            (𝓘(ℂ, Fin d → ℂ).prod 𝓘(ℂ, ℂ)) ω
            (id : TotalSpace ℂ F → TotalSpace ℂ F) p := contMDiffAt_id
        have h := (Bundle.contMDiffAt_totalSpace_iff.mp hId).2
        exact h
      have hbComp : ContMDiffAt (𝓘(ℂ, Fin d → ℂ).prod 𝓘(ℂ, ℂ)) 𝓘(ℂ, ℂ) ω
          (fun q => (trivializationAt ℂ F p.proj
            ⟨q.proj, if hx : q.proj ∈ U i then (t i).toSection ⟨q.proj, hx⟩ else 0⟩).2) p :=
        (hbSmooth i p.proj hi).comp p hproj
      have haComp : ContMDiffAt (𝓘(ℂ, Fin d → ℂ).prod 𝓘(ℂ, ℂ)) 𝓘(ℂ, ℂ) ω
          (fun q => (trivializationAt ℂ E (f p.proj)
            ⟨f q.proj, if hy : f q.proj ∈ V i then (s i).toSection ⟨f q.proj, hy⟩ else 0⟩).2) p :=
        (haSmooth i p.proj hi).comp p hproj
      have hb0 : (trivializationAt ℂ F p.proj
            ⟨p.proj, if hx : p.proj ∈ U i then (t i).toSection ⟨p.proj, hx⟩ else 0⟩).2 ≠ 0 :=
        hbNe i p.proj p.proj hi (FiberBundle.mem_baseSet_trivializationAt ℂ F p.proj)
      have hRHS : ContMDiffAt (𝓘(ℂ, Fin d → ℂ).prod 𝓘(ℂ, ℂ)) 𝓘(ℂ, ℂ) ω
          (fun q => (trivializationAt ℂ F p.proj q).2
            / (trivializationAt ℂ F p.proj
                ⟨q.proj, if hx : q.proj ∈ U i then (t i).toSection ⟨q.proj, hx⟩ else 0⟩).2
            * (trivializationAt ℂ E (f p.proj)
                ⟨f q.proj, if hy : f q.proj ∈ V i then (s i).toSection ⟨f q.proj, hy⟩ else 0⟩).2) p := by
        have hdiv := (hz.div₀ hbComp hb0).mul haComp
        simpa [Pi.div_def, Pi.mul_def] using hdiv
      refine hRHS.congr_of_eventuallyEq ?_
      have hUevent : ∀ᶠ q in 𝓝 p, q.proj ∈ (U i : Set X) :=
        hproj.continuousAt.eventually ((U i).isOpen.mem_nhds hi)
      have hEevent : ∀ᶠ q in 𝓝 p, f q.proj ∈ (trivializationAt ℂ E (f p.proj)).baseSet := by
        have hcont : ContinuousAt (fun q => f q.proj) p :=
          (hfC p.proj).continuousAt.comp hproj.continuousAt
        exact hcont.eventually
          ((trivializationAt ℂ E (f p.proj)).open_baseSet.mem_nhds
            (FiberBundle.mem_baseSet_trivializationAt ℂ E (f p.proj)))
      have hFevent : ∀ᶠ q in 𝓝 p, q.proj ∈ (trivializationAt ℂ F p.proj).baseSet :=
        hproj.continuousAt.eventually
          ((trivializationAt ℂ F p.proj).open_baseSet.mem_nhds
            (FiberBundle.mem_baseSet_trivializationAt ℂ F p.proj))
      filter_upwards [hUevent, hEevent, hFevent] with q hqU hqE hqF
      have hqU' : q.proj ∈ U i := hqU
      have hyV : f q.proj ∈ V i := hUV i ⟨q.proj, hqU'⟩
      have hzq : (trivializationAt ℂ F p.proj q).2
          = (trivializationAt ℂ F p.proj).linearEquivAt ℂ q.proj hqF q.2 := by
        simp [Bundle.Trivialization.linearEquivAt_apply]
      have hbq : (trivializationAt ℂ F p.proj
            ⟨q.proj, if hx : q.proj ∈ U i then (t i).toSection ⟨q.proj, hx⟩ else 0⟩).2
          = (trivializationAt ℂ F p.proj).linearEquivAt ℂ q.proj hqF
              ((t i).toSection ⟨q.proj, hqU'⟩) := by
        rw [Bundle.Trivialization.linearEquivAt_apply, dite_eq_left hqU']
      have haq : (trivializationAt ℂ E (f p.proj)
            ⟨f q.proj, if hy : f q.proj ∈ V i then (s i).toSection ⟨f q.proj, hy⟩ else 0⟩).2
          = (trivializationAt ℂ E (f p.proj)).linearEquivAt ℂ (f q.proj) hqE
              ((s i).toSection ⟨f q.proj, hyV⟩) := by
        rw [Bundle.Trivialization.linearEquivAt_apply, dite_eq_left hyV]
      have hrep : q.2 = ((trivializationAt ℂ F p.proj q).2
            / (trivializationAt ℂ F p.proj
                ⟨q.proj, if hx : q.proj ∈ U i then (t i).toSection ⟨q.proj, hx⟩ else 0⟩).2)
          • ((t i).toSection ⟨q.proj, hqU'⟩) := by
        have h := repOfCoord
          ((trivializationAt ℂ F p.proj).linearEquivAt ℂ q.proj hqF)
          ((t i).toSection ⟨q.proj, hqU'⟩) (htyNe i q.proj hqU) q.2
        rw [← hzq, ← hbq] at h
        exact h
      have hψsy : ψ q.proj ((s i).toSection ⟨f q.proj, hyV⟩)
          = (t i).toSection ⟨q.proj, hqU'⟩ := hψ i ⟨q.proj, hqU'⟩
      have hsymmTy : (ψ q.proj).symm ((t i).toSection ⟨q.proj, hqU'⟩)
          = (s i).toSection ⟨f q.proj, hyV⟩ :=
        (ContinuousLinearEquiv.symm_apply_eq (ψ q.proj)).mpr hψsy.symm
      have hsymm : (ψ q.proj).symm q.2
          = ((trivializationAt ℂ F p.proj q).2
            / (trivializationAt ℂ F p.proj
                ⟨q.proj, if hx : q.proj ∈ U i then (t i).toSection ⟨q.proj, hx⟩ else 0⟩).2)
          • ((s i).toSection ⟨f q.proj, hyV⟩ : Bundle.Pullback (f : X → Y) E q.proj) := by
        exact (congrArg _ hrep).trans
          ((ContinuousLinearEquiv.map_smul _ _ _).trans (congrArg (fun w => _ • w) hsymmTy))
      have htarget : (trivializationAt ℂ (Bundle.Pullback (f : X → Y) E) p.proj
            (TotalSpace.mk' ℂ q.proj ((ψ q.proj).symm q.2))).2
          = (trivializationAt ℂ F p.proj q).2
            / (trivializationAt ℂ F p.proj
                ⟨q.proj, if hx : q.proj ∈ U i then (t i).toSection ⟨q.proj, hx⟩ else 0⟩).2
            * (trivializationAt ℂ E (f p.proj)
                ⟨f q.proj, if hy : f q.proj ∈ V i then (s i).toSection ⟨f q.proj, hy⟩ else 0⟩).2 := by
        calc (trivializationAt ℂ (Bundle.Pullback (f : X → Y) E) p.proj
              (TotalSpace.mk' ℂ q.proj ((ψ q.proj).symm q.2))).2
            = (trivializationAt ℂ E (f p.proj)
                (Bundle.Pullback.lift (f : X → Y)
                  (TotalSpace.mk' ℂ q.proj ((ψ q.proj).symm q.2)))).2 :=
              Bundle.Pullback.trivializationAt_snd f p.proj _
          _ = (trivializationAt ℂ E (f p.proj)).linearEquivAt ℂ (f q.proj) hqE
                ((ψ q.proj).symm q.2) := by
              show (trivializationAt ℂ E (f p.proj) ⟨f q.proj, (ψ q.proj).symm q.2⟩).2
                = (trivializationAt ℂ E (f p.proj)).linearEquivAt ℂ (f q.proj) hqE
                    ((ψ q.proj).symm q.2)
              exact (Bundle.Trivialization.linearEquivAt_apply
                (trivializationAt ℂ E (f p.proj)) (f q.proj) hqE ((ψ q.proj).symm q.2)).symm
          _ = (trivializationAt ℂ E (f p.proj)).linearEquivAt ℂ (f q.proj) hqE
                (((trivializationAt ℂ F p.proj q).2
                  / (trivializationAt ℂ F p.proj
                      ⟨q.proj, if hx : q.proj ∈ U i then (t i).toSection ⟨q.proj, hx⟩
                        else 0⟩).2)
                • ((s i).toSection ⟨f q.proj, hyV⟩)) := congrArg _ hsymm
          _ = ((trivializationAt ℂ F p.proj q).2
                / (trivializationAt ℂ F p.proj
                    ⟨q.proj, if hx : q.proj ∈ U i then (t i).toSection ⟨q.proj, hx⟩ else 0⟩).2)
              • (trivializationAt ℂ E (f p.proj)).linearEquivAt ℂ (f q.proj) hqE
                  ((s i).toSection ⟨f q.proj, hyV⟩) := map_smul _ _ _
          _ = ((trivializationAt ℂ F p.proj q).2
                / (trivializationAt ℂ F p.proj
                    ⟨q.proj, if hx : q.proj ∈ U i then (t i).toSection ⟨q.proj, hx⟩ else 0⟩).2)
              * (trivializationAt ℂ E (f p.proj)
                  ⟨f q.proj, if hy : f q.proj ∈ V i then (s i).toSection ⟨f q.proj, hy⟩
                    else 0⟩).2 := by
              rw [← haq, smul_eq_mul]
      exact htarget

end HodgeAtoms
