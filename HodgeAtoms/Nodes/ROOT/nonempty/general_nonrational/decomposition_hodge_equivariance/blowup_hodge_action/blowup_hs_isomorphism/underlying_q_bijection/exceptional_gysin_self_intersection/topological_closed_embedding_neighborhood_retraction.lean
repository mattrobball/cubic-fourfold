module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.complex_coefficients.topological_compact_finiteness.topological_manifold_finite_embedding
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.complex_coefficients.topological_compact_finiteness.topological_manifold_locally_contractible
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.complex_coefficients.topological_compact_finiteness.homeomorph_locally_contractible
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.complex_coefficients.compact_finiteness.finite_simplicial_retract.manifold_enr.topological_manifold_enr.compact_lc_retraction
public import TauCeti.Geometry.Manifold.ModelTransport.Homeomorph
public import Mathlib.Topology.TietzeExtension
public import Mathlib.Topology.Defs.Basic

public section

open Topology

namespace HodgeAtoms

/-- Neighbourhood retraction for a closed embedding of a compact topological
manifold into a compact Hausdorff space, obtained from the Euclidean
neighbourhood retract property of the manifold and Tietze extension of the
embedding coordinates along the closed embedding. -/
@[blueprint "topological_closed_embedding_neighborhood_retraction"]
theorem topologicalClosedEmbedding_neighborhood_retraction
    (nD : ℕ) (D B : Type) [TopologicalSpace D] [T2Space D]
    [ChartedSpace (Fin nD → ℝ) D] [CompactSpace D]
    [TopologicalSpace B] [T2Space B] [CompactSpace B]
    (j : C(D, B)) (hj : Topology.IsClosedEmbedding j) :
    ∃ U : Set B, IsOpen U ∧ Set.range (⇑j) ⊆ U ∧
      ∃ r : C(↥U, D), ∀ d : D, ∀ hd : j d ∈ U, r ⟨j d, hd⟩ = d := by
  have : SecondCountableTopology D :=
    ChartedSpace.secondCountable_of_sigmaCompact (Fin nD → ℝ) D
  have : ChartedSpace (EuclideanSpace ℝ (Fin nD)) D :=
    Homeomorph.chartedSpaceComp
      (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin nD => ℝ)).symm.toHomeomorph D
  obtain ⟨k, f, hf⟩ := HodgeAtoms.exists_topologicalManifold_embedding (d := nD) D
  let φ : D → EuclideanSpace ℝ (Fin k) := fun d => (f d).down
  have hφemb : Topology.IsEmbedding φ :=
    Homeomorph.ulift.isEmbedding.comp hf
  set A : Set (EuclideanSpace ℝ (Fin k)) := Set.range φ with hAdef
  have hAcompact : IsCompact A := isCompact_range hφemb.continuous
  have hLCD : LocallyContractibleSpace D :=
    HodgeAtoms.topologicalManifold_locallyContractible (d := nD) D
  let hφ : D ≃ₜ A := hφemb.toHomeomorph
  have hLCA : LocallyContractibleSpace A :=
    HodgeAtoms.Homeomorph.locallyContractibleSpace hφ hLCD
  obtain ⟨UE, hUEopen, hAUE, q, hqcont, hqfix⟩ :=
    HodgeAtoms.compact_locallyContractible_neighborhoodRetract k A hAcompact hLCA
  have hSclosed : IsClosed (Set.range ⇑j) := hj.isClosed_range
  let jS : D ≃ₜ ↥(Set.range ⇑j) := hj.isEmbedding.toHomeomorph
  have hjS : ∀ d : D, jS.symm ⟨j d, ⟨d, rfl⟩⟩ = d := by
    intro d
    have h1 : jS d = ⟨j d, ⟨d, rfl⟩⟩ := Subtype.ext rfl
    rw [← h1]
    exact jS.symm_apply_apply d
  have key : ∀ i : Fin k, ∃ F : C(B, ℝ), ∀ d : D, F (j d) = φ d i := by
    intro i
    let g : C(↥(Set.range ⇑j), ℝ) :=
      ⟨fun s => (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin k => ℝ)) (φ (jS.symm s)) i,
        (continuous_apply i).comp
          ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin k => ℝ)).continuous.comp
            (hφemb.continuous.comp jS.symm.continuous))⟩
    obtain ⟨F, hF⟩ :=
      TietzeExtension.exists_restrict_eq' (Set.range ⇑j) hSclosed g
    refine ⟨F, fun d => ?_⟩
    have hFd : F (j d) = g ⟨j d, ⟨d, rfl⟩⟩ := by
      have h := DFunLike.congr_fun hF ⟨j d, ⟨d, rfl⟩⟩
      exact h
    rw [hFd]
    show (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin k => ℝ)) (φ (jS.symm ⟨j d, ⟨d, rfl⟩⟩)) i
      = φ d i
    rw [hjS d]
    rfl
  choose F hF using key
  let Ffull : C(B, EuclideanSpace ℝ (Fin k)) :=
    ⟨fun b => (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin k => ℝ)).symm (fun i => F i b),
      (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin k => ℝ)).symm.continuous.comp
        (continuous_pi fun i => (F i).continuous)⟩
  have hFfull : ∀ d : D, Ffull (j d) = φ d := by
    intro d
    apply (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin k => ℝ)).injective
    funext i
    show ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin k => ℝ))
      ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin k => ℝ)).symm (fun i => F i (j d)))) i
      = ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin k => ℝ)) (φ d)) i
    rw [ContinuousLinearEquiv.apply_symm_apply]
    exact hF i d
  refine ⟨Ffull ⁻¹' UE, hUEopen.preimage Ffull.continuous, ?_, ?_⟩
  · rintro b ⟨d, rfl⟩
    show Ffull (j d) ∈ UE
    rw [hFfull d]
    exact hAUE ⟨d, rfl⟩
  · let FU : C(↥(Ffull ⁻¹' UE), ↥UE) :=
      ⟨fun b => ⟨Ffull b.1, b.2⟩,
        Continuous.subtype_mk (Ffull.continuous.comp continuous_subtypeVal) _⟩
    refine ⟨⟨fun b => hφ.symm (q (FU b)),
      hφ.symm.continuous.comp (hqcont.comp FU.continuous)⟩, ?_⟩
    intro d hd
    have hqeq : q (FU ⟨j d, hd⟩) = ⟨φ d, ⟨d, rfl⟩⟩ := by
      have h1 : FU ⟨j d, hd⟩ = ⟨φ d, hAUE ⟨d, rfl⟩⟩ := Subtype.ext (hFfull d)
      rw [h1]
      exact hqfix ⟨φ d, ⟨d, rfl⟩⟩
    show hφ.symm (q (FU ⟨j d, hd⟩)) = d
    rw [hqeq]
    have h2 : hφ d = ⟨φ d, ⟨d, rfl⟩⟩ := Subtype.ext rfl
    rw [← h2]
    exact hφ.symm_apply_apply d

end HodgeAtoms
