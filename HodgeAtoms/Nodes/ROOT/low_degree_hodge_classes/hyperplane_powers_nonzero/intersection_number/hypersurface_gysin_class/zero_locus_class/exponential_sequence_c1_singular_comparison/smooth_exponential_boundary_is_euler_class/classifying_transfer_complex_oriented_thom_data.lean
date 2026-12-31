module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.def.thom_class
public import Mathlib.Geometry.Manifold.Sheaf.Smooth
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional
public import TauCeti.Topology.VectorBundle.EulerClass
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.normalized_curve_degree.effective_divisor_chern_degree.pairing.c1_neg_euler_oriented_real
import HodgeAtoms.Nodes.def.thom_class.oriented_local_generator_neg
import HodgeAtoms.Nodes.def.thom_class.api

public section

open Bundle CategoryTheory TauCeti Module
open scoped Manifold ContDiff

attribute [local instance 10000] NormedSpace.complexToReal

namespace HodgeAtoms

/-- A smooth complex line bundle carries its canonical complex orientation and an integral Thom
class for that orientation. -/
@[blueprint "HodgeAtoms.classifyingTransfer_complexOrientedThomData"]
theorem classifyingTransfer_complexOrientedThomData
    (d : ℕ) (N : Type) [TopologicalSpace N]
    [ChartedSpace (Fin d → ℝ) N] [IsManifold 𝓘(ℝ, Fin d → ℝ) ∞ N]
    (K : N → Type) [∀ y, AddCommGroup (K y)] [∀ y, Module ℂ (K y)]
    [∀ y, TopologicalSpace (K y)] [TopologicalSpace (TotalSpace ℂ K)]
    [∀ y, FiniteDimensional ℝ (K y)] [FiberBundle ℂ K]
    [VectorBundle ℂ ℂ K] [VectorBundle ℝ ℂ K]
    [ContMDiffVectorBundle ∞ ℂ K 𝓘(ℝ, Fin d → ℝ)]
    (hlineK : ∀ y, Module.finrank ℂ (K y) = 1) :
    ∃ (oK : OrientedRealVectorBundle N ℂ K (Fin (finrank ℝ ℂ))),
      (∀ (y : N) (e : K y ≃ₗ[ℂ] ℂ),
        Orientation.map (Fin (finrank ℝ ℂ)) (e.restrictScalars ℝ)
          (oK.toVectorBundleOrientation y) =
            Complex.basisOneI.orientation.reindex ℝ ℂ
              (finCongr Complex.finrank_real_complex.symm)) ∧
      ∃ (uK : (thomPair ℂ K).singularCohomology (ModuleCat.of ℤ ℤ) ℤ
        (ModuleCat.of ℤ ℤ) (finrank ℝ ℂ)),
        IsOrientedThomClass oK uK := by
  obtain ⟨-, oK, -, hframe⟩ := complexLineBundleOrientedRealBridge K
  let ω0 : Orientation ℝ ℂ (Fin (finrank ℝ ℂ)) :=
    Complex.basisOneI.orientation.reindex ℝ ℂ (finCongr Complex.finrank_real_complex.symm)
  have hn0 : Fintype.card (Fin (finrank ℝ ℂ)) = finrank ℝ ℂ := by simp
  let g0 := orientedLocalGenerator ℂ (finrank ℝ ℂ)
    (ω0.reindex ℝ ℂ (finCongr (by simp : finrank ℝ ℂ = finrank ℝ ℂ)))
    (ContinuousLinearEquiv.ofFinrankEq (finrank_euclideanSpace_fin).symm)
  let uK := oK.toVectorBundleOrientation.thomClassOfModel hn0 ω0 g0
  have hindep : ∀ (hn : Fintype.card (Fin (finrank ℝ ℂ)) = finrank ℝ ℂ),
      oK.toVectorBundleOrientation.thomClassOfModel hn (-ω0) (-g0) =
        oK.toVectorBundleOrientation.thomClassOfModel hn ω0 g0 := by
    intro hn
    refine oK.toVectorBundleOrientation.eq_thomClassOfModel_of_forall ?_
    intro e _ b hb
    constructor
    · intro hmap
      have h' : e.mapOrientation (Fin (finrank ℝ ℂ)) hb
          (oK.toVectorBundleOrientation b) = -(-ω0) := by
        rw [neg_neg ω0]
        exact hmap
      refine (oK.toVectorBundleOrientation.singularCohomologyMap_fiberThomPairMap_thomClassOfModel_of_mapOrientation_eq_neg
        e hb h').trans ?_
      exact (congrArg Neg.neg (map_neg _ _)).trans (neg_neg _)
    · intro hmap
      refine (oK.toVectorBundleOrientation.singularCohomologyMap_fiberThomPairMap_thomClassOfModel_of_mapOrientation_eq
        e hb hmap).trans ?_
      exact map_neg _ _
  refine ⟨oK, hframe, uK, ?_⟩
  apply IsOrientedThomClass.intro
  intro b w hn
  rcases Orientation.eq_or_eq_neg w ω0 (by simp) with hω | hω
  · rw [hω]
  · rw [hω, Orientation.reindex_neg, orientedLocalGenerator_neg]
    exact (hindep hn).symm

end HodgeAtoms
