module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».topological_vector_bundle_on_points
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.InternalHom.FinitePresentation
public import TauCeti.AlgebraicGeometry.IdealSheaf.Module
public import TauCeti.AlgebraicGeometry.Modules.Stalk
public import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.Manifold
public import Mathlib.Geometry.Manifold.MFDeriv.Basic
public import Mathlib.Geometry.Manifold.VectorBundle.Pullback
public import Mathlib.Geometry.Manifold.VectorBundle.Tangent
import HodgeAtoms.Nodes.«def».topological_vector_bundle_on_points.api
import HodgeAtoms.Nodes.«def».algebraic_bundle_chern_class.atlas_frame_vector
import HodgeAtoms.Nodes.«def».iritani.master_normal_chern_factors_public.normal_space_comparison.points.frame_functionals
import HodgeAtoms.Nodes.«def».iritani.master_normal_chern_factors_public.normal_space_comparison.points.coordinate_map
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.blowup_hs_isomorphism.underlying_q_bijection.exceptional_gysin_self_intersection.normal_euler_class.evaluate_derivative
import SymplecticGeometry.Geometry.Manifold.VectorBundle.Pullback
import TauCeti.Geometry.Manifold.Complex.Analytic

public section

open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite Bundle
open scoped AlgebraicGeometry Manifold ContDiff

namespace HodgeAtoms

/-- Let `N` be a vector bundle on a smooth closed subvariety `Z` of `X` isomorphic to the dual of
the pulled back ideal sheaf. Each frame of an atlas of `N` gives linear coordinates on the tangent
spaces of `X` along `Z`. They vanish exactly on the vectors tangent to `Z`, change by the
coordinate changes of the topological bundle of `N`, and vary continuously. -/
theorem exists_normalCoordinates_family {X Z : Over (Spec (CommRingCat.of ℂ))} (i : Z ⟶ X)
    (d m : ℕ) [SmoothOfRelativeDimension d X.hom] [SmoothOfRelativeDimension m Z.hom]
    [IsClosedImmersion i.left] {M : Z.left.Modules} [M.IsFinitePresentation]
    (hfree : ∀ z : Z.left, Module.Free (Z.left.presheaf.stalk z) (M.presheaf.stalk z))
    (hfin : ∀ z : Z.left, Module.Finite (Z.left.presheaf.stalk z) (M.presheaf.stalk z))
    (e : (Scheme.Modules.pullback i.left).obj i.left.ker.sheaf ≅ M) (r : ℕ)
    (N : TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.FixedRank Z.left r)
    (ε : N.obj.obj ≅ SheafOfModules.dual M) (a : TopologicalVectorBundleOnPointsAtlas Z r N.obj.obj) :
    ∃ c : a.I → ∀ z : ComplexPoint Z,
        TangentSpace 𝓘(ℂ, Fin d → ℂ) (Point.map i z) →ₗ[ℂ] (Fin r → ℂ),
      (∀ j z, z.underlying ∈ a.X j → ∀ v, c j z v = 0 ↔ ∃ u : TangentSpace 𝓘(ℂ, Fin m → ℂ) z,
        mfderiv 𝓘(ℂ, Fin m → ℂ) 𝓘(ℂ, Fin d → ℂ) (Point.map i : ComplexPoint Z → ComplexPoint X)
          z u = v) ∧
      (∀ j k z, z.underlying ∈ a.X j → z.underlying ∈ a.X k → ∀ v,
        (topologicalVectorBundleOnPoints Z r N a).coordChange j k z (c j z v) = c k z v) ∧
      ∀ j (q : TotalSpace (Fin d → ℂ) ((Point.map i : ComplexPoint Z → ComplexPoint X) *ᵖ
          (TangentSpace 𝓘(ℂ, Fin d → ℂ)))), q.proj.underlying ∈ a.X j →
        ContinuousAt (fun p : TotalSpace (Fin d → ℂ)
          ((Point.map i : ComplexPoint Z → ComplexPoint X) *ᵖ (TangentSpace 𝓘(ℂ, Fin d → ℂ))) =>
            c j p.proj p.snd) q := by
  classical
  obtain ⟨τ, hA, hB, hC⟩ := exists_frameFunctionals M N.obj.obj hfree hfin ε a
  choose c hc huniq hker using fun (j : a.I) (z : ComplexPoint Z) (h : z.underlying ∈ a.X j) =>
    exists_normal_coordinates i d m e z (τ j z.underlying h) (hA j z.underlying h)
  let c' (j : a.I) (z : ComplexPoint Z) :
      TangentSpace 𝓘(ℂ, Fin d → ℂ) (Point.map i z) →ₗ[ℂ] (Fin r → ℂ) :=
    if h : z.underlying ∈ a.X j then c j z h else 0
  have hc' : ∀ j z (h : z.underlying ∈ a.X j), c' j z = c j z h := fun j z h => dite_eq_left h
  refine ⟨c', fun j z h v => ?_, fun j k z hj hk v => ?_, fun j q hq => ?_⟩
  · rw [hc' j z h]
    exact hker j z h v
  · obtain ⟨G, hG, hGc⟩ := exists_atlasFrameVector_transition Z r N a j k
    rw [hGc z, hc' j z hj, hc' k z hk, Matrix.mulVecCLM_apply]
    refine huniq k z hk v _ fun V hz s => ?_
    have hz' : z.underlying ∈ a.X j ⊓ a.X k := ⟨hj, hk⟩
    have hev : ∀ x y, Point.evaluate (a.X j ⊓ a.X k) (G x y) z =
        z.stalkHom (Z.left.presheaf.germ (a.X j ⊓ a.X k) z.underlying hz' (G x y)) := fun x y => by
      rw [Point.evaluate, dite_eq_left hz']
    refine (hc j z hj v V hz s).trans ?_
    simp only [hB j k G hG z.underlying hz', map_sum, map_mul, ← hev, Matrix.mulVec, dotProduct,
      Matrix.of_apply, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun p _ => ?_
    ring
  · obtain ⟨V, hz₀, hV, s, hs⟩ := exists_dual_local_equations i.left e (a.X j) (τ j) (hA j) (hC j)
      q.proj.underlying hq
    let f : Fin r → Γ(X.left, V) := fun l => Scheme.Modules.Hom.app i.left.ker.sheafι V (s l)
    have hval : ∀ (z : ComplexPoint Z) (hz : z.underlying ∈ i.left ⁻¹ᵁ V)
        (v : TangentSpace 𝓘(ℂ, Fin d → ℂ) (Point.map i z)) (l : Fin r),
        c' j z v l = mfderiv 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ, ℂ)
          (fun w : ComplexPoint X => Point.evaluate V (f l) w) (Point.map i z) v := by
      intro z hz v l
      rw [hc' j z (hV hz)]
      refine Eq.symm ((germDerivFun_eq d (Point.map i z) v _ V hz (f l) rfl).trans ?_)
      refine (hc j z (hV hz) v V hz (s l)).trans ?_
      rw [Finset.sum_eq_single l]
      · rw [hs z.underlying hz, ite_eq_left rfl, map_one, one_mul]
      · intro k _ hk
        rw [hs z.underlying hz, ite_eq_right hk, map_zero, zero_mul]
      · exact fun hl => absurd (Finset.mem_univ l) hl
    refine continuousAt_pi.mpr fun l => ?_
    have hF : ContMDiffAt 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ, ℂ) 1
        (fun w : ComplexPoint X => Point.evaluate V (f l) w) (Point.map i q.proj) := by
      rw [TauCeti.contMDiffAt_iff_eventually_mdifferentiableAt (n := 1) one_ne_zero]
      filter_upwards [(Point.isOpen_overOpen V).mem_nhds (show Point.map i q.proj ∈ _ from hz₀)]
        with y hy
      exact mdifferentiableAt_evaluate y V hy (f l)
    refine (Bundle.Pullback.continuousAt_mfderiv_apply
      (Point.map i : ComplexPoint Z → ComplexPoint X) (q := q) hF le_rfl).congr ?_
    have hproj : Continuous (fun p : TotalSpace (Fin d → ℂ)
        ((Point.map i : ComplexPoint Z → ComplexPoint X) *ᵖ (TangentSpace 𝓘(ℂ, Fin d → ℂ))) =>
          p.proj) :=
      Pullback.continuous_proj (Fin d → ℂ) (TangentSpace 𝓘(ℂ, Fin d → ℂ)) _
    filter_upwards [((Point.isOpen_overOpen (i.left ⁻¹ᵁ V)).preimage hproj).mem_nhds hz₀] with p hp
    exact (hval p.proj hp p.snd l).symm

end HodgeAtoms
