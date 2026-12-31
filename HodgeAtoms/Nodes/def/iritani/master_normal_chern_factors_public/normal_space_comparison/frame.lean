module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.closed_immersion_complex_points_smooth_embedding
public import HodgeConjecture.Lemmas.AlgebraicGeometry.Cycle.Component.NormalCoordinates
public import HodgeConjecture.Definitions.Topology.Dimension.Basic
public import HodgeConjecture.Lemmas.AlgebraicGeometry.Smooth.Equidimensional
public import TauCeti.Geometry.Manifold.SmoothEmbedding.NormalSpace.VectorBundle.Basic
public import Mathlib.CategoryTheory.Monoidal.Ring
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.blowup_hs_isomorphism.underlying_q_bijection.exceptional_gysin_self_intersection.normal_euler_class.evaluate_derivative
import SymplecticGeometry.Geometry.Manifold.VectorBundle.Pullback
import TauCeti.Geometry.Manifold.Complex.Analytic

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MvPolynomial
open scoped AlgebraicGeometry BigOperators TensorProduct Manifold ContDiff

namespace HodgeAtoms

set_option quotPrecheck false

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "Z[" X "," I "]" => Over.mk ((I).subschemeι ≫ (X).hom)

/-- Continuity of the frame pairing on representatives: for regular functions
`f_1, ..., f_r` on an open `U` of `X`, the map sending a pulled-back ambient tangent
vector over a centre point `z` lying over `U` to `df_j(v)` is continuous on the
pullback tangent bundle over the open locus. -/
theorem continuous_normalPairingFrame_onRepresentatives
    (X : Over S) [AlgebraicGeometry.IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    (I : X.left.IdealSheafData)
    [AlgebraicGeometry.IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.hom)]
    (r : ℕ) (_hr : 2 ≤ r)
    (_hcodim : ∀ z : I.subscheme, ∃ m : ℕ,
      (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
    (U : X.left.Opens) (f : Fin r → Γ(X.left, U)) :
    letI : SmoothOfRelativeDimension (TopologicalSpace.dim I.subscheme) Z[X,I].hom :=
      SmoothOfRelativeDimension.of_isIntegral (I.subschemeι ≫ X.hom)
    let i : Z[X,I] ⟶ X := Over.homMk I.subschemeι rfl
    have : IsClosedImmersion i.left := inferInstanceAs (IsClosedImmersion I.subschemeι)
    let emb : TauCeti.SmoothEmbedding
        𝓘(ℂ, Fin (TopologicalSpace.dim I.subscheme) → ℂ)
        𝓘(ℂ, Fin (TopologicalSpace.dim X.left) → ℂ) ω
        (ComplexPoint Z[X,I]) (ComplexPoint X) :=
      TauCeti.SmoothEmbedding.ofIsSmoothEmbedding (Point.map i)
        (closedImmersion_complexPoint_isSmoothEmbedding i
          (TopologicalSpace.dim X.left) (TopologicalSpace.dim I.subscheme))
    ∀ j : Fin r, ContinuousOn
      (fun q : Bundle.TotalSpace (Fin (TopologicalSpace.dim X.left) → ℂ)
          ((⇑emb) *ᵖ (TangentSpace 𝓘(ℂ, Fin (TopologicalSpace.dim X.left) → ℂ))) =>
        (mfderiv 𝓘(ℂ, Fin (TopologicalSpace.dim X.left) → ℂ) 𝓘(ℂ, ℂ)
          (fun w : ComplexPoint X => Point.evaluate U (f j) w) (emb q.proj) q.snd : ℂ))
      {q | emb q.proj ∈ Point.overOpen U} := by
  intro _i _hCI emb j q hq
  have hu : (emb q.proj).underlying ∈ U := hq
  have hF : ContMDiffAt 𝓘(ℂ, Fin (TopologicalSpace.dim X.left) → ℂ) 𝓘(ℂ, ℂ) 1
      (fun w : ComplexPoint X => Point.evaluate U (f j) w) (emb q.proj) := by
    rw [TauCeti.contMDiffAt_iff_eventually_mdifferentiableAt (n := 1) one_ne_zero]
    filter_upwards [(Point.isOpen_overOpen U).mem_nhds hq] with y hy
    exact mdifferentiableAt_evaluate y U hy (f j)
  exact (Bundle.Pullback.continuousAt_mfderiv_apply (⇑emb) hF le_rfl).continuousWithinAt

end HodgeAtoms
