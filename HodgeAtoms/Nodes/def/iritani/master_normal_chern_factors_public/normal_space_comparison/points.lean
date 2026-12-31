module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.closed_immersion_complex_points_smooth_embedding
public import HodgeConjecture.Lemmas.AlgebraicGeometry.Cycle.Component.NormalCoordinates
public import HodgeConjecture.Definitions.Topology.Dimension.Basic
public import HodgeConjecture.Lemmas.AlgebraicGeometry.Smooth.Equidimensional
public import TauCeti.Geometry.Manifold.SmoothEmbedding.NormalSpace.VectorBundle.Basic
public import HodgeAtoms.Nodes.«def».topological_vector_bundle_on_points
public import TauCeti.AlgebraicGeometry.NormalCone.Basic
public import Mathlib.CategoryTheory.Monoidal.Ring
import HodgeAtoms.Nodes.«def».iritani.master_normal_chern_factors_public.normal_space_comparison.conormalFinite
import HodgeAtoms.Nodes.«def».iritani.master_normal_chern_factors_public.normal_space_comparison.points.bundle_iso
import HodgeAtoms.Nodes.«def».iritani.master_normal_chern_factors_public.normal_space_comparison.points.coordinate_family
import HodgeAtoms.Nodes.«def».topological_vector_bundle_on_points.api
import TauCeti.AlgebraicGeometry.VectorBundle.Stalk

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MvPolynomial
open scoped AlgebraicGeometry BigOperators TensorProduct Manifold ContDiff

namespace HodgeAtoms

set_option quotPrecheck false

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "Z[" X "," I "]" => Over.mk ((I).subschemeι ≫ (X).hom)

/-- The topological normal space bundle of `Z(C)` in `X(C)` is fibrewise continuously
linearly isomorphic to the topological vector bundle on points associated to the algebraic
normal bundle `N` (any fixed-rank sheaf isomorphic to the dual of the conormal sheaf),
for every atlas of frames `a` of `N`. -/
@[blueprint "normal_space_iso_dual_conormal_points"]
theorem normalSpace_iso_dual_conormal_points
    (X : Over S) [AlgebraicGeometry.IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    (I : X.left.IdealSheafData)
    [AlgebraicGeometry.IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.hom)]
    (r : ℕ) (hr : 2 ≤ r)
    (hcodim : ∀ z : I.subscheme, ∃ m : ℕ,
      (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
    (N : TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.FixedRank Z[X,I].left r)
    (e : N.obj.obj ≅ SheafOfModules.dual (Scheme.Hom.conormal I.subschemeι).obj)
    (a : TopologicalVectorBundleOnPointsAtlas Z[X,I] r N.obj.obj) :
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
    have hdim : Module.finrank ℂ (Fin r → ℂ) =
        Module.finrank ℂ (Fin (TopologicalSpace.dim X.left) → ℂ) -
        Module.finrank ℂ (Fin (TopologicalSpace.dim I.subscheme) → ℂ) := by
      have : JacobsonSpace I.subscheme :=
        LocallyOfFiniteType.jacobsonSpace (I.subschemeι ≫ X.hom)
      have hcl : closure (closedPoints I.subscheme) = Set.univ := by
        simpa using JacobsonSpace.closure_inter_closedPoints (X := I.subscheme) isClosed_univ
      obtain ⟨z, hz⟩ : (closedPoints I.subscheme).Nonempty := by
        rw [← closure_nonempty_iff, hcl]
        exact Set.univ_nonempty
      have hzX : IsClosed ({I.subschemeι z} : Set X.left) := by
        simpa [Set.image_singleton] using I.subschemeι.isClosedEmbedding.isClosedMap _ hz
      obtain ⟨m, hmZ, hmX⟩ := hcodim z
      have hZ : Order.coheight z = TopologicalSpace.dim I.subscheme :=
        SmoothOfRelativeDimension.coheight_eq_dimension_of_isClosed
          (f := I.subschemeι ≫ X.hom) z hz
      have hX : Order.coheight (I.subschemeι z) = TopologicalSpace.dim X.left :=
        SmoothOfRelativeDimension.coheight_eq_dimension_of_isClosed
          (f := X.hom) (I.subschemeι z) hzX
      have hmZ' : m = TopologicalSpace.dim I.subscheme := Nat.cast_injective (hmZ.trans hZ)
      have hmX' : m + r = TopologicalSpace.dim X.left := Nat.cast_injective (hmX.trans hX)
      simp only [Module.finrank_fin_fun]
      omega
    letI : FiberBundle (Fin r → ℂ) (fun z => emb.isImmersion.NormalSpace z WithTop.top_ne_zero) :=
      emb.normalSpaceFiberBundle WithTop.top_ne_zero hdim
    letI : VectorBundle ℂ (Fin r → ℂ) (fun z => emb.isImmersion.NormalSpace z WithTop.top_ne_zero) :=
      emb.normalSpaceVectorBundle WithTop.top_ne_zero hdim
    ∃ φ : ∀ z : ComplexPoint Z[X,I],
        emb.isImmersion.NormalSpace z WithTop.top_ne_zero ≃L[ℂ]
          (topologicalVectorBundleOnPoints Z[X,I] r N a).Fiber z,
      Continuous fun v : Bundle.TotalSpace (Fin r → ℂ)
          (fun z => emb.isImmersion.NormalSpace z WithTop.top_ne_zero) =>
        Bundle.TotalSpace.mk' (Fin r → ℂ) v.proj (φ v.proj v.snd) := by
  intro i hCI emb hdim
  haveI : SmoothOfRelativeDimension (TopologicalSpace.dim I.subscheme) Z[X,I].hom :=
    SmoothOfRelativeDimension.of_isIntegral (I.subschemeι ≫ X.hom)
  haveI : IsClosedImmersion i.left := hCI
  have hC := conormal_isFiniteLocallyFree X I r hr hcodim
  haveI : (Scheme.Hom.conormal I.subschemeι).obj.IsFinitePresentation := hC.2
  obtain ⟨c, hker, hchange, hcont⟩ := exists_normalCoordinates_family i
    (TopologicalSpace.dim X.left) (TopologicalSpace.dim I.subscheme)
    (M := (Scheme.Hom.conormal I.subschemeι).obj)
    (fun y => TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.free_stalk
      ⟨(Scheme.Hom.conormal I.subschemeι).obj, hC⟩ y)
    (fun y => TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.finite_stalk
      ⟨(Scheme.Hom.conormal I.subschemeι).obj, hC⟩ y)
    (Scheme.Hom.conormalObjIsoPullbackKer I.subschemeι).symm r N e a
  have hb : ∀ (j : a.I) (z : ComplexPoint Z[X,I]),
      z ∈ (topologicalVectorBundleOnPoints Z[X,I] r N a).baseSet j → z.underlying ∈ a.X j :=
    fun j z hz => by
      rw [topologicalVectorBundleOnPoints_baseSet] at hz
      exact hz
  exact exists_normalSpace_iso_of_coordinates (Point.map i) emb
    (TauCeti.SmoothEmbedding.coe_ofIsSmoothEmbedding _ _) WithTop.top_ne_zero hdim
    (topologicalVectorBundleOnPoints Z[X,I] r N a) c
    (fun j z hz => hker j z (hb j z hz))
    (fun j k z hj hk => hchange j k z (hb j z hj) (hb k z hk))
    (fun j q hq => hcont j q (hb j q.proj hq))

end HodgeAtoms
