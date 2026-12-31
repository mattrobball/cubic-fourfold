module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.closed_immersion_complex_points_smooth_embedding
public import HodgeConjecture.Lemmas.AlgebraicGeometry.Cycle.Component.NormalCoordinates
public import HodgeConjecture.Definitions.Topology.Dimension.Basic
public import HodgeConjecture.Lemmas.AlgebraicGeometry.Smooth.Equidimensional
public import TauCeti.Geometry.Manifold.SmoothEmbedding.NormalSpace.VectorBundle.Basic
public import HodgeAtoms.Nodes.«def».algebraic_bundle_chern_class
public import TauCeti.AlgebraicGeometry.NormalCone.Basic
public import HodgeAtoms.Nodes.«def».iritani.complex_vector_bundle_grothendieck_chern_public.masterNormalChernClass_congr
import HodgeAtoms.Nodes.«def».iritani.master_normal_chern_factors_public.normal_space_comparison.points
public import Mathlib.CategoryTheory.Monoidal.Ring

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MvPolynomial
open scoped AlgebraicGeometry BigOperators TensorProduct Manifold ContDiff

namespace HodgeAtoms

set_option quotPrecheck false

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "Z[" X "," I "]" => Over.mk ((I).subschemeι ≫ (X).hom)

/-- For every commutative ring `k`, the `k`-valued Grothendieck Chern classes of the
topological normal bundle of `Z(C)` in `X(C)` equal the algebraic Chern classes of any
rank-`r` bundle `N` isomorphic to the dual of the conormal sheaf. -/
@[blueprint "normal_space_chern_eq_algebraic"]
theorem masterNormalChernClass_normalSpace_eq_algebraic
    (X : Over S) [AlgebraicGeometry.IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    (I : X.left.IdealSheafData)
    [AlgebraicGeometry.IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.hom)]
    (r : ℕ) (hr : 2 ≤ r)
    (hcodim : ∀ z : I.subscheme, ∃ m : ℕ,
      (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
    (N : TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.FixedRank Z[X,I].left r)
    (e : N.obj.obj ≅ SheafOfModules.dual (Scheme.Hom.conormal I.subschemeι).obj)
    (a : TopologicalVectorBundleOnPointsAtlas Z[X,I] r N.obj.obj)
    (k : Type) [CommRing k] :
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
    masterNormalChernClass (ComplexPoint Z[X,I]) (Fin r → ℂ)
        (fun z => emb.isImmersion.NormalSpace z WithTop.top_ne_zero) k =
      algebraicBundleChernClass Z[X,I] r N k := by
  intro _i _hCI emb _hdim
  letI : SmoothOfRelativeDimension (TopologicalSpace.dim I.subscheme) Z[X,I].hom :=
    SmoothOfRelativeDimension.of_isIntegral (I.subschemeι ≫ X.hom)
  letI : FiberBundle (Fin r → ℂ) (fun z => emb.isImmersion.NormalSpace z WithTop.top_ne_zero) :=
    emb.normalSpaceFiberBundle WithTop.top_ne_zero _hdim
  letI : VectorBundle ℂ (Fin r → ℂ) (fun z => emb.isImmersion.NormalSpace z WithTop.top_ne_zero) :=
    emb.normalSpaceVectorBundle WithTop.top_ne_zero _hdim
  obtain ⟨φ, hφ⟩ := normalSpace_iso_dual_conormal_points X I r hr hcodim N e a
  rw [algebraicBundleChernClass_eq Z[X,I] r N a k]
  exact masterNormalChernClass_congr _ _ _ _ φ hφ k

end HodgeAtoms
