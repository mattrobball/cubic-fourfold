module

public meta import HodgeAtoms.Blueprint.Attr
public import Other.AlgebraicGeometry.SmoothProjectiveVariety
public import HodgeAtoms.Nodes.«def».iritani.closed_immersion_complex_points_smooth_embedding
public import HodgeConjecture.Lemmas.AlgebraicGeometry.Cycle.Component.NormalCoordinates
public import TauCeti.Geometry.Manifold.SmoothEmbedding.NormalSpace.VectorBundle.Basic
public import HodgeAtoms.Nodes.«def».iritani.complex_vector_bundle_grothendieck_chern_public.masterNormalChernClass
public import HodgeAtoms.Nodes.«def».iritani.master_normal_chern_factors_public.embedOrdinaryToLocalized
public import HodgeAtoms.Nodes.«def».iritani.master_normal_chern_factors_public.masterNormalFactorX
public import HodgeAtoms.Nodes.«def».iritani.master_normal_chern_factors_public.masterNormalFactorZPos
public import Mathlib.CategoryTheory.Monoidal.Ring
public import HodgeAtoms.Nodes.«def».iritani.master_normal_chern_factors_public.master_scalar_weight_units
public import HodgeAtoms.Nodes.«def».iritani.master_normal_chern_factors_public.master_center_euler_unit
public import HodgeAtoms.Nodes.«def».iritani.master_normal_chern_factors_public.master_exceptional_line_unit

public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MvPolynomial
open scoped AlgebraicGeometry BigOperators TensorProduct Manifold ContDiff

namespace HodgeAtoms

set_option quotPrecheck false

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "Z[" X "," I "]" => Over.mk ((I).subschemeι ≫ (X).hom)

/-- The Chern classes `c_0, …, c_r` in `H^*(Z; ℂ)` of the normal bundle of a smooth centre `Z` of
codimension `r` in `X`, formed from the normal spaces at the complex points. -/
@[blueprint "center_normal_chern_class"]
def centerNormalChernClass (X : SmoothProjectiveComplexVariety) (I : X.scheme.IdealSheafData)
    [AlgebraicGeometry.IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)] (r : ℕ)
    (hcodim : ∀ z : I.subscheme, ∃ m : ℕ,
      (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z)) :
    Fin (r + 1) → OrdinaryCohomologyRing (ComplexPoint Z[X.over,I]) ℂ :=
  letI : SmoothOfRelativeDimension (TopologicalSpace.dim I.subscheme) Z[X.over,I].hom :=
    SmoothOfRelativeDimension.of_isIntegral (I.subschemeι ≫ X.over.hom)
  let i : Z[X.over,I] ⟶ X.over := Over.homMk I.subschemeι rfl
  have : IsClosedImmersion i.left := inferInstanceAs (IsClosedImmersion I.subschemeι)
  let emb : TauCeti.SmoothEmbedding
      𝓘(ℂ, Fin (TopologicalSpace.dim I.subscheme) → ℂ)
      𝓘(ℂ, Fin (TopologicalSpace.dim X.over.left) → ℂ) ω
      (ComplexPoint Z[X.over,I]) (ComplexPoint X.over) :=
    TauCeti.SmoothEmbedding.ofIsSmoothEmbedding (Point.map i)
      (closedImmersion_complexPoint_isSmoothEmbedding i
        (TopologicalSpace.dim X.over.left) (TopologicalSpace.dim I.subscheme))
  have hdim : Module.finrank ℂ (Fin r → ℂ) =
      Module.finrank ℂ (Fin (TopologicalSpace.dim X.over.left) → ℂ) -
      Module.finrank ℂ (Fin (TopologicalSpace.dim I.subscheme) → ℂ) := by
    have : JacobsonSpace I.subscheme :=
      LocallyOfFiniteType.jacobsonSpace (I.subschemeι ≫ X.over.hom)
    have hcl : closure (closedPoints I.subscheme) = Set.univ := by
      simpa using JacobsonSpace.closure_inter_closedPoints (X := I.subscheme) isClosed_univ
    obtain ⟨z, hz⟩ : (closedPoints I.subscheme).Nonempty := by
      rw [← closure_nonempty_iff, hcl]
      exact Set.univ_nonempty
    have hzX : IsClosed ({I.subschemeι z} : Set X.over.left) := by
      simpa [Set.image_singleton] using I.subschemeι.isClosedEmbedding.isClosedMap _ hz
    obtain ⟨m, hmZ, hmX⟩ := hcodim z
    have hZ : Order.coheight z = TopologicalSpace.dim I.subscheme :=
      SmoothOfRelativeDimension.coheight_eq_dimension_of_isClosed
        (f := I.subschemeι ≫ X.over.hom) z hz
    have hX : Order.coheight (I.subschemeι z) = TopologicalSpace.dim X.over.left :=
      SmoothOfRelativeDimension.coheight_eq_dimension_of_isClosed
        (f := X.over.hom) (I.subschemeι z) hzX
    have hmZ' : m = TopologicalSpace.dim I.subscheme := Nat.cast_injective (hmZ.trans hZ)
    have hmX' : m + r = TopologicalSpace.dim X.over.left := Nat.cast_injective (hmX.trans hX)
    simp only [Module.finrank_fin_fun]
    omega
  letI : FiberBundle (Fin r → ℂ) (fun z => emb.isImmersion.NormalSpace z WithTop.top_ne_zero) :=
    emb.normalSpaceFiberBundle WithTop.top_ne_zero hdim
  letI : VectorBundle ℂ (Fin r → ℂ) (fun z => emb.isImmersion.NormalSpace z WithTop.top_ne_zero) :=
    emb.normalSpaceVectorBundle WithTop.top_ne_zero hdim
  fun k => masterNormalChernClass (ComplexPoint Z[X.over,I]) (Fin r → ℂ)
    (fun z => emb.isImmersion.NormalSpace z WithTop.top_ne_zero) ℂ
    (k.cast (congrArg (· + 1) (Module.finrank_fin_fun ℂ).symm))

end HodgeAtoms
