module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.closed_immersion_complex_points_smooth_embedding
public import HodgeConjecture.Lemmas.AlgebraicGeometry.Cycle.Component.NormalCoordinates
public import TauCeti.Geometry.Manifold.SmoothEmbedding.NormalSpace.VectorBundle.Basic
public import HodgeAtoms.Nodes.«def».iritani.complex_vector_bundle_grothendieck_chern_public.masterNormalChernClass
public import HodgeAtoms.Nodes.«def».iritani.master_normal_chern_factors_public.embedOrdinaryToLocalized
public import HodgeAtoms.Nodes.«def».iritani.master_normal_chern_factors_public.masterNormalFactorX
public import HodgeAtoms.Nodes.«def».iritani.master_normal_chern_factors_public.masterNormalFactorZPos
public import Mathlib.CategoryTheory.Monoidal.Ring

import HodgeAtoms.Nodes.«def».iritani.master_normal_chern_factors_public.master_scalar_weight_units
import HodgeAtoms.Nodes.«def».iritani.master_normal_chern_factors_public.master_center_euler_unit
import HodgeAtoms.Nodes.«def».iritani.master_normal_chern_factors_public.master_exceptional_line_unit

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MvPolynomial
open scoped AlgebraicGeometry BigOperators TensorProduct Manifold ContDiff

namespace HodgeAtoms

set_option quotPrecheck false

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)
local notation "Pline" => Over.mk (ProjectiveSpace.toBase (Fin 2) S)
local notation "Z[" X "," I "]" => Over.mk ((I).subschemeι ≫ (X).hom)
local notation "Bl[" X "," I "]" => Over.mk ((I).blowUpπ ≫ (X).hom)








/-- For every integer `c`, all four normal-bundle Chern factors lie in the center of the
corresponding localized equivariant cohomology ring and are units in that center. -/
@[blueprint "master_normal_chern_factors"]
theorem masterNormalFactors_central_and_isUnit
    (X : Over S) [AlgebraicGeometry.IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    (I : X.left.IdealSheafData)
    [AlgebraicGeometry.IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.hom)]
    (r : ℕ) (hr : 2 ≤ r)
    (hcodim : ∀ z : I.subscheme, ∃ m : ℕ,
      (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
    {model : Σ G : Grp (Over S), ModObj G.X Pline}
    (g : degenerationGeometry X I model)
    (c : ℤ) :
    letI : MulAction ℂˣ (ComplexPoint X) :=
      Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint X))
    letI : ContinuousSMul ℂˣ (ComplexPoint X) := trivialTorusAction_continuousSMul (ComplexPoint X)
    letI : MulAction ℂˣ (ComplexPoint Z[X,I]) :=
      Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint Z[X,I]))
    letI : ContinuousSMul ℂˣ (ComplexPoint Z[X,I]) :=
      trivialTorusAction_continuousSMul (ComplexPoint Z[X,I])
    letI : MulAction ℂˣ (ComplexPoint Bl[X,I]) :=
      Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint Bl[X,I]))
    letI : ContinuousSMul ℂˣ (ComplexPoint Bl[X,I]) :=
      trivialTorusAction_continuousSMul (ComplexPoint Bl[X,I])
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
    let ch : Fin (r + 1) → OrdinaryCohomologyRing (ComplexPoint Z[X,I]) ℂ :=
      fun k => masterNormalChernClass (ComplexPoint Z[X,I]) (Fin r → ℂ)
        (fun z => emb.isImmersion.NormalSpace z WithTop.top_ne_zero) ℂ
        (k.cast (congrArg (· + 1) (Module.finrank_fin_fun ℂ).symm))
    (∃ h : masterNormalFactorX X c ∈ Subring.center (LocalizedBorelLoopCohomology (ComplexPoint X) ℂ),
      IsUnit (⟨masterNormalFactorX X c, h⟩ :
        Subring.center (LocalizedBorelLoopCohomology (ComplexPoint X) ℂ))) ∧
    (∃ h : masterNormalFactorZNeg (ComplexPoint Z[X,I]) r ch c ∈
        Subring.center (LocalizedBorelLoopCohomology (ComplexPoint Z[X,I]) ℂ),
      IsUnit (⟨masterNormalFactorZNeg (ComplexPoint Z[X,I]) r ch c, h⟩ :
        Subring.center (LocalizedBorelLoopCohomology (ComplexPoint Z[X,I]) ℂ))) ∧
    (∃ h : masterNormalFactorZPos X I c ∈
        Subring.center (LocalizedBorelLoopCohomology (ComplexPoint Z[X,I]) ℂ),
      IsUnit (⟨masterNormalFactorZPos X I c, h⟩ :
        Subring.center (LocalizedBorelLoopCohomology (ComplexPoint Z[X,I]) ℂ))) ∧
    (∃ h : masterNormalFactorXt X I g c ∈
        Subring.center (LocalizedBorelLoopCohomology (ComplexPoint Bl[X,I]) ℂ),
      IsUnit (⟨masterNormalFactorXt X I g c, h⟩ :
        Subring.center (LocalizedBorelLoopCohomology (ComplexPoint Bl[X,I]) ℂ))) := by
  obtain ⟨hx, hp⟩ := masterScalarWeightUnits X I c
  exact ⟨hx, masterCenterEulerUnit X I r hr hcodim c, hp,
    masterExceptionalLineUnit X I r hr hcodim g c⟩

end HodgeAtoms
