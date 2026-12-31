module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeConjecture.Lemmas.AlgebraicGeometry.Cycle.Component.NormalCoordinates
public import TauCeti.Geometry.Manifold.SmoothEmbedding.NormalSpace.VectorBundle.Basic
public import HodgeAtoms.Nodes.«def».iritani.master_normal_chern_factors_public.masterNormalFactorX
public import HodgeAtoms.Nodes.«def».iritani.master_normal_chern_factors_public.masterNormalFactorZPos
public import Mathlib.CategoryTheory.Monoidal.Ring
import HodgeAtoms.Nodes.«def».iritani.master_normal_chern_factors.api
import HodgeAtoms.Nodes.«def».iritani.master_normal_chern_factors_public.localizedZ.api
import HodgeAtoms.Nodes.«def».iritani.master_normal_chern_factors_public.masterNormalFactorX.api
import HodgeAtoms.Nodes.«def».iritani.master_normal_chern_factors_public.masterNormalFactorZPos.api

public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MvPolynomial
open scoped AlgebraicGeometry BigOperators TensorProduct Manifold ContDiff

namespace HodgeAtoms

set_option quotPrecheck false

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)
local notation "Pline" => Over.mk (ProjectiveSpace.toBase (Fin 2) S)
local notation "Z[" X "," I "]" => Over.mk ((I).subschemeι ≫ (X).hom)
local notation "Bl[" X "," I "]" => Over.mk ((I).blowUpπ ≫ (X).hom)

/-- The two pure weight factors are central units. -/
@[blueprint "master_scalar_weight_units"]
theorem masterScalarWeightUnits
    (X : Over S) (I : X.left.IdealSheafData) (c : ℤ) :
    letI : MulAction ℂˣ (ComplexPoint X) :=
      Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint X))
    letI : ContinuousSMul ℂˣ (ComplexPoint X) := trivialTorusAction_continuousSMul (ComplexPoint X)
    letI : MulAction ℂˣ (ComplexPoint Z[X,I]) :=
      Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint Z[X,I]))
    letI : ContinuousSMul ℂˣ (ComplexPoint Z[X,I]) :=
      trivialTorusAction_continuousSMul (ComplexPoint Z[X,I])
    (∃ h : masterNormalFactorX X c ∈ Subring.center (LocalizedBorelLoopCohomology (ComplexPoint X) ℂ),
      IsUnit (⟨masterNormalFactorX X c, h⟩ :
        Subring.center (LocalizedBorelLoopCohomology (ComplexPoint X) ℂ))) ∧
    (∃ h : masterNormalFactorZPos X I c ∈
        Subring.center (LocalizedBorelLoopCohomology (ComplexPoint Z[X,I]) ℂ),
      IsUnit (⟨masterNormalFactorZPos X I c, h⟩ :
        Subring.center (LocalizedBorelLoopCohomology (ComplexPoint Z[X,I]) ℂ))) := by
  have hLinearUnit :
      ∀ (F : Type) [TopologicalSpace F] [MulAction ℂˣ F] [ContinuousSMul ℂˣ F] (s : ℂ),
        s ≠ 0 →
        ∃ h : s • localizedLambda F + (c : ℂ) • localizedZ F ∈
            Subring.center (LocalizedBorelLoopCohomology F ℂ),
          IsUnit (⟨s • localizedLambda F + (c : ℂ) • localizedZ F, h⟩ :
            Subring.center (LocalizedBorelLoopCohomology F ℂ)) := by
    intro F _ _ _ s hs
    let p : MvPolynomial Bool ℂ :=
      MvPolynomial.C s * MvPolynomial.X true + MvPolynomial.C (c : ℂ) * MvPolynomial.X false
    have hp_hom : p.IsHomogeneous 1 :=
      ((MvPolynomial.isHomogeneous_X ℂ true).C_mul s).add
        ((MvPolynomial.isHomogeneous_X ℂ false).C_mul (c : ℂ))
    have hp_ne : p ≠ 0 := by
      intro h0
      have heval := congrArg (MvPolynomial.eval (fun b : Bool => if b then (1 : ℂ) else 0)) h0
      simp [p] at heval
      exact hs heval
    have hp_mem :
        p ∈ Submonoid.closure {q : MvPolynomial Bool ℂ | q ≠ 0 ∧ ∃ n : ℕ, q.IsHomogeneous n} :=
      Submonoid.subset_closure ⟨hp_ne, 1, hp_hom⟩
    have hp_unit :
        IsUnit (algebraMap (MvPolynomial Bool ℂ) (HomogeneousParameterLocalization ℂ) p) :=
      IsLocalization.map_units (HomogeneousParameterLocalization ℂ) ⟨p, hp_mem⟩
    let toCenter :
        HomogeneousParameterLocalization ℂ →+*
          Subring.center (LocalizedBorelLoopCohomology F ℂ) :=
      (algebraMap (HomogeneousParameterLocalization ℂ)
        (LocalizedBorelLoopCohomology F ℂ)).codRestrict
        (Subring.center (LocalizedBorelLoopCohomology F ℂ))
        (fun r => Subring.mem_center_iff.mpr fun x => (Algebra.commutes r x).symm)
    have hImgUnit :
        IsUnit (toCenter (algebraMap (MvPolynomial Bool ℂ) (HomogeneousParameterLocalization ℂ) p)) :=
      hp_unit.map toCenter
    have hVal :
        (toCenter (algebraMap (MvPolynomial Bool ℂ) (HomogeneousParameterLocalization ℂ) p) :
          LocalizedBorelLoopCohomology F ℂ) =
          s • localizedLambda F + (c : ℂ) • localizedZ F := by
      change algebraMap (HomogeneousParameterLocalization ℂ) (LocalizedBorelLoopCohomology F ℂ)
          (algebraMap (MvPolynomial Bool ℂ) (HomogeneousParameterLocalization ℂ) p) = _
      rw [← IsScalarTower.algebraMap_apply (MvPolynomial Bool ℂ)
        (HomogeneousParameterLocalization ℂ) (LocalizedBorelLoopCohomology F ℂ)]
      simp only [p, map_add, map_mul, ← localizedLambda_def, ← localizedZ_def,
        ← MvPolynomial.algebraMap_eq,
        ← IsScalarTower.algebraMap_apply ℂ (MvPolynomial Bool ℂ) (LocalizedBorelLoopCohomology F ℂ)]
      rw [← Algebra.smul_def, ← Algebra.smul_def]
    refine ⟨hVal ▸ (toCenter (algebraMap (MvPolynomial Bool ℂ)
      (HomogeneousParameterLocalization ℂ) p)).2, ?_⟩
    have hEq :
        (⟨s • localizedLambda F + (c : ℂ) • localizedZ F,
          hVal ▸ (toCenter (algebraMap (MvPolynomial Bool ℂ)
            (HomogeneousParameterLocalization ℂ) p)).2⟩ :
          Subring.center (LocalizedBorelLoopCohomology F ℂ)) =
        toCenter (algebraMap (MvPolynomial Bool ℂ) (HomogeneousParameterLocalization ℂ) p) :=
      Subtype.ext hVal.symm
    rw [hEq]
    exact hImgUnit
  refine ⟨?_, ?_⟩
  · let : MulAction ℂˣ (ComplexPoint X) :=
      Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint X))
    let : ContinuousSMul ℂˣ (ComplexPoint X) := trivialTorusAction_continuousSMul (ComplexPoint X)
    have hEqX :
        masterNormalFactorX X c =
          (-1 : ℂ) • localizedLambda (ComplexPoint X) +
            (c : ℂ) • localizedZ (ComplexPoint X) := by
      rw [masterNormalFactorX_def X c, zero_sub]
      exact congrArg (· + (c : ℂ) • localizedZ (ComplexPoint X))
        (neg_one_smul ℂ (localizedLambda (ComplexPoint X))).symm
    rw [hEqX]
    exact hLinearUnit (ComplexPoint X) (-1) (by norm_num)
  · let : MulAction ℂˣ (ComplexPoint Z[X,I]) :=
      Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint Z[X,I]))
    let : ContinuousSMul ℂˣ (ComplexPoint Z[X,I]) :=
      trivialTorusAction_continuousSMul (ComplexPoint Z[X,I])
    have hEqZ :
        masterNormalFactorZPos X I c =
          (1 : ℂ) • localizedLambda (ComplexPoint Z[X,I]) +
            (c : ℂ) • localizedZ (ComplexPoint Z[X,I]) := by
      rw [masterNormalFactorZPos_def X I c]
      exact congrArg (· + (c : ℂ) • localizedZ (ComplexPoint Z[X,I]))
        (one_smul ℂ (localizedLambda (ComplexPoint Z[X,I]))).symm
    rw [hEqZ]
    exact hLinearUnit (ComplexPoint Z[X,I]) 1 one_ne_zero

end HodgeAtoms
