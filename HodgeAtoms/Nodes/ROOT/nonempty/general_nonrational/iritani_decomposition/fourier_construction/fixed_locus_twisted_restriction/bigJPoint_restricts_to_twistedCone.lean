module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.master_normal_chern_factors_public.embedOrdinaryToLocalized
public import HodgeAtoms.Nodes.«def».iritani.master_normal_chern_factors_public.masterNormalFactorX
public import HodgeAtoms.Nodes.«def».iritani.master_normal_chern_factors_public.masterNormalFactorZPos
public import HodgeAtoms.Nodes.«def».iritani.master_equivariant_j_function
public import HodgeAtoms.Nodes.«def».iritani.master_normal_chern_factors_public.localizedZ
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data_public.masterCenterNormalData
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.admissible_substitution.laurent_coefficient_map
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_public.complexPoint_continuousSMul
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.lifted_torus_action
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.normal_weight_decomposition
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.localized_laurent_class
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.equivariant_big_j_point
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.restricts_to_twisted_cone
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.center_normal_chern_class
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.eulerLoopCoeff_ext_of_basis
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.eulerLoop_positive_input
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.bigJFixedExpansionStages
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.bigJFixedVertex_negative
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.positive_part
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.restricts_to_twisted_cone.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.twisted_cone_point.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.stage_expansion_at_zero.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.pullback_compatibility.api
import HodgeAtoms.Nodes.«def».iritani.center_inverse_lambda_expansion.exists

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open scoped MonObj
open HodgeAtoms.QRR
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes

namespace HodgeAtoms

set_option quotPrecheck false
set_option cleanup.letToHave false

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)
local notation "T'" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))
local notation "Z[" X "," I "]" => Over.mk ((I).subschemeι ≫ (X).hom)
local notation "Bl[" X "," I "]" => Over.mk ((I).blowUpπ ≫ (X).hom)
open scoped TensorProduct
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.center_maps.finite_pushforward_fibers

/-- For a smooth projective complex variety with rank-one torus action and an ample class, restrict a rational equivariant big J point with even total input and finite parameter sublevels to a fixed component. For any decomposition of its normal bundle into nonzero weights and any homogeneous cohomology basis, the expansion at zero belongs to the inverse Euler twisted cone with degrees pushed forward to the ambient variety. -/
theorem bigJPoint_restricts_to_twistedCone :
    ∀ (Y : SmoothProjectiveComplexVariety) [ModObj (T).X Y.over],
      letI : MulAction (𝟙_ (Over S) ⟶ (T).X) (ComplexPoint Y.over) :=
        CategoryTheory.Hom.mulAction (𝟙_ (Over S))
      letI : MulAction ℂˣ (ComplexPoint Y.over) :=
        MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
      letI : ContinuousSMul ℂˣ (ComplexPoint Y.over) := complexPoint_continuousSMul Y.over
      letI : ModObj (T').X Y.over := liftedTorusModObj Y.over
      ∀ (A : InvertibleSheaf Y.over.left), IsAmple Y.over.left A →
      ∀ (F : SmoothProjectiveComplexVariety) (i : F.over ⟶ Y.over) [IsClosedImmersion i.left],
        IsTorusFixedComponent Y F i →
      ∀ {Wt : Finset ℤ} (hWt : 0 ∉ Wt) (V : Wt → FiniteLocallyFreeSheaf F.scheme),
        IsNormalWeightDecomposition Y F i Wt V →
      ∀ {J : Type} [LinearOrder J] (degx : J → ℤ) (pos : J → ℕ),
        (∀ n, {j | pos j ≤ n}.Finite) →
      ∀ {ν : Type} [Fintype ν] [DecidableEq ν] (φ : Module.Basis ν ℂ (CohomologyRing F))
        (deg : ν → ℕ), (∀ j, φ j ∈ DirectSum.summand ℂ (cohomologyPart F) (deg j)) →
      ∀ fam : effectiveNumericalCurveClasses Y.over.hom → (J →₀ ℕ) →
          LocalizedBorelLoopCohomology (ComplexPoint Y.over) ℂ,
        IsEquivariantBigJPoint Y A degx pos fam →
        RestrictsToInverseEulerTwistedCone Y F i hWt V A degx pos φ deg fam := by
  intro Y act
  letI : MulAction (𝟙_ (Over S) ⟶ (T).X) (ComplexPoint Y.over) :=
    CategoryTheory.Hom.mulAction (𝟙_ (Over S))
  letI : MulAction ℂˣ (ComplexPoint Y.over) :=
    MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
  letI : ContinuousSMul ℂˣ (ComplexPoint Y.over) := complexPoint_continuousSMul Y.over
  letI : ModObj (T').X Y.over := liftedTorusModObj Y.over
  refine fun A ha F i _ hi {_} hw V hv {_} _ degx pos hp {_} _ _ φ deg hd fam hj => ?_
  letI : MulAction ℂˣ (ComplexPoint F.over) :=
    Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint F.over))
  letI : ContinuousSMul ℂˣ (ComplexPoint F.over) :=
    trivialTorusAction_continuousSMul (ComplexPoint F.over)
  have heq := fixedComponent_point_equivariance Y F i hi
  choose e he using fun d m => exists_centerInverseLambdaExpansion (ComplexPoint F.over)
    (localizedBorelPullback (Point.continuousMap i) heq (fam d m))
  obtain ⟨f, hf, h0⟩ := bigJFixedExpansionStages Y A ha F i hi degx pos hp fam hj heq e he
  obtain ⟨τ, hτ, hpos, hz, hcoeff⟩ := eulerLoop_positive_input _ degx pos f
    ((hasInverseLambdaStageCoefficients_iff _ _ _ e f).mp hf).1 h0
  apply (restrictsToInverseEulerTwistedCone_iff Y F i hw V A degx pos φ deg fam).mpr
  refine ⟨heq, e, f, he, hf, (isInverseEulerTwistedConePoint_iff F hw V (novikovDegree Y)
    (energyOnEffectiveNumericalClasses Y.over.hom A) degx pos
    (numericalInclusionPushforward (Z := F) (Y := Y) i.left (Over.w i)) φ deg f).mpr
    ⟨τ, hτ, hpos, hz, hcoeff, ?_⟩⟩
  intro n
  apply eulerLoopCoeff_ext_of_basis _ degx pos φ n
  intro k
  by_cases hk : k < 0
  · exact bigJFixedVertex_negative Y A ha F i hi hw V hv degx pos hp φ deg hd fam hj
      heq e he f τ hf hτ hpos hz hcoeff n k hk
  have hc := hcoeff n k
  have hJ := eulerJStage_positivePart (novikovDegree Y) _ degx pos
    (numericalInclusionPushforward (Z := F) (Y := Y) i.left (Over.w i))
    (eulerNormalizationTwistedCorrelator F hw V) φ deg
    (fun j => equivariantEulerClass F hw V * (1 ⊗ₜ[ℂ] dualVectors F φ j)) (fun _ => 1)
    n (τ n) (hpos n) k
  rw [if_pos (le_of_not_gt hk), map_sub] at hc hJ
  exact sub_left_inj.mp (hJ.symm.trans hc)

end HodgeAtoms
