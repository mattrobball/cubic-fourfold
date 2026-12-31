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
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.bigJFixedExpansionStages.expansion_support
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.bigJFixedExpansionStages.stage_construction
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.bigJFixedExpansionStages.origin_class
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.bounded_degree_finiteness.finite_ample_energy_sublevel
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.actual_ample_energy_on_effective_numerical_classes.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.smooth_projective_grothendieck_projective_compatibility
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.reconstruction_uniqueness.energy_apply.api
import HodgeAtoms.Nodes.«def».iritani.iritani_fixed_divisor_pullback
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.mirror_map_taylor_asymptotics.center_map_jacobian.child2_expansion_unique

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

/-- For a rational equivariant big J point on a smooth projective target with ample energy and finite parameter sublevels, the inverse-lambda expansions after pullback to a fixed component admit compatible Euler stages whose initial stage is z times the unit. -/
theorem bigJFixedExpansionStages :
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
      ∀ {J : Type} [LinearOrder J] (degx : J → ℤ) (pos : J → ℕ),
        (∀ n, {j | pos j ≤ n}.Finite) →
      ∀ fam : effectiveNumericalCurveClasses Y.over.hom → (J →₀ ℕ) →
          LocalizedBorelLoopCohomology (ComplexPoint Y.over) ℂ,
        IsEquivariantBigJPoint Y A degx pos fam →
        letI : MulAction ℂˣ (ComplexPoint F.over) :=
          Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint F.over))
        letI : ContinuousSMul ℂˣ (ComplexPoint F.over) :=
          trivialTorusAction_continuousSMul (ComplexPoint F.over)
        let ω := energyOnEffectiveNumericalClasses Y.over.hom A
        let H := CohomologyRing F
        ∀ (hi : ∀ (t : ℂˣ) (q : ComplexPoint F.over),
            Point.continuousMap i (t • q) = t • Point.continuousMap i q)
          (e : effectiveNumericalCurveClasses Y.over.hom → (J →₀ ℕ) →
            LaurentSeries (LaurentPolynomial H)),
          (∀ d m, CenterInverseLambdaExpansion (ComplexPoint F.over)
            (localizedBorelPullback (Point.continuousMap i) hi (fam d m)) (e d m)) →
          ∃ f : ∀ n, EulerLoopStage ω degx pos H n,
            HasInverseLambdaStageCoefficients ω degx pos e f ∧
            f 0 = (HahnSeries.single 1 1 : LaurentSeries (EulerStage ω degx pos 0)) ⊗ₜ[ℂ] (1 : H) := by
  intro Y act
  let : MulAction (𝟙_ (Over S) ⟶ (T).X) (ComplexPoint Y.over) :=
    CategoryTheory.Hom.mulAction (𝟙_ (Over S))
  let : MulAction ℂˣ (ComplexPoint Y.over) :=
    MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
  let : ContinuousSMul ℂˣ (ComplexPoint Y.over) := complexPoint_continuousSMul Y.over
  let : ModObj (T').X Y.over := liftedTorusModObj Y.over
  refine fun A hA F i _ _ {_} _ degx pos hpos fam hJ => ?_
  let : MulAction ℂˣ (ComplexPoint F.over) :=
    Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint F.over))
  let : ContinuousSMul ℂˣ (ComplexPoint F.over) :=
    trivialTorusAction_continuousSMul (ComplexPoint F.over)
  refine fun hi e he => ?_
  obtain ⟨N, b, M, hM⟩ := bigJFixed_cohomology_degree_bound F
  have hsupp : ∀ d m,
      (∃ K : ℤ, ∀ (a k : ℤ), k < K → ((e d m).coeff (-a)).coeff k = 0) ∧
      (∀ k : ℤ, {a : ℤ | ((e d m).coeff (-a)).coeff k ≠ 0}.Finite) :=
    fun d m => bigJFixed_expansion_support (ComplexPoint F.over) M hM
      (localizedBorelPullback (Point.continuousMap i) hi (fam d m)) (e d m) (he d m)
  have hω_fin : ∀ B : ℝ,
      {d : effectiveNumericalCurveClasses Y.over.hom |
        energyOnEffectiveNumericalClasses Y.over.hom A d ≤ B}.Finite :=
    fun B => finite_ampleEnergy_sublevel Y
      (smoothProjectiveComplexVariety_isGrothendieckProjective Y) A hA B
  obtain ⟨f, hf⟩ := bigJFixed_stage_exists (energyOnEffectiveNumericalClasses Y.over.hom A)
    degx pos b hω_fin hpos e (fun d m => (hsupp d m).1) (fun d m => (hsupp d m).2)
  have hω_pos : ∀ d : effectiveNumericalCurveClasses Y.over.hom,
      d ≠ 0 → (1 : ℝ) ≤ energyOnEffectiveNumericalClasses Y.over.hom A d := by
    intro d hd
    have hp := positiveEnergyOnEffectiveNumericalClasses Y A
      (smoothProjectiveComplexVariety_isGrothendieckProjective Y) hA d hd
    rw [energyOnEffectiveNumericalClasses_apply] at hp ⊢
    have hlt : (0 : ℤ) < degreeOnNumericalQuotient Y.over.hom A d.1 := by exact_mod_cast hp
    have hle : (1 : ℤ) ≤ degreeOnNumericalQuotient Y.over.hom A d.1 := by omega
    exact_mod_cast hle
  have hfam00 : fam 0 0 = localizedZ (ComplexPoint Y.over) :=
    bigJFixed_origin_eq_localizedZ Y A hA degx pos fam hJ
  have hpull00 : localizedBorelPullback (Point.continuousMap i) hi (fam 0 0) =
      localizedZ (ComplexPoint F.over) := by
    rw [hfam00]
    exact localizedBorelPullback_localizedZ (Point.continuousMap i) hi
  have he00 : e 0 0 = HahnSeries.single 0 (LaurentPolynomial.T 1) := by
    have he0 := he 0 0
    rw [hpull00] at he0
    exact centerInverseLambdaExpansion_unique (ComplexPoint F.over)
      (localizedZ (ComplexPoint F.over)) (e 0 0)
      (HahnSeries.single 0 (LaurentPolynomial.T 1)) he0
      (bigJFixed_expansion_localizedZ (ComplexPoint F.over))
  exact ⟨f, hf, bigJFixed_stage_zero_eq (energyOnEffectiveNumericalClasses Y.over.hom A)
    degx pos b hω_pos e f hf he00⟩

end HodgeAtoms
