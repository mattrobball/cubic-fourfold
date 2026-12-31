module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.master_fourier_homogeneous_input.leading.shift_leading
public import HodgeAtoms.Nodes.«def».iritani.master_fourier_homogeneous_input.leading.exceptional_leading
public import HodgeAtoms.Nodes.«def».iritani.master_fourier_homogeneous_input.leading.shift_generation
public import HodgeAtoms.Nodes.«def».iritani.master_fourier_homogeneous_input.leading.loop_linear_maps.api
public import HodgeAtoms.Nodes.«def».iritani.master_fourier_homogeneous_input.leading.loop_surjective
public import HodgeAtoms.Nodes.«def».iritani.graded_novikov_bulk.map
public import HodgeAtoms.Nodes.«def».iritani.rational_bulk_lattice_inclusion.api
public import HodgeAtoms.Nodes.«def».iritani.master_borel_kirwan_evaluation_public.masterKirwanMapTotal
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.blowup_fourier_isomorphism.kirwan_kernel_shift_generation.actual_kirwan_kernel_components
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.child4_public.gradedNovikovBulkCompletion.api
import HodgeAtoms.Nodes.«def».iritani.master_fourier_homogeneous_input.leading.kernel_generation_hShE
import HodgeAtoms.Nodes.«def».iritani.master_fourier_homogeneous_input.leading.kernel_generation_hdec
import HodgeAtoms.Nodes.«def».iritani.master_fourier_homogeneous_input.leading.kernel_generation_surj2

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory TauCeti.AlgebraicGeometry
open scoped MonObj
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.blowup_forward.direct_sum_condition.common_ring_domain.energy_completion_ring.energy_series_comm_ring
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.one_cycle_group

namespace HodgeAtoms

set_option quotPrecheck false

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)
local notation "Index" => {a : ℕ // 0 < a}
local notation "N₁[" X "]" => oneCycleGroup (X).left ⧸
  (⨅ L : InvertibleSheaf (X).left, (oneCyclePairing (X).hom L).ker)

/-- Kirwan kernel generation in the numerical completion: every loop class
`f` whose coefficients lie in the kernel of the total Kirwan map is the
leading term of `P(1)(incl c₁) + P(-1)(incl c₂) + incl s₃`, where `c₁, c₂`
are constants (supported at the zero curve class and trivial bulk monomial)
for the conjugated shifts `P(±1)`, and `c₃` is an exceptional constant
(coefficient `ĵ_*π̂^*γ`) whose inverse-shift image is divisible by `x·y⁻¹`
with quotient `s₃` of leading term
`i_{Z×ℙ¹*}(pr₁^* e^{z∂λ}γ) + i_X*α`. -/
@[blueprint "master_fourier_homogeneous_input_kirwan_kernel_generation"]
theorem masterFourierHomogeneousInput_kirwan_kernel_generation
    (X : SmoothProjectiveComplexVariety) (I : X.scheme.IdealSheafData)
    [IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)]
    (r : ℕ) (hr : 2 ≤ r)
    (hcodim : ∀ z : I.subscheme, ∃ m : ℕ,
      (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
    (g : degenerationGeometry X.over I
      ⟨T, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩)
    (h : DegenerationHyperplaneClasses g)
    (ω : AmpleRealDivisorClass (masterEquivariantTarget X I).scheme)
    (degree : Index → ℕ)
    (bulk : letI := masterTargetMulAction g
      letI := masterTarget_continuousSMul g
      Index → BorelCohomologyRing (ComplexPoint (masterEquivariantTarget X I).over) ℂ)
    (hbulk : ∀ a q, q ≠ degree a → (bulk a) q = 0) :
    letI := masterTargetModObj g
    letI := masterTargetMulAction g
    letI := masterTarget_continuousSMul g
    letI : MulAction ℂˣ (ComplexPoint X.over) :=
      Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint X.over))
    letI := trivialTorusAction_continuousSMul (ComplexPoint X.over)
    letI : MulAction ℂˣ (ComplexPoint (Over.mk (I.subschemeι ≫ X.over.hom))) :=
      Action.instMulAction
        (Action.trivial (V := Type) ℂˣ (ComplexPoint (Over.mk (I.subschemeι ≫ X.over.hom))))
    letI := trivialTorusAction_continuousSMul
      (ComplexPoint (Over.mk (I.subschemeι ≫ X.over.hom)))
    letI : MulAction ℂˣ (ComplexPoint (Over.mk (I.blowUpπ ≫ X.over.hom))) :=
      Action.instMulAction
        (Action.trivial (V := Type) ℂˣ (ComplexPoint (Over.mk (I.blowUpπ ≫ X.over.hom))))
    letI := trivialTorusAction_continuousSMul
      (ComplexPoint (Over.mk (I.blowUpπ ≫ X.over.hom)))
    letI := g.action
    letI : MulAction (𝟙_ (Over S) ⟶ (T).X) (ComplexPoint (masterBlowup X.over I)) :=
      CategoryTheory.Hom.mulAction (𝟙_ (Over S))
    letI : MulAction ℂˣ (ComplexPoint (masterBlowup X.over I)) :=
      MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
    letI := complexPoint_continuousSMul (masterBlowup X.over I)
    let W := masterEquivariantTarget X I
    let F := ComplexPoint W.over
    let D := effectiveNumericalCurveClasses W.structureMap
    let wt : D →+ ℝ := (ampleCurveEnergy W.structureMap ω).comp D.subtype
    let LGrading : TauCeti.InternalGrading ℂ (LocalizedBorelLoopCohomology F ℂ) ℤ :=
      ⟨localizedBorelLoopDegree F ℂ, localizedBorelLoopDegree_isInternal F ℂ⟩
    let incl := rationalBulkLatticeInclusion F D (novikovCurveDegree W) wt degree
    let P := masterConjugatedRationalBulkShift X I r hr hcodim g ω degree bulk hbulk
    let coeffC (q : D) (mb) (u) : LocalizedBorelLoopCohomology F ℂ :=
      gradedNovikovBulkCoeff ℂ (LocalizedBorelLoopCohomology F ℂ) LGrading
        D (novikovCurveDegree W) wt degree q mb u
    let coeffP (q : D) (mb) (u) : BorelLoopCohomologyRing F ℂ :=
      gradedNovikovBulkCoeff ℂ (BorelLoopCohomologyRing F ℂ) (borelLoopIntegerGrading F)
        D (novikovCurveDegree W) wt degree q mb u
    let ρ := masterBorelRestriction (R := ℂ) X.over I g
    let rXloop : BorelLoopCohomologyRing F ℂ →
        BorelLoopCohomologyRing (ComplexPoint X.over) ℂ :=
      borelLoopMap ((AlgHom.fst ℂ _ _).comp ρ).toLinearMap
    let rXtloop : BorelLoopCohomologyRing F ℂ →
        BorelLoopCohomologyRing (ComplexPoint (Over.mk (I.blowUpπ ≫ X.over.hom))) ℂ :=
      borelLoopMap ((AlgHom.snd ℂ _ _).comp ((AlgHom.snd ℂ _ _).comp ρ)).toLinearMap
    let push := masterBorelSupportGysin (R := ℂ) X.over I r hr hcodim g
    let exc := masterBorelExceptionalGysinPullback X.over
      ⟨inferInstance, inferInstance⟩ I r hr hcodim g h
    let xOrb : masterOrdinaryCoordinateSubgroup N₁[X.over] := ⟨(0, ![1, 0, 0]), rfl⟩
    let yOrb : masterOrdinaryCoordinateSubgroup N₁[X.over] := ⟨(0, ![0, 1, 0]), rfl⟩
    let κ := masterKirwanMapTotal X.over I g h
    ∀ f : BorelLoopCohomologyRing F ℂ, (∀ n : ℕ, κ (f.coeff n) = 0) →
      ∃ c₁ c₂ c₃ : gradedNovikovBulkCompletion ℂ (BorelLoopCohomologyRing F ℂ)
          (borelLoopIntegerGrading F) D (novikovCurveDegree W) wt degree,
        (∀ q mb, (q ≠ 0 ∨ mb ≠ (0, ∅)) → coeffP q mb c₁ = 0) ∧
        (∀ q mb, (q ≠ 0 ∨ mb ≠ (0, ∅)) → coeffP q mb c₂ = 0) ∧
        (∀ q mb, (q ≠ 0 ∨ mb ≠ (0, ∅)) → coeffP q mb c₃ = 0) ∧
        ∃ s₃ : gradedNovikovBulkCompletion ℂ (BorelLoopCohomologyRing F ℂ)
            (borelLoopIntegerGrading F) D (novikovCurveDegree W) wt degree,
          ∃ gam : BorelLoopCohomologyRing
              (ComplexPoint (Over.mk (I.subschemeι ≫ X.over.hom))) ℂ,
            ∃ α : BorelLoopCohomologyRing (ComplexPoint X.over) ℂ,
              coeffP 0 (0, ∅) c₃ = borelLoopMap exc gam ∧
              (∀ (q : D) mb,
                (∀ q' : D, masterEffectiveOrdinaryCoordinate X I r hr hcodim g q ≠
                  masterEffectiveOrdinaryCoordinate X I r hr hcodim g q' + (xOrb - yOrb)) →
                coeffC q mb (P (-1) (incl c₃)) = 0) ∧
              (∀ (q' : D) mb (q : D),
                masterEffectiveOrdinaryCoordinate X I r hr hcodim g q =
                  masterEffectiveOrdinaryCoordinate X I r hr hcodim g q' + (xOrb - yOrb) →
                coeffC q mb (P (-1) (incl c₃)) =
                  borelLoopToRational F (coeffP q' mb s₃)) ∧
              coeffP 0 (0, ∅) s₃ =
                borelLoopMap push.2.2 (borelLoopLambdaTranslate _ (fun t x => rfl) gam) +
                borelLoopMap push.2.1 α ∧
              borelLoopToRational F f =
                coeffC 0 (0, ∅) (P 1 (incl c₁) + P (-1) (incl c₂) + incl s₃) := by
  letI := masterTargetMulAction g
  letI := masterTarget_continuousSMul g
  letI : MulAction ℂˣ (ComplexPoint X.over) :=
    Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint X.over))
  letI := trivialTorusAction_continuousSMul (ComplexPoint X.over)
  letI : MulAction ℂˣ (ComplexPoint (Over.mk (I.subschemeι ≫ X.over.hom))) :=
    Action.instMulAction
      (Action.trivial (V := Type) ℂˣ (ComplexPoint (Over.mk (I.subschemeι ≫ X.over.hom))))
  letI := trivialTorusAction_continuousSMul
    (ComplexPoint (Over.mk (I.subschemeι ≫ X.over.hom)))
  letI : MulAction ℂˣ (ComplexPoint (Over.mk (I.blowUpπ ≫ X.over.hom))) :=
    Action.instMulAction
      (Action.trivial (V := Type) ℂˣ (ComplexPoint (Over.mk (I.blowUpπ ≫ X.over.hom))))
  letI := trivialTorusAction_continuousSMul
    (ComplexPoint (Over.mk (I.blowUpπ ≫ X.over.hom)))
  letI := g.action
  letI : MulAction (𝟙_ (Over S) ⟶ (T).X) (ComplexPoint (masterBlowup X.over I)) :=
    CategoryTheory.Hom.mulAction (𝟙_ (Over S))
  letI : MulAction ℂˣ (ComplexPoint (masterBlowup X.over I)) :=
    MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
  letI := complexPoint_continuousSMul (masterBlowup X.over I)
  intro W F D wt LGrading incl P coeffC coeffP ρ rXloop rXtloop push exc xOrb yOrb κ f hf
  apply Classical.byContradiction
  intro hgoal
  have hcomp := actualKirwanKernelComponents X.over I r hr hcodim g h
  obtain ⟨hXt, hX⟩ := kernelGeneration_surj2 X I g ρ (hcomp.1) (hcomp.2.1)
  let co : gradedNovikovBulkCompletion ℂ (BorelLoopCohomologyRing F ℂ)
        (borelLoopIntegerGrading F) D (novikovCurveDegree W) wt degree →ₗ[ℂ]
      BorelLoopCohomologyRing F ℂ :=
    gradedNovikovBulkCoeff ℂ (BorelLoopCohomologyRing F ℂ) (borelLoopIntegerGrading F)
      D (novikovCurveDegree W) wt degree 0 (0, ∅)
  let con : gradedNovikovBulkCompletion ℂ (BorelLoopCohomologyRing F ℂ)
        (borelLoopIntegerGrading F) D (novikovCurveDegree W) wt degree → Prop :=
    fun c => ∀ q mb, (q ≠ 0 ∨ mb ≠ (0, ∅)) → coeffP q mb c = 0
  have hcon : ∀ u, ∃ x, con x ∧ co x = u := fun u =>
    gradedNovikovBulkCompletion_exists_single ℂ (BorelLoopCohomologyRing F ℂ)
      (borelLoopIntegerGrading F) D (novikovCurveDegree W) wt degree 0 (0, ∅) u
  let LTm : gradedNovikovBulkCompletion ℂ (LocalizedBorelLoopCohomology F ℂ) LGrading
        D (novikovCurveDegree W) wt degree →ₗ[ℂ] LocalizedBorelLoopCohomology F ℂ :=
    gradedNovikovBulkCoeff ℂ (LocalizedBorelLoopCohomology F ℂ) LGrading
      D (novikovCurveDegree W) wt degree 0 (0, ∅)
  have hLTi : ∀ s, LTm (incl s) = borelLoopToRational F (co s) := fun s => by
    show gradedNovikovBulkCoeff ℂ (LocalizedBorelLoopCohomology F ℂ) LGrading
        D (novikovCurveDegree W) wt degree 0 (0, ∅)
        (rationalBulkLatticeInclusion F D (novikovCurveDegree W) wt degree s) =
      borelLoopToRational F (co s)
    rw [rationalBulkLatticeInclusion_eq_map]
    exact gradedNovikovBulkMap_coeff (borelLoopIntegerGrading F) LGrading D
      (novikovCurveDegree W) wt degree (borelLoopToRational F)
      (borelLoopLocalization_preservesDegree F) s 0 (0, ∅)
  let P₁m : BorelLoopCohomologyRing (ComplexPoint (Over.mk (I.blowUpπ ≫ X.over.hom))) ℂ →ₗ[ℂ]
        LocalizedBorelLoopCohomology F ℂ :=
    (borelLoopToRational F).comp (borelLoopMapLM push.1)
  let P₂m : BorelLoopCohomologyRing (ComplexPoint X.over) ℂ →ₗ[ℂ]
        LocalizedBorelLoopCohomology F ℂ :=
    (borelLoopToRational F).comp (borelLoopMapLM push.2.1)
  let P₃m : BorelLoopCohomologyRing (ComplexPoint (Over.mk (I.subschemeι ≫ X.over.hom))) ℂ →ₗ[ℂ]
        LocalizedBorelLoopCohomology F ℂ :=
    (borelLoopToRational F).comp (borelLoopMapLM push.2.2)
  let R₁m : BorelLoopCohomologyRing F ℂ →ₗ[ℂ]
        BorelLoopCohomologyRing (ComplexPoint (Over.mk (I.blowUpπ ≫ X.over.hom))) ℂ :=
    borelLoopMapLM ((AlgHom.snd ℂ _ _).comp ((AlgHom.snd ℂ _ _).comp ρ)).toLinearMap
  let R₂m : BorelLoopCohomologyRing F ℂ →ₗ[ℂ]
        BorelLoopCohomologyRing (ComplexPoint X.over) ℂ :=
    borelLoopMapLM ((AlgHom.fst ℂ _ _).comp ρ).toLinearMap
  let t₁m : BorelLoopCohomologyRing (ComplexPoint (Over.mk (I.blowUpπ ≫ X.over.hom))) ℂ →ₗ[ℂ]
        BorelLoopCohomologyRing (ComplexPoint (Over.mk (I.blowUpπ ≫ X.over.hom))) ℂ :=
    borelLoopLambdaTranslateNegLM _ (fun t x => rfl)
  let t₂m : BorelLoopCohomologyRing (ComplexPoint X.over) ℂ →ₗ[ℂ]
        BorelLoopCohomologyRing (ComplexPoint X.over) ℂ :=
    borelLoopLambdaTranslateLM _ (fun t x => rfl)
  let t₃m : BorelLoopCohomologyRing (ComplexPoint (Over.mk (I.subschemeι ≫ X.over.hom))) ℂ →ₗ[ℂ]
        BorelLoopCohomologyRing (ComplexPoint (Over.mk (I.subschemeι ≫ X.over.hom))) ℂ :=
    borelLoopLambdaTranslateLM _ (fun t x => rfl)
  have eP₁m : ∀ u, P₁m u = borelLoopToRational F (borelLoopMap push.1 u) := fun u =>
    congrArg (borelLoopToRational F) (borelLoopMapLM_apply push.1 u)
  have eP₂m : ∀ u, P₂m u = borelLoopToRational F (borelLoopMap push.2.1 u) := fun u =>
    congrArg (borelLoopToRational F) (borelLoopMapLM_apply push.2.1 u)
  have eP₃m : ∀ u, P₃m u = borelLoopToRational F (borelLoopMap push.2.2 u) := fun u =>
    congrArg (borelLoopToRational F) (borelLoopMapLM_apply push.2.2 u)
  have ht₁ : Function.Surjective t₁m := fun p =>
    ⟨borelLoopLambdaTranslateLM _ (fun t x => rfl) p,
      (borelLoopLambdaTranslateNegLM_apply _ _ _).trans
        ((congrArg _ (borelLoopLambdaTranslateLM_apply _ _ _)).trans
          (borelLoopLambdaTranslateNeg_comp_translate _ _ p))⟩
  have ht₂ : Function.Surjective t₂m := fun p =>
    ⟨borelLoopLambdaTranslateNegLM _ (fun t x => rfl) p,
      (borelLoopLambdaTranslateLM_apply _ _ _).trans
        ((congrArg _ (borelLoopLambdaTranslateNegLM_apply _ _ _)).trans
          (borelLoopLambdaTranslate_comp_neg _ _ p))⟩
  have ht₃ : Function.Surjective t₃m := fun p =>
    ⟨borelLoopLambdaTranslateNegLM _ (fun t x => rfl) p,
      (borelLoopLambdaTranslateLM_apply _ _ _).trans
        ((congrArg _ (borelLoopLambdaTranslateNegLM_apply _ _ _)).trans
          (borelLoopLambdaTranslate_comp_neg _ _ p))⟩
  have hSE := kernelGeneration_hShE X I r hr hcodim g h ω degree bulk hbulk
  have hS := hSE.1
  have hE := hSE.2
  obtain ⟨q', a', c', hfdec⟩ := kernelGeneration_hdec X I r hr hcodim g h ω degree bulk hbulk f hf
  have hf' : borelLoopToRational F f = P₁m q' + P₂m a' + P₃m c' := by
    rw [hfdec, eP₁m, eP₂m, eP₃m]
    exact (map_add (borelLoopToRational F) _ _).trans
      (congrArg₂ (· + ·) (map_add (borelLoopToRational F) _ _) (Eq.refl _))
  have key : ∀ {A : Type} [AddCommGroup A] {e x₁ x₂ x₃ p q c r : A},
      e = p + q + c → x₁ = p → x₂ = q - r → x₃ = c + r → e = x₁ + x₂ + x₃ := by
    intro A _ e x₁ x₂ x₃ p q c r he h₁ h₂ h₃
    rw [he, h₁, h₂, h₃]
    abel
  obtain ⟨u₃, hu₃⟩ := ht₃ c'
  obtain ⟨c₃, hc₃, s₃, α, ⟨gam, α', hg, hz, hsupp, hs₃'⟩, hs₃⟩ := hE u₃
  obtain ⟨u₁, hu₁⟩ := ht₁ q'
  obtain ⟨x₁, hx₁⟩ := hXt u₁
  obtain ⟨c₁, hc₁, hco₁⟩ := hcon x₁
  obtain ⟨u₂, hu₂⟩ := ht₂ (a' - α)
  obtain ⟨x₂, hx₂⟩ := hX u₂
  obtain ⟨c₂, hc₂, hco₂⟩ := hcon x₂
  have h₁ : LTm (P 1 (incl c₁)) = P₁m q' :=
    ((hS c₁ hc₁).1).trans (congrArg P₁m (((congrArg t₁m ((congrArg R₁m hco₁).trans hx₁))).trans hu₁))
  have h₂ : LTm (P (-1) (incl c₂)) = P₂m a' - P₂m α :=
    (((hS c₂ hc₂).2).trans (congrArg P₂m (((congrArg t₂m ((congrArg R₂m hco₂).trans hx₂))).trans
      hu₂))).trans (map_sub P₂m a' α)
  have h₃ : LTm (incl s₃) = P₃m c' + P₂m α :=
    ((hLTi s₃).trans (congrArg (borelLoopToRational F)
      (hs₃.trans (congrArg (fun y => borelLoopMapLM push.2.2 y + borelLoopMapLM push.2.1 α)
        hu₃)))).trans (map_add (borelLoopToRational F) _ _)
  have add3 : ∀ {M N : Type} {_ : AddCommMonoid M} {_ : AddCommMonoid N} {_ : Module ℂ M}
      {_ : Module ℂ N} (L : M →ₗ[ℂ] N) (x y z : M), L (x + y + z) = L x + L y + L z := by
    intro M N _ _ _ _ L x y z
    rw [map_add, map_add]
  refine hgoal ⟨c₁, c₂, c₃, hc₁, hc₂, hc₃, s₃, gam, α', hg, hz, hsupp, hs₃', ?_⟩
  exact (key hf' h₁ h₂ h₃).trans (add3 LTm _ _ _).symm

end HodgeAtoms
