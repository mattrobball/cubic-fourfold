module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.seidel_space.pairing
import HodgeAtoms.Nodes.change.descendant_bulk_coefficient
import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.«def».iritani.torus_borel_cohomology.api
import HodgeAtoms.Nodes.«def».iritani.master_normal_grothendieck_chern_public.ordinaryCohomologyPullback.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.is_virtual_fundamental_class
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.structure_constants.bulk_coefficient_bookkeeping.coefficient_finiteness_public.bulkKoszulSign
public import HodgeAtoms.Nodes.«def».iritani.seidel_space.fibre_localization_public.seidelFibreLocalizationModule
public import HodgeAtoms.Nodes.«def».iritani.seidel_space.fibre_localization_public.seidelFibreToLocalization
public import HodgeAtoms.Nodes.«def».iritani.seidel_space.lift_public.seidelBulkLift
public import HodgeAtoms.Nodes.«def».iritani.seidel_space.variety_public.IsSectionClass
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.finite_parameter_theorem.projective_effective_curve_homology
public import Mathlib.Algebra.Order.Archimedean.Real.Hom
public import Mathlib.Algebra.Order.Star.Rat
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic
public import Mathlib.Data.Multiset.Interval
public import Mathlib.Data.Rat.Denumerable
public import Mathlib.FieldTheory.IsRealClosed.Real
public import Mathlib.Topology.Algebra.Algebra.Rat
public import Mathlib.Topology.Instances.RatLemmas
public import Mathlib.Topology.UniformSpace.Ultra.Constructions

public noncomputable section

open AlgebraicGeometry CategoryTheory MonoidalCategory CartesianMonoidalCategory
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open scoped MonObj

namespace HodgeAtoms

local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))
local notation "BulkIndex[" d "]" => (({a : {n : ℕ // 0 < n} // Even (d a)} →₀ ℕ) ×
  Finset {a : {n : ℕ // 0 < n} // Odd (d a)})

/-- The exponents of a bulk monomial, as a multi-index on all bulk coordinates. -/
def bulkIndexExponent {d : {a : ℕ // 0 < a} → ℕ} (m : BulkIndex[d]) : {a : ℕ // 0 < a} →₀ ℕ :=
  m.1.mapDomain Subtype.val + ∑ a ∈ m.2, Finsupp.single a.val 1

/-- The bulk exponent of the empty monomial is zero. -/
theorem bulkIndexExponent_zero_pair {d : {a : ℕ // 0 < a} → ℕ} :
    bulkIndexExponent (d := d)
      ((0 : {a : {n : ℕ // 0 < n} // Even (d a)} →₀ ℕ),
        (∅ : Finset {a : {n : ℕ // 0 < n} // Odd (d a)})) = 0 := by
  simp [bulkIndexExponent]

/-- The sign operator of a torus-equivariant cohomology ring: multiplication by `(-1)^k` in
degree `k`, as a relation between a class and its image. -/
@[blueprint "torus_borel_sign_exists_unique"]
theorem torusBorelSign_existsUnique (κ Y : Type) [TopologicalSpace Y] [MulAction (κ → ℂˣ) Y] :
    ∃! s : torusBorelCohomology κ Y →ₗ[ℂ] torusBorelCohomology κ Y,
      ∀ x (n k : ℕ), ((s x).val n) k = (-1 : ℂ) ^ k • (x.val n) k := by
  classical
  let sgn : ∀ n : ℕ, OrdinaryCohomologyRing (torusBorelApproximation κ Y n) ℂ →ₗ[ℂ]
      OrdinaryCohomologyRing (torusBorelApproximation κ Y n) ℂ :=
    fun _ => DirectSum.lmap (fun k => ((-1 : ℂ) ^ k) • LinearMap.id)
  have hsgn : ∀ (n : ℕ) (z : OrdinaryCohomologyRing (torusBorelApproximation κ Y n) ℂ)
      (k : ℕ), ((sgn n z) k) = (-1 : ℂ) ^ k • (z k) := by
    intro n z k
    simp [sgn]
  let s : torusBorelCohomology κ Y →ₗ[ℂ] torusBorelCohomology κ Y :=
    { toFun := fun x => ⟨fun n => sgn n (x.val n), by
        rw [mem_torusBorelCohomology_iff]
        obtain ⟨hcompat, N, hbound⟩ := (mem_torusBorelCohomology_iff x.val).mp x.property
        refine ⟨fun n m h => ?_, N, fun n k hk => ?_⟩
        · ext k
          show (ordinaryCohomologyPullback ℂ (torusBorelInclusion κ Y h).hom
            (sgn m (x.val m))) k = (sgn n (x.val n)) k
          rw [Stack.ordinaryCohomologyPullback_apply, hsgn, map_smul,
            ← Stack.ordinaryCohomologyPullback_apply, hcompat n m h, hsgn]
        · show ((sgn n (x.val n)) k) = 0
          rw [hsgn, hbound n k hk, smul_zero]⟩
      map_add' := by
        intro x y
        apply Subtype.ext
        funext n
        simp [map_add]
      map_smul' := by
        intro c x
        apply Subtype.ext
        funext n
        simp [map_smul] }
  refine ⟨s, fun x n k => hsgn n (x.val n) k, fun s' hs' => ?_⟩
  ext x n k
  rw [hs' x n k]
  exact (hsgn n (x.val n) k).symm

/-- The sign operator of torus-equivariant cohomology, which multiplies degree `k` by `(-1)^k`. -/
@[blueprint "torus_borel_sign"]
def torusBorelSign (κ Y : Type) [TopologicalSpace Y] [MulAction (κ → ℂˣ) Y] :
    torusBorelCohomology κ Y →ₗ[ℂ] torusBorelCohomology κ Y :=
  (torusBorelSign_existsUnique κ Y).choose

section

variable {k : ℤ} {Y : SmoothProjectiveComplexVariety} [ModObj (T).X Y.over]
  [MulAction ℂˣ (ComplexPoint Y.over)] [ContinuousSMul ℂˣ (ComplexPoint Y.over)]

/-- The coefficient of the bulk monomial `θ^m` in the section-class sum
`Σ_n ⟨i_{0*} a₀, θ̂, …, θ̂, i_{∞*} a_∞⟩_{0,n+2,sec} / n!`, with the coordinates moved to the left.
The bulk class is `Σ_j θ^j e_j`, and `odd` is the parity of the coordinates. -/
@[blueprint "seidel_section_coefficient"]
def seidelSectionCoefficient (E : SeidelVariety k Y)
    (e : {a : ℕ // 0 < a} → BorelCohomologyRing (ComplexPoint Y.over) ℂ)
    (odd : {a : ℕ // 0 < a} → Bool) (sec : EquivariantNumericalCurveGroup Y.over)
    (m : {a : ℕ // 0 < a} →₀ ℕ) (a₀ : SeidelFibreCohomology 0 (ComplexPoint Y.over))
    (aInf : SeidelFibreCohomology k (ComplexPoint Y.over)) : MvPolynomial Bool ℂ :=
  descendantBulkCoefficient odd m fun word =>
    E.sectionCorrelator sec
      (seidelGysinZero k (ComplexPoint Y.over)
          (letI := seidelFibreAction 0 (ComplexPoint Y.over)
           ((torusBorelSign Bool (ComplexPoint Y.over))^[word.countP odd]) a₀) ::
        word.map (fun j => seidelBulkLift k (ComplexPoint Y.over) (e j)) ++
        [seidelGysinInfinity k (ComplexPoint Y.over) aInf])

open scoped Classical in
/-- An additive map from the completed module of the fibre over `[1,0]` to the Novikov-localized
completed module of the fibre over `[0,1]` is the untransported section-class correspondence of `β`
when `k = -βbar`, where `βbar` is the cocharacter coordinate of `β` (the integer whose cast to
`ℂ` is the weight-one pairing of `β`), `ordinary` is the ordinary inclusion of effective homology
classes into equivariant numerical curve classes, and, after multiplication by a Novikov monomial
which clears denominators, the coefficients of its values pair with every class of the target
fibre to the section-class invariants of the Seidel variety in the classes `-β + d`. -/
@[blueprint "is_seidel_correspondence"]
def IsSeidelCorrespondence (action : IsRankOneTorusAction Y)
    (E : SeidelVariety k Y) (d : {a : ℕ // 0 < a} → ℕ)
    (e : {a : ℕ // 0 < a} → BorelCohomologyRing (ComplexPoint Y.over) ℂ)
    (degM : ↥(projectiveEffectiveCurveHomology Y.over) →+ ℤ)
    (wt : ↥(projectiveEffectiveCurveHomology Y.over) →+ ℝ) (hwt : ∀ m, 0 ≤ wt m)
    (ordinary : ↥(projectiveEffectiveCurveHomology Y.over) →+
      EquivariantNumericalCurveGroup Y.over)
    (hordinary : ordinary = ordinaryEquivariantCurveClass Y.over)
    (β : EquivariantNumericalCurveGroup Y.over)
    (βbar : EquivariantNumericalCurveGroup Y.over →+ ℤ)
    (hβbar : ∀ b, ((βbar b : ℤ) : ℂ) = equivariantWeightOnePairing Y.over b)
    (hk : k = -βbar β)
    (F : seidelFibreCompletion 0 (ComplexPoint Y.over)
          ↥(projectiveEffectiveCurveHomology Y.over) degM wt d →+
        seidelFibreLocalization k (ComplexPoint Y.over)
          ↥(projectiveEffectiveCurveHomology Y.over) degM wt d hwt) : Prop :=
  ∀ x, (∃ (δ : ↥(projectiveEffectiveCurveHomology Y.over))
      (y : seidelFibreCompletion k (ComplexPoint Y.over)
        ↥(projectiveEffectiveCurveHomology Y.over) degM wt d),
      AddMonoidAlgebra.single δ (1 : ℂ) • F x =
        seidelFibreToLocalization k (ComplexPoint Y.over) _ degM wt hwt d y) ∧
    ∀ (δ : ↥(projectiveEffectiveCurveHomology Y.over))
      (y : seidelFibreCompletion k (ComplexPoint Y.over)
        ↥(projectiveEffectiveCurveHomology Y.over) degM wt d),
      AddMonoidAlgebra.single δ (1 : ℂ) • F x =
        seidelFibreToLocalization k (ComplexPoint Y.over) _ degM wt hwt d y →
      ∀ q mb aInf, seidelFibrePairing k Y action
          (gradedNovikovBulkCoeff ℂ (SeidelFibreCohomology k (ComplexPoint Y.over))
            (seidelFibreGrading k (ComplexPoint Y.over)) _ degM wt d q mb y) aInf =
        ∑ᶠ t : ↥(projectiveEffectiveCurveHomology Y.over) × BulkIndex[d] × BulkIndex[d],
          if bulkIndexExponent t.2.1 + bulkIndexExponent t.2.2 = bulkIndexExponent mb then
            ((bulkKoszulSign (fun a => (d a : ℤ))
              ((bulkIndexExponent t.2.1).toMultiset.sort ++
                (bulkIndexExponent t.2.2).toMultiset.sort).get : ℤ) : ℂ) •
              seidelSectionCoefficient E e (fun a => decide (d a % 2 = 1))
                (-β + ordinary q - ordinary δ - ordinary t.1) (bulkIndexExponent t.2.2)
                (gradedNovikovBulkCoeff ℂ (SeidelFibreCohomology 0 (ComplexPoint Y.over))
                  (seidelFibreGrading 0 (ComplexPoint Y.over)) _ degM wt d t.1 t.2.1 x) aInf
          else 0

end

end HodgeAtoms
