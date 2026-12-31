module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.source_map_injective
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.source_map_injective.proper_pushforward_effective
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.euler_similarity.source_coefficient_map_rename
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.triple_root_property.full_bulk_index_equivalence
import HodgeAtoms.Nodes.def.proper_numerical_curve_pushforward.api.properNumericalCurvePushforward_mk
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.smooth_projective_grothendieck_projective_compatibility
import Mathlib.Data.Rat.Cast.CharZero
public import HodgeAtoms.Nodes.Concepts.SmoothConnectedClosedSubvariety
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.coefficient_rings
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.cubic_small_quantum_matrix.anticanonical_class.curve_degree_additive.effective_cartier_divisor_invertible_sheaf
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.euler_similarity.translated_coefficient_map_public.IsTranslatedEulerCoefficientMap
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.actual_ample_energy_on_effective_numerical_classes.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class_public.mixedKroneckerPairing
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class_public.projectiveCycleClass
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.lieberman.complexify
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.lieberman.rational_structure.pairing_compatibility
public import Hironaka.Algebra.Local.PowerSeriesRegular
public import Hironaka.Scheme.BlowUp.BlowUpAlong
public import Hironaka.Scheme.BlowUp.Glue.Global
public import Mathlib.Algebra.Lie.Basic
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.Analysis.InnerProductSpace.Positive
public import Mathlib.CategoryTheory.Limits.FunctorCategory.Filtered
public import Mathlib.CategoryTheory.Limits.FunctorCategory.Shapes.Products
public import Mathlib.Data.FunLike.Fintype
import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.RingTheory.GradedAlgebra.TensorProduct
public import Mathlib.RingTheory.Nilpotent.GeometricallyReduced
public import TauCeti.AlgebraicGeometry.Curves.Family
public import TauCeti.AlgebraicGeometry.Modules.GradedAlgebra.Sections
public import TauCeti.AlgebraicGeometry.Scheme.Regular.Scheme
public import TauCeti.CategoryTheory.ObjectProperty.FullSubcategory
public import TauCeti.CategoryTheory.Sites.Preadditive
import TauCeti.Data.Nat.Factorial.Basic
public import TauCeti.RingTheory.Nagata

public section

open AlgebraicGeometry AlgebraicTopology CategoryTheory
open TauCeti.AlgebraicGeometry (InvertibleSheaf)
open scoped TensorProduct

namespace HodgeAtoms

open Nodes.«def».proper_numerical_curve_pushforward
open Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open Nodes.ROOT.nonempty.general_nonrational.quantum_d_module
open Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing
  (oneCyclePairing)
open Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.one_cycle_group
  (oneCycleGroup)
open TauCeti.AlgebraicGeometry.Chow
  (cyclesOfDimension cycleClass mem_cyclesOfDimension_iff mem_pointsOfDimension)

local notation "Base" => Spec (CommRingCat.of ℂ)

set_option cleanup.letToHave false in
/-- The blowup's injective source substitution, written in the full ordered bulk variables,
satisfies the Euler coefficient formula with the given rational divisor classes. -/
@[blueprint "blowup_source_coefficient_map"]
theorem exists_blowupSourceCoefficientMap
    (Y : SmoothProjectiveComplexVariety) (n r : ℕ)
    [SmoothOfRelativeDimension n Y.structureMap]
    (I : Y.scheme.IdealSheafData)
    (hZ : SmoothConnectedClosedSubvariety Y.structureMap I.subschemeι
      (I.subschemeι ≫ Y.structureMap))
    [SmoothOfRelativeDimension (n - r) (I.subschemeι ≫ Y.structureMap)]
    (hr : 2 ≤ r) (hrn : r ≤ n)
    (O : Over Base) (e : O = Over.mk (I.blowUpπ ≫ Y.structureMap))
    [hIntegral : AlgebraicGeometry.IsIntegral O.left] [hSmooth : Smooth O.hom] [hProjective : IsProjective O.hom]
    [hDim : SmoothOfRelativeDimension (TopologicalSpace.dim O.left) O.hom]
    [hHausdorff : T2Space (ComplexPoint O)] [hCountable : SecondCountableTopology (ComplexPoint O)]
    (L : InvertibleSheaf Y.scheme) (hL : IsAmple Y.scheme L)
    (A : InvertibleSheaf O.left) (hA : IsAmple O.left A)
    (m s : ℕ) (hms : m ≤ s)
    (k : {i : Fin (s + 1) // m < i.val} → ℕ) (hk : ∀ i, 2 ≤ k i)
    (N : ℕ) (hN : 0 < N) (hdiv : (if Even r then r - 1 else 2 * (r - 1)) ∣ N)
    (ξ : Fin m → (TopCat.of (ComplexPoint O)).singularCohomology
      (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) 2)
    (pairing : Fin m → ↥(effectiveNumericalCurveClasses O.hom) →+ ℂ)
    (hPairing :
      let T := TopCat.of (ComplexPoint O)
      letI : O.left.Over Base := OverClass.fromOver O
      letI : LocallyOfFiniteType (O.left ↘ Base) := inferInstanceAs (LocallyOfFiniteType O.hom)
      letI : IsLocallyNoetherian O.left := LocallyOfFiniteType.isLocallyNoetherian O.hom
      let chow := (cycleClass (X := O.left) (k := 1)).comp
        (AddSubgroup.inclusion (show oneCycleGroup O.left ≤ cyclesOfDimension O.left 1 from
          fun _ hz => mem_cyclesOfDimension_iff.mpr
            (fun x hx => mem_pointsOfDimension.mpr ⟨1, hz x hx, rfl⟩)))
      let cycle := (projectiveCycleClass O 1).toAddMonoidHom.comp
        ((TensorProduct.mk ℤ ℚ _ 1).toAddMonoidHom.comp chow)
      ∀ j (β : ↥(effectiveNumericalCurveClasses O.hom)) (z : oneCycleGroup O.left),
        QuotientAddGroup.mk z = β.val →
          pairing j β = mixedKroneckerPairing ℂ T 2 (rationalToComplexCohomology T 2 (ξ j)) (cycle z)) :
    letI : O.left.Over Base := OverClass.fromOver O
    letI : IsProper (O.left ↘ Base) := IsProjective.isProper (f := O.hom)
    letI : SmoothOfRelativeDimension (TopologicalSpace.dim O.left) (O.left ↘ Base) := ‹_›
    let rings := coefficientRings (F := ℂ) O.left (TopologicalSpace.dim O.left) A hA ℂ m s hms k hk
    let energyY := energyOnEffectiveNumericalClasses Y.structureMap L
    let B := TauCeti.NovikovSeries (LaurentSeries ℂ) ↥(effectiveNumericalCurveClasses Y.structureMap) energyY
    letI : IsProper I.blowUpπ :=
      letI := LocallyOfFiniteType.isLocallyNoetherian Y.structureMap
      Scheme.IdealSheafData.blowUp.isProper_π I
    let blowupIso := eqToIso e
    let p : O.left ⟶ Y.scheme := blowupIso.hom.left ≫ I.blowUpπ
    let hp : p ≫ Y.structureMap = O.hom :=
      (Category.assoc _ _ _).trans (Over.w blowupIso.hom)
    letI : IsProper p := show IsProper (blowupIso.hom.left ≫ I.blowUpπ) from inferInstance
    let pushT : ↥(effectiveNumericalCurveClasses O.hom) →+ ↥(effectiveNumericalCurveClasses Y.structureMap) := AddMonoidHom.codRestrict
      ((properNumericalCurvePushforward p hp).comp (effectiveNumericalCurveClasses O.hom).subtype) _
      (fun β => SourceMapInjective.properPushforward_mem_effective p hp β.2)
    let exceptional := I.exceptionalDivisor
    let hExceptional : exceptional.IsEffectiveCartierIdeal :=
      (Scheme.IdealSheafData.isEffectiveCartier_iff_isInvertible exceptional).mpr
        (Scheme.IdealSheafData.blowUp.isInvertible_comap_π I)
    let OExceptional :=
      «ROOT.nonempty.general_nonrational.cubic_small_quantum_matrix.anticanonical_class.curve_degree_additive.effective_cartier_divisor_invertible_sheaf»
        exceptional hExceptional
    let comparisonPush := properNumericalCurvePushforward
      (v := O.hom) (w := I.blowUpπ ≫ Y.structureMap)
      blowupIso.hom.left (Over.w blowupIso.hom)
    let degreeT := (degreeOnNumericalQuotient (I.blowUpπ ≫ Y.structureMap) OExceptional).comp
      (comparisonPush.comp (effectiveNumericalCurveClasses O.hom).subtype)
    let divIdx (j : Fin m) : Fin (s + 1) :=
      ⟨j.val + 1, Nat.succ_lt_succ (j.isLt.trans_le hms)⟩
    let bulkIdx : Option {i : Fin (s + 1) // m < i.val} → Fin (s + 1) :=
      Option.elim' 0 Subtype.val
    ∃ ψ : rings.finiteHomogeneous →+* MvPowerSeries (Fin (s + 1)) B,
      Function.Injective ψ ∧
      IsTranslatedEulerCoefficientMap (energyOnEffectiveNumericalClasses O.hom A) energyY
        rings.finiteHomogeneous pushT (N • degreeT) pairing
        (MvPowerSeries.X ∘ bulkIdx) (MvPowerSeries.X ∘ divIdx) 0 ψ := by
  classical
  subst O
  let fBl := I.blowUpπ ≫ Y.structureMap
  let : I.blowUp.Over Base := OverClass.ofHom fBl
  let : IsProper I.blowUpπ := by
    let := LocallyOfFiniteType.isLocallyNoetherian Y.structureMap
    exact Scheme.IdealSheafData.blowUp.isProper_π I
  let : IsProper fBl := show IsProper (I.blowUpπ ≫ Y.structureMap) from inferInstance
  let : IsProper (I.blowUp ↘ Base) := ‹IsProper fBl›
  let : SmoothOfRelativeDimension n fBl :=
    smoothOfRelativeDimension_blowUpπ_comp Y.structureMap n r I hrn
  let : SmoothOfRelativeDimension n (I.blowUp ↘ Base) := ‹SmoothOfRelativeDimension n fBl›
  let : AlgebraicGeometry.IsIntegral I.blowUp := hIntegral
  let : Smooth fBl := hSmooth
  let : SmoothOfRelativeDimension (TopologicalSpace.dim I.blowUp) (I.blowUp ↘ Base) := hDim
  have hdim : TopologicalSpace.dim I.blowUp = n := SmoothOfRelativeDimension.dim_eq fBl n
  intro rings energyY B blowupIso p hp pushT exceptional hExceptional OExceptional comparisonPush
    degreeT divIdx bulkIdx
  let X := Over.mk fBl
  let : AlgebraicGeometry.IsIntegral X.left := hIntegral
  let : IsProjective X.hom := hProjective
  let : SmoothOfRelativeDimension n X.hom := ‹SmoothOfRelativeDimension n fBl›
  let : T2Space (ComplexPoint X) := hHausdorff
  let : SecondCountableTopology (ComplexPoint X) := hCountable
  let : X.left.Over Base := OverClass.fromOver X
  let : LocallyOfFiniteType (X.left ↘ Base) := inferInstanceAs (LocallyOfFiniteType X.hom)
  let : IsLocallyNoetherian X.left := LocallyOfFiniteType.isLocallyNoetherian X.hom
  let T := TopCat.of (ComplexPoint X)
  let chow := (cycleClass (X := X.left) (k := 1)).comp
    (AddSubgroup.inclusion (show oneCycleGroup X.left ≤ cyclesOfDimension X.left 1 from
      fun _ hz => mem_cyclesOfDimension_iff.mpr
        (fun x hx => mem_pointsOfDimension.mpr ⟨1, hz x hx, rfl⟩)))
  let cycle := (projectiveCycleClass X 1).toAddMonoidHom.comp
    ((TensorProduct.mk ℤ ℚ _ 1).toAddMonoidHom.comp chow)
  let numericalKernel := ⨅ L, (oneCyclePairing fBl L).ker
  let f (j : Fin m) : oneCycleGroup I.blowUp →+ ℚ :=
    (mixedKroneckerPairing ℚ T 2 (ξ j)).toAddMonoidHom.comp cycle
  have hKernel (j : Fin m) : numericalKernel ≤ (f j).ker := by
    intro z hz
    apply AddMonoidHom.mem_ker.mpr
    apply (Rat.cast_injective (α := ℂ))
    change (mixedKroneckerPairing ℚ T 2 (ξ j) (cycle z) : ℂ) = (0 : ℚ)
    rw [← liebermanRationalStructurePairingCompatibility T 2 (ξ j) (cycle z), Rat.cast_zero]
    exact (numericalPairing X n).1 z
      (fun L => AddMonoidHom.mem_ker.mp (AddSubgroup.mem_iInf.mp hz L))
      (rationalToComplexCohomology T 2 (ξ j))
  let q (j : Fin m) : ↥(effectiveNumericalCurveClasses fBl) →+ ℚ :=
    (QuotientAddGroup.lift numericalKernel (f j) (hKernel j)).comp
      (effectiveNumericalCurveClasses fBl).subtype
  have hPairingC (j : Fin m) : (Rat.castHom ℂ).toAddMonoidHom.comp (q j) = pairing j := by
    apply AddMonoidHom.ext
    intro β
    obtain ⟨z, hz⟩ := QuotientAddGroup.mk'_surjective numericalKernel β.val
    change ((QuotientAddGroup.lift numericalKernel (f j) (hKernel j)) β.val : ℂ) = pairing j β
    rw [← (show QuotientAddGroup.mk z = β.val from hz), QuotientAddGroup.lift_mk]
    exact (liebermanRationalStructurePairingCompatibility T 2 (ξ j) (cycle z)).symm.trans
      (hPairing j β z hz).symm
  have hRing (d : ℕ) (hd : d = n) [SmoothOfRelativeDimension d (I.blowUp ↘ Base)] :
      (coefficientRings (F := ℂ) I.blowUp d A hA ℂ m s hms k hk).finiteHomogeneous =
        (coefficientRings (F := ℂ) I.blowUp n A hA ℂ m s hms k hk).finiteHomogeneous := by
    subst d
    rfl
  have hR := hRing (TopologicalSpace.dim I.blowUp) hdim
  change ∃ ψ : rings.finiteHomogeneous →+* MvPowerSeries (Fin (s + 1)) B,
    Function.Injective ψ ∧ IsTranslatedEulerCoefficientMap _ _ rings.finiteHomogeneous
      pushT (N • degreeT) pairing _ _ 0 ψ
  have hR' : rings.finiteHomogeneous = _ := hR
  rw [hR']
  let degree : ↥(effectiveNumericalCurveClasses fBl) →+ ℤ :=
    (degreeOnNumericalQuotient fBl OExceptional).comp (effectiveNumericalCurveClasses fBl).subtype
  have hComparison : ∀ β, comparisonPush β = β := by
    have hIso : blowupIso.hom.left = 𝟙 I.blowUp := by
      simp [blowupIso]
    have hId (g : I.blowUp ⟶ I.blowUp) [IsProper g] (hg : g ≫ fBl = fBl)
        (h : g = 𝟙 I.blowUp) (β) : properNumericalCurvePushforward g hg β = β := by
      subst g
      refine QuotientAddGroup.induction_on β ?_
      intro z
      rw [properNumericalCurvePushforward_mk]
      apply congrArg QuotientAddGroup.mk
      apply Subtype.ext
      exact AlgebraicGeometry.AlgebraicCycle.map_id (fun x : I.blowUp => Order.height x) z.1
    exact hId blowupIso.hom.left (Over.w blowupIso.hom) hIso
  have hDegree : degreeT = degree := by
    ext β
    change degreeOnNumericalQuotient fBl OExceptional (comparisonPush β.val) =
      degreeOnNumericalQuotient fBl OExceptional β.val
    rw [hComparison]
  rw [hDegree]
  have hpφ : p = I.blowUpπ := by
    simp [p, blowupIso]
  have hPush (g : I.blowUp ⟶ Y.scheme) [IsProper g] (hg : g ≫ Y.structureMap = fBl)
      (h : g = I.blowUpπ) :
      properNumericalCurvePushforward g hg =
        properNumericalCurvePushforward (v := fBl) (w := Y.structureMap) I.blowUpπ rfl := by
    subst g
    rfl
  have hSupport (β : ↥(effectiveNumericalCurveClasses fBl)) (α : ↥(effectiveNumericalCurveClasses Y.structureMap)) :
      pushT β = α ↔
        properNumericalCurvePushforward (v := fBl) (w := Y.structureMap) I.blowUpπ rfl β.val =
          α.val := by
    rw [Subtype.ext_iff]
    change properNumericalCurvePushforward p hp β.val = α.val ↔ _
    rw [hPush p hp hpφ]
  obtain ⟨ψ₀, hInjective, hRaw⟩ :=
    sourceMapInjective Y n r I hZ hr hrn L A hL hA m s hms k hk N hN hdiv q
  let positive (β : ↥(effectiveNumericalCurveClasses Y.structureMap)) (hβ : β ≠ 0) : 0 < energyY β :=
    positiveEnergyOnEffectiveNumericalClasses Y L
      (smoothProjectiveComplexVariety_isGrothendieckProjective Y) hL β hβ
  obtain ⟨eVars, heVars⟩ := exists_fullBulkIndexEquivalence s m hms
  have hBulk (i : Option {j : Fin (s + 1) // m < j.val}) : eVars (Sum.inl i) = bulkIdx i :=
    heVars _
  have hDiv (j : Fin m) : eVars (Sum.inr j) = divIdx j := heVars _
  have h := certifyRenamedRawSource (energyOnEffectiveNumericalClasses fBl A) energyY positive
    _ pushT degree N q eVars ψ₀ hInjective
    (fun a δ => by
      let C := coefficientRings (F := ℂ) I.blowUp n A hA ℂ m s hms k hk
      exact (C.polynomial_mem_iff a.1).mp (C.finiteHomogeneous_le_polynomial a.2) δ)
    (fun a α u v => by
      simp only [hSupport]
      exact hRaw a α u v)
  refine ⟨_, h.1, ?_⟩
  have hCertificate := h.2
  simp only [Function.Embedding.trans_apply, Function.Embedding.inl_apply,
    Function.Embedding.inr_apply, Equiv.coe_toEmbedding, hPairingC, hBulk, hDiv] at hCertificate
  exact hCertificate

end HodgeAtoms
