module

public import HodgeAtoms.Nodes.«def».dm_stack_chern_character
public import HodgeAtoms.Nodes.«def».dm_stack_chern_character.chern_operation_total
public import HodgeAtoms.Nodes.«def».stack_layer.stack_connected_component_inclusion
public import HodgeAtoms.Nodes.«def».chow.stack_point_of_object.api
public import HodgeAtoms.Nodes.«def».stack_layer.stack_bundle_rank_on_connected_components
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackFiniteLocallyFree_pullback.api
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackFiniteLocallyFree_toEtale
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.structure_sheaf_comm_ring
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.structure_sheaf_comparison
public import Mathlib.RingTheory.PowerSeries.Basic
public import Mathlib.RingTheory.PowerSeries.Inverse
import HodgeAtoms.Nodes.«def».chern_operations_dm_stacks.whitney_formula
import HodgeAtoms.Nodes.«def».chern_operations_dm_stacks.whitney_formula.chern_operation_total_zero
import HodgeAtoms.Nodes.«def».dm_stack_chern_character.api
import HodgeAtoms.Nodes.«def».stack_layer.stack_connected_component_inclusion.api
import HodgeAtoms.Nodes.«def».dm_stack_chern_character.chern_operation_total_commute
import HodgeAtoms.Nodes.«def».stack_layer.spec_of_field
import TauCeti.Algebra.Ring.Invertible
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.perfect_amplitude.two_term_index_complex
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_total_left_pullback
public import StacksFrontier.AlgebraicGeometry.Perfect.SingleDegreeRankOpen
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.perfect_amplitude.two_term_index_complex.short_exact
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.behrend_fantechi_zero_section_class.point_zero_obstruction_and_cone.zero_finite_locally_free

public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Sheaf AlgebraicGeometry TauCeti.AlgebraicGeometry
open Opposite
open scoped ZeroObject
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans MonoidalCategory
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image

namespace HodgeAtoms.Stack

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 512

local notation "ℂₛ" => Spec (CommRingCat.of ℂ)
local notation "RingEt[" X "]" => structureSheafCommRing (StackInGroupoids.toSchPseudofunctor X)
local notation "Oet[" X "]" => ringCatSheaf (RingEt[X])
set_option quotPrecheck false in
local notation "ModEt[" X "]" => SheafOfModules.{1} (Oet[X])
local notation "Cell(" Y "," X ";" f "," g ")" => @Iso _
  (Pseudofunctor.StrongTrans.homCategory
    (F := StackInGroupoids.toSchPseudofunctor Y) (G := StackInGroupoids.toSchPseudofunctor X)) f g

set_option quotPrecheck false in
/-- The small étale module of a Cartesian finite locally free module, over the ring-valued
structure sheaf used by direct images and pullbacks. -/
local notation "EtaleOf[" hX "]" E:max =>
  (SheafOfModules.restrictScalars (structureSheafComparison _).hom).obj
    (stackFiniteLocallyFree_toEtale E)

universe u

set_option backward.isDefEq.respectTransparency true in
/-- The total Chern operation series of a finite locally free module on a separated
finite-type Deligne–Mumford stack is a unit in the endomorphism-valued power series ring:
its constant coefficient is the identity endomorphism. -/
theorem chernTotalSeries_isUnit
    {K : Type u} [Field K]
    (Y : StackOver (Spec (CommRingCat.of K)))
    (hY : IsDeligneMumford Y.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack Y ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack Y)
    (F : StackFiniteLocallyFreeModule Y.X) (r : ℕ)
    (hF : ∀ (x : Y.X.toSchPseudofunctor.CoGrothendieck) (t : x.base),
      (F.pullback x).rank t = r) :
    IsUnit (PowerSeries.mk (chernOperationTotal Y hY F r hF)) := by
  apply (@PowerSeries.isUnit_iff_constantCoeff _ Module.End.instRing _).mpr
  rw [PowerSeries.constantCoeff_mk,
    chernOperationTotal_zero_dm_stacks Y hY F r hF]
  exact isUnit_one

/-- Virtual total Chern cancellation on a separated finite-type Deligne–Mumford stack:
given a finite locally free module `C` with short exact sequences `0 → A1 → C → B2 → 0`
and `0 → A2 → C → B1 → 0`, the total Chern series satisfy
`c_t(A1) * c_t(B1)⁻¹ʳ = c_t(A2) * c_t(B2)⁻¹ʳ` in the endomorphism-valued power series ring.
The Whitney product identities give `c_t(A1) * c_t(B2) = c_t(C) = c_t(A2) * c_t(B1)`;
coefficientwise commutation of the Chern operations makes the series commute, and
cancellation by the unit series `c_t(B2)` finishes. -/
theorem chernTotalVirtual_cancel
    {K : Type u} [Field K]
    (Y : StackOver (Spec (CommRingCat.of K)))
    (hY : IsDeligneMumford Y.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack Y ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack Y)
    (A1 A2 B1 B2 C : StackFiniteLocallyFreeModule Y.X)
    (rA1 rA2 rB1 rB2 rC : ℕ)
    (hA1 : ∀ (x : Y.X.toSchPseudofunctor.CoGrothendieck) (t : x.base),
      (A1.pullback x).rank t = rA1)
    (hA2 : ∀ (x : Y.X.toSchPseudofunctor.CoGrothendieck) (t : x.base),
      (A2.pullback x).rank t = rA2)
    (hB1 : ∀ (x : Y.X.toSchPseudofunctor.CoGrothendieck) (t : x.base),
      (B1.pullback x).rank t = rB1)
    (hB2 : ∀ (x : Y.X.toSchPseudofunctor.CoGrothendieck) (t : x.base),
      (B2.pullback x).rank t = rB2)
    (hC : ∀ (x : Y.X.toSchPseudofunctor.CoGrothendieck) (t : x.base),
      (C.pullback x).rank t = rC)
    (f1 : stackFiniteLocallyFree_toEtale A1 ⟶ stackFiniteLocallyFree_toEtale C)
    (g1 : stackFiniteLocallyFree_toEtale C ⟶ stackFiniteLocallyFree_toEtale B2)
    (w1 : f1 ≫ g1 = 0)
    (hseq1 : (ShortComplex.mk f1 g1 w1).ShortExact)
    (f2 : stackFiniteLocallyFree_toEtale A2 ⟶ stackFiniteLocallyFree_toEtale C)
    (g2 : stackFiniteLocallyFree_toEtale C ⟶ stackFiniteLocallyFree_toEtale B1)
    (w2 : f2 ≫ g2 = 0)
    (hseq2 : (ShortComplex.mk f2 g2 w2).ShortExact) :
    PowerSeries.mk (chernOperationTotal Y hY A1 rA1 hA1) *
        Ring.inverse (PowerSeries.mk (chernOperationTotal Y hY B1 rB1 hB1)) =
      PowerSeries.mk (chernOperationTotal Y hY A2 rA2 hA2) *
        Ring.inverse (PowerSeries.mk (chernOperationTotal Y hY B2 rB2 hB2)) := by
  have hwhit := (chernOperations_whitney Y hY).2
  have hprod1 : PowerSeries.mk (chernOperationTotal Y hY C rC hC) =
      PowerSeries.mk (chernOperationTotal Y hY A1 rA1 hA1) *
        PowerSeries.mk (chernOperationTotal Y hY B2 rB2 hB2) := by
    apply PowerSeries.ext
    intro k
    rw [PowerSeries.coeff_mk, PowerSeries.coeff_mul]
    simp only [PowerSeries.coeff_mk]
    exact (hwhit A1 C B2 rA1 rC rB2 hA1 hC hB2 f1 g1 w1 hseq1).1 k
  have hprod2 : PowerSeries.mk (chernOperationTotal Y hY C rC hC) =
      PowerSeries.mk (chernOperationTotal Y hY A2 rA2 hA2) *
        PowerSeries.mk (chernOperationTotal Y hY B1 rB1 hB1) := by
    apply PowerSeries.ext
    intro k
    rw [PowerSeries.coeff_mk, PowerSeries.coeff_mul]
    simp only [PowerSeries.coeff_mk]
    exact (hwhit A2 C B1 rA2 rC rB1 hA2 hC hB1 f2 g2 w2 hseq2).1 k
  have heq : PowerSeries.mk (chernOperationTotal Y hY A1 rA1 hA1) *
        PowerSeries.mk (chernOperationTotal Y hY B2 rB2 hB2) =
      PowerSeries.mk (chernOperationTotal Y hY A2 rA2 hA2) *
        PowerSeries.mk (chernOperationTotal Y hY B1 rB1 hB1) :=
    hprod1.symm.trans hprod2
  have hcomm : ∀ (F G : StackFiniteLocallyFreeModule Y.X) (r s : ℕ)
      (hF : ∀ (x : Y.X.toSchPseudofunctor.CoGrothendieck) (t : x.base),
        (F.pullback x).rank t = r)
      (hG : ∀ (x : Y.X.toSchPseudofunctor.CoGrothendieck) (t : x.base),
        (G.pullback x).rank t = s),
      Commute (PowerSeries.mk (chernOperationTotal Y hY F r hF))
        (PowerSeries.mk (chernOperationTotal Y hY G s hG)) := by
    intro F G r s hF hG
    show PowerSeries.mk (chernOperationTotal Y hY F r hF) *
        PowerSeries.mk (chernOperationTotal Y hY G s hG) =
      PowerSeries.mk (chernOperationTotal Y hY G s hG) *
        PowerSeries.mk (chernOperationTotal Y hY F r hF)
    apply PowerSeries.ext
    intro n
    rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul]
    simp only [PowerSeries.coeff_mk]
    rw [← Finset.Nat.sum_antidiagonal_swap
      (f := fun p => chernOperationTotal Y hY G s hG p.1 *
        chernOperationTotal Y hY F r hF p.2)]
    apply Finset.sum_congr rfl
    intro p _
    exact (chernOperationTotal_commute Y hY F G r s hF hG p.1 p.2).eq
  have hcB1B2 := hcomm B1 B2 rB1 rB2 hB1 hB2
  have hcinv : Commute
      (Ring.inverse (PowerSeries.mk (chernOperationTotal Y hY B1 rB1 hB1)))
      (PowerSeries.mk (chernOperationTotal Y hY B2 rB2 hB2)) :=
    (hcB1B2.symm.ringInverse_right).symm
  have huB1 : IsUnit (PowerSeries.mk (chernOperationTotal Y hY B1 rB1 hB1)) :=
    chernTotalSeries_isUnit Y hY B1 rB1 hB1
  have huB2 : IsUnit (PowerSeries.mk (chernOperationTotal Y hY B2 rB2 hB2)) :=
    chernTotalSeries_isUnit Y hY B2 rB2 hB2
  have step1 : (PowerSeries.mk (chernOperationTotal Y hY A1 rA1 hA1) *
        Ring.inverse (PowerSeries.mk (chernOperationTotal Y hY B1 rB1 hB1))) *
      PowerSeries.mk (chernOperationTotal Y hY B2 rB2 hB2) =
    PowerSeries.mk (chernOperationTotal Y hY A2 rA2 hA2) := by
    calc (PowerSeries.mk (chernOperationTotal Y hY A1 rA1 hA1) *
          Ring.inverse (PowerSeries.mk (chernOperationTotal Y hY B1 rB1 hB1))) *
        PowerSeries.mk (chernOperationTotal Y hY B2 rB2 hB2)
        = PowerSeries.mk (chernOperationTotal Y hY A1 rA1 hA1) *
          (Ring.inverse (PowerSeries.mk (chernOperationTotal Y hY B1 rB1 hB1)) *
            PowerSeries.mk (chernOperationTotal Y hY B2 rB2 hB2)) :=
        mul_assoc _ _ _
      _ = PowerSeries.mk (chernOperationTotal Y hY A1 rA1 hA1) *
          (PowerSeries.mk (chernOperationTotal Y hY B2 rB2 hB2) *
            Ring.inverse (PowerSeries.mk (chernOperationTotal Y hY B1 rB1 hB1))) := by
        rw [hcinv.eq]
      _ = (PowerSeries.mk (chernOperationTotal Y hY A1 rA1 hA1) *
          PowerSeries.mk (chernOperationTotal Y hY B2 rB2 hB2)) *
          Ring.inverse (PowerSeries.mk (chernOperationTotal Y hY B1 rB1 hB1)) :=
        (mul_assoc _ _ _).symm
      _ = (PowerSeries.mk (chernOperationTotal Y hY A2 rA2 hA2) *
          PowerSeries.mk (chernOperationTotal Y hY B1 rB1 hB1)) *
          Ring.inverse (PowerSeries.mk (chernOperationTotal Y hY B1 rB1 hB1)) := by
        rw [heq]
      _ = PowerSeries.mk (chernOperationTotal Y hY A2 rA2 hA2) *
          (PowerSeries.mk (chernOperationTotal Y hY B1 rB1 hB1) *
            Ring.inverse (PowerSeries.mk (chernOperationTotal Y hY B1 rB1 hB1))) :=
        mul_assoc _ _ _
      _ = PowerSeries.mk (chernOperationTotal Y hY A2 rA2 hA2) := by
        rw [Ring.mul_inverse_cancel _ huB1, mul_one]
  have step2 : (PowerSeries.mk (chernOperationTotal Y hY A1 rA1 hA1) *
        Ring.inverse (PowerSeries.mk (chernOperationTotal Y hY B1 rB1 hB1))) *
      PowerSeries.mk (chernOperationTotal Y hY B2 rB2 hB2) =
    (PowerSeries.mk (chernOperationTotal Y hY A2 rA2 hA2) *
      Ring.inverse (PowerSeries.mk (chernOperationTotal Y hY B2 rB2 hB2))) *
      PowerSeries.mk (chernOperationTotal Y hY B2 rB2 hB2) := by
    rw [step1, mul_assoc, Ring.inverse_mul_cancel _ huB2, mul_one]
  exact huB2.mul_right_cancel step2

set_option backward.isDefEq.respectTransparency true in
/-- The Chern character of a two-term complex of finite locally free modules on a separated
finite-type Deligne–Mumford stack is the difference of the Chern characters of its two terms. -/
theorem complexChernCharacter_twoTerm {M' : StackOver ℂₛ}
    (hM' : IsDeligneMumford M'.X ∧ dmFiniteTypeProperStacks.IsSeparatedStack M' ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack M')
    (K : CochainComplex (SheafOfModules.{0}
        (ringCatSheaf (StackBigFlatSite.structureSheaf M'.X.toSchPseudofunctor
          M'.X.isGroupoid))) ℤ) [K.IsStrictlyGE 0] [K.IsStrictlyLE 1]
    (E : ℤ → StackFiniteLocallyFreeModule M'.X) (e : ∀ n, (E n).carrier ≅ K.X n)
    (r : ℤ → ℕ)
    (hr : ∀ (n : ℤ) (x : M'.X.toSchPseudofunctor.CoGrothendieck) (t : x.base),
      ((E n).pullback x).rank t = r n)
    (E0 E1 : StackFiniteLocallyFreeModule M'.X) (r0 r1 : ℕ)
    (h0 : ∀ (x : M'.X.toSchPseudofunctor.CoGrothendieck) (t : x.base),
      (E0.pullback x).rank t = r0)
    (h1 : ∀ (x : M'.X.toSchPseudofunctor.CoGrothendieck) (t : x.base),
      (E1.pullback x).rank t = r1)
    (hE0 : E 0 = E0) (hE1 : E 1 = E1) (hr0 : r 0 = r0) (hr1 : r 1 = r1)
    (j : ℕ) (m : ℤ) :
    (dmStackChernCharacter M' hM').2.2 K 0 1 E e r hr j m =
      (dmStackChernCharacter M' hM').1 E0 r0 h0 j m -
        (dmStackChernCharacter M' hM').1 E1 r1 h1 j m := by
  have hdef := (dmStackChernCharacter_def M' hM').2.2 K 0 1 E e r hr j m
  rw [hdef]
  have hIcc : Finset.Icc (0 : ℤ) 1 = ({0, 1} : Finset ℤ) := by decide
  rw [hIcc, Finset.sum_pair (by decide : (0 : ℤ) ≠ 1)]
  simp only [Int.negOnePow_zero, Int.negOnePow_one]
  simp only [Units.smul_def, Units.val_neg, Units.val_one, one_smul, neg_one_smul, sub_eq_add_neg]
  have key0 : (dmStackChernCharacter M' hM').1 (E 0) (r 0) (hr 0) j m =
      (dmStackChernCharacter M' hM').1 E0 r0 h0 j m := by
    obtain rfl : E0 = E 0 := hE0.symm
    obtain rfl : r0 = r 0 := hr0.symm
    exact congrArg (fun h => (dmStackChernCharacter M' hM').1 (E 0) (r 0) h j m)
      (Subsingleton.elim _ _)
  have key1 : (dmStackChernCharacter M' hM').1 (E 1) (r 1) (hr 1) j m =
      (dmStackChernCharacter M' hM').1 E1 r1 h1 j m := by
    obtain rfl : E1 = E 1 := hE1.symm
    obtain rfl : r1 = r 1 := hr1.symm
    exact congrArg (fun h => (dmStackChernCharacter M' hM').1 (E 1) (r 1) h j m)
      (Subsingleton.elim _ _)
  rw [key0, key1]

/-- The spectrum of a field is nonempty. -/
theorem nonempty_of_isSpecOfField {S : Scheme.{u}} (hS : IsSpecOfField S) :
    Nonempty S := by
  obtain ⟨K, hK, ⟨e⟩⟩ := hS
  letI : Nontrivial K := hK.nontrivial
  letI : IsDomain K := hK.isDomain
  have h : Nonempty (Spec K) := ⟨⟨⊥, Ideal.isPrime_bot⟩⟩
  exact h.map (fun p => e.inv p)

/-- On one connected component the rank of a Cartesian finite locally free module is a single
number: two rank witnesses for the same module agree. -/
theorem rank_eq_of_hasRank {M M' : StackOver ℂₛ} (i : StackOver.Hom M' M)
    (c : ConnectedComponents (StackPoints M.X))
    (hinc : IsStackConnectedComponentInclusion i.left c)
    (E : StackFiniteLocallyFreeModule M'.X) {r r' : ℕ}
    (h : ∀ (x : M'.X.toSchPseudofunctor.CoGrothendieck) (t : x.base),
      (E.pullback x).rank t = r)
    (h' : ∀ (x : M'.X.toSchPseudofunctor.CoGrothendieck) (t : x.base),
      (E.pullback x).rank t = r') : r = r' := by
  obtain ⟨x0, hx0⟩ : ∃ x0, ConnectedComponents.mk x0 = c := ⟨Quot.out c, Quot.out_eq c⟩
  have hmem : x0 ∈ Set.range (stackPointsMap i.left) := by
    rw [isStackConnectedComponentInclusion_range_eq hinc]
    exact hx0
  obtain ⟨y, -⟩ := hmem
  obtain ⟨t⟩ := nonempty_of_isSpecOfField (Quot.out y).isSpecOfField
  exact (h ⟨(Quot.out y).S, (Quot.out y).x⟩ t).symm.trans
    (h' ⟨(Quot.out y).S, (Quot.out y).x⟩ t)

/-- The image of an object point under the map of stack points induced by a morphism is the
object point of the image object. -/
theorem stackPointsMap_ofObj_eq {X Y : StackInGroupoids.{u}}
    (ψ : StackInGroupoids.Hom X Y) {T : Scheme.{u}}
    (y : X.toSchPseudofunctor.obj (.mk (op T))) (t : T) :
    stackPointsMap ψ (StackPoints.ofObj y t) =
      StackPoints.ofObj ((ψ.app ⟨op T⟩).toFunctor.obj y) t := by
  have e2 : stackPointsMap ψ (StackPoints.ofObj y t) =
      (Quot.mk _ (⟨Spec (T.residueField t), ⟨T.residueField t, Field.toIsField _, ⟨Iso.refl _⟩⟩,
        (ψ.app ⟨op (Spec (T.residueField t))⟩).toFunctor.obj
          ((X.toSchPseudofunctor.map (T.fromSpecResidueField t).op.toLoc).toFunctor.obj y)⟩ :
        StackFieldPoint Y.toSchPseudofunctor) : StackPoints Y) := by
    rw [StackPoints.ofObj_eq_quot_mk]
    exact stackPointsMap_mk ψ _ _ _
  refine e2.trans ?_
  rw [StackPoints.ofObj_eq_quot_mk]
  apply Quot.sound
  exact ⟨Spec (T.residueField t), ⟨T.residueField t, Field.toIsField _, ⟨Iso.refl _⟩⟩,
    𝟙 _, 𝟙 _, ⟨(Y.toSchPseudofunctor.map (𝟙 _).op.toLoc).toFunctor.mapIso
      ((Cat.Hom.toNatIso (ψ.naturality (T.fromSpecResidueField t).op.toLoc)).app y)⟩⟩

/-- The rank of a finite locally free module is constant on a connected component: on the
component inclusion it has a single value. -/
theorem exists_hasRank {M M' : StackOver ℂₛ} (i : StackInGroupoids.Hom M'.X M.X)
    (c : ConnectedComponents (StackPoints M.X))
    (hinc : IsStackConnectedComponentInclusion i c)
    (E : StackFiniteLocallyFreeModule M.X) :
    ∃ r : ℕ, ∀ (x : M'.X.toSchPseudofunctor.CoGrothendieck) (t : x.base),
      ((stackFiniteLocallyFree_pullback i E).pullback x).rank t = r := by
  obtain ⟨rf, hrf, -⟩ := stackBundleRankOnConnectedComponents E
  refine ⟨rf c, fun x t => ?_⟩
  rw [stackFiniteLocallyFree_pullback_pullback]
  refine (hrf ((Pseudofunctor.CoGrothendieck.map i).obj x) t).symm.trans ?_
  congr 1
  have h : stackPointsMap i (StackPoints.ofObj x.fiber t) =
      StackPoints.ofObj ((Pseudofunctor.CoGrothendieck.map i).obj x).fiber t :=
    stackPointsMap_ofObj_eq i x.fiber t
  rw [← h]
  have hmem : stackPointsMap i (StackPoints.ofObj x.fiber t) ∈
      {x : StackPoints M.X | ConnectedComponents.mk x = c} := by
    rw [← isStackConnectedComponentInclusion_range_eq hinc]
    exact ⟨_, rfl⟩
  exact hmem

-- One form for these instances, the one that the public statement of `twoTermIndexComplex` uses.
attribute [-instance] CategoryTheory.catToReflQuiver
attribute [-instance] Stacks.CategoryTheory.Abelian.abelianRegular
attribute [local irreducible] Sheaf.moduleDirectImage Sheaf.modulePullback

attribute [local instance] HasDerivedCategory.standard _root_.Child1

/-- The first homology of the derived direct image of a finite locally free module on the source
along a proper flat morphism, computed through the split resolution `0 → E → E → 0`, vanishes.
This is the vanishing that makes the pushed resolution right exact. -/
theorem isZero_homology_pushforward_splitResolution {C M : StackOver ℂₛ} {Y : Over ℂₛ}
    (π : StackOver.Hom C M) (f : StackInGroupoids.Hom C.X (schemeStack Y.left))
    (hC : IsDeligneMumford C.X) (hM : IsDeligneMumford M.X)
    (hProper : IsProperStack π.left)
    (hFlatFP : IsRepresentableWith (HoldsViaSome (@Flat ⊓ @LocallyOfFinitePresentation)) π.left)
    (hFibre : ∀ (k : Type) [Field k] [IsAlgClosed k]
      (s : StackInGroupoids.Hom (schemeStack (Spec (.of k))) M.X),
      ∃ (R : SpaceRep π.left s) (D : Scheme.{0}) (d : D ⟶ Spec (.of k))
        (e : R.space ≅ yoneda.obj D),
        e.hom ≫ yoneda.map d = R.toBase ∧ IsProper d ∧ topologicalKrullDim D ≤ 1 ∧
          IsZero ((Scheme.Modules.cohomologyFunctor D 1).obj (SheafOfModules.unit D.ringCatSheaf)))
    (S : ShortComplex (ModEt[schemeStack Y.left]))
    (hV : SheafOfModules.isFiniteLocallyFree (Oet[schemeStack Y.left]) S.X₁)
    (genX : S.X₁.GeneratingSections) (hGenX : genX.IsFiniteType) :
    let hY := schemeStack_isDeligneMumford Y.left
    let πEt := inducedEtaleRingedToposMorphism π.left hM hC
    let fEt := inducedEtaleRingedToposMorphism f hY hC
    let pull := Sheaf.modulePullback (RingEt[schemeStack Y.left]) (RingEt[C.X]) fEt
    let Rπ := unboundedTotalDirectImage πEt
    IsZero ((DerivedCategory.homologyFunctor (ModEt[M.X]) 1).obj
      (Rπ.obj ((DerivedCategory.singleFunctor (ModEt[C.X]) 0).obj (pull.obj S.X₁)))) := by
  let hY := schemeStack_isDeligneMumford Y.left
  let πEt := inducedEtaleRingedToposMorphism π.left hM hC
  let fEt := inducedEtaleRingedToposMorphism f hY hC
  let pull := Sheaf.modulePullback (RingEt[schemeStack Y.left]) (RingEt[C.X]) fEt
  let push := Sheaf.moduleDirectImage πEt
  have zero_lf : SheafOfModules.isFiniteLocallyFree (Oet[schemeStack Y.left])
      (0 : ModEt[schemeStack Y.left]) :=
    isFiniteLocallyFree_of_isZero (isZero_zero _)
  have hS'' : (ShortComplex.mk (𝟙 S.X₁)
      (0 : S.X₁ ⟶ (0 : ModEt[schemeStack Y.left]))).ShortExact :=
    ShortComplex.Splitting.shortExact (S := _)
      { r := 𝟙 S.X₁, s := 0
        f_r := by simp
        s_g := by simp
        id := by simp }
  obtain ⟨-, -, -, -, hSplit⟩ :=
    twoTermIndexComplex π f hC hM hProper hFlatFP hFibre
      (ShortComplex.mk (𝟙 S.X₁) (0 : S.X₁ ⟶ (0 : ModEt[schemeStack Y.left])))
      hS'' hV hV zero_lf
      genX hGenX
      { I := PEmpty.{2}
        s := fun i => i.elim
        epi := ⟨fun g h _ => (isZero_zero _).eq_of_src g h⟩ }
      ⟨inferInstance⟩
  obtain ⟨iA'', -, -, -⟩ := hSplit
  have h0 : IsZero ((DerivedCategory.homologyFunctor (ModEt[M.X]) 1).obj
      ((DerivedCategory.singleFunctor (ModEt[M.X]) 0).obj (push.obj (pull.obj S.X₁)))) :=
    Stacks.AlgebraicGeometry.Scheme.Modules.isZero_homologyFunctor_singleFunctor_obj
      (push.obj (pull.obj S.X₁)) (i := 0) (j := 1) (by decide)
  exact (Iso.isZero_iff ((DerivedCategory.homologyFunctor (ModEt[M.X]) 1).mapIso iA'')).mp h0

/-- Under the hypotheses of `twoTermIndexComplex` for a globally generated two-term resolution,
if the first homology of the derived direct image of the kernel term vanishes, then the cokernel
of the pushed map is zero. -/
theorem isZero_cokernel_pushforward_of_homology_vanishing {C M : StackOver ℂₛ} {Y : Over ℂₛ}
    (π : StackOver.Hom C M) (f : StackInGroupoids.Hom C.X (schemeStack Y.left))
    (hC : IsDeligneMumford C.X) (hM : IsDeligneMumford M.X)
    (hProper : IsProperStack π.left)
    (hFlatFP : IsRepresentableWith (HoldsViaSome (@Flat ⊓ @LocallyOfFinitePresentation)) π.left)
    (hFibre : ∀ (k : Type) [Field k] [IsAlgClosed k]
      (s : StackInGroupoids.Hom (schemeStack (Spec (.of k))) M.X),
      ∃ (R : SpaceRep π.left s) (D : Scheme.{0}) (d : D ⟶ Spec (.of k))
        (e : R.space ≅ yoneda.obj D),
        e.hom ≫ yoneda.map d = R.toBase ∧ IsProper d ∧ topologicalKrullDim D ≤ 1 ∧
          IsZero ((Scheme.Modules.cohomologyFunctor D 1).obj (SheafOfModules.unit D.ringCatSheaf)))
    (S : ShortComplex (ModEt[schemeStack Y.left])) (hS : S.ShortExact)
    (hV : SheafOfModules.isFiniteLocallyFree (Oet[schemeStack Y.left]) S.X₁)
    (hA : SheafOfModules.isFiniteLocallyFree (Oet[schemeStack Y.left]) S.X₂)
    (hB : SheafOfModules.isFiniteLocallyFree (Oet[schemeStack Y.left]) S.X₃)
    (genA : S.X₂.GeneratingSections) (hGenA : genA.IsFiniteType)
    (genB : S.X₃.GeneratingSections) (hGenB : genB.IsFiniteType)
    (hH₁ : let hY := schemeStack_isDeligneMumford Y.left
      let πEt := inducedEtaleRingedToposMorphism π.left hM hC
      let fEt := inducedEtaleRingedToposMorphism f hY hC
      let pull := Sheaf.modulePullback (RingEt[schemeStack Y.left]) (RingEt[C.X]) fEt
      let Rπ := unboundedTotalDirectImage πEt
      IsZero ((DerivedCategory.homologyFunctor (ModEt[M.X]) 1).obj
        (Rπ.obj ((DerivedCategory.singleFunctor (ModEt[C.X]) 0).obj (pull.obj S.X₁))))) :
    let hY := schemeStack_isDeligneMumford Y.left
    let πEt := inducedEtaleRingedToposMorphism π.left hM hC
    let fEt := inducedEtaleRingedToposMorphism f hY hC
    let pull := Sheaf.modulePullback (RingEt[schemeStack Y.left]) (RingEt[C.X]) fEt
    let push := Sheaf.moduleDirectImage πEt
    IsZero (cokernel (push.map (pull.map S.g))) := by
  let hY := schemeStack_isDeligneMumford Y.left
  let πEt := inducedEtaleRingedToposMorphism π.left hM hC
  let fEt := inducedEtaleRingedToposMorphism f hY hC
  let pull := Sheaf.modulePullback (RingEt[schemeStack Y.left]) (RingEt[C.X]) fEt
  let push := Sheaf.moduleDirectImage πEt
  obtain ⟨-, -, -, hcoker, -⟩ :=
    twoTermIndexComplex π f hC hM hProper hFlatFP hFibre S hS hV hA hB genA hGenA genB hGenB
  obtain ⟨e⟩ := hcoker
  exact hH₁.of_iso e.symm

/-- The pushforward of a short exact sequence of finite locally free étale modules on the source,
whose terms are finitely globally generated, is short exact on the base. This is the
right-exactness input for the two-term resolution computations: applying `twoTermIndexComplex` to
the sequence identifies the pushed-forward first term with the kernel of the pushed map, and
applying it to the split sequence `S.X₁ → S.X₁ → 0` identifies the first derived homology of the
pushforward of `S.X₁` with the cokernel of the pushed map, which then vanishes. -/
theorem twoTermResolution_pushforward_shortExact {C M : StackOver ℂₛ} {Y : Over ℂₛ}
    (π : StackOver.Hom C M) (f : StackInGroupoids.Hom C.X (schemeStack Y.left))
    (hC : IsDeligneMumford C.X) (hM : IsDeligneMumford M.X)
    (hProper : IsProperStack π.left)
    (hFlatFP : IsRepresentableWith (HoldsViaSome (@Flat ⊓ @LocallyOfFinitePresentation)) π.left)
    (hFibre : ∀ (k : Type) [Field k] [IsAlgClosed k]
      (s : StackInGroupoids.Hom (schemeStack (Spec (.of k))) M.X),
      ∃ (R : SpaceRep π.left s) (D : Scheme.{0}) (d : D ⟶ Spec (.of k))
        (e : R.space ≅ yoneda.obj D),
        e.hom ≫ yoneda.map d = R.toBase ∧ IsProper d ∧ topologicalKrullDim D ≤ 1 ∧
          IsZero ((Scheme.Modules.cohomologyFunctor D 1).obj (SheafOfModules.unit D.ringCatSheaf)))
    (S : ShortComplex (ModEt[schemeStack Y.left])) (hS : S.ShortExact)
    (hV : SheafOfModules.isFiniteLocallyFree (Oet[schemeStack Y.left]) S.X₁)
    (hA : SheafOfModules.isFiniteLocallyFree (Oet[schemeStack Y.left]) S.X₂)
    (hB : SheafOfModules.isFiniteLocallyFree (Oet[schemeStack Y.left]) S.X₃)
    (genX : S.X₁.GeneratingSections) (hGenX : genX.IsFiniteType)
    (genA : S.X₂.GeneratingSections) (hGenA : genA.IsFiniteType)
    (genB : S.X₃.GeneratingSections) (hGenB : genB.IsFiniteType) :
    let hY := schemeStack_isDeligneMumford Y.left
    let πEt := inducedEtaleRingedToposMorphism π.left hM hC
    let fEt := inducedEtaleRingedToposMorphism f hY hC
    let pull := Sheaf.modulePullback (RingEt[schemeStack Y.left]) (RingEt[C.X]) fEt
    let push := Sheaf.moduleDirectImage πEt
    ∃ w : push.map (pull.map S.f) ≫ push.map (pull.map S.g) = 0,
      (ShortComplex.mk (push.map (pull.map S.f)) (push.map (pull.map S.g)) w).ShortExact := by
  let hY := schemeStack_isDeligneMumford Y.left
  let πEt := inducedEtaleRingedToposMorphism π.left hM hC
  let fEt := inducedEtaleRingedToposMorphism f hY hC
  let pull := Sheaf.modulePullback (RingEt[schemeStack Y.left]) (RingEt[C.X]) fEt
  let push := Sheaf.moduleDirectImage πEt
  have hPull : pull.Additive :=
    (Sheaf.modulePullback_preserves_kflat_and_quasi_iso (RingEt[schemeStack Y.left])
      (RingEt[C.X]) fEt).choose
  haveI := hPull
  have hPullPi : (Sheaf.modulePullback _ _ πEt).Additive :=
    (Sheaf.modulePullback_preserves_kflat_and_quasi_iso _ _ πEt).choose
  haveI := hPullPi
  have hPush : push.Additive :=
    (Sheaf.modulePullbackDirectImageAdjunction _ _ πEt).right_adjoint_additive
  haveI := hPush
  haveI := (Sheaf.modulePullbackDirectImageAdjunction _ _ πEt).rightAdjoint_preservesLimits
  refine ⟨?_, ?_⟩
  · rw [← push.map_comp, ← pull.map_comp, S.zero, pull.map_zero, push.map_zero]
  · have hPullSES : (S.map pull).ShortExact :=
      modulePullback_shortExact_of_finiteLocallyFree (RingEt[schemeStack Y.left]) (RingEt[C.X])
        fEt S hS hV hA hB
    have hLimit := KernelFork.mapIsLimit _ hPullSES.fIsKernel push
    have hexact := ShortComplex.exact_of_f_is_kernel
      (ShortComplex.mk (push.map (pull.map S.f)) (push.map (pull.map S.g))
        (by rw [← push.map_comp, ← pull.map_comp, S.zero, pull.map_zero, push.map_zero])) hLimit
    have hmono := mono_of_isLimit_fork hLimit
    have hH₁ :=
      isZero_homology_pushforward_splitResolution π f hC hM hProper hFlatFP hFibre S hV genX hGenX
    have hcok :=
      isZero_cokernel_pushforward_of_homology_vanishing π f hC hM hProper hFlatFP hFibre
        S hS hV hA hB genA hGenA genB hGenB hH₁
    have hepi : Epi (push.map (pull.map S.g)) :=
      CategoryTheory.Preadditive.epi_of_isZero_cokernel _ hcok
    exact ShortComplex.ShortExact.mk' hexact hmono hepi

/-- Cancelling a common factor in a ratio of total Chern series: if both numerators are the
same element times the corresponding denominator, the ratios agree. -/
theorem chernTotalVirtual_eq_of_common {R : Type*} [Ring R] {cA0 cA1 cB0 cB1 cV : R}
    (h0 : cA0 = cV * cB0) (h1 : cA1 = cV * cB1)
    (hu0 : IsUnit cB0) (hu1 : IsUnit cB1) :
    cA0 * Ring.inverse cB0 = cA1 * Ring.inverse cB1 := by
  rw [h0, h1]
  rw [mul_assoc, Ring.mul_inverse_cancel cB0 hu0, mul_one,
    mul_assoc, Ring.mul_inverse_cancel cB1 hu1, mul_one]

/-- Rearranging an additive Whitney identity into an equality of differences. -/
theorem sub_eq_sub_of_add_eq_add {R : Type*} [AddCommGroup R] {a b c d : R}
    (h : a + c = b + d) : a - d = b - c :=
  sub_eq_sub_iff_add_eq_add.mpr h

end HodgeAtoms.Stack
