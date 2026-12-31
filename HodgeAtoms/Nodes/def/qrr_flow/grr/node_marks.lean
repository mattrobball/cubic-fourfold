module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».qrr_flow.grr.node_datum
import HodgeAtoms.Nodes.«def».qrr_flow.grr.boundary_marks
import Mathlib.Data.Fintype.EquivFin
public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans Classical

namespace HodgeAtoms

open Stack QRR

set_option backward.isDefEq.respectTransparency false

open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
  (effectiveNumericalCurveClasses)

local notation "CH[" X "]" => DirectSum ℤ (fun m => rationalChowGroup (StackOver.X X) m)
local notation "H₂(" Y ")" =>
  AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint (SmoothProjectiveComplexVariety.over Y))
local notation "M(" Y "," n "," β ")" => stableMapDMRealization Y n β
set_option quotPrecheck false in
local notation "pf(" j "," β ")" =>
  IntegralKronecker.integralHomologyMap 2 (complexAnalytification.map j) β

local notation "B₀" => Spec (CommRingCat.of ℂ)
set_option quotPrecheck false in
local notation "ev(" Y "," n "," β "," i ")" =>
  ((evaluationProductMorphism Y n β).left ≫
    schemeStackMap (WidePullback.π (fun _ : Fin n => (SmoothProjectiveComplexVariety.over Y).hom) i) :
      (stableMapDMRealization Y n β).X.toSchPseudofunctor ⟶
      (schemeStack (SmoothProjectiveComplexVariety.over Y).left).toSchPseudofunctor)

/-- The extra left marking can be numbered zero with all old labels shifted by one. -/
theorem qrrFlowGRRWideMarks {n : ℕ} (I : Finset (Fin n)) :
    ∃ marks : OneNodeMarks (Fin.last (I.card+1)) (0 : Fin (Iᶜ.card+2)) ≃ Fin (n+2),
    (∀ h, marks (.inl ⟨0, h⟩) = 0) ∧
    (∀ (t : Fin I.card) h,
    marks (.inl ⟨t.succ.castSucc, h⟩) = (I.orderEmbOfFin rfl t).castSucc.succ) ∧
    (∀ (t : Fin (Iᶜ.card+1)) h, marks (.inr ⟨t.succ, h⟩) =
    (Fin.snoc (α := fun _ => Fin (n+1)) (fun t => (Iᶜ.orderEmbOfFin rfl t).castSucc)
      (Fin.last n) t).succ) := by
  obtain ⟨e, hl, hr⟩ := qrrFlowGRRBoundaryMarks I
  let L : Fin (I.card + 1) → Fin (n+2) := Fin.cases 0 fun t =>
    (e (.inl ⟨t.castSucc, (Fin.castSucc_lt_last t).ne⟩)).succ
  let F : OneNodeMarks (Fin.last (I.card+1)) (0 : Fin (Iᶜ.card+2)) → Fin (n+2) :=
    Sum.elim (fun t => L (t.1.castPred t.2)) (fun t => (e (.inr t)).succ)
  have left (t : Fin (I.card+1)) :
      F (.inl ⟨t.castSucc, (Fin.castSucc_lt_last t).ne⟩) = L t :=
    congrArg L Fin.castPred_castSucc
  have surj : Function.Surjective F := by
    intro r
    refine Fin.cases ⟨_, left 0⟩ (fun k => ?_) r
    obtain ⟨x, rfl⟩ := e.surjective k
    rcases x with (⟨i, hi⟩ | j)
    · refine ⟨_, (left (i.castPred hi).succ).trans ?_⟩
      simp [L]
    · exact ⟨.inr j, rfl⟩
  have card : Fintype.card (OneNodeMarks (Fin.last (I.card+1)) (0 : Fin (Iᶜ.card+2))) =
      Fintype.card (Fin (n+2)) := by
    have h := Finset.card_add_card_compl I
    rw [Fintype.card_fin] at h
    rw [Fintype.card_sum, Fintype.card_subtype_compl, Fintype.card_subtype_compl]
    simp only [Fintype.card_fin, Fintype.card_unique]
    omega
  refine ⟨Equiv.ofBijective F ((Fintype.bijective_iff_surjective_and_card F).2 ⟨surj, card⟩),
    fun _ => left 0, fun t _ => (left t.succ).trans ?_, fun t _ => congrArg Fin.succ (hr t)⟩
  simpa only [L, Fin.cases_succ] using congrArg Fin.succ (hl t)

end HodgeAtoms
