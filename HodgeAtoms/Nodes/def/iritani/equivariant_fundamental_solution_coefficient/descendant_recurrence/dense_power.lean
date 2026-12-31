module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.master_rationality_pole_support.integral_test_descent
public import HodgeAtoms.Nodes.«def».iritani.equivariant_fundamental_solution_coefficient.descendant_recurrence.stack_line_nat_pow
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.master_rationality_pole_support.dense_open_big_site_trivial
import HodgeAtoms.Nodes.«def».iritani.equivariant_fundamental_solution_coefficient.descendant_recurrence.stack_line_nat_pow_etale
import HodgeAtoms.Nodes.«def».iritani.equivariant_fundamental_solution_coefficient.descendant_recurrence.stack_line_nat_pow.api
import HodgeAtoms.Nodes.«def».chow.vector_bundle_flat_pullback_injective.chart_hyperplane_section.etale_retraction_bridge
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_finite_locally_free_pullback_comp_iso
import HodgeAtoms.Nodes.«def».chern_operations_dm_stacks.whitney_formula.segre_divisor.first_chern_on_integral
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks_public.wholeIntegralClosedSubstack

public noncomputable section

open AlgebraicGeometry CategoryTheory Opposite TauCeti.AlgebraicGeometry
open HodgeAtoms.Stack.IntegralSubstack
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

/-- A positive power taken on the target has a frame on a dense open of the integral source. -/
theorem exists_denseOpen_stackLineNatPow {B : Scheme.{0}} (Y : StackOver B)
    (V : IntegralClosedSubstack Y) {Q : StackInGroupoids.{0}} (k : StackInGroupoids.Hom Y.X Q)
    (P : StackFiniteLocallyFreeModule Q)
    (hP : ∀ (x : Q.toSchPseudofunctor.CoGrothendieck) (t : x.base), (P.pullback x).rank t = 1) :
    ∃ (m : ℕ) (_ : 0 < m) (A : Set (dmFiniteTypeProperStacks.points V.W.toStack))
      (_ : @IsOpen _ (dmFiniteTypeProperStacks.pointsTopology V.W.toStack) A)
      (_ : @Dense _ (dmFiniteTypeProperStacks.pointsTopology V.W.toStack) A)
      (T_A : ClosedSubstack V.W.toStack),
      (∀ a : StackFieldPoint V.W.toStack.toSchPseudofunctor,
        T_A.objects.prop ⟨op a.S⟩ a.x ↔
          (show dmFiniteTypeProperStacks.points V.W.toStack from
            Quot.mk _ ⟨a.S, a.isSpecOfField, a.x⟩) ∉ A) ∧
      let U := T_A.openComplement (V.W.toStackOver Y)
      Nonempty ((stackFiniteLocallyFree_pullback
        ((U.2.left.vcomp (V.W.inclusionOver Y).left).vcomp k) (stackLineNatPow P m)).carrier ≅
          (stackFiniteLocallyFree_unit U.1.X).carrier) := by
  let i : StackInGroupoids.Hom V.W.toStack Y.X := (V.W.inclusionOver Y).left
  let q : StackInGroupoids.Hom V.W.toStack Q := i.vcomp k
  let L : StackFiniteLocallyFreeModule V.W.toStack := stackFiniteLocallyFree_pullback q P
  have hL : ∀ (x : V.W.toStack.toSchPseudofunctor.CoGrothendieck) (t : x.base),
      (L.pullback x).rank t = 1 :=
    stackFiniteLocallyFree_pullback_rank q P 1 hP
  let LN : ℕ → StackFiniteLocallyFreeModule V.W.toStack := fun n =>
    stackFiniteLocallyFree_pullback i (stackFiniteLocallyFree_pullback k (stackLineNatPow P n))
  have hLN_rank : ∀ (n : ℕ) (x : V.W.toStack.toSchPseudofunctor.CoGrothendieck) (t : x.base),
      ((LN n).pullback x).rank t = 1 := fun n =>
    stackFiniteLocallyFree_pullback_rank i _ 1
      (stackFiniteLocallyFree_pullback_rank k _ 1 (stackLineNatPow_rank_one P hP n))
  have hLN_etale : ∀ n : ℕ,
      let toComm := _root_.SheafOfModules.restrictScalars.{1}
        (structureSheafComparison V.W.toStack).hom
      let fromComm := _root_.SheafOfModules.restrictScalars.{1}
        (structureSheafComparison V.W.toStack).inv
      Nonempty (stackFiniteLocallyFree_toEtale (LN n) ≅
        fromComm.obj (TauCeti.SheafOfModules.nFoldSheafTensorPower
          (structureSheafCommRing V.W.toStack.toSchPseudofunctor)
          (toComm.obj (stackFiniteLocallyFree_toEtale L)) n).1) := by
    intro n toComm fromComm
    have hcomp : (LN n).carrier ≅
        (stackFiniteLocallyFree_pullback q (stackLineNatPow P n)).carrier :=
      stackFiniteLocallyFree_pullbackCompIso i k (stackLineNatPow P n)
    obtain ⟨h1⟩ := stackFiniteLocallyFree_toEtale_nonempty_iso hcomp
    obtain ⟨h2⟩ := stackFiniteLocallyFree_toEtale_pullback_stackLineNatPow_iso
      (wholeIntegralClosedSubstack Y V).isDeligneMumford q P n
    exact ⟨h1 ≪≫ h2⟩
  obtain ⟨m, hm, A, hAopen, hAdense, T_A, hT_A, ⟨hiso⟩⟩ :=
    exists_denseOpen_of_toEtale_natPow_iso Y V L hL LN hLN_rank hLN_etale
  refine ⟨m, Nat.succ_le_iff.mp hm, A, hAopen, hAdense, T_A, hT_A, ?_⟩
  let U := T_A.openComplement (V.W.toStackOver Y)
  let e1 : (stackFiniteLocallyFree_pullback U.2.left (LN m)).carrier ≅
      (stackFiniteLocallyFree_pullback (U.2.left.vcomp i)
        (stackFiniteLocallyFree_pullback k (stackLineNatPow P m))).carrier :=
    stackFiniteLocallyFree_pullbackCompIso U.2.left i
      (stackFiniteLocallyFree_pullback k (stackLineNatPow P m))
  let e2 : (stackFiniteLocallyFree_pullback (U.2.left.vcomp i)
        (stackFiniteLocallyFree_pullback k (stackLineNatPow P m))).carrier ≅
      (stackFiniteLocallyFree_pullback ((U.2.left.vcomp i).vcomp k)
        (stackLineNatPow P m)).carrier :=
    stackFiniteLocallyFree_pullbackCompIso (U.2.left.vcomp i) k (stackLineNatPow P m)
  exact ⟨e2.symm ≪≫ e1.symm ≪≫ hiso⟩

end HodgeAtoms.Stack
