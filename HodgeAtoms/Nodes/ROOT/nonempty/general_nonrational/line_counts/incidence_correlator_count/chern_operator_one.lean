module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.«def».first_chern_cap_operator
public import TauCeti.AlgebraicGeometry.VectorBundle.FixedRank

import HodgeAtoms.Nodes.«def».first_chern_cap_operator.iso
import HodgeAtoms.Nodes.«def».first_chern_cap_operator.dual
import HodgeAtoms.Nodes.«def».chow.first_chern_cap_closed_pushforward
import HodgeAtoms.Nodes.«def».chow.flat_pullback_open_restrict
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.LocalTriviality
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.SymmetricAlgebra
import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.GradedAlgebra.SymmetricAlgebra.Sections
import TauCeti.AlgebraicGeometry.Modules.Tensor.Sections
import TauCeti.AlgebraicGeometry.Modules.AffineRestriction
import TauCeti.AlgebraicGeometry.RelativeProj.TwistingSheaf.Pushforward
import TauCeti.AlgebraicGeometry.LineBundle.Dual
import TauCeti.Algebra.Category.ModuleCat.Sheaf.LocalIsomorphism
import TauCeti.Algebra.Category.ModuleCat.Sheaf.Invertible.Restriction
import Mathlib.AlgebraicGeometry.Morphisms.IsIso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.incidence_correlator_count.chern_operator_one.helpers
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.cubic_small_quantum_matrix.line_exists.top_chern_forces_zero.chern_operators_public.chernOperator
import HodgeAtoms.Nodes.«def».chow.flat_pullback.api
import HodgeAtoms.Nodes.«def».chow.proper_pushforward
import HodgeAtoms.Nodes.«def».vector_bundle_projective_completion_chart_package.stack_module_direct_sum_public.finiteLocallyFree_pullbackAdditive

public noncomputable section

open AlgebraicGeometry CategoryTheory Limits Opposite MonoidalCategory TopologicalSpace Order
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Chow
open HodgeAtoms.Stack
open scoped DirectSum

namespace HodgeAtoms

open ChernOpOne

/-- For a rank-1 invertible sheaf `L` on a scheme `Y` locally of finite type over `Spec F`
(`F` a field), the first integral Chern operator `c₁(E)` of `E = L` (viewed as a fixed-rank-1
finite locally free sheaf) agrees with the first Chern cap operator `c₁(L) ∩ -` in every
integer degree `n`. -/
@[blueprint "incidence_correlator_count_chern_operator_one"]
theorem incidence_correlator_count_chern_operator_one
    (F : Type 0) [Field F] (Y : Scheme.{0}) [IsLocallyNoetherian Y]
    [Y.Over (Spec (CommRingCat.of F))]
    [LocallyOfFiniteType (Y ↘ Spec (CommRingCat.of F))]
    (L : TauCeti.AlgebraicGeometry.InvertibleSheaf Y) (n : ℤ) :
    let E : TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.FixedRank Y 1 :=
      (TauCeti.AlgebraicGeometry.InvertibleSheaf.toFixedRankOne Y).obj L
    ∀ α : TauCeti.AlgebraicGeometry.Chow.ChowGroup Y (n + 1),
      Eq.mp (congrArg (TauCeti.AlgebraicGeometry.Chow.ChowGroup Y)
          (show n + 1 - ((1 : ℕ) : ℤ) = n by omega))
        (HodgeAtoms.ChernOperators.chernOperator F Y E 1 (n + 1) α) =
      haveI := L.property
      HodgeAtoms.Chow.ChowGroup.chernCap F L.obj (n := n) α := by
  classical
  intro E α
  have : SheafOfModules.isInvertible Y L.obj := L.property
  let B : FiniteLocallyFreeSheaf Y := ⟨E.obj.obj, E.obj.property⟩
  let D : QuasicoherentSheaf Y := Stack.dualQuasicoherent B
  let F' : Y.Modules := D.obj
  have : F'.IsQuasicoherent := D.property
  let P : Scheme.{0} := F'.projectiveBundle
  let p : P ⟶ Y := F'.projectiveBundleπ
  let O1 : InvertibleSheaf P := (Stack.schemeTautologicalLine D).dual
  have : SheafOfModules.isInvertible P O1.obj := O1.property
  let : P.Over (Spec (CommRingCat.of F)) := ⟨p ≫ (Y ↘ Spec (CommRingCat.of F))⟩
  let : p.IsOver (Spec (CommRingCat.of F)) := ⟨rfl⟩
  have : F'.IsFiniteType :=
    FiniteLocallyFreeSheaf.instIsFiniteTypeOpensCarrierCarrierCommRingCatObjModulesIsFiniteLocallyFree
      B.dual
  have : IsProper p := F'.isProper_projectiveBundleπ
  have hp_iso : IsIso p := projectiveBundleπ_isIso_of_invertible Y L
  have : IsOpenImmersion p := inferInstance
  have : IsClosedImmersion p := inferInstance
  have : LocallyOfFiniteType p := inferInstance
  have : LocallyOfFiniteType (P ↘ Spec (CommRingCat.of F)) := by
    change LocallyOfFiniteType (p ≫ (Y ↘ Spec (CommRingCat.of F)))
    infer_instance
  have : IsLocallyNoetherian P :=
    LocallyOfFiniteType.isLocallyNoetherian (P ↘ Spec (CommRingCat.of F))
  obtain ⟨hO1_iso⟩ := pullback_dual_iso_O1_of_invertible Y L
  -- Step 4: Unfold `chernOperator` and compute `- p_* (c₁(O1) ∩ p^* α) = - c₁(L^∨) ∩ α = c₁(L) ∩ α`.
  have hId0 : ∀ (a b : ℤ) (hab : a = b) (w : ChowGroup Y a),
      Eq.mp (congrArg (fun t => ChowGroup Y a →+ ChowGroup Y t) hab) (AddMonoidHom.id _) w =
        Eq.mp (congrArg (ChowGroup Y) hab) w := by
    rintro a _ rfl w; rfl
  have hChern1 : HodgeAtoms.ChernOperators.chernOperator F Y E 1 (n + 1) α =
      - Eq.mp (congrArg (ChowGroup Y)
          (show (n + 1 - (1 : ℤ)) = (n + 1) - ((1 : ℕ) : ℤ) by omega))
        (HodgeAtoms.Chow.integralSegreOperator F Y E.obj.obj E.obj.property 1 (le_refl 1)
          (HodgeAtoms.ChernOperators.fixed_rank_locally_free E) (n + 1) 1 α) := by
    rw [HodgeAtoms.ChernOperators.chernOperator.eq_def]
    simp only [le_refl, ↓reduceDIte, AddMonoidHom.neg_apply]
    have hIcc : (Finset.Icc 1 (0 + 1)).attach = {⟨1, by simp⟩} := by
      ext ⟨x, hx⟩
      simp only [Finset.mem_attach, Finset.mem_singleton, Subtype.mk.injEq, true_iff]
      simp only [Nat.zero_add, Finset.Icc_self, Finset.mem_singleton] at hx
      exact hx
    rw [hIcc, Finset.sum_singleton, AddMonoidHom.comp_apply, AddMonoidHom.comp_apply,
      hId0 _ _ (by simp)]
    have hC0 : HodgeAtoms.ChernOperators.chernOperator F Y E 0 (n + 1) α =
        Eq.mp (congrArg (ChowGroup Y)
          (show (n + 1) = (n + 1) - ((0 : ℕ) : ℤ) by omega)) α := by
      rw [HodgeAtoms.ChernOperators.chernOperator.eq_def]
      exact hId0 _ _ (by omega) α
    change - Eq.mp _ (HodgeAtoms.Chow.integralSegreOperator F Y E.obj.obj E.obj.property 1 (le_refl 1)
        (HodgeAtoms.ChernOperators.fixed_rank_locally_free E)
        ((n + 1) - ((0 : ℕ) : ℤ)) 1
        (HodgeAtoms.ChernOperators.chernOperator F Y E 0 (n + 1) α)) = _
    rw [hC0]
    have hSegreCast : ∀ (a b : ℤ) (hab : a = b)
        (h1 : a - (1 : ℤ) = (n + 1) - ((1 : ℕ) : ℤ))
        (h2 : b - (1 : ℤ) = (n + 1) - ((1 : ℕ) : ℤ))
        (x : ChowGroup Y a),
        Eq.mp (congrArg (ChowGroup Y) h2)
          (HodgeAtoms.Chow.integralSegreOperator F Y E.obj.obj E.obj.property 1 (le_refl 1)
            (HodgeAtoms.ChernOperators.fixed_rank_locally_free E) b 1
            (Eq.mp (congrArg (ChowGroup Y) hab) x)) =
        Eq.mp (congrArg (ChowGroup Y) h1)
          (HodgeAtoms.Chow.integralSegreOperator F Y E.obj.obj E.obj.property 1 (le_refl 1)
            (HodgeAtoms.ChernOperators.fixed_rank_locally_free E) a 1 x) := by
      rintro a _ rfl h1 h2 x; rfl
    exact congrArg Neg.neg
      (hSegreCast (n + 1) ((n + 1) - ((0 : ℕ) : ℤ))
        (by omega) (by omega) (by omega) α)
  -- Compute `integralSegreOperator ... 1 α = p_* (c₁(O1) ∩ p^* α) = c₁(L^∨) ∩ α`.
  have hSegre1 :
      Eq.mp (congrArg (ChowGroup Y) (show (n + 1 - (1 : ℤ)) = n by omega))
        (HodgeAtoms.Chow.integralSegreOperator F Y E.obj.obj E.obj.property 1 (le_refl 1)
          (HodgeAtoms.ChernOperators.fixed_rank_locally_free E) (n + 1) 1 α) =
      haveI := L.dual.property
      HodgeAtoms.Chow.ChowGroup.chernCap F L.dual.obj (n := n) α := by
    -- Unfold `integralSegreOperator` at `e = 1, j = 1`.
    unfold HodgeAtoms.Chow.integralSegreOperator
    simp only [zero_le_one, ↓reduceDIte, Int.toNat_one]
    dsimp only [HodgeAtoms.projectiveBundleOfLines]
    -- `chernCapPow F O1.obj 1 k` is `chernCap F O1.obj`.
    have hPushPull : ∀ (β : ChowGroup Y (n + 1)),
        HodgeAtoms.Chow.ChowGroup.map F p
          (HodgeAtoms.Chow.ChowGroup.chernCap F O1.obj (n := n)
            (Eq.mp (congrArg (ChowGroup P) (show (n + 1) + (0 : ℕ) = n + 1 by omega))
              (HodgeAtoms.Chow.ChowGroup.flatPullback F p 0 β))) =
        haveI := L.dual.property
        HodgeAtoms.Chow.ChowGroup.chernCap F L.dual.obj (n := n) β := by
      intro β
      have : SheafOfModules.isInvertible P ((Scheme.Modules.pullback p).obj L.dual.obj) :=
        TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible_pullback p L.dual.obj
      have : SheafOfModules.isInvertible Y L.dual.obj := L.dual.property
      rw [← Chow.ChowGroup.chernCap_iso F ((Scheme.Modules.pullback p).obj L.dual.obj) O1.obj hO1_iso]
      obtain ⟨β', rfl⟩ := cycleClass_surjective β
      rw [HodgeAtoms.Chow.ChowGroup.flatPullback_cycleClass]
      have hFlatEq :
          Eq.mp (congrArg (ChowGroup P) (show (n + 1) + (0 : ℕ) = n + 1 by omega))
            (cycleClass (TauCeti.AlgebraicGeometry.Chow.cyclesPullback F p 0 β')) =
          cycleClass (cyclesRestrict F p β') := by
        have h := HodgeAtoms.Chow.cyclesFlatPullback_of_isOpenImmersion F p β'
        have h' : ∀ (a b : ℤ) (hab : a = b) (γ : cyclesOfDimension P a),
            Eq.mp (congrArg (ChowGroup P) hab) (cycleClass γ) =
              cycleClass (Eq.mp (congrArg (fun k => (cyclesOfDimension P k : Type _)) hab) γ) := by
          rintro a _ rfl γ; rfl
        rw [h' _ _ (show (n + 1) + (0 : ℕ) = n + 1 by omega)]
        congr 1
        apply Subtype.ext
        have hcoe : ∀ (a b : ℤ) (hab : a = b) (γ : cyclesOfDimension P a),
            ((Eq.mp (congrArg (fun k => (cyclesOfDimension P k : Type _)) hab) γ :
                cyclesOfDimension P b) : AlgebraicCycle P ℤ) = (γ : AlgebraicCycle P ℤ) := by
          rintro a _ rfl γ; rfl
        rw [hcoe _ _ (show (n + 1) + (0 : ℕ) = n + 1 by omega)]
        exact h
      rw [hFlatEq, HodgeAtoms.Chow.ChowGroup.chernCap_cycleClass,
        HodgeAtoms.Chow.ChowGroup.map_eq_pushforward]
      obtain ⟨a, ha, hrep⟩ := HodgeAtoms.Chow.exists_chernCapCycle_cyclesPushforward_eq F
        L.dual.obj p (cyclesRestrict F p β')
      have hPushRestr : cyclesPushforward p (cyclesRestrict F p β') = β' := by
        apply Subtype.ext
        ext y
        have hy : y = p ((inv p) y) := by
          rw [← Scheme.Hom.comp_apply, IsIso.inv_hom_id]
          rfl
        conv_lhs => rw [hy]
        rw [cyclesPushforward_apply, cyclesRestrict_apply, ← hy]
      rw [hPushRestr] at hrep
      rw [HodgeAtoms.Chow.ChowGroup.chernCap_cycleClass]
      change ChowGroup.pushforward p (cycleClass (HodgeAtoms.Chow.cyclesChernCapCycle F _ _)) =
        cycleClass (HodgeAtoms.Chow.cyclesChernCapCycle F L.dual.obj β')
      rw [ChowGroup.pushforward_cycleClass, cycleClass_eq_cycleClass_iff]
      have hDiff : cyclesPushforward p
            (HodgeAtoms.Chow.cyclesChernCapCycle F ((Scheme.Modules.pullback p).obj L.dual.obj)
              (cyclesRestrict F p β')) -
          HodgeAtoms.Chow.cyclesChernCapCycle F L.dual.obj β' =
          -(cyclesPushforward p a) := by
        apply Subtype.ext
        rw [AddSubgroup.coe_sub, AddSubgroup.coe_neg]
        change (cyclesPushforward p _ : AlgebraicCycle Y ℤ) -
            HodgeAtoms.Chow.chernCapCycle L.dual.obj β'.val = _
        rw [hrep, map_add, AddSubgroup.coe_add]
        abel
      rw [hDiff]
      exact (RatEquiv Y n).neg_mem (cyclesPushforward_mem_ratEquiv p ha)
    have hCastMatch : ∀ (k1 : ℤ) (h1 : k1 + (0 : ℕ) = (k1 - 1) + ((1 : ℕ) : ℤ))
        (h2 : k1 - 1 = n) (h3 : k1 = n + 1) (x : ChowGroup Y k1),
        Eq.mp (congrArg (ChowGroup Y) h2)
          (HodgeAtoms.Chow.ChowGroup.map F p
            (HodgeAtoms.ChernOperators.chernCapPow F O1.obj 1 (k1 - 1)
              (h1 ▸ HodgeAtoms.Chow.ChowGroup.flatPullback F p 0 x))) =
        HodgeAtoms.Chow.ChowGroup.map F p
          (HodgeAtoms.Chow.ChowGroup.chernCap F O1.obj (n := n)
            (Eq.mp (congrArg (ChowGroup P) (show (n + 1) + (0 : ℕ) = n + 1 by omega))
              (HodgeAtoms.Chow.ChowGroup.flatPullback F p 0
                (Eq.mp (congrArg (ChowGroup Y) h3) x)))) := by
      intro k1 h1 h2 h3 x
      subst h3
      have hstep : ∀ (a : ℤ) (ha : a = n) (ha1 : (n + 1) + (0 : ℕ) = a + ((1 : ℕ) : ℤ))
          (z : ChowGroup P ((n + 1) + (0 : ℕ))),
          Eq.mp (congrArg (ChowGroup Y) ha)
            (HodgeAtoms.Chow.ChowGroup.map F p
              (HodgeAtoms.ChernOperators.chernCapPow F O1.obj 1 a (ha1 ▸ z))) =
          HodgeAtoms.Chow.ChowGroup.map F p
            (HodgeAtoms.Chow.ChowGroup.chernCap F O1.obj (n := n)
              (Eq.mp (congrArg (ChowGroup P) (show (n + 1) + (0 : ℕ) = n + 1 by omega)) z)) := by
        intro a ha ha1 z
        subst a
        simp only [HodgeAtoms.ChernOperators.chernCapPow_succ_apply,
          HodgeAtoms.ChernOperators.chernCapPow_zero_apply]
        have hMpCompP : ∀ (x y z' : ℤ) (hxy : x = y) (hyz : y = z') (hxz : x = z') (w : ChowGroup P x),
            Eq.mp (congrArg (ChowGroup P) hyz) (hxy ▸ w) = Eq.mp (congrArg (ChowGroup P) hxz) w := by
          rintro x _ _ rfl rfl _ w; rfl
        have hMapComm : ∀ (a b : ℤ) (hab : a = b) (w : ChowGroup P a),
            Eq.mp (congrArg (ChowGroup Y) hab)
              (HodgeAtoms.Chow.ChowGroup.map F p w) =
              HodgeAtoms.Chow.ChowGroup.map F p (Eq.mp (congrArg (ChowGroup P) hab) w) := by
          rintro a _ rfl w; rfl
        have hChCapComm : ∀ (a b : ℤ) (hab : a = b) (w : ChowGroup P (a + 1)),
            Eq.mp (congrArg (ChowGroup P) hab)
              (HodgeAtoms.Chow.ChowGroup.chernCap F O1.obj (n := a) w) =
              HodgeAtoms.Chow.ChowGroup.chernCap F O1.obj (n := b)
                (Eq.mp (congrArg (ChowGroup P) (show a + 1 = b + 1 by omega)) w) := by
          rintro a _ rfl w; rfl
        have hMpComp : ∀ (a b c : ℤ) (hab : a = b) (hbc : b = c) (hac : a = c)
            (w : ChowGroup P a),
            Eq.mp (congrArg (ChowGroup P) hbc) (Eq.mp (congrArg (ChowGroup P) hab) w) =
              Eq.mp (congrArg (ChowGroup P) hac) w := by
          rintro a _ _ rfl rfl _ w; rfl
        rw [hMapComm n n rfl, hChCapComm (n + ((0 : ℕ) : ℤ)) n (by omega)]
        have hIn : Eq.mp (congrArg (ChowGroup P)
            (show (n + ((1 : ℕ) : ℤ)) = (n + ((0 : ℕ) : ℤ)) + 1 by omega)) (ha1 ▸ z) =
            Eq.mp (congrArg (ChowGroup P)
              (show ((n + 1) + ((0 : ℕ) : ℤ)) = (n + ((0 : ℕ) : ℤ)) + 1 by omega)) z :=
          hMpCompP ((n + 1) + ((0 : ℕ) : ℤ)) (n + ((1 : ℕ) : ℤ)) ((n + ((0 : ℕ) : ℤ)) + 1)
            ha1 (by omega) (by omega) z
        have hOut : Eq.mp (congrArg (ChowGroup P)
            (show ((n + ((0 : ℕ) : ℤ)) + 1) = n + 1 by omega))
            (Eq.mp (congrArg (ChowGroup P)
              (show ((n + 1) + ((0 : ℕ) : ℤ)) = (n + ((0 : ℕ) : ℤ)) + 1 by omega)) z) =
            Eq.mp (congrArg (ChowGroup P)
              (show ((n + 1) + ((0 : ℕ) : ℤ)) = n + 1 by omega)) z :=
          hMpComp ((n + 1) + ((0 : ℕ) : ℤ)) ((n + ((0 : ℕ) : ℤ)) + 1) (n + 1)
            (by omega) (by omega) (by omega) z
        exact congrArg (HodgeAtoms.Chow.ChowGroup.map F p)
          (congrArg (HodgeAtoms.Chow.ChowGroup.chernCap F O1.obj (n := n))
            ((congrArg (fun w => Eq.mp (congrArg (ChowGroup P)
              (show ((n + ((0 : ℕ) : ℤ)) + 1) = n + 1 by omega)) w) hIn).trans hOut))
      exact hstep _ h2 h1 (HodgeAtoms.Chow.ChowGroup.flatPullback F p 0 x)
    have hHomCast : ∀ (a b : ℤ) (hab : a = b)
        (f : ChowGroup Y (n + 1) →+ ChowGroup P a) (x : ChowGroup Y (n + 1)),
        (hab ▸ f : ChowGroup Y (n + 1) →+ ChowGroup P b) x = hab ▸ f x := by
      rintro a _ rfl f x; rfl
    simp only [AddMonoidHom.comp_apply]
    change Eq.mp (congrArg (ChowGroup Y) (show (n + 1 - (1 : ℤ)) = n by omega))
        (HodgeAtoms.Chow.ChowGroup.map F p
          (HodgeAtoms.ChernOperators.chernCapPow F O1.obj 1 ((n + 1) - 1)
            (((show (n + 1) + (0 : ℕ) = ((n + 1) - 1) + ((1 : ℕ) : ℤ) by omega) ▸
              HodgeAtoms.Chow.ChowGroup.flatPullback F p 0) α))) = _
    rw [hHomCast]
    exact (hCastMatch (n + 1) (by omega) (by omega) (by omega) α).trans (hPushPull _)
  -- Combine `hChern1`, `hSegre1`, and `chernCap_dual`!
  have hDual := Chow.ChowGroup.chernCap_dual F L (n := n) α
  rw [hChern1]
  have hNegMp : ∀ (a b : ℤ) (hab : a = b) (x : ChowGroup Y a),
      Eq.mp (congrArg (ChowGroup Y) hab) (-x) = - Eq.mp (congrArg (ChowGroup Y) hab) x := by
    rintro a _ rfl x; rfl
  have hMpCompY : ∀ (a b c : ℤ) (hab : a = b) (hbc : b = c) (hac : a = c) (x : ChowGroup Y a),
      Eq.mp (congrArg (ChowGroup Y) hbc) (Eq.mp (congrArg (ChowGroup Y) hab) x) =
        Eq.mp (congrArg (ChowGroup Y) hac) x := by
    rintro a _ _ rfl rfl _ x; rfl
  rw [hNegMp _ _ (show (n + 1) - ((1 : ℕ) : ℤ) = n by omega),
    hMpCompY _ _ _
      (show (n + 1 - (1 : ℤ)) = (n + 1) - ((1 : ℕ) : ℤ) by omega)
      (show (n + 1) - ((1 : ℕ) : ℤ) = n by omega)
      (show (n + 1 - (1 : ℤ)) = n by omega),
    hSegre1, hDual, neg_neg]

end HodgeAtoms
