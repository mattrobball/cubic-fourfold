module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chern_operations_dm_stacks
import HodgeAtoms.Nodes.«def».chern_operations_dm_stacks.api
import HodgeAtoms.Nodes.«def».segre_operations_dm_stacks.api
import HodgeAtoms.Nodes.«def».chern_operations_dm_stacks.whitney_formula.segre_whitney
import HodgeAtoms.Nodes.«def».chern_operations_dm_stacks.whitney_formula.chern_whitney_of_segre
import HodgeAtoms.Nodes.«def».dm_stack_chern_character.chern_operation_total.api
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.etale_module_has_rank_one_is_invertible
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.projective_bundle_geometry_a
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part3_e_line_bundle_formula
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part3_d_flat_pullback
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part2.open_immersion_segre_unfold
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part2.rank_vanishing

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- Chern operations in degrees above the rank of a finite locally free module vanish. -/
@[blueprint "chern_operation_rank_bound"]
theorem chernOperationRankBound
    {K : Type u} [Field K]
    (Y : StackOver (Spec (CommRingCat.of K)))
    (hY : IsDeligneMumford Y.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack Y ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack Y)
    (F : StackFiniteLocallyFreeModule Y.X)
    (r : ℕ)
    (hF : ∀ (x : Y.X.toSchPseudofunctor.CoGrothendieck) (t : x.base),
      (F.pullback x).rank t = r)
    (j : ℕ) (hjr : r < j)
    (m : ℤ) (γ : rationalChowGroup Y.X m) :
    chernOperationsDMStacks Y hY F r hF j m γ = 0 := by
  have key : ∀ (r : ℕ) (Y : StackOver (Spec (CommRingCat.of K)))
      (hY : IsDeligneMumford Y.X ∧
        dmFiniteTypeProperStacks.IsSeparatedStack Y ∧
        dmFiniteTypeProperStacks.IsFiniteTypeStack Y)
      (F : StackFiniteLocallyFreeModule Y.X)
      (hF : ∀ (x : Y.X.toSchPseudofunctor.CoGrothendieck) (t : x.base),
        (F.pullback x).rank t = r)
      (j : ℕ) (hjr : r < j) (m : ℤ) (γ : rationalChowGroup Y.X m),
      chernOperationsDMStacks Y hY F r hF j m γ = 0 := by
    intro r
    induction r with
    | zero =>
      intro Y hY F hF j hjr m γ
      have hidY : ∀ {p q : ℤ} (h : p = q) (x : rationalChowGroup Y.X p),
          (((h ▸ (LinearMap.id : rationalChowGroup Y.X p →ₗ[ℚ]
              rationalChowGroup Y.X p)) :
            rationalChowGroup Y.X p →ₗ[ℚ] rationalChowGroup Y.X q) x) =
            cast (congrArg (rationalChowGroup Y.X) h) x := by
        intro p q h x
        cases h
        rfl
      have hseries : PowerSeries.mk (fun i => DirectSum.toModule ℚ ℤ
            (DirectSum ℤ (fun d => rationalChowGroup Y.X d)) (fun m' =>
            (DirectSum.lof ℚ ℤ (fun d => rationalChowGroup Y.X d) (m' - (i : ℤ))).comp
              ((segreOperationsDMStacks Y hY F 0 hF).2 i m'))) = 1 := by
        apply PowerSeries.ext
        intro i
        rw [PowerSeries.coeff_mk]
        cases i with
        | zero =>
          rw [PowerSeries.coeff_one]
          simp only [↓reduceIte]
          apply DirectSum.linearMap_ext
          intro m'
          apply LinearMap.ext
          intro x
          simp only [LinearMap.comp_apply, one_apply_eq_self]
          rw [DirectSum.toModule_lof, LinearMap.comp_apply,
            segreOperationsDMStacks_zero_eq_id Y hY F 0 hF m', hidY]
          have hcastgen : ∀ {a b : ℤ} (h : a = b) (x : rationalChowGroup Y.X a),
              DirectSum.lof ℚ ℤ (fun d => rationalChowGroup Y.X d) b
                  (cast (congrArg (rationalChowGroup Y.X) h) x) =
                DirectSum.lof ℚ ℤ (fun d => rationalChowGroup Y.X d) a x := by
            intro a b h x
            cases h
            rfl
          exact hcastgen (by simp : m' = m' - ((0 : ℕ) : ℤ)) x
        | succ i =>
          rw [PowerSeries.coeff_one]
          simp only [Nat.succ_ne_zero, ↓reduceIte]
          apply DirectSum.linearMap_ext
          intro m'
          apply LinearMap.ext
          intro x
          simp only [LinearMap.comp_apply, LinearMap.zero_apply]
          rw [DirectSum.toModule_lof, LinearMap.comp_apply,
            segreOperationsDMStacks_zero_succ_eq_zero Y hY F hF i m']
          simp
      have h1 := chernOperationsDMStacks_coeff_of_unit Y hY F 0 hF
        (1 : (PowerSeries (Module.End ℚ
          (DirectSum ℤ (fun d => rationalChowGroup Y.X d))))ˣ)
        (by simp [hseries]) j m
      rw [h1]
      simp only [LinearMap.comp_apply]
      have hj0 : j ≠ 0 := by omega
      simp [PowerSeries.coeff_one, hj0]
    | succ n ih =>
      intro Y hY F hF j hjr m γ
      have hcast_zero : ∀ {X : StackOver (Spec (CommRingCat.of K))} {a b : ℤ}
          (h : a = b) (x : rationalChowGroup X.X a),
          cast (congrArg (rationalChowGroup X.X) h) x = 0 → x = 0 := by
        intro X a b h x hx
        cases h
        exact hx
      have hcast_zero' : ∀ {X : StackOver (Spec (CommRingCat.of K))} {a b : ℤ}
          (h : a = b), cast (congrArg (rationalChowGroup X.X) h)
            (0 : rationalChowGroup X.X a) = 0 := by
        intro X a b h
        cases h
        rfl
      have hcast_merge : ∀ {X : StackOver (Spec (CommRingCat.of K))} {a b c : ℤ}
          (h₁ : a = b) (h₂ : b = c) (h₃ : a = c) (x : rationalChowGroup X.X a),
          cast (congrArg (rationalChowGroup X.X) h₂)
              (cast (congrArg (rationalChowGroup X.X) h₁) x) =
            cast (congrArg (rationalChowGroup X.X) h₃) x := by
        intro X a b c h₁ h₂ h₃ x
        cases h₁
        cases h₂
        rfl
      set F_et := stackFiniteLocallyFree_toEtale F with hFet_def
      set hF_et := stackFiniteLocallyFree_toEtale_hasRank hY.1 F (n + 1) hF with hhFet_def
      set P := stackProjectiveBundleStack Y hY.1 F_et hF_et with hPdef
      set p := stackProjectiveBundleProj Y hY.1 F_et hF_et with hpdef
      set taut := stackTautologicalLineSubbundle Y hY.1 F hF with htautdef
      set pF := stackFiniteLocallyFree_pullback p.left F with hpFdef
      have hpF : ∀ (x : P.X.toSchPseudofunctor.CoGrothendieck) (t : x.base),
          (pF.pullback x).rank t = n + 1 :=
        fun x t => hF ((Pseudofunctor.CoGrothendieck.map p.left).obj x) t
      have hP : IsDeligneMumford P.X ∧
          dmFiniteTypeProperStacks.IsSeparatedStack P ∧
          dmFiniteTypeProperStacks.IsFiniteTypeStack P :=
        ⟨stackProjectiveBundle_isDeligneMumford hY.1 F_et hF_et,
          HodgeAtoms.stackProjectiveBundle_isSeparated hY.1 hY.2.1 F_et hF_et,
          stackProjectiveBundle_isFiniteType hY.1 hY.2.2 F_et hF_et⟩
      obtain ⟨hP', hpProper, hpFlat, hpRelDim, -, -, Q, qMap, hQrank, hcomp, hseq⟩ :=
        projectiveBundleGeometryA Y hY (Nat.succ_pos n) F hF
      have hQrank' : ∀ (x : P.X.toSchPseudofunctor.CoGrothendieck) (t : x.base),
          (Q.pullback x).rank t = n := hQrank
      have hlineRank : ∀ (x : P.X.toSchPseudofunctor.CoGrothendieck) (t : x.base),
          (taut.line.pullback x).rank t = 1 := taut.line_rank_eq
      haveI : TauCeti.SheafOfModules.IsInvertible
          (R := structureSheaf P.X.toSchPseudofunctor)
          (stackFiniteLocallyFree_toEtale taut.line) :=
        etaleModuleHasRank_one_isInvertible _
          (stackFiniteLocallyFree_toEtale_hasRank hP.1 taut.line 1 hlineRank)
      have hline := (chernOperationsPart3ELineBundleFormula P hP
        (stackFiniteLocallyFree_toEtale taut.line)).2 taut.line hlineRank ⟨Iso.refl _⟩
      have hline0 : ∀ (a : ℕ) (ha : 2 ≤ a) (d : ℤ) (z : rationalChowGroup P.X d),
          chernOperationsDMStacks P hP taut.line 1 hlineRank a d z = 0 :=
        fun a ha d z => (hline d z).2 a ha
      have hwj := chernWhitney_of_segre_dm_stacks P hP taut.line pF Q 1 (n + 1) n
        hlineRank hpF hQrank'
        (segreWhitney_dm_stacks P hP taut.line pF Q 1 (n + 1) n
          hlineRank hpF hQrank'
          (stackFiniteLocallyFree_toEtaleMap taut.inclusion)
          (stackFiniteLocallyFree_toEtaleMap qMap) hcomp hseq) j
      set δP := rationalChowFlatPullback hP hY p hpFlat n hpRelDim m γ with hδPdef
      have hflat := (chernOperationsPart3DFlatPullback Y hY F (n + 1) hF).2
        m j (Nat.succ_pos n) F_et hF_et γ
      have hflat0 : cast (congrArg (rationalChowGroup P.X)
            (show m - (j : ℤ) + ((n : ℕ) : ℤ) = m + ((n : ℕ) : ℤ) - (j : ℤ) by omega))
            (rationalChowFlatPullback hP hY p hpFlat n hpRelDim (m - (j : ℤ))
              (chernOperationsDMStacks Y hY F (n + 1) hF j m γ)) =
          chernOperationsDMStacks P hP pF (n + 1) hpF j (m + ((n : ℕ) : ℤ)) δP := hflat
      have hPvan : chernOperationsDMStacks P hP pF (n + 1) hpF j
          (m + ((n : ℕ) : ℤ)) δP = 0 := by
        have htot : chernOperationTotal P hP pF (n + 1) hpF j
            (DirectSum.lof ℚ ℤ (fun d => rationalChowGroup P.X d) (m + ((n : ℕ) : ℤ)) δP) = 0 := by
          rw [hwj]
          simp only [LinearMap.sum_apply]
          apply Finset.sum_eq_zero
          intro pr hpr
          have hsum : pr.1 + pr.2 = j := Finset.mem_antidiagonal.mp hpr
          rw [mul_apply_eq_comp]
          by_cases hb : n < pr.2
          · have hQx : chernOperationTotal P hP Q n hQrank' pr.2
                (DirectSum.lof ℚ ℤ (fun d => rationalChowGroup P.X d) (m + ((n : ℕ) : ℤ)) δP) = 0 := by
              rw [chernOperationTotal_lof, ih P hP Q hQrank' pr.2 hb _ δP]
              simp
            rw [hQx]
            simp
          · have ha : 2 ≤ pr.1 := by omega
            rw [chernOperationTotal_lof P hP Q n hQrank' pr.2 _ δP,
              chernOperationTotal_lof P hP taut.line 1 hlineRank pr.1 _
                (chernOperationsDMStacks P hP Q n hQrank' pr.2 _ δP),
              hline0 pr.1 ha]
            simp
        have hlof := chernOperationTotal_lof P hP pF (n + 1) hpF j (m + ((n : ℕ) : ℤ)) δP
        rw [htot] at hlof
        have hcc := congrArg (DirectSum.component ℚ ℤ (fun d => rationalChowGroup P.X d)
          (m + ((n : ℕ) : ℤ) - (j : ℤ))) hlof
        simpa using hcc.symm
      set cγ := chernOperationsDMStacks Y hY F (n + 1) hF j m γ with hcγdef
      have hpull0 : rationalChowFlatPullback hP hY p hpFlat n hpRelDim (m - (j : ℤ)) cγ = 0 :=
        hcast_zero (show m - (j : ℤ) + ((n : ℕ) : ℤ) = m + ((n : ℕ) : ℤ) - (j : ℤ) by omega)
          _ (hflat0.trans hPvan)
      set O1 := stackFiniteLocallyFree_toEtale taut.twisting with hO1def
      haveI : TauCeti.SheafOfModules.IsInvertible
          (R := structureSheaf P.X.toSchPseudofunctor) O1 :=
        etaleModuleHasRank_one_isInvertible O1
          (stackFiniteLocallyFree_toEtale_hasRank hP.1 taut.twisting 1 taut.twisting_rank_eq)
      have hδeq : (m - (j : ℤ)) = (m - (j : ℤ)) + ((0 : ℕ) : ℤ) := by simp
      have hS := segreOperations_openImmersion_segre_unfold Y hY F n hF (m - (j : ℤ)) n
        (cast (congrArg (rationalChowGroup Y.X) hδeq) cγ)
      have hS0 : (segreOperationsDMStacks Y hY F (n + 1) hF).1 n
            ((m - (j : ℤ)) + ((0 : ℕ) : ℤ))
            (cast (congrArg (rationalChowGroup Y.X) hδeq) cγ) =
          cast (congrArg (rationalChowGroup Y.X)
            (show ((m - (j : ℤ)) + ((0 : ℕ) : ℤ) + (n : ℤ) - (n : ℤ)) =
              ((m - (j : ℤ)) + ((0 : ℕ) : ℤ) + (((n + 1 : ℕ)) : ℤ) - 1 - (n : ℤ)) by
              push_cast; omega))
            (chowProperPushforward K (((m - (j : ℤ)) + ((0 : ℕ) : ℤ)) + (n : ℤ) - (n : ℤ))
              hP hY p hpProper
              (firstChernChowOperationIter P hP O1 n
                (((m - (j : ℤ)) + ((0 : ℕ) : ℤ)) + (n : ℤ))
                (rationalChowFlatPullback hP hY p hpFlat n hpRelDim
                  ((m - (j : ℤ)) + ((0 : ℕ) : ℤ))
                  (cast (congrArg (rationalChowGroup Y.X) hδeq) cγ)))) := hS
      have hpullδ : rationalChowFlatPullback hP hY p hpFlat n hpRelDim
            ((m - (j : ℤ)) + ((0 : ℕ) : ℤ))
            (cast (congrArg (rationalChowGroup Y.X) hδeq) cγ) = 0 := by
        have hcastpull : ∀ {a b : ℤ} (h : a = b) (x : rationalChowGroup Y.X a),
            rationalChowFlatPullback hP hY p hpFlat n hpRelDim b
                (cast (congrArg (rationalChowGroup Y.X) h) x) =
              cast (congrArg (rationalChowGroup P.X) (congrArg (fun z => z + (n : ℤ)) h))
                (rationalChowFlatPullback hP hY p hpFlat n hpRelDim a x) := by
          intro a b h x
          cases h
          rfl
        rw [hcastpull hδeq cγ, hpull0]
        exact hcast_zero' (congrArg (fun z => z + (n : ℤ)) hδeq)
      have hSzero : (segreOperationsDMStacks Y hY F (n + 1) hF).1 n
            ((m - (j : ℤ)) + ((0 : ℕ) : ℤ))
            (cast (congrArg (rationalChowGroup Y.X) hδeq) cγ) = 0 := by
        rw [hS0, hpullδ]
        simp only [map_zero]
        exact hcast_zero' (show ((m - (j : ℤ)) + ((0 : ℕ) : ℤ) + (n : ℤ) - (n : ℤ)) =
              ((m - (j : ℤ)) + ((0 : ℕ) : ℤ) + (((n + 1 : ℕ)) : ℤ) - 1 - (n : ℤ)) by
              push_cast; omega)
      have hrv0 : cast (congrArg (rationalChowGroup Y.X)
            (show (m - (j : ℤ)) + (((n + 1 : ℕ)) : ℤ) - 1 - ((n : ℕ) : ℤ) = m - (j : ℤ) by
              push_cast; omega))
            ((segreOperationsDMStacks Y hY F (n + 1) hF).1 n (m - (j : ℤ)) cγ) = cγ :=
        (segreOperations_rankVanishing Y hY F (n + 1) hF (m - (j : ℤ)) n
          (Nat.succ_pos n) cγ).2.1
      have hScastgen : ∀ {a b : ℤ} (h : a = b) (x : rationalChowGroup Y.X a),
          (segreOperationsDMStacks Y hY F (n + 1) hF).1 n b
              (cast (congrArg (rationalChowGroup Y.X) h) x) =
            cast (congrArg (rationalChowGroup Y.X)
              (congrArg (fun z => z + (((n + 1 : ℕ)) : ℤ) - 1 - (n : ℤ)) h))
              ((segreOperationsDMStacks Y hY F (n + 1) hF).1 n a x) := by
        intro a b h x
        cases h
        rfl
      calc cγ = cast (congrArg (rationalChowGroup Y.X)
              (show (m - (j : ℤ)) + (((n + 1 : ℕ)) : ℤ) - 1 - ((n : ℕ) : ℤ) = m - (j : ℤ) by
                push_cast; omega))
              ((segreOperationsDMStacks Y hY F (n + 1) hF).1 n (m - (j : ℤ)) cγ) := hrv0.symm
        _ = cast (congrArg (rationalChowGroup Y.X)
              (show ((m - (j : ℤ)) + ((0 : ℕ) : ℤ)) + (((n + 1 : ℕ)) : ℤ) - 1 - (n : ℤ) =
                m - (j : ℤ) by push_cast; omega))
              (cast (congrArg (rationalChowGroup Y.X)
                (congrArg (fun z => z + (((n + 1 : ℕ)) : ℤ) - 1 - (n : ℤ)) hδeq))
                ((segreOperationsDMStacks Y hY F (n + 1) hF).1 n (m - (j : ℤ)) cγ)) :=
            (hcast_merge (congrArg (fun z => z + (((n + 1 : ℕ)) : ℤ) - 1 - (n : ℤ)) hδeq)
              (show ((m - (j : ℤ)) + ((0 : ℕ) : ℤ)) + (((n + 1 : ℕ)) : ℤ) - 1 - (n : ℤ) =
                m - (j : ℤ) by push_cast; omega)
              (show (m - (j : ℤ)) + (((n + 1 : ℕ)) : ℤ) - 1 - ((n : ℕ) : ℤ) = m - (j : ℤ) by
                push_cast; omega)
              ((segreOperationsDMStacks Y hY F (n + 1) hF).1 n (m - (j : ℤ)) cγ)).symm
        _ = cast (congrArg (rationalChowGroup Y.X)
              (show ((m - (j : ℤ)) + ((0 : ℕ) : ℤ)) + (((n + 1 : ℕ)) : ℤ) - 1 - (n : ℤ) =
                m - (j : ℤ) by push_cast; omega))
              ((segreOperationsDMStacks Y hY F (n + 1) hF).1 n
                ((m - (j : ℤ)) + ((0 : ℕ) : ℤ))
                (cast (congrArg (rationalChowGroup Y.X) hδeq) cγ)) := by
            rw [hScastgen hδeq cγ]
        _ = cast (congrArg (rationalChowGroup Y.X)
              (show ((m - (j : ℤ)) + ((0 : ℕ) : ℤ)) + (((n + 1 : ℕ)) : ℤ) - 1 - (n : ℤ) =
                m - (j : ℤ) by push_cast; omega)) 0 := by rw [hSzero]
        _ = 0 := hcast_zero' (show ((m - (j : ℤ)) + ((0 : ℕ) : ℤ)) + (((n + 1 : ℕ)) : ℤ) - 1 -
                (n : ℤ) = m - (j : ℤ) by push_cast; omega)
  exact key r Y hY F hF j hjr m γ

end HodgeAtoms.Stack
