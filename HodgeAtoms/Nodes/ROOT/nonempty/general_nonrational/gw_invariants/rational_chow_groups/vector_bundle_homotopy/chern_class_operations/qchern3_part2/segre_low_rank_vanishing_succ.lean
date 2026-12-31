module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».segre_operations_dm_stacks
import HodgeAtoms.Nodes.«def».chow.chow_proper_flat_positive_push
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle.stack_projective_bundle_chart_representation
import HodgeAtoms.Nodes.«def».stack_layer.users.prestable_curves.smooth_artin_stack_definition
import HodgeAtoms.Nodes.«def».stack_layer.proper_space_hom.api.of_iso
import Hironaka.Scheme.ProjectiveBundle.Proper
import HodgeAtoms.Nodes.«ROOT».nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part2.segre_low_rank_vanishing_pos
public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- For positive rank, the Segre operations vanish in numerical degree below `r - 1`. -/
@[blueprint "HodgeAtoms.Stack.segreLowRankVanishing_succ"]
theorem segreLowRankVanishing_succ {K : Type u} [Field K]
    (Y : StackOver (Spec (CommRingCat.of K)))
    (hY : IsDeligneMumford Y.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack Y ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack Y)
    (F : StackFiniteLocallyFreeModule Y.X)
    (r' : ℕ)
    (hF : ∀ (x : Y.X.toSchPseudofunctor.CoGrothendieck) (t : x.base),
      (F.pullback x).rank t = r' + 1)
    (m : ℤ) (e : ℕ) (γ : rationalChowGroup Y.X m) :
    e + 2 ≤ r' + 1 →
      ((segreOperationsDMStacks Y hY F (r' + 1) hF).1 e m) γ = 0 := by
  intro he
  cases e with
  | zero =>
    have hr' : 0 < r' := by omega
    let F_et := stackFiniteLocallyFree_toEtale F
    let hF_et := stackFiniteLocallyFree_toEtale_hasRank hY.1 F (r' + 1) hF
    let P := (stackProjectiveBundleStack Y hY.1 F_et hF_et)
    let p := (stackProjectiveBundleProj Y hY.1 F_et hF_et)
    let hP : IsDeligneMumford P.X ∧
        dmFiniteTypeProperStacks.IsSeparatedStack P ∧
        dmFiniteTypeProperStacks.IsFiniteTypeStack P :=
      ⟨stackProjectiveBundle_isDeligneMumford hY.1 F_et hF_et,
        HodgeAtoms.stackProjectiveBundle_isSeparated hY.1 hY.2.1 F_et hF_et,
        stackProjectiveBundle_isFiniteType hY.1 hY.2.2 F_et hF_et⟩
    let hpProper : IsProperMorphismDMStacks hP hY p :=
      stackProjectiveBundle_isProper hY F_et hF_et
    let hpFlat : IsFlatMorphismDMStacks p.left :=
      stackProjectiveBundle_isFlat hY.1 F_et hF_et
    let hpRelDim : IsPureRelativeDimensionDMStacks p.left r' :=
      stackProjectiveBundle_isPureRelativeDimension hY.1 F_et (Nat.succ_pos r') hF_et
    let taut := stackTautologicalLineSubbundle Y hY.1 F hF
    let O1_et := stackFiniteLocallyFree_toEtale taut.twisting
    let hO1_rank := stackFiniteLocallyFree_toEtale_hasRank hP.1 taut.twisting 1
      taut.twisting_rank_eq
    letI : TauCeti.SheafOfModules.IsInvertible (R := structureSheaf P.X.toSchPseudofunctor)
        O1_et := etaleModuleHasRank_one_isInvertible O1_et hO1_rank
    let pull := rationalChowFlatPullback hP hY p hpFlat r' hpRelDim m
    let cap := firstChernChowOperationIter P hP O1_et 0 (m + (r' : ℤ))
    let push := chowProperPushforward K (m + (r' : ℤ) - ((0 : ℕ) : ℤ)) hP hY p hpProper
    let castOut : rationalChowGroup Y.X (m + (r' : ℤ) - ((0 : ℕ) : ℤ)) →ₗ[ℚ]
        rationalChowGroup Y.X (m + ((r' + 1 : ℕ) : ℤ) - 1 - ((0 : ℕ) : ℤ)) :=
      (by push_cast; omega : m + (r' : ℤ) - ((0 : ℕ) : ℤ) =
        m + ((r' + 1 : ℕ) : ℤ) - 1 - ((0 : ℕ) : ℤ)) ▸ LinearMap.id
    have hS0form : ((segreOperationsDMStacks Y hY F (r' + 1) hF).1 0 m) γ =
        castOut (push (cap (pull γ))) := rfl
    have hcast : ∀ {a b : ℤ} (h : a = b) (x : rationalChowGroup P.X a),
        (((h ▸ (LinearMap.id : rationalChowGroup P.X a →ₗ[ℚ] rationalChowGroup P.X a) :
          rationalChowGroup P.X a →ₗ[ℚ] rationalChowGroup P.X b)) x) =
          cast (congrArg (rationalChowGroup P.X) h) x := by
      intro a b h x
      cases h
      rfl
    have hcastself : ∀ {a : ℤ} (e : a = a) (x : rationalChowGroup P.X a),
        cast (congrArg (rationalChowGroup P.X) e) x = x := by
      intro a e x
      cases e
      rfl
    have hpush : ∀ {a b : ℤ} (h : a = b) (x : rationalChowGroup P.X a),
        chowProperPushforward K b hP hY p hpProper
            (cast (congrArg (rationalChowGroup P.X) h) x) =
          cast (congrArg (rationalChowGroup Y.X) h)
            (chowProperPushforward K a hP hY p hpProper x) := by
      intro a b h x
      cases h
      rfl
    have hProperStack : IsProperStack p.left := by
      refine ⟨P.X.isGroupoid, Y.X.isGroupoid, ?_⟩
      intro T t
      obtain ⟨R, e, he⟩ := stackProjectiveBundle_chart Y hY.1 F_et hF_et t
      let M := (projectiveBundleTestModule hY.1 F_et hF_et t).dual
      let D : SheafOfModules T.ringCatSheaf := M.obj
      have hfree : D.IsLocallyFree := M.property.1
      have : D.IsQuasicoherent := by
        have : D.IsLocallyFree := hfree
        infer_instance
      have : M.obj.IsQuasicoherent := this
      have hft :=
        FiniteLocallyFreeSheaf.instIsFiniteTypeOpensCarrierCarrierCommRingCatObjModulesIsFiniteLocallyFree
          M
      have hProper : IsProper M.obj.projectiveBundleπ := by
        have := hft
        exact M.obj.isProper_projectiveBundleπ
      refine ⟨R, ?_⟩
      rw [isProperHom_iff_of_iso e he.symm]
      exact ((scheme_agreement M.obj.projectiveBundleπ).2.2.2.2.2.2.2.2).2 hProper
    obtain ⟨hpPP, hpush0⟩ := chowProperPushforward_flatPullback_positive hP hY p
      hProperStack hpFlat r' hr' hpRelDim
    have hzero : chowProperPushforward K (m + (r' : ℤ)) hP hY p hpProper (pull γ) = 0 :=
      hpush0 m γ
    have hcapcast : cap (pull γ) =
        cast (congrArg (rationalChowGroup P.X)
          (show m + (r' : ℤ) = m + (r' : ℤ) - ((0 : ℕ) : ℤ) by simp)) (pull γ) :=
      hcast (show m + (r' : ℤ) = m + (r' : ℤ) - ((0 : ℕ) : ℤ) by simp) (pull γ)
    have hpushstep :
        (chowProperPushforward K (m + (r' : ℤ) - ((0 : ℕ) : ℤ)) hP hY p hpProper)
            (cast (congrArg (rationalChowGroup P.X)
              (show m + (r' : ℤ) = m + (r' : ℤ) - ((0 : ℕ) : ℤ) by simp)) (pull γ)) =
          cast (congrArg (rationalChowGroup Y.X)
            (show m + (r' : ℤ) = m + (r' : ℤ) - ((0 : ℕ) : ℤ) by simp))
            (chowProperPushforward K (m + (r' : ℤ)) hP hY p hpProper (pull γ)) :=
      hpush (show m + (r' : ℤ) = m + (r' : ℤ) - ((0 : ℕ) : ℤ) by simp) (pull γ)
    have hzeroCast : ∀ {a b : ℤ} (h : a = b),
        cast (congrArg (rationalChowGroup Y.X) h)
            (0 : rationalChowGroup Y.X a) = (0 : rationalChowGroup Y.X b) := by
      intro a b h
      cases h
      rfl
    have hfin : push (cap (pull γ)) = 0 := by
      calc push (cap (pull γ))
          = (chowProperPushforward K (m + (r' : ℤ) - ((0 : ℕ) : ℤ)) hP hY p hpProper)
              (cast (congrArg (rationalChowGroup P.X)
                (show m + (r' : ℤ) = m + (r' : ℤ) - ((0 : ℕ) : ℤ) by simp)) (pull γ)) :=
          congrArg _ hcapcast
        _ = cast (congrArg (rationalChowGroup Y.X)
              (show m + (r' : ℤ) = m + (r' : ℤ) - ((0 : ℕ) : ℤ) by simp))
              (chowProperPushforward K (m + (r' : ℤ)) hP hY p hpProper (pull γ)) :=
          hpushstep
        _ = cast (congrArg (rationalChowGroup Y.X)
              (show m + (r' : ℤ) = m + (r' : ℤ) - ((0 : ℕ) : ℤ) by simp))
              (0 : rationalChowGroup Y.X (m + (r' : ℤ))) :=
          congrArg _ hzero
        _ = 0 := hzeroCast (show m + (r' : ℤ) = m + (r' : ℤ) - ((0 : ℕ) : ℤ) by simp)
    rw [hS0form, hfin]
    exact map_zero _
  | succ e' =>
    exact segreLowRankVanishing_pos Y hY F r' hF m (e' + 1) γ (Nat.succ_pos e') he

end HodgeAtoms.Stack
