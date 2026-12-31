module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».segre_operations_dm_stacks
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.representable_open_immersion_flat_pure_zero
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part2.open_immersion_projective_bundle_base_change
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part2.open_immersion_pushforward_base_change
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part2.open_immersion_flat_base_change
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part2.open_immersion_segre_unfold

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- Segre operations commute with flat pullback along representable open immersions, positive
rank case. -/
@[blueprint "open_immersion_pullback_succ"]
theorem segreOperations_openImmersionPullback_succ
    {K : Type u} [Field K]
    (Y : StackOver (Spec (CommRingCat.of K)))
    (hY : IsDeligneMumford Y.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack Y ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack Y)
    (F : StackFiniteLocallyFreeModule Y.X)
    (r' : ℕ)
    (hF : ∀ (x : Y.X.toSchPseudofunctor.CoGrothendieck) (t : x.base),
      (F.pullback x).rank t = r' + 1)
    (m : ℤ) (e : ℕ) :
    let S := (segreOperationsDMStacks Y hY F (r' + 1) hF).1
    ∀ (Y' : StackOver (Spec (CommRingCat.of K)))
      (hY' : IsDeligneMumford Y'.X ∧
        dmFiniteTypeProperStacks.IsSeparatedStack Y' ∧
        dmFiniteTypeProperStacks.IsFiniteTypeStack Y')
      (g : StackOver.Hom Y' Y),
      representableOpenImmersion Y.X.toSchPseudofunctor Y'.X.toSchPseudofunctor g.left →
      ∃ (hgFlat : IsFlatMorphismDMStacks g.left)
        (hgDim : IsPureRelativeDimensionDMStacks g.left 0),
        let gF := stackFiniteLocallyFree_pullback g.left F
        have hgF : ∀ (x : Y'.X.toSchPseudofunctor.CoGrothendieck) (t : x.base),
            (gF.pullback x).rank t = r' + 1 :=
          fun x t => hF ((Pseudofunctor.CoGrothendieck.map g.left).obj x) t
        ∀ γ : rationalChowGroup Y.X m,
          cast (congrArg (rationalChowGroup Y'.X)
              (by omega : m + ((r' + 1 : ℕ) : ℤ) - 1 - (e : ℤ) + ((0 : ℕ) : ℤ) =
                m + ((0 : ℕ) : ℤ) + ((r' + 1 : ℕ) : ℤ) - 1 - (e : ℤ)))
            (rationalChowFlatPullback hY' hY g hgFlat 0 hgDim
              (m + (r' + 1 : ℕ) - 1 - (e : ℤ)) (S e m γ)) =
          (segreOperationsDMStacks Y' hY' gF (r' + 1) hgF).1 e (m + ((0 : ℕ) : ℤ))
            (rationalChowFlatPullback hY' hY g hgFlat 0 hgDim m γ) := by
  intro S Y' hY' g hgOpen
  obtain ⟨hgFlat, hgDim⟩ := representableOpenImmersion_flat_pure_zero g.left hgOpen
  refine ⟨hgFlat, hgDim, ?_⟩
  intro gF hgF γ
  -- the two degree transports used inside the two Segre definitions
  have hSY0 : m + (r' : ℤ) - (e : ℤ) = m + ((r' + 1 : ℕ) : ℤ) - 1 - (e : ℤ) := by
    push_cast; omega
  have hSY0' : m + ((0 : ℕ) : ℤ) + (r' : ℤ) - (e : ℤ) =
      m + ((0 : ℕ) : ℤ) + ((r' + 1 : ℕ) : ℤ) - 1 - (e : ℤ) := by
    push_cast; omega
  -- Y-side projective bundle data, exactly as in the definition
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
  -- Y'-side projective bundle data, exactly as in the definition
  let gF_et := stackFiniteLocallyFree_toEtale gF
  let hgF_et := stackFiniteLocallyFree_toEtale_hasRank hY'.1 gF (r' + 1) hgF
  let P' := (stackProjectiveBundleStack Y' hY'.1 gF_et hgF_et)
  let p' := (stackProjectiveBundleProj Y' hY'.1 gF_et hgF_et)
  let hP' : IsDeligneMumford P'.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack P' ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack P' :=
    ⟨stackProjectiveBundle_isDeligneMumford hY'.1 gF_et hgF_et,
      HodgeAtoms.stackProjectiveBundle_isSeparated hY'.1 hY'.2.1 gF_et hgF_et,
      stackProjectiveBundle_isFiniteType hY'.1 hY'.2.2 gF_et hgF_et⟩
  let hpProper' : IsProperMorphismDMStacks hP' hY' p' :=
    stackProjectiveBundle_isProper hY' gF_et hgF_et
  let hpFlat' : IsFlatMorphismDMStacks p'.left :=
    stackProjectiveBundle_isFlat hY'.1 gF_et hgF_et
  let hpRelDim' : IsPureRelativeDimensionDMStacks p'.left r' :=
    stackProjectiveBundle_isPureRelativeDimension hY'.1 gF_et (Nat.succ_pos r') hgF_et
  let taut' := stackTautologicalLineSubbundle Y' hY'.1 gF hgF
  let O1'_et := stackFiniteLocallyFree_toEtale taut'.twisting
  let hO1'_rank := stackFiniteLocallyFree_toEtale_hasRank hP'.1 taut'.twisting 1
    taut'.twisting_rank_eq
  letI : TauCeti.SheafOfModules.IsInvertible (R := structureSheaf P'.X.toSchPseudofunctor)
      O1'_et := etaleModuleHasRank_one_isInvertible O1'_et hO1'_rank
  -- the Segre formula in the definition's transport (▸) form, where it holds by rfl
  have hcastY : ∀ {a b : ℤ} (h : a = b) (x : rationalChowGroup Y.X a),
      (((h ▸ (LinearMap.id : rationalChowGroup Y.X a →ₗ[ℚ] rationalChowGroup Y.X a) :
        rationalChowGroup Y.X a →ₗ[ℚ] rationalChowGroup Y.X b)) x) =
        cast (congrArg (rationalChowGroup Y.X) h) x := by
    intro a b h x
    cases h
    rfl
  have hSY : S e m γ =
      (((by push_cast; omega :
          m + (r' : ℤ) - (e : ℤ) = m + ((r' + 1 : ℕ) : ℤ) - 1 - (e : ℤ)) ▸
          (LinearMap.id : rationalChowGroup Y.X (m + (r' : ℤ) - (e : ℤ)) →ₗ[ℚ]
            rationalChowGroup Y.X (m + (r' : ℤ) - (e : ℤ))) :
          rationalChowGroup Y.X (m + (r' : ℤ) - (e : ℤ)) →ₗ[ℚ]
            rationalChowGroup Y.X (m + ((r' + 1 : ℕ) : ℤ) - 1 - (e : ℤ)))
        (chowProperPushforward K (m + (r' : ℤ) - (e : ℤ)) hP hY p hpProper
          (firstChernChowOperationIter P hP O1_et e (m + (r' : ℤ))
            (rationalChowFlatPullback hP hY p hpFlat r' hpRelDim m γ)))) := rfl
  have hSYc : S e m γ =
      cast (congrArg (rationalChowGroup Y.X) hSY0)
        (chowProperPushforward K (m + (r' : ℤ) - (e : ℤ)) hP hY p hpProper
          (firstChernChowOperationIter P hP O1_et e (m + (r' : ℤ))
            (rationalChowFlatPullback hP hY p hpFlat r' hpRelDim m γ))) := by
    rw [hSY]
    exact hcastY hSY0 _
  have hSY'c : (segreOperationsDMStacks Y' hY' gF (r' + 1) hgF).1 e (m + ((0 : ℕ) : ℤ))
      (rationalChowFlatPullback hY' hY g hgFlat 0 hgDim m γ) =
      cast (congrArg (rationalChowGroup Y'.X) hSY0')
        (chowProperPushforward K (m + ((0 : ℕ) : ℤ) + (r' : ℤ) - (e : ℤ)) hP' hY' p'
          hpProper'
          (firstChernChowOperationIter P' hP' O1'_et e (m + ((0 : ℕ) : ℤ) + (r' : ℤ))
            (rationalChowFlatPullback hP' hY' p' hpFlat' r' hpRelDim' (m + ((0 : ℕ) : ℤ))
              (rationalChowFlatPullback hY' hY g hgFlat 0 hgDim m γ)))) :=
    segreOperations_openImmersion_segre_unfold Y' hY' gF r' hgF m e
      (rationalChowFlatPullback hY' hY g hgFlat 0 hgDim m γ)
  rw [hSYc, hSY'c]
  -- the projective bundle base change along the open immersion
  obtain ⟨gp, hgpFlat, hgpDim, hsq, hcap⟩ :=
    openImmersionProjectiveBundle_baseChange Y hY F (r' + 1) (by omega) hF Y' hY' g hgOpen
  -- degree transport of the Segre output commutes with the flat pullback along g
  have castTrans : ∀ {X : StackInGroupoids.{u}} {i j k : ℤ} (h₁ : i = j) (h₂ : j = k)
      (x : rationalChowGroup X i),
      cast (congrArg (rationalChowGroup X) h₂) (cast (congrArg (rationalChowGroup X) h₁) x) =
        cast (congrArg (rationalChowGroup X) (h₁.trans h₂)) x := by
    intro X i j k h₁ h₂ x
    subst h₁
    subst h₂
    rfl
  have fCast : ∀ (X Y : StackOver (Spec (CommRingCat.of K)))
      (hX : IsDeligneMumford X.X ∧
        dmFiniteTypeProperStacks.IsSeparatedStack X ∧
        dmFiniteTypeProperStacks.IsFiniteTypeStack X)
      (hY : IsDeligneMumford Y.X ∧
        dmFiniteTypeProperStacks.IsSeparatedStack Y ∧
        dmFiniteTypeProperStacks.IsFiniteTypeStack Y)
      (u : StackOver.Hom X Y) (hu : IsFlatMorphismDMStacks u.left) (s : ℕ)
      (hn : IsPureRelativeDimensionDMStacks u.left s) {i i' : ℤ} (ee : i = i')
      (x : rationalChowGroup Y.X i),
      rationalChowFlatPullback hX hY u hu s hn i' (cast (congrArg (rationalChowGroup Y.X) ee) x) =
        cast (congrArg (rationalChowGroup X.X) (congrArg (fun t : ℤ => t + (s : ℤ)) ee))
          (rationalChowFlatPullback hX hY u hu s hn i x) := by
    intro X Y hX hY u hu s hn i i' ee x
    subst ee
    rfl
  -- Step 1: the innermost pair (flat pullback along p, then along g) is a flat base change
  rw [← openImmersionFlatPullback_baseChange Y Y' P P' hY hY' hP hP' g p p' gp 0 r' hgFlat hgDim
    hgpFlat hgpDim hpFlat hpRelDim hpFlat' hpRelDim' hsq m γ]
  -- Step 2: the first Chern cap transfers across the projective bundle base change
  rw [← hcap e (m + (r' : ℤ)) (m + ((0 : ℕ) : ℤ) + (r' : ℤ)) (by omega)
    (rationalChowFlatPullback hP hY p hpFlat r' hpRelDim m γ)]
  -- Step 3: flat pullback along g commutes with the proper pushforward along p
  rw [← openImmersionPushforward_baseChange Y Y' P P' hY hY' hP hP' g p p' gp 0 hgFlat hgDim
    hpProper hpProper' hgpFlat hgpDim hsq (m + (r' : ℤ) - (e : ℤ))
    (m + ((0 : ℕ) : ℤ) + (r' : ℤ) - (e : ℤ)) (by omega)
    (firstChernChowOperationIter P hP O1_et e (m + (r' : ℤ))
      (rationalChowFlatPullback hP hY p hpFlat r' hpRelDim m γ))]
  -- Step 4: move the flat pullback along g across the Segre degree transport
  rw [fCast Y' Y hY' hY g hgFlat 0 hgDim hSY0
    (chowProperPushforward K (m + (r' : ℤ) - (e : ℤ)) hP hY p hpProper
      (firstChernChowOperationIter P hP O1_et e (m + (r' : ℤ))
        (rationalChowFlatPullback hP hY p hpFlat r' hpRelDim m γ)))]
  -- Step 5: reassociate the degree transports on both sides; the remaining transports prove
  -- the same equality of degrees, so the two sides agree by proof irrelevance
  rw [castTrans _ (by omega : m + ((r' + 1 : ℕ) : ℤ) - 1 - (e : ℤ) + ((0 : ℕ) : ℤ) =
    m + ((0 : ℕ) : ℤ) + ((r' + 1 : ℕ) : ℤ) - 1 - (e : ℤ))]
  rw [castTrans _ hSY0']
  all_goals first | omega | rfl

end HodgeAtoms.Stack
