module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.stack_rational_flat_pullback
public import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part2.open_immersion_flat_base_change_cycle_level

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- Flat pullbacks commute across a two-Cartesian square of separated finite-type
Deligne-Mumford stacks over a field whose horizontal maps are flat of pure relative dimension
`n` and whose vertical maps are flat of pure relative dimension `d`, for natural numbers
`n` and `d`. -/
@[blueprint "open_immersion_flat_base_change"]
theorem openImmersionFlatPullback_baseChange
    {K : Type u} [Field K]
    (Y Y' P P' : StackOver (Spec (CommRingCat.of K)))
    (hY : IsDeligneMumford Y.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack Y ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack Y)
    (hY' : IsDeligneMumford Y'.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack Y' ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack Y')
    (hP : IsDeligneMumford P.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack P ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack P)
    (hP' : IsDeligneMumford P'.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack P' ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack P')
    (g : StackOver.Hom Y' Y) (p : StackOver.Hom P Y) (p' : StackOver.Hom P' Y')
    (gp : StackOver.Hom P' P)
    (n : ℕ) (d : ℕ)
    (hgFlat : IsFlatMorphismDMStacks g.left)
    (hgDim : IsPureRelativeDimensionDMStacks g.left n)
    (hgpFlat : IsFlatMorphismDMStacks gp.left)
    (hgpDim : IsPureRelativeDimensionDMStacks gp.left n)
    (hpFlat : IsFlatMorphismDMStacks p.left)
    (hpDim : IsPureRelativeDimensionDMStacks p.left d)
    (hpFlat' : IsFlatMorphismDMStacks p'.left)
    (hpDim' : IsPureRelativeDimensionDMStacks p'.left d)
    (hsq : IsTwoCartesian gp.left p'.left p.left g.left)
    (k : ℤ) (δ : rationalChowGroup Y.X k) :
    cast (congrArg (rationalChowGroup P'.X)
        (by omega : k + ((d : ℕ) : ℤ) + ((n : ℕ) : ℤ) = k + ((n : ℕ) : ℤ) + ((d : ℕ) : ℤ)))
      (rationalChowFlatPullback hP' hP gp hgpFlat n hgpDim (k + ((d : ℕ) : ℤ))
        (rationalChowFlatPullback hP hY p hpFlat d hpDim k δ)) =
    rationalChowFlatPullback hP' hY' p' hpFlat' d hpDim' (k + ((n : ℕ) : ℤ))
      (rationalChowFlatPullback hY' hY g hgFlat n hgDim k δ) := by
  have hcastmk : ∀ {i j : ℤ} (h : i = j)
      (x : rationalCycleGroupDMStack P' hP'.1 hP'.2.1 hP'.2.2 i),
      cast (congrArg (fun t : ℤ => rationalCycleGroupDMStack P' hP'.1 hP'.2.1 hP'.2.2 t ⧸
          rationalEquivalenceSubspace K P' hP' t) h)
        ((rationalEquivalenceSubspace K P' hP' i).mkQ x) =
      (rationalEquivalenceSubspace K P' hP' j).mkQ
        (cast (congrArg (rationalCycleGroupDMStack P' hP'.1 hP'.2.1 hP'.2.2) h) x) := by
    intro i j h x
    subst h
    rfl
  have hquot : ∀ x : rationalCycleGroupDMStack Y hY.1 hY.2.1 hY.2.2 k ⧸
        rationalEquivalenceSubspace K Y hY k,
      cast (congrArg (fun t : ℤ => rationalCycleGroupDMStack P' hP'.1 hP'.2.1 hP'.2.2 t ⧸
          rationalEquivalenceSubspace K P' hP' t)
        (by omega : k + ((d : ℕ) : ℤ) + ((n : ℕ) : ℤ) = k + ((n : ℕ) : ℤ) + ((d : ℕ) : ℤ)))
        ((FlatPullback K hP' hP gp hgpFlat n hgpDim (k + ((d : ℕ) : ℤ)))
          ((FlatPullback K hP hY p hpFlat d hpDim k) x)) =
      (FlatPullback K hP' hY' p' hpFlat' d hpDim' (k + ((n : ℕ) : ℤ)))
        ((FlatPullback K hY' hY g hgFlat n hgDim k) x) := by
    intro x
    obtain ⟨z, rfl⟩ := (rationalEquivalenceSubspace K Y hY k).mkQ_surjective x
    have hz : cast (congrArg (fun t : ℤ => rationalCycleGroupDMStack P' hP'.1 hP'.2.1 hP'.2.2 t ⧸
          rationalEquivalenceSubspace K P' hP' t)
        (by omega : k + ((d : ℕ) : ℤ) + ((n : ℕ) : ℤ) = k + ((n : ℕ) : ℤ) + ((d : ℕ) : ℤ)))
        ((rationalEquivalenceSubspace K P' hP' (k + ((d : ℕ) : ℤ) + ((n : ℕ) : ℤ))).mkQ
          ((flatPullbackCycleMap hP' hP gp hgpFlat n hgpDim
              (flat_pullback_dimension_over_field K hP' hP gp hgpFlat n hgpDim)
              (k + ((d : ℕ) : ℤ)))
            ((flatPullbackCycleMap hP hY p hpFlat d hpDim
              (flat_pullback_dimension_over_field K hP hY p hpFlat d hpDim) k) z))) =
      (rationalEquivalenceSubspace K P' hP' (k + ((n : ℕ) : ℤ) + ((d : ℕ) : ℤ))).mkQ
        ((flatPullbackCycleMap hP' hY' p' hpFlat' d hpDim'
            (flat_pullback_dimension_over_field K hP' hY' p' hpFlat' d hpDim')
            (k + ((n : ℕ) : ℤ)))
          ((flatPullbackCycleMap hY' hY g hgFlat n hgDim
            (flat_pullback_dimension_over_field K hY' hY g hgFlat n hgDim) k) z)) := by
      rw [hcastmk (by omega : k + ((d : ℕ) : ℤ) + ((n : ℕ) : ℤ) =
        k + ((n : ℕ) : ℤ) + ((d : ℕ) : ℤ))]
      exact congrArg _
        (openImmersionFlatPullback_baseChange_cycleLevel Y Y' P P' hY hY' hP hP' g p p' gp
          n d hgFlat hgDim hgpFlat hgpDim hpFlat hpDim hpFlat' hpDim' hsq k z)
    simp only [FlatPullback_mkQ]
    exact hz
  have hcastE : ∀ {i j : ℤ} (h : i = j)
      (y : rationalCycleGroupDMStack P' hP'.1 hP'.2.1 hP'.2.2 i ⧸
        rationalEquivalenceSubspace K P' hP' i),
      cast (congrArg (rationalChowGroup P'.X) h)
        (((rationalChowQuotientComparison P' hP' i).exists.choose) y) =
      ((rationalChowQuotientComparison P' hP' j).exists.choose)
        (cast (congrArg (fun t : ℤ => rationalCycleGroupDMStack P' hP'.1 hP'.2.1 hP'.2.2 t ⧸
          rationalEquivalenceSubspace K P' hP' t) h) y) := by
    intro i j h y
    subst h
    rfl
  simp only [rationalChowFlatPullback, LinearMap.comp_apply, LinearEquiv.coe_coe,
    LinearEquiv.symm_apply_apply]
  rw [hcastE (by omega : k + ((d : ℕ) : ℤ) + ((n : ℕ) : ℤ) =
    k + ((n : ℕ) : ℤ) + ((d : ℕ) : ℤ))]
  exact congrArg _ (hquot _)

end HodgeAtoms.Stack

