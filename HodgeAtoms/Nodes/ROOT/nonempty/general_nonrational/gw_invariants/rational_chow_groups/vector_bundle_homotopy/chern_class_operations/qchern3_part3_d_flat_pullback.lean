module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chern_operations_dm_stacks
public import HodgeAtoms.Nodes.«def».chow.principal_cartier_chow_intersection
import HodgeAtoms.Nodes.«def».chern_operations_dm_stacks.naturality
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.representable_open_immersion_flat_pure_zero
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part2.open_immersion_pullback
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part2.projective_bundle_pullback

public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped BigOperators

namespace HodgeAtoms.Stack

universe u

/-- Chern operations commute with the specified flat pullbacks. -/
@[blueprint "qchern3_part3_d_flat_pullback"]
theorem chernOperationsPart3DFlatPullback
    {K : Type u} [Field K] :
    let B := Spec (CommRingCat.of K)
    let HasRank {X : StackOver B} (E : StackFiniteLocallyFreeModule X.X) (n : ℕ) :=
      ∀ (x : X.X.toSchPseudofunctor.CoGrothendieck) (t : x.base), (E.pullback x).rank t = n
    ∀ (Y : StackOver B) (hY : IsSeparatedDMFiniteType Y)
      (F : StackFiniteLocallyFreeModule Y.X) (r : ℕ) (hF : HasRank F r),
      let c := chernOperationsDMStacks Y hY F r hF
      ((∀ (m : ℤ) (j : ℕ) (Y' : StackOver B) (hY' : IsSeparatedDMFiniteType Y') (g : StackOver.Hom Y' Y),
        representableOpenImmersion Y.X.toSchPseudofunctor Y'.X.toSchPseudofunctor g.left →
        ∃ (hgFlat : IsFlatMorphismDMStacks g.left)
          (hgDim : IsPureRelativeDimensionDMStacks g.left 0),
          let gF := stackFiniteLocallyFree_pullback g.left F
          have hgF : HasRank gF r :=
            fun x t => hF ((Pseudofunctor.CoGrothendieck.map g.left).obj x) t
          ∀ γ : rationalChowGroup Y.X m,
            cast (congrArg (rationalChowGroup Y'.X)
              (by omega : m - (j : ℤ) + (0 : ℤ) = m + (0 : ℤ) - (j : ℤ)))
              (rationalChowFlatPullback hY' hY g hgFlat 0 hgDim (m - (j : ℤ))
                (c j m γ)) =
            chernOperationsDMStacks Y' hY' gF r hgF j (m + 0)
              (rationalChowFlatPullback hY' hY g hgFlat 0 hgDim m γ)) ∧
        (∀ (m : ℤ) (j : ℕ) {ρ : ℕ} (hρ : 1 ≤ ρ)
          (G : SheafOfModules.{u + 1} (structureSheaf Y.X.toSchPseudofunctor))
          (hG : EtaleModuleHasRank G ρ),
          let P := (stackProjectiveBundleStack Y hY.1 G hG)
          let p := (stackProjectiveBundleProj Y hY.1 G hG)
          let hP : IsSeparatedDMFiniteType P :=
            ⟨stackProjectiveBundle_isDeligneMumford hY.1 G hG,
              HodgeAtoms.stackProjectiveBundle_isSeparated hY.1 hY.2.1 G hG,
              stackProjectiveBundle_isFiniteType hY.1 hY.2.2 G hG⟩
          let hpFlat : IsFlatMorphismDMStacks p.left :=
            stackProjectiveBundle_isFlat hY.1 G hG
          let hpDim : IsPureRelativeDimensionDMStacks p.left (ρ - 1) :=
            stackProjectiveBundle_isPureRelativeDimension hY.1 G (Nat.pos_of_ne_zero (by omega)) hG
          let pF := stackFiniteLocallyFree_pullback p.left F
          have hpF : HasRank pF r :=
            fun x t => hF ((Pseudofunctor.CoGrothendieck.map p.left).obj x) t
          ∀ γ : rationalChowGroup Y.X m,
            cast (congrArg (rationalChowGroup P.X)
              (by omega : m - (j : ℤ) + ((ρ - 1 : ℕ) : ℤ) =
                m + ((ρ - 1 : ℕ) : ℤ) - (j : ℤ)))
              (rationalChowFlatPullback hP hY p hpFlat (ρ - 1) hpDim
                (m - (j : ℤ)) (c j m γ)) =
            chernOperationsDMStacks P hP pF r hpF j (m + (ρ - 1 : ℕ))
              (rationalChowFlatPullback hP hY p hpFlat (ρ - 1) hpDim m γ))) := by
  intro B HasRank Y hY F r hF c
  constructor
  · intro m j W hW g hgOpen
    obtain ⟨hgFlat, hgDim⟩ := representableOpenImmersion_flat_pure_zero g.left hgOpen
    refine ⟨hgFlat, hgDim, ?_⟩
    intro gF hgF γ
    refine chernOperationsDMStacks_naturality Y hY F r hF W hW gF hgF
      (fun d => d + (0 : ℤ)) (fun d => by simp)
      (fun d => rationalChowFlatPullback hW hY g hgFlat 0 hgDim d) ?_ m j γ
    intro d e x
    obtain ⟨_, _, h⟩ := segreOperations_openImmersionPullback Y hY F r hF d e W hW g hgOpen
    exact h x
  · intro m j ρ hρ G hG P p hP hpFlat hpDim pF hpF γ
    refine chernOperationsDMStacks_naturality Y hY F r hF P hP pF hpF
      (fun d => d + ((ρ - 1 : ℕ) : ℤ)) (fun d => by simp)
      (fun d => rationalChowFlatPullback hP hY p hpFlat (ρ - 1) hpDim d) ?_ m j γ
    intro d e x
    exact segreOperations_projectiveBundlePullback Y hY F r hF d e hρ G hG x

end HodgeAtoms.Stack
