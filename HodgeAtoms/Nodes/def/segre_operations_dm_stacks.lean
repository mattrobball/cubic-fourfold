module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.stack_rational_pushforward
public import HodgeAtoms.Nodes.«def».chow.stack_rational_flat_pullback
public import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.first_chern_chow_operation_iter
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stack_tautological_line_subbundle
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle_is_proper
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle_is_flat
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle_pure_relative_dimension
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.etale_module_has_rank_one_is_invertible
public import Mathlib.Analysis.LocallyConvex.WithSeminorms

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- The Segre operations `S_e(F)` and `s_i(F)` on the rational Chow groups of a separated
finite-type Deligne–Mumford stack `Y` over a field `K` for a Cartesian finite locally free module
`F` of constant rank `r ≥ 0`. For `r ≥ 1`, using the projective bundle `p : P(F) → Y` of relative
dimension `r - 1` and `ξ = c₁(𝒪_{P(F)}(1))` on the small étale site, `S_e(F)(α) = p_*(ξ^e ∩ p^*α)`
and `s_i(F) = S_{r - 1 + i}(F)`. For `r = 0`, `S_e(F) = 0`, `s_0(F) = id`, and `s_i(F) = 0` for
`i > 0`. -/
@[blueprint "def.segre_operations_dm_stacks"]
def segreOperationsDMStacks
    {K : Type u} [Field K]
    (Y : StackOver (Spec (CommRingCat.of K)))
    (hY : IsDeligneMumford Y.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack Y ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack Y)
    (F : StackFiniteLocallyFreeModule Y.X)
    (r : ℕ)
    (hF : ∀ (x : Y.X.toSchPseudofunctor.CoGrothendieck) (t : x.base),
      (F.pullback x).rank t = r) :
    (∀ (e : ℕ) (m : ℤ),
      rationalChowGroup Y.X m →ₗ[ℚ]
        rationalChowGroup Y.X (m + (r : ℤ) - 1 - (e : ℤ))) ×
      (∀ (i : ℕ) (m : ℤ),
        rationalChowGroup Y.X m →ₗ[ℚ] rationalChowGroup Y.X (m - (i : ℤ))) :=
  match r, hF with
  | 0, _ =>
    (fun _ _ => 0,
      fun i m =>
        match i with
        | 0 => (by simp : m = m - ((0 : ℕ) : ℤ)) ▸ LinearMap.id
        | _ + 1 => 0)
  | r' + 1, hF =>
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
    let S : (e : ℕ) → (m : ℤ) →
        rationalChowGroup Y.X m →ₗ[ℚ]
          rationalChowGroup Y.X (m + ((r' + 1 : ℕ) : ℤ) - 1 - (e : ℤ)) :=
      fun e m =>
        let pull := rationalChowFlatPullback hP hY p hpFlat r' hpRelDim m
        let cap := firstChernChowOperationIter P hP O1_et e (m + (r' : ℤ))
        let push := chowProperPushforward K (m + (r' : ℤ) - (e : ℤ)) hP hY p hpProper
        let castOut :
            rationalChowGroup Y.X (m + (r' : ℤ) - (e : ℤ)) →ₗ[ℚ]
              rationalChowGroup Y.X (m + ((r' + 1 : ℕ) : ℤ) - 1 - (e : ℤ)) :=
          (by push_cast; omega :
            m + (r' : ℤ) - (e : ℤ) = m + ((r' + 1 : ℕ) : ℤ) - 1 - (e : ℤ)) ▸ LinearMap.id
        castOut.comp (push.comp (cap.comp pull))
    (S,
      fun i m =>
        let castOut :
            rationalChowGroup Y.X (m + ((r' + 1 : ℕ) : ℤ) - 1 - ((r' + i : ℕ) : ℤ)) →ₗ[ℚ]
              rationalChowGroup Y.X (m - (i : ℤ)) :=
          (by push_cast; omega :
            m + ((r' + 1 : ℕ) : ℤ) - 1 - ((r' + i : ℕ) : ℤ) = m - (i : ℤ)) ▸ LinearMap.id
        castOut.comp (S (r' + i) m))

end HodgeAtoms.Stack
