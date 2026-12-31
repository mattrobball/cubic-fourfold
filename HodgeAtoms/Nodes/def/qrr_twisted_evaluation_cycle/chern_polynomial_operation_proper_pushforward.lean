module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».dm_stack_chern_character.chern_polynomial_operation.api
public import HodgeAtoms.Nodes.«def».dm_stack_chern_character.chern_operation_total.api
public import HodgeAtoms.Nodes.«def».chow.stack_rational_pushforward
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part3_c_proper_pushforward
import HodgeAtoms.Nodes.«def».dm_stack_chern_character.chern_operation_total_commute
import HodgeAtoms.Nodes.Concepts.clopen_chern_refinement

public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Sheaf AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Pseudofunctor.StrongTrans IsMulCommutative BigOperators

namespace HodgeAtoms.Stack

local notation "DM" X => IsDeligneMumford (StackOver.X X) ∧
  dmFiniteTypeProperStacks.IsSeparatedStack X ∧ dmFiniteTypeProperStacks.IsFiniteTypeStack X

universe u

/-- The projection formula for a polynomial in the Chern operations of a finite locally free
module along a proper morphism of separated finite-type Deligne–Mumford stacks. -/
theorem chernPolynomialOperation_properPushforward
    {K : Type u} [Field K]
    {Y' Y : StackOver (Spec (CommRingCat.of K))}
    (hY' : DM Y') (hY : DM Y)
    (u : StackOver.Hom Y' Y) (hu : IsProperMorphismDMStacks hY' hY u)
    (F : StackFiniteLocallyFreeModule Y.X) (r : ℕ)
    (hF : ∀ (x : Y.X.toSchPseudofunctor.CoGrothendieck) (t : x.base),
      (F.pullback x).rank t = r)
    (P : MvPolynomial (Fin r) ℚ) (j : ℕ) (m : ℤ)
    (γ : rationalChowGroup Y'.X m) :
    chowProperPushforward K (m - (j : ℤ)) hY' hY u hu
        (chernPolynomialOperation Y' hY' (stackFiniteLocallyFree_pullback u.left F) r
          (fun x t => hF ((Pseudofunctor.CoGrothendieck.map u.left).obj x) t) P j m γ) =
      chernPolynomialOperation Y hY F r hF P j m
        (chowProperPushforward K m hY' hY u hu γ) := by
  classical
  let F' : StackFiniteLocallyFreeModule Y'.X := stackFiniteLocallyFree_pullback u.left F
  let hF' : ∀ (x : Y'.X.toSchPseudofunctor.CoGrothendieck) (t : x.base),
      (F'.pullback x).rank t = r :=
    fun x t => hF ((Pseudofunctor.CoGrothendieck.map u.left).obj x) t
  let Rpush : (DirectSum ℤ fun n => rationalChowGroup Y'.X n) →ₗ[ℚ]
      (DirectSum ℤ fun n => rationalChowGroup Y.X n) :=
    DirectSum.lmap (fun n => chowProperPushforward K n hY' hY u hu)
  let c : Fin r → Module.End ℚ (DirectSum ℤ fun d => rationalChowGroup Y.X d) :=
    fun i => chernOperationTotal Y hY F r hF (i + 1)
  let c' : Fin r → Module.End ℚ (DirectSum ℤ fun d => rationalChowGroup Y'.X d) :=
    fun i => chernOperationTotal Y' hY' F' r hF' (i + 1)
  haveI : IsMulCommutative (Algebra.adjoin ℚ (Set.range c)) :=
    Algebra.isMulCommutative_adjoin ℚ <| by
      rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩ _
      exact chernOperationTotal_commute Y hY F F r r hF hF (a + 1) (b + 1)
  haveI : IsMulCommutative (Algebra.adjoin ℚ (Set.range c')) :=
    Algebra.isMulCommutative_adjoin ℚ <| by
      rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩ _
      exact chernOperationTotal_commute Y' hY' F' F' r r hF' hF' (a + 1) (b + 1)
  have hR : ∀ (n : ℤ) (x : rationalChowGroup Y'.X n),
      Rpush (DirectSum.lof ℚ ℤ (fun d => rationalChowGroup Y'.X d) n x) =
        DirectSum.lof ℚ ℤ (fun d => rationalChowGroup Y.X d) n
          (chowProperPushforward K n hY' hY u hu x) :=
    fun n x => DirectSum.lmap_lof _ _ _
  have hcommMap : ∀ (i : Fin r),
      Rpush ∘ₗ c' i = c i ∘ₗ Rpush := by
    intro i
    refine DirectSum.linearMap_ext ℚ fun n => LinearMap.ext fun x => ?_
    simp only [LinearMap.comp_apply]
    change Rpush (chernOperationTotal Y' hY' F' r hF' ((i : ℕ) + 1)
        (DirectSum.lof ℚ ℤ (fun d => rationalChowGroup Y'.X d) n x)) =
      chernOperationTotal Y hY F r hF ((i : ℕ) + 1)
        (Rpush (DirectSum.lof ℚ ℤ (fun d => rationalChowGroup Y'.X d) n x))
    calc
      Rpush (chernOperationTotal Y' hY' F' r hF' ((i : ℕ) + 1)
          (DirectSum.lof ℚ ℤ (fun d => rationalChowGroup Y'.X d) n x))
          = Rpush (DirectSum.lof ℚ ℤ (fun d => rationalChowGroup Y'.X d)
              (n - (((i : ℕ) + 1 : ℕ) : ℤ))
              (chernOperationsDMStacks Y' hY' F' r hF' ((i : ℕ) + 1) n x)) := by
            rw [chernOperationTotal_lof]
      _ = DirectSum.lof ℚ ℤ (fun d => rationalChowGroup Y.X d)
              (n - (((i : ℕ) + 1 : ℕ) : ℤ))
              (chowProperPushforward K (n - (((i : ℕ) + 1 : ℕ) : ℤ)) hY' hY u hu
                (chernOperationsDMStacks Y' hY' F' r hF' ((i : ℕ) + 1) n x)) := by
            rw [hR]
      _ = DirectSum.lof ℚ ℤ (fun d => rationalChowGroup Y.X d)
              (n - (((i : ℕ) + 1 : ℕ) : ℤ))
              (chernOperationsDMStacks Y hY F r hF ((i : ℕ) + 1) n
                (chowProperPushforward K n hY' hY u hu x)) := by
            apply congrArg (DirectSum.lof ℚ ℤ (fun d => rationalChowGroup Y.X d)
              (n - (((i : ℕ) + 1 : ℕ) : ℤ)))
            exact chernOperationsPart3CProperPushforward (K := K) Y hY F r hF
              n ((i : ℕ) + 1) Y' hY' u hu x
      _ = chernOperationTotal Y hY F r hF ((i : ℕ) + 1)
              (DirectSum.lof ℚ ℤ (fun d => rationalChowGroup Y.X d) n
                (chowProperPushforward K n hY' hY u hu x)) := by
            rw [chernOperationTotal_lof]
      _ = chernOperationTotal Y hY F r hF ((i : ℕ) + 1)
              (Rpush (DirectSum.lof ℚ ℤ (fun d => rationalChowGroup Y'.X d) n x)) := by
            rw [hR]
  have hcomm : ∀ (i : Fin r) (v : DirectSum ℤ fun d => rationalChowGroup Y'.X d),
      Rpush (c' i v) = c i (Rpush v) :=
    fun i v => LinearMap.congr_fun (hcommMap i) v
  have hcomp : ∀ (v : DirectSum ℤ fun d => rationalChowGroup Y'.X d) (d : ℤ),
      chowProperPushforward K d hY' hY u hu
          (DirectSum.component ℚ ℤ (fun n => rationalChowGroup Y'.X n) d v) =
        DirectSum.component ℚ ℤ (fun n => rationalChowGroup Y.X n) d (Rpush v) := by
    intro v d
    change chowProperPushforward K d hY' hY u hu (v d) =
      (DirectSum.lmap (fun n => chowProperPushforward K n hY' hY u hu) v) d
    rw [DirectSum.lmap_apply]
  have hAeval := linearMap_aeval_adjoin_apply Rpush c' c hcomm P
    (DirectSum.lof ℚ ℤ (fun d => rationalChowGroup Y'.X d) m γ)
  rw [chernPolynomialOperation_apply Y' hY' F' r hF' P j m γ,
    chernPolynomialOperation_apply Y hY F r hF P j m
      (chowProperPushforward K m hY' hY u hu γ)]
  rw [hcomp]
  rw [← hR m γ]
  exact congrArg (DirectSum.component ℚ ℤ (fun d => rationalChowGroup Y.X d) (m - (j : ℤ))) hAeval

end HodgeAtoms.Stack
