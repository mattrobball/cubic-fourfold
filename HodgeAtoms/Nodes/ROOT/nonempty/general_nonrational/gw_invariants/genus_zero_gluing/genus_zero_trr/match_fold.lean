module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.product_cap
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.evaluation_map
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.unfold.api
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_chern_class.independence

public section
open CategoryTheory AlgebraicGeometry
namespace HodgeAtoms
open Stack

/-- Capping the exterior product by a line from the second projection
acts on the second factor. -/
@[blueprint "HodgeAtoms.trrProduct_cap_right"]
theorem trrProduct_cap_right {K : Type} [Field K]
    {X Y P : StackOver (Spec (CommRingCat.of K))}
    (hX : IsSeparatedDMFiniteType X) (hY : IsSeparatedDMFiniteType Y)
    (hP : IsSeparatedDMFiniteType P)
    (x : StackOver.Hom P X) (y : StackOver.Hom P Y)
    (prod : IsTwoCartesian x.left y.left X.toBase Y.toBase)
    (L : SheafOfModules.{1} (structureSheaf Y.X.toSchPseudofunctor))
    [hL : TauCeti.SheafOfModules.IsInvertible (R := structureSheaf Y.X.toSchPseudofunctor) L]
    (N : SheafOfModules.{1} (structureSheaf P.X.toSchPseudofunctor))
    [hN : TauCeti.SheafOfModules.IsInvertible (R := structureSheaf P.X.toSchPseudofunctor) N]
    (iso : N ≅ rationalSectionPullbackTarget y.left hP.1 hY.1 L)
    (a b : ℤ) (α : rationalChowGroup X.X a) (β : rationalChowGroup Y.X b) :
    rationalChowReindex (show a + b - 1 = a + (b - 1) by omega)
      (firstChernChowOperation P hP N (a+b)
        ((bigJFixed_chow_product hX hY hP x y prod a b).exists.choose α β)) =
    (bigJFixed_chow_product hX hY hP x y prod a (b-1)).exists.choose α
      (firstChernChowOperation Y hY L b β) := by
  have e := trrProduct_cap_left hY hX hP y x (isTwoCartesian_swap prod) L N iso b a β α
  rw [← bigJFixed_product_swap hX hY hP x y prod a b α β,
    ← bigJFixed_product_swap hX hY hP x y prod a (b-1) α _,
    firstChernChowOperation_reindex P hP N (add_comm a b) (by omega),
    rationalChowReindex_trans_apply] at e
  have f := congrArg (rationalChowReindex (X := P.X) (add_comm (b-1) a)) e
  rw [rationalChowReindex_trans_apply, rationalChowReindex_trans_apply] at f
  exact f

/-- A degree-dependent operation intertwining one marked cap intertwines
the full list of descendant powers at the prescribed output degree. -/
@[blueprint "HodgeAtoms.trrMatch_fold"]
theorem trrMatch_fold (Y : SmoothProjectiveComplexVariety) (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
    (b : Fin n → ℕ) {V : Type*} (step : V → Fin n → V)
    (T : ∀ m : ℤ, rationalChowGroup (stableMapDMRealization Y n β).X m → V)
    (h : ∀ i, b i ≠ 0 → ∀ m z,
      step (T m z) i = T (m - 1) (stableMapPsiPower Y n β i 1 m z)) :
    let a := descendantCycleDim Y n (fun _ => 0) β
    let d := descendantCycleDim Y n b β
    ((List.finRange n).flatMap (fun i => List.replicate (b i) i)).foldl step
        (T a (virtualFundamentalClass Y n β a)) =
      T d (descendantPsiCapClass Y n β b d) := by
  intro a d
  let A := fun m => rationalChowGroup (stableMapDMRealization Y n β).X m
  let op := fun (z : ∀ m, A m) (i : Fin n) => stableMapPsiPowerStep Y n β i z
  let ms := (List.finRange n).flatMap (fun i => List.replicate (b i) i)
  have castT {k l : ℤ} (e : k = l) (z : A k) :
      T l (cast (congrArg A e) z) = T k z := by subst l; rfl
  have aux (is : List (Fin n)) (hi : ∀ i ∈ is, b i ≠ 0) (m : ℤ)
      (hm : m = d + is.length) (z : ∀ m, A m) :
      is.foldl step (T m (z m)) = T d (is.foldl op z d) := by
    induction is generalizing m z with
    | nil =>
      simp only [List.length_nil, Nat.cast_zero, add_zero] at hm
      subst m
      rfl
    | cons i is ih =>
      simp only [List.length_cons, Nat.cast_add, Nat.cast_one] at hm
      rw [List.foldl_cons, List.foldl_cons, ← ih (fun j hj => hi j (List.mem_cons_of_mem _ hj))
        (m-1) (by omega) (op z i)]
      unfold op
      rw [stableMapPsiPowerStep_apply, castT, h i (hi i (by simp))]
      exact congrArg (fun k : ℤ => is.foldl step (T (k - 1)
        (stableMapPsiPower Y n β i 1 k (z k)))) (sub_add_cancel m 1).symm
      omega
  rw [descendantPsiCapClass_eq_fold]
  apply aux ms
  · intro i hi
    obtain ⟨j, _, hj⟩ := List.mem_flatMap.mp hi
    obtain ⟨hj, rfl⟩ := List.mem_replicate.mp hj
    exact hj
  · have len : ms.length = ∑ i, b i := by
      simp only [ms, List.length_flatMap, List.length_replicate,
        ← List.sum_toFinset b (List.nodup_finRange n), List.toFinset_finRange]
    unfold a d
    rw [len, descendantCycleDim_eq, descendantCycleDim_eq]
    simp

end HodgeAtoms
