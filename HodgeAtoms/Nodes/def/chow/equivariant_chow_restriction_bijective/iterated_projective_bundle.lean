module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.equivariant_chow_restriction_bijective.iterated_punctured_algebra
public import HodgeAtoms.Nodes.«def».chow.stack_rational_flat_pullback
public import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.first_chern_chow_operation
public import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.first_chern_chow_operation_iter
public import HodgeAtoms.Nodes.«def».chow.deformation_specialization_exists_public.rationalChowReindex
public import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.first_chern_chow_flat_pullback.reindex
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.first_chern_chow_operation_iter.api
import HodgeAtoms.Nodes.«def».chow.deformation_specialization_exists_public.rationalChowReindex.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part1.commutativity
import HodgeAtoms.Nodes.«def».chow.refined_gysin_segre.degree_transport
import HodgeAtoms.Nodes.Concepts.dm_flat_pullback_iso_invariance
import HodgeAtoms.Nodes.«def».chow.stack_rational_flat_pullback_comp
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_self_intersection.flat_pullback_equiv
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_chern_class.independence
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part2.equiv_is_proper_flat_pure_dim_zero

public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

section IteratedProjectiveBundle

variable {K : Type u} [Field K]

/-- Multi-indexed iterated first Chern operation `∏_{j : Fin r} c₁(H_j)^{k j}` acting on
rational Chow groups of a separated finite-type Deligne–Mumford stack `X`. -/
def multiChernIter
    (X : StackOver (Spec (CommRingCat.of K))) (hX : IsSeparatedDMFiniteType X) :
    ∀ {r : ℕ}
      (H : Fin r → SheafOfModules.{u + 1} (structureSheaf X.X.toSchPseudofunctor))
      [∀ j, TauCeti.SheafOfModules.IsInvertible (R := structureSheaf X.X.toSchPseudofunctor) (H j)]
      (k : Fin r → ℕ) (d : ℤ),
      rationalChowGroup X.X d →ₗ[ℚ] rationalChowGroup X.X (d - ∑ j : Fin r, (k j : ℤ))
  | 0, _, _, _, d =>
    rationalChowReindex (X := X.X) (by simp : d = d - ∑ _j : Fin 0, _)
  | r + 1, H, hH, k, d =>
    letI : ∀ j : Fin r, TauCeti.SheafOfModules.IsInvertible
        (R := structureSheaf X.X.toSchPseudofunctor) (H j.castSucc) := fun j => hH j.castSucc
    letI : TauCeti.SheafOfModules.IsInvertible
        (R := structureSheaf X.X.toSchPseudofunctor) (H (Fin.last r)) := hH (Fin.last r)
    (rationalChowReindex (X := X.X)
      (by rw [Fin.sum_univ_castSucc]; ring :
        d - (k (Fin.last r) : ℤ) - ∑ j : Fin r, (k j.castSucc : ℤ) =
          d - ∑ j : Fin (r + 1), (k j : ℤ))).comp
      ((multiChernIter X hX (fun j => H j.castSucc) (fun j => k j.castSucc)
          (d - (k (Fin.last r) : ℤ))).comp
        (firstChernChowOperationIter X hX (H (Fin.last r)) (k (Fin.last r)) d))

/-- The `r`-fold projective-bundle formula map associated to a flat morphism `q : Z → Y`
of pure relative dimension `r * n` and `r` invertible sheaves `H_0, …, H_{r-1}` on `Z`:
it sends `(β_k)_{k : Fin r → Fin (n + 1)}` (with `β_k` in degree
`N - r * (n + 1) + ∑ j, k j`) to `∑_k (∏_j c₁(H_j)^{k j}) ∩ q^* β_k` in `CH_{N - r}(Z)_ℚ`. -/
def iteratedProjectiveBundleFormulaMap
    {Y Z : StackOver (Spec (CommRingCat.of K))}
    (hY : IsSeparatedDMFiniteType Y) (hZ : IsSeparatedDMFiniteType Z)
    (r n : ℕ)
    (q : StackOver.Hom Z Y)
    (hqFlat : IsFlatMorphismDMStacks q.left)
    (hqDim : IsPureRelativeDimensionDMStacks q.left (r * n))
    (H : Fin r → SheafOfModules.{u + 1} (structureSheaf Z.X.toSchPseudofunctor))
    [∀ j, TauCeti.SheafOfModules.IsInvertible (R := structureSheaf Z.X.toSchPseudofunctor) (H j)]
    (N : ℤ) :
    (∀ k : Fin r → Fin (n + 1),
        rationalChowGroup Y.X (N - (r : ℤ) * ((n + 1 : ℕ) : ℤ) + ∑ l : Fin r, ((k l : ℕ) : ℤ))) →ₗ[ℚ]
      rationalChowGroup Z.X (N - (r : ℤ)) :=
  ∑ k : Fin r → Fin (n + 1),
    (rationalChowReindex (X := Z.X)
      (by
        push_cast
        ring :
        N - (r : ℤ) * ((n + 1 : ℕ) : ℤ) + (∑ l : Fin r, ((k l : ℕ) : ℤ)) +
            ((r * n : ℕ) : ℤ) - ∑ l : Fin r, ((k l : ℕ) : ℤ) = N - (r : ℤ))).comp
      ((multiChernIter Z hZ H (fun l => (k l : ℕ))
          (N - (r : ℤ) * ((n + 1 : ℕ) : ℤ) + (∑ l : Fin r, ((k l : ℕ) : ℤ)) +
            ((r * n : ℕ) : ℤ))).comp
        ((rationalChowFlatPullback hZ hY q hqFlat (r * n) hqDim
            (N - (r : ℤ) * ((n + 1 : ℕ) : ℤ) + ∑ l : Fin r, ((k l : ℕ) : ℤ))).comp
          (LinearMap.proj k)))

/-- A single first Chern operation commutes with an iterated first Chern operation. -/
theorem firstChernChowOperation_comm_iter
    {X : StackOver (Spec (CommRingCat.of K))} (hX : IsSeparatedDMFiniteType X)
    (A B : SheafOfModules.{u + 1} (structureSheaf X.X.toSchPseudofunctor))
    [TauCeti.SheafOfModules.IsInvertible (R := structureSheaf X.X.toSchPseudofunctor) A]
    [TauCeti.SheafOfModules.IsInvertible (R := structureSheaf X.X.toSchPseudofunctor) B]
    (e : ℕ) (d : ℤ) (x : rationalChowGroup X.X d) :
    firstChernChowOperation X hX A (d - (e : ℤ)) (firstChernChowOperationIter X hX B e d x) =
      rationalChowReindex (X := X.X) (by omega : d - 1 - (e : ℤ) = d - (e : ℤ) - 1)
        (firstChernChowOperationIter X hX B e (d - 1) (firstChernChowOperation X hX A d x)) := by
  induction e with
  | zero =>
    have h0 : d = d - ((0 : ℕ) : ℤ) := by omega
    have h0' : d - 1 = d - 1 - ((0 : ℕ) : ℤ) := by omega
    rw [firstChernChowOperationIter_zero X hX B d h0 x,
      firstChernChowOperationIter_zero X hX B (d - 1) h0' _,
      ← rationalChowReindex_apply (X := X.X) h0,
      ← rationalChowReindex_apply (X := X.X) h0',
      firstChernChowOperation_reindex X hX A h0 (by omega) x,
      rationalChowReindex_trans]
  | succ e ih =>
    have hs : d - (e : ℤ) - 1 = d - ((e + 1 : ℕ) : ℤ) := by push_cast; omega
    have hs' : d - 1 - (e : ℤ) - 1 = d - 1 - ((e + 1 : ℕ) : ℤ) := by push_cast; omega
    rw [firstChernChowOperationIter_succ X hX B e d hs x,
      firstChernChowOperationIter_succ X hX B e (d - 1) hs' _,
      ← rationalChowReindex_apply (X := X.X) hs,
      ← rationalChowReindex_apply (X := X.X) hs',
      firstChernChowOperation_reindex X hX A hs (by push_cast; omega) _,
      firstChernChowOperation_commutativity X hX A B (d - (e : ℤ)) _,
      ih,
      firstChernChowOperation_reindex X hX B (by omega : d - 1 - (e : ℤ) = d - (e : ℤ) - 1)
        (by omega) _,
      rationalChowReindex_trans, rationalChowReindex_trans]

/-- Iterated first Chern operations of pulled-back line bundles commute with flat pullback. -/
theorem firstChernChowOperationIter_flatPullback
    {X Y : StackOver (Spec (CommRingCat.of K))}
    (hX : IsSeparatedDMFiniteType X) (hY : IsSeparatedDMFiniteType Y)
    (g : StackOver.Hom X Y) (hg : IsFlatMorphismDMStacks g.left)
    (dim : ℕ) (hdim : IsPureRelativeDimensionDMStacks g.left dim)
    (B : StackFiniteLocallyFreeModule Y.X) (BX : StackFiniteLocallyFreeModule X.X)
    [TauCeti.SheafOfModules.IsInvertible (R := structureSheaf Y.X.toSchPseudofunctor)
      (stackFiniteLocallyFree_toEtale B)]
    [TauCeti.SheafOfModules.IsInvertible (R := structureSheaf X.X.toSchPseudofunctor)
      (stackFiniteLocallyFree_toEtale BX)]
    (e : Nonempty (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback g.left B) ≅
      stackFiniteLocallyFree_toEtale BX))
    (c : ℕ) (d : ℤ) (x : rationalChowGroup Y.X d) :
    firstChernChowOperationIter X hX (stackFiniteLocallyFree_toEtale BX) c (d + (dim : ℤ))
        (rationalChowFlatPullback hX hY g hg dim hdim d x) =
      rationalChowReindex (X := X.X) (by omega : d - (c : ℤ) + (dim : ℤ) = d + (dim : ℤ) - (c : ℤ))
        (rationalChowFlatPullback hX hY g hg dim hdim (d - (c : ℤ))
          (firstChernChowOperationIter Y hY (stackFiniteLocallyFree_toEtale B) c d x)) := by
  induction c with
  | zero =>
    have h0X : d + (dim : ℤ) = d + (dim : ℤ) - ((0 : ℕ) : ℤ) := by omega
    have h0Y : d = d - ((0 : ℕ) : ℤ) := by omega
    rw [firstChernChowOperationIter_zero X hX _ _ h0X _,
      firstChernChowOperationIter_zero Y hY _ _ h0Y _,
      ← rationalChowReindex_apply (X := X.X) h0X,
      ← rationalChowReindex_apply (X := Y.X) h0Y,
      rationalChowFlatPullback_reindex hX hY g hg dim hdim h0Y x,
      rationalChowReindex_trans]
  | succ c ih =>
    have hsX : d + (dim : ℤ) - (c : ℤ) - 1 = d + (dim : ℤ) - ((c + 1 : ℕ) : ℤ) := by
      push_cast; omega
    have hsY : d - (c : ℤ) - 1 = d - ((c + 1 : ℕ) : ℤ) := by push_cast; omega
    rw [firstChernChowOperationIter_succ X hX _ c _ hsX _,
      firstChernChowOperationIter_succ Y hY _ c _ hsY _,
      ← rationalChowReindex_apply (X := X.X) hsX,
      ← rationalChowReindex_apply (X := Y.X) hsY,
      ih,
      firstChernChowOperation_reindex X hX _
        (by omega : d - (c : ℤ) + (dim : ℤ) = d + (dim : ℤ) - (c : ℤ))
        (by omega) _,
      rationalChowReindex_trans]
    have hfp := firstChernChowOperation_flatPullback_reindex hX hY g hg dim hdim B BX e
      (by push_cast; omega : d - (c : ℤ) + (dim : ℤ) - 1 = d + (dim : ℤ) - ((c + 1 : ℕ) : ℤ))
      (by push_cast; omega : d - (c : ℤ) - 1 + (dim : ℤ) = d + (dim : ℤ) - ((c + 1 : ℕ) : ℤ))
      (firstChernChowOperationIter Y hY (stackFiniteLocallyFree_toEtale B) c d x)
    rw [hfp, rationalChowFlatPullback_reindex hX hY g hg dim hdim hsY _,
      rationalChowReindex_trans]

/-- Basic algebraic laws for `multiChernIter`: zero multi-index, reindexing, congruence,
commutativity with `c₁(A)`, incrementing one exponent, and flat pullback compatibility. -/
theorem multiChernIter_laws
    {X : StackOver (Spec (CommRingCat.of K))} (hX : IsSeparatedDMFiniteType X) :
    (∀ {l : ℕ} (H : Fin l → SheafOfModules.{u + 1} (structureSheaf X.X.toSchPseudofunctor))
      [∀ j, TauCeti.SheafOfModules.IsInvertible (R := structureSheaf X.X.toSchPseudofunctor) (H j)]
      (d : ℤ) (x : rationalChowGroup X.X d),
      multiChernIter X hX H (fun _ => 0) d x =
        rationalChowReindex (X := X.X) (by simp) x) ∧
    (∀ {l : ℕ} (H : Fin l → SheafOfModules.{u + 1} (structureSheaf X.X.toSchPseudofunctor))
      [∀ j, TauCeti.SheafOfModules.IsInvertible (R := structureSheaf X.X.toSchPseudofunctor) (H j)]
      (k : Fin l → ℕ) {d₁ d₂ : ℤ} (hd : d₁ = d₂) (x : rationalChowGroup X.X d₁),
      multiChernIter X hX H k d₂ (rationalChowReindex (X := X.X) hd x) =
        rationalChowReindex (X := X.X) (by rw [hd]) (multiChernIter X hX H k d₁ x)) ∧
    (∀ {l : ℕ} (H : Fin l → SheafOfModules.{u + 1} (structureSheaf X.X.toSchPseudofunctor))
      [∀ j, TauCeti.SheafOfModules.IsInvertible (R := structureSheaf X.X.toSchPseudofunctor) (H j)]
      {k₁ k₂ : Fin l → ℕ} (hk : k₁ = k₂) (d : ℤ) (x : rationalChowGroup X.X d),
      multiChernIter X hX H k₁ d x =
        rationalChowReindex (X := X.X) (by subst hk; rfl) (multiChernIter X hX H k₂ d x)) ∧
    (∀ {l : ℕ} (H : Fin l → SheafOfModules.{u + 1} (structureSheaf X.X.toSchPseudofunctor))
      [∀ j, TauCeti.SheafOfModules.IsInvertible (R := structureSheaf X.X.toSchPseudofunctor) (H j)]
      (A : SheafOfModules.{u + 1} (structureSheaf X.X.toSchPseudofunctor))
      [TauCeti.SheafOfModules.IsInvertible (R := structureSheaf X.X.toSchPseudofunctor) A]
      (k : Fin l → ℕ) (d : ℤ) (x : rationalChowGroup X.X d),
      firstChernChowOperation X hX A (d - ∑ j : Fin l, (k j : ℤ)) (multiChernIter X hX H k d x) =
        rationalChowReindex (X := X.X) (by omega)
          (multiChernIter X hX H k (d - 1) (firstChernChowOperation X hX A d x))) ∧
    (∀ {l : ℕ} (H : Fin l → SheafOfModules.{u + 1} (structureSheaf X.X.toSchPseudofunctor))
      [∀ j, TauCeti.SheafOfModules.IsInvertible (R := structureSheaf X.X.toSchPseudofunctor) (H j)]
      (k : Fin l → ℕ) (j : Fin l) (d : ℤ) (x : rationalChowGroup X.X d),
      firstChernChowOperation X hX (H j) (d - ∑ i : Fin l, (k i : ℤ))
          (multiChernIter X hX H k d x) =
        rationalChowReindex (X := X.X)
          (by
            have hsum : ∑ i : Fin l, ((Function.update k j (k j + 1) i : ℕ) : ℤ) =
                (∑ i : Fin l, (k i : ℤ)) + 1 := by
              have h1 := Finset.add_sum_erase (Finset.univ : Finset (Fin l))
                (fun i => ((Function.update k j (k j + 1) i : ℕ) : ℤ)) (Finset.mem_univ j)
              have h2 := Finset.add_sum_erase (Finset.univ : Finset (Fin l))
                (fun i => (k i : ℤ)) (Finset.mem_univ j)
              have hs : ∑ i ∈ Finset.univ.erase j, ((Function.update k j (k j + 1) i : ℕ) : ℤ) =
                  ∑ i ∈ Finset.univ.erase j, (k i : ℤ) :=
                Finset.sum_congr rfl fun i hi => by
                  rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
              rw [← h1, ← h2, hs, Function.update_self]
              push_cast; ring
            omega)
          (multiChernIter X hX H (Function.update k j (k j + 1)) d x)) := by
  have hzero : ∀ {l : ℕ} (H : Fin l → SheafOfModules.{u + 1} (structureSheaf X.X.toSchPseudofunctor))
      [∀ j, TauCeti.SheafOfModules.IsInvertible (R := structureSheaf X.X.toSchPseudofunctor) (H j)]
      (d : ℤ) (x : rationalChowGroup X.X d),
      multiChernIter X hX H (fun _ => 0) d x =
        rationalChowReindex (X := X.X) (by simp) x := by
    intro l
    induction l with
    | zero => intro H _ d x; rfl
    | succ l ih =>
      intro H hH d x
      have : ∀ j : Fin l, TauCeti.SheafOfModules.IsInvertible
          (R := structureSheaf X.X.toSchPseudofunctor) (H j.castSucc) := fun j => hH j.castSucc
      have : TauCeti.SheafOfModules.IsInvertible
          (R := structureSheaf X.X.toSchPseudofunctor) (H (Fin.last l)) := hH (Fin.last l)
      change rationalChowReindex (X := X.X)
        (by simp : d - ((0 : ℕ) : ℤ) - ∑ _j : Fin l, ((0 : ℕ) : ℤ) =
          d - ∑ _j : Fin (l + 1), ((0 : ℕ) : ℤ))
        (multiChernIter X hX (fun j => H j.castSucc) (fun _ => 0) (d - ((0 : ℕ) : ℤ))
          (firstChernChowOperationIter X hX (H (Fin.last l)) 0 d x)) = _
      rw [ih (fun j => H j.castSucc),
        firstChernChowOperationIter_zero X hX (H (Fin.last l)) d (by simp) x,
        ← rationalChowReindex_apply (X := X.X) (by simp),
        rationalChowReindex_trans, rationalChowReindex_trans]
  have hreindex : ∀ {l : ℕ} (H : Fin l → SheafOfModules.{u + 1} (structureSheaf X.X.toSchPseudofunctor))
      [∀ j, TauCeti.SheafOfModules.IsInvertible (R := structureSheaf X.X.toSchPseudofunctor) (H j)]
      (k : Fin l → ℕ) {d₁ d₂ : ℤ} (hd : d₁ = d₂) (x : rationalChowGroup X.X d₁),
      multiChernIter X hX H k d₂ (rationalChowReindex (X := X.X) hd x) =
        rationalChowReindex (X := X.X) (by rw [hd]) (multiChernIter X hX H k d₁ x) := by
    intro l H _ k d₁ d₂ hd x
    subst hd
    rw [rationalChowReindex_rfl, rationalChowReindex_rfl]
  have hcongr : ∀ {l : ℕ} (H : Fin l → SheafOfModules.{u + 1} (structureSheaf X.X.toSchPseudofunctor))
      [∀ j, TauCeti.SheafOfModules.IsInvertible (R := structureSheaf X.X.toSchPseudofunctor) (H j)]
      {k₁ k₂ : Fin l → ℕ} (hk : k₁ = k₂) (d : ℤ) (x : rationalChowGroup X.X d),
      multiChernIter X hX H k₁ d x =
        rationalChowReindex (X := X.X) (by subst hk; rfl) (multiChernIter X hX H k₂ d x) := by
    intro l H _ k₁ k₂ hk d x
    subst hk
    rw [rationalChowReindex_rfl]
  have hcomm : ∀ {l : ℕ} (H : Fin l → SheafOfModules.{u + 1} (structureSheaf X.X.toSchPseudofunctor))
      [∀ j, TauCeti.SheafOfModules.IsInvertible (R := structureSheaf X.X.toSchPseudofunctor) (H j)]
      (A : SheafOfModules.{u + 1} (structureSheaf X.X.toSchPseudofunctor))
      [TauCeti.SheafOfModules.IsInvertible (R := structureSheaf X.X.toSchPseudofunctor) A]
      (k : Fin l → ℕ) (d : ℤ) (x : rationalChowGroup X.X d),
      firstChernChowOperation X hX A (d - ∑ j : Fin l, (k j : ℤ)) (multiChernIter X hX H k d x) =
        rationalChowReindex (X := X.X) (by omega)
          (multiChernIter X hX H k (d - 1) (firstChernChowOperation X hX A d x)) := by
    intro l
    induction l with
    | zero =>
      intro H _ A _ k d x
      change firstChernChowOperation X hX A _ (rationalChowReindex (X := X.X) _ x) =
        rationalChowReindex (X := X.X) _ (rationalChowReindex (X := X.X) _
          (firstChernChowOperation X hX A d x))
      rw [firstChernChowOperation_reindex X hX A (by simp) (by simp) x, rationalChowReindex_trans]
    | succ l ih =>
      intro H hH A _ k d x
      have : ∀ j : Fin l, TauCeti.SheafOfModules.IsInvertible
          (R := structureSheaf X.X.toSchPseudofunctor) (H j.castSucc) := fun j => hH j.castSucc
      have : TauCeti.SheafOfModules.IsInvertible
          (R := structureSheaf X.X.toSchPseudofunctor) (H (Fin.last l)) := hH (Fin.last l)
      change firstChernChowOperation X hX A _
          (rationalChowReindex (X := X.X)
            (by rw [Fin.sum_univ_castSucc]; ring :
              d - (k (Fin.last l) : ℤ) - ∑ j : Fin l, (k j.castSucc : ℤ) =
                d - ∑ j : Fin (l + 1), (k j : ℤ))
            (multiChernIter X hX (fun j => H j.castSucc) (fun j => k j.castSucc)
              (d - (k (Fin.last l) : ℤ))
              (firstChernChowOperationIter X hX (H (Fin.last l)) (k (Fin.last l)) d x))) =
        rationalChowReindex (X := X.X) (by omega)
          (rationalChowReindex (X := X.X)
            (by rw [Fin.sum_univ_castSucc]; ring :
              d - 1 - (k (Fin.last l) : ℤ) - ∑ j : Fin l, (k j.castSucc : ℤ) =
                d - 1 - ∑ j : Fin (l + 1), (k j : ℤ))
            (multiChernIter X hX (fun j => H j.castSucc) (fun j => k j.castSucc)
              (d - 1 - (k (Fin.last l) : ℤ))
              (firstChernChowOperationIter X hX (H (Fin.last l)) (k (Fin.last l)) (d - 1)
                (firstChernChowOperation X hX A d x))))
      rw [firstChernChowOperation_reindex X hX A
        (by rw [Fin.sum_univ_castSucc]; ring)
        (by rw [Fin.sum_univ_castSucc]; ring) _]
      rw [ih (fun j => H j.castSucc) A (fun j => k j.castSucc) (d - (k (Fin.last l) : ℤ)) _]
      rw [firstChernChowOperation_comm_iter hX A (H (Fin.last l)) (k (Fin.last l)) d x]
      rw [hreindex (fun j => H j.castSucc) (fun j => k j.castSucc) _ _]
      rw [rationalChowReindex_trans, rationalChowReindex_trans, rationalChowReindex_trans]
  have hupd : ∀ {l : ℕ} (H : Fin l → SheafOfModules.{u + 1} (structureSheaf X.X.toSchPseudofunctor))
      [∀ j, TauCeti.SheafOfModules.IsInvertible (R := structureSheaf X.X.toSchPseudofunctor) (H j)]
      (k : Fin l → ℕ) (j : Fin l) (d : ℤ) (x : rationalChowGroup X.X d),
      firstChernChowOperation X hX (H j) (d - ∑ i : Fin l, (k i : ℤ))
          (multiChernIter X hX H k d x) =
        rationalChowReindex (X := X.X)
          (by
            have hsum : ∑ i : Fin l, ((Function.update k j (k j + 1) i : ℕ) : ℤ) =
                (∑ i : Fin l, (k i : ℤ)) + 1 := by
              have h1 := Finset.add_sum_erase (Finset.univ : Finset (Fin l))
                (fun i => ((Function.update k j (k j + 1) i : ℕ) : ℤ)) (Finset.mem_univ j)
              have h2 := Finset.add_sum_erase (Finset.univ : Finset (Fin l))
                (fun i => (k i : ℤ)) (Finset.mem_univ j)
              have hs : ∑ i ∈ Finset.univ.erase j, ((Function.update k j (k j + 1) i : ℕ) : ℤ) =
                  ∑ i ∈ Finset.univ.erase j, (k i : ℤ) :=
                Finset.sum_congr rfl fun i hi => by
                  rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
              rw [← h1, ← h2, hs, Function.update_self]
              push_cast; ring
            omega)
          (multiChernIter X hX H (Function.update k j (k j + 1)) d x) := by
    intro l
    induction l with
    | zero => intro _ _ _ j; exact j.elim0
    | succ l ih =>
      intro H hH k j d x
      have : ∀ i : Fin l, TauCeti.SheafOfModules.IsInvertible
          (R := structureSheaf X.X.toSchPseudofunctor) (H i.castSucc) := fun i => hH i.castSucc
      have : TauCeti.SheafOfModules.IsInvertible
          (R := structureSheaf X.X.toSchPseudofunctor) (H (Fin.last l)) := hH (Fin.last l)
      refine Fin.lastCases ?_ ?_ j
      · have hku : (fun i : Fin l => Function.update k (Fin.last l) (k (Fin.last l) + 1) i.castSucc) =
            (fun i : Fin l => k i.castSucc) := by
          ext i; exact Function.update_of_ne (Fin.castSucc_ne_last i) _ _
        have hkl : Function.update k (Fin.last l) (k (Fin.last l) + 1) (Fin.last l) =
            k (Fin.last l) + 1 := Function.update_self _ _ _
        change firstChernChowOperation X hX (H (Fin.last l)) _
            (rationalChowReindex (X := X.X)
              (by rw [Fin.sum_univ_castSucc]; ring :
                d - (k (Fin.last l) : ℤ) - ∑ i : Fin l, (k i.castSucc : ℤ) =
                  d - ∑ i : Fin (l + 1), (k i : ℤ))
              (multiChernIter X hX (fun i => H i.castSucc) (fun i => k i.castSucc)
                (d - (k (Fin.last l) : ℤ))
                (firstChernChowOperationIter X hX (H (Fin.last l)) (k (Fin.last l)) d x))) =
          rationalChowReindex (X := X.X) _
            (rationalChowReindex (X := X.X)
              (by rw [Fin.sum_univ_castSucc]; ring :
                d - (Function.update k (Fin.last l) (k (Fin.last l) + 1) (Fin.last l) : ℤ) -
                    ∑ i : Fin l, ((Function.update k (Fin.last l) (k (Fin.last l) + 1) i.castSucc : ℕ) : ℤ) =
                  d - ∑ i : Fin (l + 1), ((Function.update k (Fin.last l) (k (Fin.last l) + 1) i : ℕ) : ℤ))
              (multiChernIter X hX (fun i => H i.castSucc)
                (fun i => Function.update k (Fin.last l) (k (Fin.last l) + 1) i.castSucc)
                (d - (Function.update k (Fin.last l) (k (Fin.last l) + 1) (Fin.last l) : ℤ))
                (firstChernChowOperationIter X hX (H (Fin.last l))
                  (Function.update k (Fin.last l) (k (Fin.last l) + 1) (Fin.last l)) d x)))
        rw [firstChernChowOperation_reindex X hX (H (Fin.last l))
          (by rw [Fin.sum_univ_castSucc]; ring) (by rw [Fin.sum_univ_castSucc]; ring) _]
        rw [hcomm (fun i => H i.castSucc) (H (Fin.last l)) (fun i => k i.castSucc)
          (d - (k (Fin.last l) : ℤ)) _]
        rw [rationalChowReindex_trans]
        have hs : d - (k (Fin.last l) : ℤ) - 1 = d - ((k (Fin.last l) + 1 : ℕ) : ℤ) := by
          push_cast; omega
        have hsucc := firstChernChowOperationIter_succ X hX (H (Fin.last l)) (k (Fin.last l)) d hs x
        have hsucc' :
            firstChernChowOperation X hX (H (Fin.last l)) (d - (k (Fin.last l) : ℤ))
                (firstChernChowOperationIter X hX (H (Fin.last l)) (k (Fin.last l)) d x) =
              rationalChowReindex (X := X.X) hs.symm
                (firstChernChowOperationIter X hX (H (Fin.last l)) (k (Fin.last l) + 1) d x) := by
          rw [hsucc, ← rationalChowReindex_apply (X := X.X) hs,
            rationalChowReindex_trans, rationalChowReindex_rfl]
        rw [hsucc', hreindex (fun i => H i.castSucc) (fun i => k i.castSucc) hs.symm _,
          rationalChowReindex_trans, rationalChowReindex_trans]
        have hrew : ∀ (e : ℕ) (he : e = k (Fin.last l) + 1)
            (hdeg : d - ((k (Fin.last l) + 1 : ℕ) : ℤ) - ∑ i : Fin l, (k i.castSucc : ℤ) =
              d - ∑ i : Fin (l + 1), (k i : ℤ) - 1),
            rationalChowReindex (X := X.X) (by subst he; exact hdeg)
              (multiChernIter X hX (fun i => H i.castSucc) (fun i => k i.castSucc) (d - (e : ℤ))
                (firstChernChowOperationIter X hX (H (Fin.last l)) e d x)) =
            rationalChowReindex (X := X.X) hdeg
              (multiChernIter X hX (fun i => H i.castSucc) (fun i => k i.castSucc)
                (d - ((k (Fin.last l) + 1 : ℕ) : ℤ))
                (firstChernChowOperationIter X hX (H (Fin.last l)) (k (Fin.last l) + 1) d x)) := by
          intro e he hdeg; subst he; rfl
        rw [hcongr (fun i => H i.castSucc) hku _ _, rationalChowReindex_trans]
        exact (hrew (Function.update k (Fin.last l) (k (Fin.last l) + 1) (Fin.last l)) hkl
          (by rw [Fin.sum_univ_castSucc]; push_cast; ring)).symm
      · intro j'
        have hku : (fun i : Fin l => Function.update k j'.castSucc (k j'.castSucc + 1) i.castSucc) =
            Function.update (fun i : Fin l => k i.castSucc) j' (k j'.castSucc + 1) := by
          ext i
          by_cases hi : i = j'
          · subst i; simp
          · have hne : i.castSucc ≠ j'.castSucc := fun h => hi (Fin.castSucc_injective l h)
            simp [Function.update_of_ne hi, Function.update_of_ne hne]
        have hkl : Function.update k j'.castSucc (k j'.castSucc + 1) (Fin.last l) =
            k (Fin.last l) := Function.update_of_ne (Fin.castSucc_ne_last j').symm _ _
        change firstChernChowOperation X hX (H j'.castSucc) _
            (rationalChowReindex (X := X.X)
              (by rw [Fin.sum_univ_castSucc]; ring :
                d - (k (Fin.last l) : ℤ) - ∑ i : Fin l, (k i.castSucc : ℤ) =
                  d - ∑ i : Fin (l + 1), (k i : ℤ))
              (multiChernIter X hX (fun i => H i.castSucc) (fun i => k i.castSucc)
                (d - (k (Fin.last l) : ℤ))
                (firstChernChowOperationIter X hX (H (Fin.last l)) (k (Fin.last l)) d x))) =
          rationalChowReindex (X := X.X) _
            (rationalChowReindex (X := X.X)
              (by rw [Fin.sum_univ_castSucc]; ring :
                d - (Function.update k j'.castSucc (k j'.castSucc + 1) (Fin.last l) : ℤ) -
                    ∑ i : Fin l, ((Function.update k j'.castSucc (k j'.castSucc + 1) i.castSucc : ℕ) : ℤ) =
                  d - ∑ i : Fin (l + 1), ((Function.update k j'.castSucc (k j'.castSucc + 1) i : ℕ) : ℤ))
              (multiChernIter X hX (fun i => H i.castSucc)
                (fun i => Function.update k j'.castSucc (k j'.castSucc + 1) i.castSucc)
                (d - (Function.update k j'.castSucc (k j'.castSucc + 1) (Fin.last l) : ℤ))
                (firstChernChowOperationIter X hX (H (Fin.last l))
                  (Function.update k j'.castSucc (k j'.castSucc + 1) (Fin.last l)) d x)))
        rw [firstChernChowOperation_reindex X hX (H j'.castSucc)
          (by rw [Fin.sum_univ_castSucc]; ring) (by rw [Fin.sum_univ_castSucc]; ring) _]
        rw [ih (fun i => H i.castSucc) (fun i => k i.castSucc) j' (d - (k (Fin.last l) : ℤ)) _]
        rw [rationalChowReindex_trans, rationalChowReindex_trans]
        rw [hcongr (fun i => H i.castSucc) hku _ _, rationalChowReindex_trans]
        have hrew : ∀ (e : ℕ) (he : e = k (Fin.last l))
            (hdeg : d - (k (Fin.last l) : ℤ) -
                ∑ i : Fin l, ((Function.update (fun i : Fin l => k i.castSucc) j' (k j'.castSucc + 1) i : ℕ) : ℤ) =
              d - ∑ i : Fin (l + 1), (k i : ℤ) - 1),
            rationalChowReindex (X := X.X) (by subst he; exact hdeg)
              (multiChernIter X hX (fun i => H i.castSucc)
                (Function.update (fun i : Fin l => k i.castSucc) j' (k j'.castSucc + 1))
                (d - (e : ℤ)) (firstChernChowOperationIter X hX (H (Fin.last l)) e d x)) =
            rationalChowReindex (X := X.X) hdeg
              (multiChernIter X hX (fun i => H i.castSucc)
                (Function.update (fun i : Fin l => k i.castSucc) j' (k j'.castSucc + 1))
                (d - (k (Fin.last l) : ℤ))
                (firstChernChowOperationIter X hX (H (Fin.last l)) (k (Fin.last l)) d x)) := by
          intro e he hdeg; subst he; rfl
        have hku' : ∑ i : Fin l,
            ((Function.update (fun i : Fin l => k i.castSucc) j' (k j'.castSucc + 1) i : ℕ) : ℤ) =
            (∑ i : Fin l, (k i.castSucc : ℤ)) + 1 := by
          have h1 := Finset.add_sum_erase (Finset.univ : Finset (Fin l))
            (fun i => ((Function.update (fun i : Fin l => k i.castSucc) j' (k j'.castSucc + 1) i : ℕ) : ℤ))
            (Finset.mem_univ j')
          have h2 := Finset.add_sum_erase (Finset.univ : Finset (Fin l))
            (fun i => (k i.castSucc : ℤ)) (Finset.mem_univ j')
          have hs : ∑ i ∈ Finset.univ.erase j',
              ((Function.update (fun i : Fin l => k i.castSucc) j' (k j'.castSucc + 1) i : ℕ) : ℤ) =
              ∑ i ∈ Finset.univ.erase j', (k i.castSucc : ℤ) :=
            Finset.sum_congr rfl fun i hi => by
              rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
          rw [← h1, ← h2, hs, Function.update_self]; push_cast; ring
        exact (hrew (Function.update k j'.castSucc (k j'.castSucc + 1) (Fin.last l)) hkl
          (by rw [hku', Fin.sum_univ_castSucc]; ring)).symm
  exact ⟨hzero, hreindex, hcongr, hcomm, hupd⟩

/-- `multiChernIter` commutes with flat pullback of pulled-back line bundles. -/
theorem multiChernIter_flatPullback
    {X Y : StackOver (Spec (CommRingCat.of K))}
    (hX : IsSeparatedDMFiniteType X) (hY : IsSeparatedDMFiniteType Y)
    (g : StackOver.Hom X Y) (hg : IsFlatMorphismDMStacks g.left)
    (dim : ℕ) (hdim : IsPureRelativeDimensionDMStacks g.left dim)
    {l : ℕ}
    (B : Fin l → StackFiniteLocallyFreeModule Y.X)
    (BX : Fin l → StackFiniteLocallyFreeModule X.X)
    [∀ j, TauCeti.SheafOfModules.IsInvertible (R := structureSheaf Y.X.toSchPseudofunctor)
      (stackFiniteLocallyFree_toEtale (B j))]
    [∀ j, TauCeti.SheafOfModules.IsInvertible (R := structureSheaf X.X.toSchPseudofunctor)
      (stackFiniteLocallyFree_toEtale (BX j))]
    (e : ∀ j, Nonempty (stackFiniteLocallyFree_toEtale
        (stackFiniteLocallyFree_pullback g.left (B j)) ≅
      stackFiniteLocallyFree_toEtale (BX j)))
    (k : Fin l → ℕ) (d : ℤ) (x : rationalChowGroup Y.X d) :
    multiChernIter X hX (fun j => stackFiniteLocallyFree_toEtale (BX j)) k (d + (dim : ℤ))
        (rationalChowFlatPullback hX hY g hg dim hdim d x) =
      rationalChowReindex (X := X.X)
        (by omega : d - (∑ j : Fin l, (k j : ℤ)) + (dim : ℤ) =
          d + (dim : ℤ) - ∑ j : Fin l, (k j : ℤ))
        (rationalChowFlatPullback hX hY g hg dim hdim (d - ∑ j : Fin l, (k j : ℤ))
          (multiChernIter Y hY (fun j => stackFiniteLocallyFree_toEtale (B j)) k d x)) := by
  induction l generalizing d with
  | zero =>
    change rationalChowReindex (X := X.X) _ _ =
      rationalChowReindex (X := X.X) _ (rationalChowFlatPullback hX hY g hg dim hdim _
        (rationalChowReindex (X := Y.X) _ x))
    rw [rationalChowFlatPullback_reindex hX hY g hg dim hdim _ x, rationalChowReindex_trans]
  | succ l ih =>
    have : ∀ j : Fin l, TauCeti.SheafOfModules.IsInvertible
        (R := structureSheaf Y.X.toSchPseudofunctor)
        (stackFiniteLocallyFree_toEtale (B j.castSucc)) := fun j => inferInstance
    have : ∀ j : Fin l, TauCeti.SheafOfModules.IsInvertible
        (R := structureSheaf X.X.toSchPseudofunctor)
        (stackFiniteLocallyFree_toEtale (BX j.castSucc)) := fun j => inferInstance
    have : TauCeti.SheafOfModules.IsInvertible
        (R := structureSheaf Y.X.toSchPseudofunctor)
        (stackFiniteLocallyFree_toEtale (B (Fin.last l))) := inferInstance
    have : TauCeti.SheafOfModules.IsInvertible
        (R := structureSheaf X.X.toSchPseudofunctor)
        (stackFiniteLocallyFree_toEtale (BX (Fin.last l))) := inferInstance
    change rationalChowReindex (X := X.X)
        (by rw [Fin.sum_univ_castSucc]; ring :
          d + (dim : ℤ) - (k (Fin.last l) : ℤ) - ∑ j : Fin l, (k j.castSucc : ℤ) =
            d + (dim : ℤ) - ∑ j : Fin (l + 1), (k j : ℤ))
        (multiChernIter X hX (fun j => stackFiniteLocallyFree_toEtale (BX j.castSucc))
          (fun j => k j.castSucc) (d + (dim : ℤ) - (k (Fin.last l) : ℤ))
          (firstChernChowOperationIter X hX (stackFiniteLocallyFree_toEtale (BX (Fin.last l)))
            (k (Fin.last l)) (d + (dim : ℤ))
            (rationalChowFlatPullback hX hY g hg dim hdim d x))) =
      rationalChowReindex (X := X.X) (by omega)
        (rationalChowFlatPullback hX hY g hg dim hdim (d - ∑ j : Fin (l + 1), (k j : ℤ))
          (rationalChowReindex (X := Y.X)
            (by rw [Fin.sum_univ_castSucc]; ring :
              d - (k (Fin.last l) : ℤ) - ∑ j : Fin l, (k j.castSucc : ℤ) =
                d - ∑ j : Fin (l + 1), (k j : ℤ))
            (multiChernIter Y hY (fun j => stackFiniteLocallyFree_toEtale (B j.castSucc))
              (fun j => k j.castSucc) (d - (k (Fin.last l) : ℤ))
              (firstChernChowOperationIter Y hY (stackFiniteLocallyFree_toEtale (B (Fin.last l)))
                (k (Fin.last l)) d x))))
    rw [firstChernChowOperationIter_flatPullback hX hY g hg dim hdim (B (Fin.last l))
      (BX (Fin.last l)) (e (Fin.last l)) (k (Fin.last l)) d x]
    rw [(multiChernIter_laws hX).2.1 (fun j => stackFiniteLocallyFree_toEtale (BX j.castSucc))
      (fun j => k j.castSucc) _ _]
    rw [ih (fun j => B j.castSucc) (fun j => BX j.castSucc) (fun j => e j.castSucc)
      (fun j => k j.castSucc) (d - (k (Fin.last l) : ℤ)) _]
    rw [rationalChowFlatPullback_reindex hX hY g hg dim hdim _ _,
      rationalChowReindex_trans, rationalChowReindex_trans, rationalChowReindex_trans]

/-- Stepwise injectivity suffices for tower injectivity. Under the additional
hypothesis `full`, surjectivity and nilpotence also propagate up the tower. -/
theorem iteratedTrivialProjectiveBundle_chow_of_steps (full : Prop) :
    ∀ (r n : ℕ)
      (Z : Fin (r + 1) → StackOver (Spec (CommRingCat.of K)))
      (hZ : ∀ k : Fin (r + 1), IsSeparatedDMFiniteType (Z k))
      (q : ∀ k : Fin (r + 1), StackOver.Hom (Z k) (Z 0))
      (hqFlat : ∀ k : Fin (r + 1), IsFlatMorphismDMStacks (q k).left)
      (hqDim : ∀ k : Fin (r + 1), IsPureRelativeDimensionDMStacks (q k).left ((k : ℕ) * n))
      (_hq0 : @Iso _ (Pseudofunctor.StrongTrans.homCategory
        (F := (Z 0).X.toSchPseudofunctor) (G := (Z 0).X.toSchPseudofunctor))
        (q 0).left (𝟙 (StackOver.toOver (Z 0)) : StackOver.Hom (Z 0) (Z 0)).left)
      (p : ∀ i : Fin r, StackOver.Hom (Z i.succ) (Z i.castSucc))
      (hpFlat : ∀ i : Fin r, IsFlatMorphismDMStacks (p i).left)
      (hpDim : ∀ i : Fin r, IsPureRelativeDimensionDMStacks (p i).left n)
      (_hcomp : ∀ i : Fin r,
        @Iso _ (Pseudofunctor.StrongTrans.homCategory
          (F := (Z i.succ).X.toSchPseudofunctor) (G := (Z 0).X.toSchPseudofunctor))
          ((p i).left ≫ (q i.castSucc).left) (q i.succ).left)
      (H : ∀ (k : Fin (r + 1)), Fin (k : ℕ) → StackFiniteLocallyFreeModule (Z k).X)
      [∀ (k : Fin (r + 1)) (j : Fin (k : ℕ)), TauCeti.SheafOfModules.IsInvertible
        (R := structureSheaf (Z k).X.toSchPseudofunctor)
        (stackFiniteLocallyFree_toEtale (H k j))]
      (_hHpull : ∀ (i : Fin r) (j : Fin (i : ℕ)),
        Nonempty (stackFiniteLocallyFree_toEtale
            (stackFiniteLocallyFree_pullback (p i).left (H i.castSucc j)) ≅
          stackFiniteLocallyFree_toEtale (H i.succ j.castSucc)))
      (_hstep_bij : ∀ (i : Fin r) (d : ℤ),
        let f :=
          ((∑ j : Fin (n + 1),
            (rationalChowReindex (X := (Z i.succ).X)
              (by omega : d - (n : ℤ) + ((j : ℕ) : ℤ) + (n : ℤ) - ((j : ℕ) : ℤ) = d)).comp
              ((firstChernChowOperationIter (Z i.succ) (hZ i.succ)
                  (stackFiniteLocallyFree_toEtale (H i.succ (Fin.last i))) (j : ℕ)
                  (d - (n : ℤ) + ((j : ℕ) : ℤ) + (n : ℤ))).comp
                ((rationalChowFlatPullback (hZ i.succ) (hZ i.castSucc) (p i) (hpFlat i) n (hpDim i)
                    (d - (n : ℤ) + ((j : ℕ) : ℤ))).comp
                  (LinearMap.proj j))) :
            (∀ j : Fin (n + 1), rationalChowGroup (Z i.castSucc).X (d - (n : ℤ) + ((j : ℕ) : ℤ))) →ₗ[ℚ]
              rationalChowGroup (Z i.succ).X d))
        Function.Injective f ∧ (full → Function.Surjective f))
      (_hstep_nilp : full → ∀ (i : Fin r) (d : ℤ),
        firstChernChowOperationIter (Z i.succ) (hZ i.succ)
          (stackFiniteLocallyFree_toEtale (H i.succ (Fin.last i))) (n + 1) d = 0),
      let Hr : Fin r → SheafOfModules.{u + 1} (structureSheaf (Z (Fin.last r)).X.toSchPseudofunctor) :=
        fun j => stackFiniteLocallyFree_toEtale (H (Fin.last r) j)
      (∀ N : ℤ, let f :=
        (iteratedProjectiveBundleFormulaMap (hZ 0) (hZ (Fin.last r)) r n
          (q (Fin.last r)) (hqFlat (Fin.last r)) (hqDim (Fin.last r)) Hr N)
        Function.Injective f ∧ (full → Function.Surjective f)) ∧
      (full → ∀ (j : Fin r) (d : ℤ),
        firstChernChowOperationIter (Z (Fin.last r)) (hZ (Fin.last r)) (Hr j) (n + 1) d = 0) := by
  intro r
  induction r with
  | zero =>
    intro n Z hZ q hqFlat hqDim hq0 _ _ _ _ H _ _ _ _ Hr
    refine ⟨fun N => ?_, fun _ j => j.elim0⟩
    have hidFlat : IsFlatMorphismDMStacks
        (𝟙 (StackOver.toOver (Z 0)) : StackOver.Hom (Z 0) (Z 0)).left :=
      (equiv_isProper_flat_pureDimensionZero (hZ 0) (hZ 0) (𝟙 (StackOver.toOver (Z 0))) (by
        rw [StackInGroupoids.Hom.isFiberwiseEquiv_iff]; intro T; exact Functor.isEquivalence_refl)).2.1
    have hidDim : IsPureRelativeDimensionDMStacks
        (𝟙 (StackOver.toOver (Z 0)) : StackOver.Hom (Z 0) (Z 0)).left 0 :=
      (equiv_isProper_flat_pureDimensionZero (hZ 0) (hZ 0) (𝟙 (StackOver.toOver (Z 0))) (by
        rw [StackInGroupoids.Hom.isFiberwiseEquiv_iff]; intro T; exact Functor.isEquivalence_refl)).2.2
    have hq0_eq := dmFlatPullbackIsoInvariance (hZ 0) (hZ 0) (q 0) (𝟙 (StackOver.toOver (Z 0))) hq0
      (hqFlat 0) hidFlat (0 * n) (hqDim 0) (by simpa [Nat.zero_mul] using hidDim)
      (N - ((0 : ℕ) : ℤ) * ((n + 1 : ℕ) : ℤ) + ∑ l : Fin 0, (((Fin.elim0 l : Fin (n + 1)) : ℕ) : ℤ))
    have hre_bij : ∀ {a b : ℤ} (h : a = b),
        Function.Bijective (rationalChowReindex (X := (Z 0).X) h) := by
      intro a b h
      refine ⟨fun x y hxy => ?_, fun y => ⟨rationalChowReindex h.symm y, by
        rw [rationalChowReindex_trans, rationalChowReindex_rfl]⟩⟩
      have h' := congrArg (rationalChowReindex (X := (Z 0).X) h.symm) hxy
      rwa [rationalChowReindex_trans, rationalChowReindex_rfl,
        rationalChowReindex_trans, rationalChowReindex_rfl] at h'
    have hval : ∀ β : ∀ k : Fin 0 → Fin (n + 1),
        rationalChowGroup (Z 0).X (N - ((0 : ℕ) : ℤ) * ((n + 1 : ℕ) : ℤ) + ∑ l : Fin 0, ((k l : ℕ) : ℤ)),
        iteratedProjectiveBundleFormulaMap (hZ 0) (hZ (Fin.last 0)) 0 n
          (q (Fin.last 0)) (hqFlat (Fin.last 0)) (hqDim (Fin.last 0)) Hr N β =
        rationalChowReindex (X := (Z 0).X) (by simp) (β Fin.elim0) := by
      intro β
      simp only [iteratedProjectiveBundleFormulaMap, LinearMap.sum_apply, LinearMap.comp_apply,
        LinearMap.proj_apply]
      rw [Finset.sum_eq_single (Fin.elim0 : Fin 0 → Fin (n + 1))]
      · change rationalChowReindex (X := (Z 0).X) _
          (rationalChowReindex (X := (Z 0).X) _
            (rationalChowFlatPullback (hZ 0) (hZ 0) (q 0) (hqFlat 0) (0 * n) (hqDim 0) _
              (β Fin.elim0))) = _
        rw [hq0_eq]
        have hrew := rationalChowFlatPullback_id_eq_reindex (hZ 0) hidFlat hidDim
          (N - ((0 : ℕ) : ℤ) * ((n + 1 : ℕ) : ℤ) + ∑ l : Fin 0, (((Fin.elim0 l : Fin (n + 1)) : ℕ) : ℤ))
          (β Fin.elim0)
        have hrew' : ∀ (e : ℕ) (he : e = 0)
            (hd : IsPureRelativeDimensionDMStacks
              (𝟙 (StackOver.toOver (Z 0)) : StackOver.Hom (Z 0) (Z 0)).left e),
            rationalChowFlatPullback (hZ 0) (hZ 0)
              (𝟙 (StackOver.toOver (Z 0)) : StackOver.Hom (Z 0) (Z 0)) hidFlat e hd
              (N - ((0 : ℕ) : ℤ) * ((n + 1 : ℕ) : ℤ) + ∑ l : Fin 0, (((Fin.elim0 l : Fin (n + 1)) : ℕ) : ℤ))
              (β Fin.elim0) =
            rationalChowReindex (X := (Z 0).X) (by subst he; simp) (β Fin.elim0) := by
          intro e he hd; subst he; exact hrew
        rw [hrew' (0 * n) (Nat.zero_mul n) (by simpa [Nat.zero_mul] using hidDim),
          rationalChowReindex_trans, rationalChowReindex_trans]
      · intro k _ hk; exact (hk (Subsingleton.elim _ _)).elim
      · intro hmem; exact (hmem (Finset.mem_univ _)).elim
    constructor
    · intro β₁ β₂ h
      rw [hval β₁, hval β₂] at h
      have h0 := (hre_bij _).1 h
      funext k
      have hk : k = Fin.elim0 := Subsingleton.elim _ _
      subst hk
      exact h0
    · intro _ y
      refine ⟨fun k => rationalChowReindex (X := (Z 0).X) (by simp) y, ?_⟩
      rw [hval, rationalChowReindex_trans, rationalChowReindex_rfl]
  | succ r ih =>
    intro n Z hZ q hqFlat hqDim hq0 p hpFlat hpDim hcomp H hH hHpull hstep_bij hstep_nilp Hr
    have hih := @ih n (fun k => Z k.castSucc) (fun k => hZ k.castSucc)
      (fun k => q k.castSucc) (fun k => hqFlat k.castSucc) (fun k => hqDim k.castSucc)
      hq0 (fun i => p i.castSucc) (fun i => hpFlat i.castSucc) (fun i => hpDim i.castSucc)
      (fun i => hcomp i.castSucc) (fun k => H k.castSucc) (fun k j => hH k.castSucc j)
      (fun i j => hHpull i.castSucc j) (fun i d => hstep_bij i.castSucc d)
      (fun h i d => hstep_nilp h i.castSucc d)
    let iL : Fin (r + 1) := Fin.last r
    have hih_bij : ∀ N : ℤ, let f :=
        (iteratedProjectiveBundleFormulaMap (hZ 0) (hZ iL.castSucc) r n
          (q iL.castSucc) (hqFlat iL.castSucc) (hqDim iL.castSucc)
          (fun j => stackFiniteLocallyFree_toEtale (H iL.castSucc j)) N)
        Function.Injective f ∧ (full → Function.Surjective f) := hih.1
    have hih_nilp := hih.2
    let pq : StackOver.Hom (Z (Fin.last (r + 1))) (Z 0) :=
      Over.homMk ((p iL).left ≫ (q iL.castSucc).left)
        (by rw [Category.assoc, Over.w (q iL.castSucc), Over.w (p iL)]; rfl)
    have hq_comp : ∀ (m : ℤ) (x : rationalChowGroup (Z 0).X m),
        rationalChowReindex (X := (Z (Fin.last (r + 1))).X)
          (by push_cast; ring : m + (((r + 1) * n : ℕ) : ℤ) =
            (m + ((r * n : ℕ) : ℤ)) + (n : ℤ))
          (rationalChowFlatPullback (hZ (Fin.last (r + 1))) (hZ 0) (q (Fin.last (r + 1)))
            (hqFlat (Fin.last (r + 1))) ((r + 1) * n) (hqDim (Fin.last (r + 1))) m x) =
        rationalChowFlatPullback (hZ (Fin.last (r + 1))) (hZ iL.castSucc) (p iL)
          (hpFlat iL) n (hpDim iL) (m + ((r * n : ℕ) : ℤ))
          (rationalChowFlatPullback (hZ iL.castSucc) (hZ 0) (q iL.castSucc)
            (hqFlat iL.castSucc) (r * n) (hqDim iL.castSucc) m x) := by
      intro m x
      obtain ⟨hpqFlat, hpqDim, hpqComp⟩ :=
        rationalChowFlatPullback_comp (hZ (Fin.last (r + 1))) (hZ iL.castSucc) (hZ 0)
          (p iL) (q iL.castSucc) (hpFlat iL) (hqFlat iL.castSucc) n (r * n)
          (hpDim iL) (hqDim iL.castSucc) m
      have hdim_eq : r * n + n = (r + 1) * n := by ring
      have hpqDim' : IsPureRelativeDimensionDMStacks pq.left ((r + 1) * n) := hdim_eq ▸ hpqDim
      have hq_eq := dmFlatPullbackIsoInvariance (hZ (Fin.last (r + 1))) (hZ 0)
        pq (q (Fin.last (r + 1))) (hcomp iL) hpqFlat (hqFlat (Fin.last (r + 1)))
        ((r + 1) * n) hpqDim' (hqDim (Fin.last (r + 1))) m
      rw [← hq_eq]
      have hrew : ∀ (e₁ e₂ : ℕ) (he : e₁ = e₂)
          (h1 : IsPureRelativeDimensionDMStacks pq.left e₁)
          (h2 : IsPureRelativeDimensionDMStacks pq.left e₂)
          (hdeg1 : m + (e₁ : ℤ) = (m + ((r * n : ℕ) : ℤ)) + (n : ℤ)),
          rationalChowReindex (X := (Z (Fin.last (r + 1))).X) (by subst he; exact hdeg1)
            (rationalChowFlatPullback (hZ (Fin.last (r + 1))) (hZ 0) pq hpqFlat e₂ h2 m x) =
          rationalChowReindex (X := (Z (Fin.last (r + 1))).X) hdeg1
            (rationalChowFlatPullback (hZ (Fin.last (r + 1))) (hZ 0) pq hpqFlat e₁ h1 m x) := by
        intro e₁ e₂ he h1 h2 hdeg1; subst he; rfl
      rw [hrew (r * n + n) ((r + 1) * n) hdim_eq hpqDim hpqDim' (by push_cast; ring)]
      exact hpqComp x
    have hbij : ∀ N : ℤ, let f :=
        (iteratedProjectiveBundleFormulaMap (hZ 0) (hZ (Fin.last (r + 1))) (r + 1) n
          (q (Fin.last (r + 1))) (hqFlat (Fin.last (r + 1))) (hqDim (Fin.last (r + 1))) Hr N)
        Function.Injective f ∧ (full → Function.Surjective f) := by
      intro N
      let d : ℤ := N - ((r + 1 : ℕ) : ℤ)
      let stepMap :
          (∀ j : Fin (n + 1), rationalChowGroup (Z iL.castSucc).X (d - (n : ℤ) + ((j : ℕ) : ℤ))) →ₗ[ℚ]
            rationalChowGroup (Z (Fin.last (r + 1))).X d :=
        ∑ j : Fin (n + 1),
          (rationalChowReindex (X := (Z (Fin.last (r + 1))).X)
            (by omega : d - (n : ℤ) + ((j : ℕ) : ℤ) + (n : ℤ) - ((j : ℕ) : ℤ) = d)).comp
            ((firstChernChowOperationIter (Z (Fin.last (r + 1))) (hZ (Fin.last (r + 1)))
                (Hr (Fin.last r)) (j : ℕ)
                (d - (n : ℤ) + ((j : ℕ) : ℤ) + (n : ℤ))).comp
              ((rationalChowFlatPullback (hZ (Fin.last (r + 1))) (hZ iL.castSucc) (p iL)
                  (hpFlat iL) n (hpDim iL) (d - (n : ℤ) + ((j : ℕ) : ℤ))).comp
                (LinearMap.proj j)))
      have hstepMap_bij : Function.Injective stepMap ∧ (full → Function.Surjective stepMap) := hstep_bij iL d
      let curry :
          (∀ k : Fin (r + 1) → Fin (n + 1),
            rationalChowGroup (Z 0).X
              (N - ((r + 1 : ℕ) : ℤ) * ((n + 1 : ℕ) : ℤ) + ∑ l : Fin (r + 1), ((k l : ℕ) : ℤ))) →
          (∀ j : Fin (n + 1),
            ∀ k' : Fin r → Fin (n + 1),
              rationalChowGroup (Z 0).X
                ((d - (n : ℤ) + ((j : ℕ) : ℤ) + (r : ℤ)) - (r : ℤ) * ((n + 1 : ℕ) : ℤ) +
                  ∑ l : Fin r, ((k' l : ℕ) : ℤ))) :=
        fun β j k' =>
          rationalChowReindex (X := (Z 0).X)
            (by
              rw [Fin.sum_univ_castSucc]
              simp only [Fin.snoc_castSucc, Fin.snoc_last, d]
              push_cast; ring)
            (β (Fin.snoc k' j))
      have hcurry_bij : Function.Bijective curry := by
        let uncurry :
            (∀ j : Fin (n + 1),
              ∀ k' : Fin r → Fin (n + 1),
                rationalChowGroup (Z 0).X
                  ((d - (n : ℤ) + ((j : ℕ) : ℤ) + (r : ℤ)) - (r : ℤ) * ((n + 1 : ℕ) : ℤ) +
                    ∑ l : Fin r, ((k' l : ℕ) : ℤ))) →
            (∀ k : Fin (r + 1) → Fin (n + 1),
              rationalChowGroup (Z 0).X
                (N - ((r + 1 : ℕ) : ℤ) * ((n + 1 : ℕ) : ℤ) +
                  ∑ l : Fin (r + 1), ((k l : ℕ) : ℤ))) :=
          fun γ k =>
            rationalChowReindex (X := (Z 0).X)
              (by
                rw [Fin.sum_univ_castSucc]
                dsimp only [d]; push_cast; ring)
              (γ (k (Fin.last r)) (fun l => k l.castSucc))
        refine Function.bijective_iff_has_inverse.mpr ⟨uncurry, ?_, ?_⟩
        · intro β
          funext k
          dsimp only [curry, uncurry]
          have hsnoc : Fin.snoc (fun l : Fin r => k l.castSucc) (k (Fin.last r)) = k := by
            funext l
            refine Fin.lastCases (by simp) (fun l' => by simp) l
          have hrew : ∀ (k₁ : Fin (r + 1) → Fin (n + 1)) (hk : k₁ = k)
              (hd1 : N - ((r + 1 : ℕ) : ℤ) * ((n + 1 : ℕ) : ℤ) + ∑ l : Fin (r + 1), ((k₁ l : ℕ) : ℤ) =
                (d - (n : ℤ) + ((k (Fin.last r) : ℕ) : ℤ) + (r : ℤ)) - (r : ℤ) * ((n + 1 : ℕ) : ℤ) +
                  ∑ l : Fin r, ((k l.castSucc : ℕ) : ℤ))
              (hd2 : (d - (n : ℤ) + ((k (Fin.last r) : ℕ) : ℤ) + (r : ℤ)) - (r : ℤ) * ((n + 1 : ℕ) : ℤ) +
                  ∑ l : Fin r, ((k l.castSucc : ℕ) : ℤ) =
                N - ((r + 1 : ℕ) : ℤ) * ((n + 1 : ℕ) : ℤ) + ∑ l : Fin (r + 1), ((k l : ℕ) : ℤ)),
              rationalChowReindex (X := (Z 0).X) hd2
                (rationalChowReindex (X := (Z 0).X) hd1 (β k₁)) = β k := by
            intro k₁ hk hd1 hd2; subst hk
            rw [rationalChowReindex_trans, rationalChowReindex_rfl]
          exact hrew _ hsnoc _ _
        · intro γ
          funext j k'
          dsimp only [curry, uncurry]
          have h1 : (Fin.snoc k' j : Fin (r + 1) → Fin (n + 1)) (Fin.last r) = j := by simp
          have h2 : (fun l : Fin r => (Fin.snoc k' j : Fin (r + 1) → Fin (n + 1)) l.castSucc) = k' := by
            funext l; simp
          have hrew : ∀ (j₁ : Fin (n + 1)) (k₁ : Fin r → Fin (n + 1))
              (hj : j₁ = j) (hk : k₁ = k')
              (hd1 : (d - (n : ℤ) + ((j₁ : ℕ) : ℤ) + (r : ℤ)) - (r : ℤ) * ((n + 1 : ℕ) : ℤ) +
                  ∑ l : Fin r, ((k₁ l : ℕ) : ℤ) =
                N - ((r + 1 : ℕ) : ℤ) * ((n + 1 : ℕ) : ℤ) +
                  ∑ l : Fin (r + 1), (((Fin.snoc k' j : Fin (r + 1) → Fin (n + 1)) l : ℕ) : ℤ))
              (hd2 : N - ((r + 1 : ℕ) : ℤ) * ((n + 1 : ℕ) : ℤ) +
                  ∑ l : Fin (r + 1), (((Fin.snoc k' j : Fin (r + 1) → Fin (n + 1)) l : ℕ) : ℤ) =
                (d - (n : ℤ) + ((j : ℕ) : ℤ) + (r : ℤ)) - (r : ℤ) * ((n + 1 : ℕ) : ℤ) +
                  ∑ l : Fin r, ((k' l : ℕ) : ℤ)),
              rationalChowReindex (X := (Z 0).X) hd2
                (rationalChowReindex (X := (Z 0).X) hd1 (γ j₁ k₁)) = γ j k' := by
            intro j₁ k₁ hj hk hd1 hd2; subst hj; subst hk
            rw [rationalChowReindex_trans, rationalChowReindex_rfl]
          exact hrew _ _ h1 h2 _ _
      let Hprev : Fin r → SheafOfModules.{u + 1} (structureSheaf (Z iL.castSucc).X.toSchPseudofunctor) :=
        fun j => stackFiniteLocallyFree_toEtale (H iL.castSucc j)
      let mid :
          (∀ j : Fin (n + 1),
            ∀ k' : Fin r → Fin (n + 1),
              rationalChowGroup (Z 0).X
                ((d - (n : ℤ) + ((j : ℕ) : ℤ) + (r : ℤ)) - (r : ℤ) * ((n + 1 : ℕ) : ℤ) +
                  ∑ l : Fin r, ((k' l : ℕ) : ℤ))) →
          (∀ j : Fin (n + 1), rationalChowGroup (Z iL.castSucc).X (d - (n : ℤ) + ((j : ℕ) : ℤ))) :=
        fun γ j =>
          rationalChowReindex (X := (Z iL.castSucc).X) (by omega)
            (iteratedProjectiveBundleFormulaMap (hZ 0) (hZ iL.castSucc) r n
              (q iL.castSucc) (hqFlat iL.castSucc) (hqDim iL.castSucc) Hprev
              (d - (n : ℤ) + ((j : ℕ) : ℤ) + (r : ℤ)) (γ j))
      have hmid_bij : Function.Injective mid ∧ (full → Function.Surjective mid) := by
        constructor
        · intro γ₁ γ₂ h
          funext j
          have hj := congrFun h j
          have hj' := congrArg (rationalChowReindex (X := (Z iL.castSucc).X)
            (by omega : d - (n : ℤ) + ((j : ℕ) : ℤ) =
              (d - (n : ℤ) + ((j : ℕ) : ℤ) + (r : ℤ)) - (r : ℤ))) hj
          rw [rationalChowReindex_trans, rationalChowReindex_rfl,
            rationalChowReindex_trans, rationalChowReindex_rfl] at hj'
          exact (hih_bij (d - (n : ℤ) + ((j : ℕ) : ℤ) + (r : ℤ))).1 hj'
        · intro hfull b
          choose γ hγ using fun (j : Fin (n + 1)) =>
            (hih_bij (d - (n : ℤ) + ((j : ℕ) : ℤ) + (r : ℤ))).2 hfull
              (rationalChowReindex (X := (Z iL.castSucc).X)
                (by omega : d - (n : ℤ) + ((j : ℕ) : ℤ) =
                  (d - (n : ℤ) + ((j : ℕ) : ℤ) + (r : ℤ)) - (r : ℤ)) (b j))
          refine ⟨γ, ?_⟩
          funext j
          dsimp only [mid]
          rw [hγ j, rationalChowReindex_trans, rationalChowReindex_rfl]
      have hfactor :
          (iteratedProjectiveBundleFormulaMap (hZ 0) (hZ (Fin.last (r + 1))) (r + 1) n
            (q (Fin.last (r + 1))) (hqFlat (Fin.last (r + 1))) (hqDim (Fin.last (r + 1))) Hr N :
            _ → _) =
          fun β => stepMap (mid (curry β)) := by
        funext β
        dsimp only [stepMap, mid, curry]
        simp only [iteratedProjectiveBundleFormulaMap, LinearMap.sum_apply, LinearMap.comp_apply,
          LinearMap.proj_apply]
        have hsum_split :
            ∀ (f : (Fin (r + 1) → Fin (n + 1)) → rationalChowGroup (Z (Fin.last (r + 1))).X d),
            ∑ k : Fin (r + 1) → Fin (n + 1), f k =
              ∑ j : Fin (n + 1), ∑ k' : Fin r → Fin (n + 1), f (Fin.snoc k' j) := by
          intro f
          rw [← Fintype.sum_prod_type']
          refine Fintype.sum_equiv
            { toFun := fun k => (k (Fin.last r), fun l => k l.castSucc)
              invFun := fun p => Fin.snoc p.2 p.1
              left_inv := fun k => by
                funext l; refine Fin.lastCases (by simp) (fun l' => by simp) l
              right_inv := fun p => by
                apply Prod.ext
                · simp
                · funext l; simp }
            f (fun p => f (Fin.snoc p.2 p.1)) (fun k => by
              dsimp only [Equiv.coe_fn_mk]
              congr 1
              funext l; refine Fin.lastCases (by simp) (fun l' => by simp) l)
        rw [hsum_split]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [rationalChowFlatPullback_reindex (hZ (Fin.last (r + 1))) (hZ iL.castSucc) (p iL)
          (hpFlat iL) n (hpDim iL) _ _]
        rw [firstChernChowOperationIter_reindex (Z (Fin.last (r + 1))) (hZ (Fin.last (r + 1)))
          (Hr (Fin.last r)) (j : ℕ) _ (by omega) _]
        rw [rationalChowReindex_trans]
        simp only [map_sum]
        refine Finset.sum_congr rfl fun k' _ => ?_
        rw [rationalChowFlatPullback_reindex (hZ (Fin.last (r + 1))) (hZ iL.castSucc) (p iL)
          (hpFlat iL) n (hpDim iL) _ _]
        rw [firstChernChowOperationIter_reindex (Z (Fin.last (r + 1))) (hZ (Fin.last (r + 1)))
          (Hr (Fin.last r)) (j : ℕ) _ (by push_cast; ring) _]
        rw [rationalChowReindex_trans]
        let m_in : ℤ :=
          (d - (n : ℤ) + ((j : ℕ) : ℤ) + (r : ℤ)) - (r : ℤ) * ((n + 1 : ℕ) : ℤ) +
            (∑ l : Fin r, ((k' l : ℕ) : ℤ)) + ((r * n : ℕ) : ℤ)
        have hpull_multi := multiChernIter_flatPullback (hZ (Fin.last (r + 1))) (hZ iL.castSucc)
          (p iL) (hpFlat iL) n (hpDim iL)
          (fun l => H iL.castSucc l) (fun l => H (Fin.last (r + 1)) l.castSucc)
          (fun l => hHpull iL l) (fun l => (k' l : ℕ)) m_in
          (rationalChowFlatPullback (hZ iL.castSucc) (hZ 0) (q iL.castSucc) (hqFlat iL.castSucc)
            (r * n) (hqDim iL.castSucc)
            ((d - (n : ℤ) + ((j : ℕ) : ℤ) + (r : ℤ)) - (r : ℤ) * ((n + 1 : ℕ) : ℤ) +
              ∑ l : Fin r, ((k' l : ℕ) : ℤ))
            (rationalChowReindex (X := (Z 0).X)
              (by
                rw [Fin.sum_univ_castSucc]
                simp only [Fin.snoc_castSucc, Fin.snoc_last, d]
                push_cast; ring) (β (Fin.snoc k' j))))
        have hiter_multi_comm : ∀ (e : ℕ) (m0 : ℤ)
            (w : rationalChowGroup (Z (Fin.last (r + 1))).X m0),
            firstChernChowOperationIter (Z (Fin.last (r + 1))) (hZ (Fin.last (r + 1)))
                (Hr (Fin.last r)) e (m0 - ∑ l : Fin r, ((k' l : ℕ) : ℤ))
                (multiChernIter (Z (Fin.last (r + 1))) (hZ (Fin.last (r + 1)))
                  (fun l => Hr l.castSucc) (fun l => (k' l : ℕ)) m0 w) =
              rationalChowReindex (X := (Z (Fin.last (r + 1))).X) (by omega)
                (multiChernIter (Z (Fin.last (r + 1))) (hZ (Fin.last (r + 1)))
                  (fun l => Hr l.castSucc) (fun l => (k' l : ℕ)) (m0 - (e : ℤ))
                  (firstChernChowOperationIter (Z (Fin.last (r + 1))) (hZ (Fin.last (r + 1)))
                    (Hr (Fin.last r)) e m0 w)) := by
          intro e
          induction e with
          | zero =>
            intro m0 w
            rw [firstChernChowOperationIter_zero _ _ _ _ (by omega) _,
              firstChernChowOperationIter_zero _ _ _ _ (by omega) _,
              ← rationalChowReindex_apply (X := (Z (Fin.last (r + 1))).X) (by omega),
              ← rationalChowReindex_apply (X := (Z (Fin.last (r + 1))).X) (by omega),
              (multiChernIter_laws (hZ (Fin.last (r + 1)))).2.1 (fun l => Hr l.castSucc)
                (fun l => (k' l : ℕ)) _ w,
              rationalChowReindex_trans]
          | succ e ihe =>
            intro m0 w
            have hs1 : m0 - (∑ l : Fin r, ((k' l : ℕ) : ℤ)) - (e : ℤ) - 1 =
                m0 - (∑ l : Fin r, ((k' l : ℕ) : ℤ)) - ((e + 1 : ℕ) : ℤ) := by push_cast; omega
            have hs2 : m0 - (e : ℤ) - 1 = m0 - ((e + 1 : ℕ) : ℤ) := by push_cast; omega
            rw [firstChernChowOperationIter_succ _ _ _ e _ hs1 _,
              firstChernChowOperationIter_succ _ _ _ e _ hs2 _,
              ← rationalChowReindex_apply (X := (Z (Fin.last (r + 1))).X) hs1,
              ← rationalChowReindex_apply (X := (Z (Fin.last (r + 1))).X) hs2,
              ihe m0 w,
              firstChernChowOperation_reindex _ _ _ (by omega) (by omega) _,
              (multiChernIter_laws (hZ (Fin.last (r + 1)))).2.2.2.1 (fun l => Hr l.castSucc)
                (Hr (Fin.last r)) (fun l => (k' l : ℕ)) (m0 - (e : ℤ)) _,
              (multiChernIter_laws (hZ (Fin.last (r + 1)))).2.1 (fun l => Hr l.castSucc)
                (fun l => (k' l : ℕ)) hs2 _,
              rationalChowReindex_trans, rationalChowReindex_trans, rationalChowReindex_trans]
        have hpull_re := congrArg (rationalChowReindex (X := (Z (Fin.last (r + 1))).X)
          (by omega : m_in + (n : ℤ) - ∑ l : Fin r, ((k' l : ℕ) : ℤ) =
            m_in - (∑ l : Fin r, ((k' l : ℕ) : ℤ)) + (n : ℤ))) hpull_multi
        rw [rationalChowReindex_trans, rationalChowReindex_rfl] at hpull_re
        dsimp only [m_in] at hpull_re
        dsimp only [Hprev]
        have hstep_pull := congrArg (firstChernChowOperationIter (Z (Fin.last (r + 1)))
          (hZ (Fin.last (r + 1))) (Hr (Fin.last r)) (j : ℕ)
          (d - (n : ℤ) + ((j : ℕ) : ℤ) + (r : ℤ) - (r : ℤ) * ((n + 1 : ℕ) : ℤ) +
            (∑ l : Fin r, ((k' l : ℕ) : ℤ)) + ((r * n : ℕ) : ℤ) -
            (∑ l : Fin r, ((k' l : ℕ) : ℤ)) + (n : ℤ))) hpull_re.symm
        refine Eq.trans ?_ (congrArg (rationalChowReindex (X := (Z (Fin.last (r + 1))).X)
          (by dsimp only [d]; push_cast; ring)) hstep_pull.symm)
        rw [firstChernChowOperationIter_reindex _ _ (Hr (Fin.last r)) (j : ℕ) _ (by omega) _,
          rationalChowReindex_trans]
        have hcomm_step := hiter_multi_comm (j : ℕ)
          (d - (n : ℤ) + ((j : ℕ) : ℤ) + (r : ℤ) - (r : ℤ) * ((n + 1 : ℕ) : ℤ) +
            (∑ l : Fin r, ((k' l : ℕ) : ℤ)) + ((r * n : ℕ) : ℤ) + (n : ℤ))
          (rationalChowFlatPullback (hZ (Fin.last (r + 1))) (hZ iL.castSucc) (p iL)
            (hpFlat iL) n (hpDim iL) _
            (rationalChowFlatPullback (hZ iL.castSucc) (hZ 0) (q iL.castSucc)
              (hqFlat iL.castSucc) (r * n) (hqDim iL.castSucc) _
              (rationalChowReindex (X := (Z 0).X)
                (by
                  rw [Fin.sum_univ_castSucc]
                  simp only [Fin.snoc_castSucc, Fin.snoc_last, d]
                  push_cast; ring) (β (Fin.snoc k' j)))))
        refine Eq.trans ?_ (congrArg (rationalChowReindex (X := (Z (Fin.last (r + 1))).X)
          (by dsimp only [d]; push_cast; ring)) hcomm_step.symm)
        rw [rationalChowReindex_trans]
        rw [rationalChowFlatPullback_reindex (hZ iL.castSucc) (hZ 0) (q iL.castSucc)
          (hqFlat iL.castSucc) (r * n) (hqDim iL.castSucc) _ (β (Fin.snoc k' j)),
          rationalChowFlatPullback_reindex (hZ (Fin.last (r + 1))) (hZ iL.castSucc) (p iL)
            (hpFlat iL) n (hpDim iL) _ _,
          ← hq_comp _ (β (Fin.snoc k' j)),
          rationalChowReindex_trans,
          firstChernChowOperationIter_reindex _ _ (Hr (Fin.last r)) (j : ℕ) _
            (by
              rw [Fin.sum_univ_castSucc]
              simp only [Fin.snoc_castSucc, Fin.snoc_last, d]
              push_cast; ring) _,
          (multiChernIter_laws (hZ (Fin.last (r + 1)))).2.1 (fun l => Hr l.castSucc)
            (fun l => (k' l : ℕ)) _ _,
          rationalChowReindex_trans]
        let ks : Fin (r + 1) → Fin (n + 1) := Fin.snoc k' j
        have hrew_lhs :
            multiChernIter (Z (Fin.last (r + 1))) (hZ (Fin.last (r + 1))) Hr
              (fun l => (ks l : ℕ))
              (N - ((r + 1 : ℕ) : ℤ) * ((n + 1 : ℕ) : ℤ) +
                (∑ l : Fin (r + 1), ((ks l : ℕ) : ℤ)) + (((r + 1) * n : ℕ) : ℤ))
              (rationalChowFlatPullback (hZ (Fin.last (r + 1))) (hZ 0) (q (Fin.last (r + 1)))
                (hqFlat (Fin.last (r + 1))) ((r + 1) * n) (hqDim (Fin.last (r + 1)))
                (N - ((r + 1 : ℕ) : ℤ) * ((n + 1 : ℕ) : ℤ) +
                  ∑ l : Fin (r + 1), ((ks l : ℕ) : ℤ))
                (β ks)) =
            rationalChowReindex (X := (Z (Fin.last (r + 1))).X)
              (by rw [Fin.sum_univ_castSucc]; ring)
              (multiChernIter (Z (Fin.last (r + 1))) (hZ (Fin.last (r + 1)))
                (fun l => Hr l.castSucc) (fun l => (ks l.castSucc : ℕ))
                (N - ((r + 1 : ℕ) : ℤ) * ((n + 1 : ℕ) : ℤ) +
                  (∑ l : Fin (r + 1), ((ks l : ℕ) : ℤ)) + (((r + 1) * n : ℕ) : ℤ) -
                  ((ks (Fin.last r) : ℕ) : ℤ))
                (firstChernChowOperationIter (Z (Fin.last (r + 1))) (hZ (Fin.last (r + 1)))
                  (Hr (Fin.last r)) (ks (Fin.last r) : ℕ)
                  (N - ((r + 1 : ℕ) : ℤ) * ((n + 1 : ℕ) : ℤ) +
                    (∑ l : Fin (r + 1), ((ks l : ℕ) : ℤ)) + (((r + 1) * n : ℕ) : ℤ))
                  (rationalChowFlatPullback (hZ (Fin.last (r + 1))) (hZ 0) (q (Fin.last (r + 1)))
                    (hqFlat (Fin.last (r + 1))) ((r + 1) * n) (hqDim (Fin.last (r + 1)))
                    (N - ((r + 1 : ℕ) : ℤ) * ((n + 1 : ℕ) : ℤ) +
                      ∑ l : Fin (r + 1), ((ks l : ℕ) : ℤ))
                    (β ks)))) := rfl
        refine Eq.trans (congrArg (rationalChowReindex (X := (Z (Fin.last (r + 1))).X)
          (by push_cast; ring)) hrew_lhs) ?_
        rw [rationalChowReindex_trans]
        have hsnoc_l : (ks (Fin.last r) : ℕ) = (j : ℕ) :=
          congrArg Fin.val (by simp [ks] : ks (Fin.last r) = j)
        have hsnoc_c : (fun l : Fin r => (ks l.castSucc : ℕ)) =
            (fun l : Fin r => (k' l : ℕ)) := by
          funext l; exact congrArg Fin.val (by simp [ks] : ks l.castSucc = k' l)
        rw [(multiChernIter_laws (hZ (Fin.last (r + 1)))).2.2.1 (fun l => Hr l.castSucc) hsnoc_c _ _,
          rationalChowReindex_trans]
        have hrew_j : ∀ (e : ℕ) (he : e = (j : ℕ))
            (hdeg1 : N - ((r + 1 : ℕ) : ℤ) * ((n + 1 : ℕ) : ℤ) +
              (∑ l : Fin (r + 1), ((ks l : ℕ) : ℤ)) + (((r + 1) * n : ℕ) : ℤ) -
              (e : ℤ) - ∑ l : Fin r, ((k' l : ℕ) : ℤ) = d),
            rationalChowReindex (X := (Z (Fin.last (r + 1))).X) hdeg1
              (multiChernIter (Z (Fin.last (r + 1))) (hZ (Fin.last (r + 1)))
                (fun l => Hr l.castSucc) (fun l => (k' l : ℕ))
                (N - ((r + 1 : ℕ) : ℤ) * ((n + 1 : ℕ) : ℤ) +
                  (∑ l : Fin (r + 1), ((ks l : ℕ) : ℤ)) +
                  (((r + 1) * n : ℕ) : ℤ) - (e : ℤ))
                (firstChernChowOperationIter (Z (Fin.last (r + 1))) (hZ (Fin.last (r + 1)))
                  (Hr (Fin.last r)) e _
                  (rationalChowFlatPullback (hZ (Fin.last (r + 1))) (hZ 0) (q (Fin.last (r + 1)))
                    (hqFlat (Fin.last (r + 1))) ((r + 1) * n) (hqDim (Fin.last (r + 1))) _
                    (β ks)))) =
            rationalChowReindex (X := (Z (Fin.last (r + 1))).X)
              (by subst he; exact hdeg1)
              (multiChernIter (Z (Fin.last (r + 1))) (hZ (Fin.last (r + 1)))
                (fun l => Hr l.castSucc) (fun l => (k' l : ℕ))
                (N - ((r + 1 : ℕ) : ℤ) * ((n + 1 : ℕ) : ℤ) +
                  (∑ l : Fin (r + 1), ((ks l : ℕ) : ℤ)) +
                  (((r + 1) * n : ℕ) : ℤ) - ((j : ℕ) : ℤ))
                (firstChernChowOperationIter (Z (Fin.last (r + 1))) (hZ (Fin.last (r + 1)))
                  (Hr (Fin.last r)) (j : ℕ) _
                  (rationalChowFlatPullback (hZ (Fin.last (r + 1))) (hZ 0) (q (Fin.last (r + 1)))
                    (hqFlat (Fin.last (r + 1))) ((r + 1) * n) (hqDim (Fin.last (r + 1))) _
                    (β ks)))) := by
          intro e he hdeg1; subst he; rfl
        exact hrew_j _ hsnoc_l _
      dsimp only
      rw [hfactor]
      exact ⟨hstepMap_bij.1.comp (hmid_bij.1.comp hcurry_bij.1),
        fun h => (hstepMap_bij.2 h).comp ((hmid_bij.2 h).comp hcurry_bij.2)⟩
    have hnilp : full → ∀ (j : Fin (r + 1)) (d : ℤ),
        firstChernChowOperationIter (Z (Fin.last (r + 1))) (hZ (Fin.last (r + 1)))
          (Hr j) (n + 1) d = 0 := by
      intro hfull j d
      refine Fin.lastCases ?_ ?_ j
      · exact hstep_nilp hfull iL d
      · intro j'
        apply LinearMap.ext
        intro y
        rw [LinearMap.zero_apply]
        obtain ⟨b, hb⟩ := (hstep_bij iL d).2 hfull y
        rw [← hb]
        simp only [LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.proj_apply, map_sum]
        refine Finset.sum_eq_zero fun t _ => ?_
        rw [firstChernChowOperationIter_reindex _ _ (Hr j'.castSucc) (n + 1) _ _ _]
        have hiter_iter_comm : ∀ (e₁ e₂ : ℕ) (m0 : ℤ)
            (w : rationalChowGroup (Z (Fin.last (r + 1))).X m0),
            firstChernChowOperationIter (Z (Fin.last (r + 1))) (hZ (Fin.last (r + 1)))
                (Hr j'.castSucc) e₁ (m0 - (e₂ : ℤ))
                (firstChernChowOperationIter (Z (Fin.last (r + 1))) (hZ (Fin.last (r + 1)))
                  (Hr (Fin.last r)) e₂ m0 w) =
              rationalChowReindex (X := (Z (Fin.last (r + 1))).X) (by omega)
                (firstChernChowOperationIter (Z (Fin.last (r + 1))) (hZ (Fin.last (r + 1)))
                  (Hr (Fin.last r)) e₂ (m0 - (e₁ : ℤ))
                  (firstChernChowOperationIter (Z (Fin.last (r + 1))) (hZ (Fin.last (r + 1)))
                    (Hr j'.castSucc) e₁ m0 w)) := by
          intro e₁
          induction e₁ with
          | zero =>
            intro e₂ m0 w
            rw [firstChernChowOperationIter_zero _ _ _ _ (by omega) _,
              firstChernChowOperationIter_zero _ _ _ _ (by omega) _,
              ← rationalChowReindex_apply (X := (Z (Fin.last (r + 1))).X) (by omega),
              ← rationalChowReindex_apply (X := (Z (Fin.last (r + 1))).X) (by omega),
              firstChernChowOperationIter_reindex _ _ _ e₂
                (by omega : m0 = m0 - ((0 : ℕ) : ℤ))
                (by omega : m0 - (e₂ : ℤ) = m0 - ((0 : ℕ) : ℤ) - (e₂ : ℤ)) w,
              rationalChowReindex_trans]
          | succ e₁ ihe =>
            intro e₂ m0 w
            have hs1 : m0 - (e₂ : ℤ) - (e₁ : ℤ) - 1 = m0 - (e₂ : ℤ) - ((e₁ + 1 : ℕ) : ℤ) := by
              push_cast; omega
            have hs2 : m0 - (e₁ : ℤ) - 1 = m0 - ((e₁ + 1 : ℕ) : ℤ) := by push_cast; omega
            rw [firstChernChowOperationIter_succ _ _ _ e₁ _ hs1 _,
              firstChernChowOperationIter_succ _ _ _ e₁ _ hs2 _,
              ← rationalChowReindex_apply (X := (Z (Fin.last (r + 1))).X) hs1,
              ← rationalChowReindex_apply (X := (Z (Fin.last (r + 1))).X) hs2,
              ihe e₂ m0 w,
              firstChernChowOperation_reindex _ _ _ (by omega) (by omega) _,
              firstChernChowOperation_comm_iter (hZ (Fin.last (r + 1))) (Hr j'.castSucc)
                (Hr (Fin.last r)) e₂ (m0 - (e₁ : ℤ)) _,
              firstChernChowOperationIter_reindex _ _ _ e₂ hs2 (by push_cast; omega) _,
              rationalChowReindex_trans, rationalChowReindex_trans, rationalChowReindex_trans]
        change rationalChowReindex (X := (Z (Fin.last (r + 1))).X)
          (by omega : d - (n : ℤ) + ((t : ℕ) : ℤ) + (n : ℤ) - ((t : ℕ) : ℤ) - ((n + 1 : ℕ) : ℤ) =
            d - ((n + 1 : ℕ) : ℤ))
          (firstChernChowOperationIter (Z (Fin.last (r + 1))) (hZ (Fin.last (r + 1)))
            (Hr j'.castSucc) (n + 1) (d - (n : ℤ) + ((t : ℕ) : ℤ) + (n : ℤ) - ((t : ℕ) : ℤ))
            (firstChernChowOperationIter (Z (Fin.last (r + 1))) (hZ (Fin.last (r + 1)))
              (Hr (Fin.last r)) (t : ℕ) (d - (n : ℤ) + ((t : ℕ) : ℤ) + (n : ℤ))
              (rationalChowFlatPullback (hZ (Fin.last (r + 1))) (hZ iL.castSucc) (p iL)
                (hpFlat iL) n (hpDim iL) (d - (n : ℤ) + ((t : ℕ) : ℤ)) (b t)))) = 0
        rw [hiter_iter_comm (n + 1) (t : ℕ) _ _]
        rw [firstChernChowOperationIter_flatPullback (hZ (Fin.last (r + 1))) (hZ iL.castSucc)
          (p iL) (hpFlat iL) n (hpDim iL) (H iL.castSucc j') (H (Fin.last (r + 1)) j'.castSucc)
          (hHpull iL j') (n + 1) _ (b t)]
        rw [hih_nilp hfull j' _, LinearMap.zero_apply, map_zero, map_zero, map_zero, map_zero, map_zero]
    exact ⟨hbij, hnilp⟩

/-- Bijectivity and `(n + 1)`-nilpotence for an `r`-step tower of rank-`(n + 1)` projective
bundles. -/
theorem iteratedTrivialProjectiveBundle_chow_bij_nilp :
    ∀ (r n : ℕ)
      (Z : Fin (r + 1) → StackOver (Spec (CommRingCat.of K)))
      (hZ : ∀ k : Fin (r + 1), IsSeparatedDMFiniteType (Z k))
      (q : ∀ k : Fin (r + 1), StackOver.Hom (Z k) (Z 0))
      (hqFlat : ∀ k : Fin (r + 1), IsFlatMorphismDMStacks (q k).left)
      (hqDim : ∀ k : Fin (r + 1), IsPureRelativeDimensionDMStacks (q k).left ((k : ℕ) * n))
      (_hq0 : @Iso _ (Pseudofunctor.StrongTrans.homCategory
        (F := (Z 0).X.toSchPseudofunctor) (G := (Z 0).X.toSchPseudofunctor))
        (q 0).left (𝟙 (StackOver.toOver (Z 0)) : StackOver.Hom (Z 0) (Z 0)).left)
      (p : ∀ i : Fin r, StackOver.Hom (Z i.succ) (Z i.castSucc))
      (hpFlat : ∀ i : Fin r, IsFlatMorphismDMStacks (p i).left)
      (hpDim : ∀ i : Fin r, IsPureRelativeDimensionDMStacks (p i).left n)
      (_hcomp : ∀ i : Fin r,
        @Iso _ (Pseudofunctor.StrongTrans.homCategory
          (F := (Z i.succ).X.toSchPseudofunctor) (G := (Z 0).X.toSchPseudofunctor))
          ((p i).left ≫ (q i.castSucc).left) (q i.succ).left)
      (H : ∀ (k : Fin (r + 1)), Fin (k : ℕ) → StackFiniteLocallyFreeModule (Z k).X)
      [∀ (k : Fin (r + 1)) (j : Fin (k : ℕ)), TauCeti.SheafOfModules.IsInvertible
        (R := structureSheaf (Z k).X.toSchPseudofunctor)
        (stackFiniteLocallyFree_toEtale (H k j))]
      (_hHpull : ∀ (i : Fin r) (j : Fin (i : ℕ)),
        Nonempty (stackFiniteLocallyFree_toEtale
            (stackFiniteLocallyFree_pullback (p i).left (H i.castSucc j)) ≅
          stackFiniteLocallyFree_toEtale (H i.succ j.castSucc)))
      (_hstep_bij : ∀ (i : Fin r) (d : ℤ),
        Function.Bijective
          ((∑ j : Fin (n + 1),
            (rationalChowReindex (X := (Z i.succ).X)
              (by omega : d - (n : ℤ) + ((j : ℕ) : ℤ) + (n : ℤ) - ((j : ℕ) : ℤ) = d)).comp
              ((firstChernChowOperationIter (Z i.succ) (hZ i.succ)
                  (stackFiniteLocallyFree_toEtale (H i.succ (Fin.last i))) (j : ℕ)
                  (d - (n : ℤ) + ((j : ℕ) : ℤ) + (n : ℤ))).comp
                ((rationalChowFlatPullback (hZ i.succ) (hZ i.castSucc) (p i) (hpFlat i) n (hpDim i)
                    (d - (n : ℤ) + ((j : ℕ) : ℤ))).comp
                  (LinearMap.proj j))) :
            (∀ j : Fin (n + 1), rationalChowGroup (Z i.castSucc).X (d - (n : ℤ) + ((j : ℕ) : ℤ))) →ₗ[ℚ]
              rationalChowGroup (Z i.succ).X d)))
      (_hstep_nilp : ∀ (i : Fin r) (d : ℤ),
        firstChernChowOperationIter (Z i.succ) (hZ i.succ)
          (stackFiniteLocallyFree_toEtale (H i.succ (Fin.last i))) (n + 1) d = 0),
      let Hr : Fin r → SheafOfModules.{u + 1} (structureSheaf (Z (Fin.last r)).X.toSchPseudofunctor) :=
        fun j => stackFiniteLocallyFree_toEtale (H (Fin.last r) j)
      (∀ N : ℤ, Function.Bijective
        (iteratedProjectiveBundleFormulaMap (hZ 0) (hZ (Fin.last r)) r n
          (q (Fin.last r)) (hqFlat (Fin.last r)) (hqDim (Fin.last r)) Hr N)) ∧
      (∀ (j : Fin r) (d : ℤ),
        firstChernChowOperationIter (Z (Fin.last r)) (hZ (Fin.last r)) (Hr j) (n + 1) d = 0) := by
  intro r n Z hZ q hqFlat hqDim hq0 p hpFlat hpDim hcomp H hH hHpull hstep hnilp Hr
  obtain ⟨hb, hn⟩ := @iteratedTrivialProjectiveBundle_chow_of_steps K _ True r n Z hZ
    q hqFlat hqDim hq0 p hpFlat hpDim hcomp H hH hHpull
    (fun i d => ⟨(hstep i d).1, fun _ => (hstep i d).2⟩) (fun _ => hnilp)
  exact ⟨fun N => ⟨(hb N).1, (hb N).2 trivial⟩, hn trivial⟩

/-- `r`-fold iterated projective-bundle formula, nilpotence, and compatibility with
`gradedZeroIncl`, `gradedHAction`, and `gradedCAction` for any `r`-step tower of
rank-`(n + 1)` projective bundles. -/
theorem iteratedTrivialProjectiveBundle_chow
    (r n : ℕ)
    (Z : Fin (r + 1) → StackOver (Spec (CommRingCat.of K)))
    (hZ : ∀ k : Fin (r + 1), IsSeparatedDMFiniteType (Z k))
    (q : ∀ k : Fin (r + 1), StackOver.Hom (Z k) (Z 0))
    (hqFlat : ∀ k : Fin (r + 1), IsFlatMorphismDMStacks (q k).left)
    (hqDim : ∀ k : Fin (r + 1), IsPureRelativeDimensionDMStacks (q k).left ((k : ℕ) * n))
    (hq0 : @Iso _ (Pseudofunctor.StrongTrans.homCategory
      (F := (Z 0).X.toSchPseudofunctor) (G := (Z 0).X.toSchPseudofunctor))
      (q 0).left (𝟙 (StackOver.toOver (Z 0)) : StackOver.Hom (Z 0) (Z 0)).left)
    (p : ∀ i : Fin r, StackOver.Hom (Z i.succ) (Z i.castSucc))
    (hpFlat : ∀ i : Fin r, IsFlatMorphismDMStacks (p i).left)
    (hpDim : ∀ i : Fin r, IsPureRelativeDimensionDMStacks (p i).left n)
    (hcomp : ∀ i : Fin r,
      @Iso _ (Pseudofunctor.StrongTrans.homCategory
        (F := (Z i.succ).X.toSchPseudofunctor) (G := (Z 0).X.toSchPseudofunctor))
        ((p i).left ≫ (q i.castSucc).left) (q i.succ).left)
    (H : ∀ (k : Fin (r + 1)), Fin (k : ℕ) → StackFiniteLocallyFreeModule (Z k).X)
    [hH : ∀ (k : Fin (r + 1)) (j : Fin (k : ℕ)), TauCeti.SheafOfModules.IsInvertible
      (R := structureSheaf (Z k).X.toSchPseudofunctor)
      (stackFiniteLocallyFree_toEtale (H k j))]
    (hHpull : ∀ (i : Fin r) (j : Fin (i : ℕ)),
      Nonempty (stackFiniteLocallyFree_toEtale
          (stackFiniteLocallyFree_pullback (p i).left (H i.castSucc j)) ≅
        stackFiniteLocallyFree_toEtale (H i.succ j.castSucc)))
    (hstep_bij : ∀ (i : Fin r) (d : ℤ),
      Function.Bijective
        ((∑ j : Fin (n + 1),
          (rationalChowReindex (X := (Z i.succ).X)
            (by omega : d - (n : ℤ) + ((j : ℕ) : ℤ) + (n : ℤ) - ((j : ℕ) : ℤ) = d)).comp
            ((firstChernChowOperationIter (Z i.succ) (hZ i.succ)
                (stackFiniteLocallyFree_toEtale (H i.succ (Fin.last i))) (j : ℕ)
                (d - (n : ℤ) + ((j : ℕ) : ℤ) + (n : ℤ))).comp
              ((rationalChowFlatPullback (hZ i.succ) (hZ i.castSucc) (p i) (hpFlat i) n (hpDim i)
                  (d - (n : ℤ) + ((j : ℕ) : ℤ))).comp
                (LinearMap.proj j))) :
          (∀ j : Fin (n + 1), rationalChowGroup (Z i.castSucc).X (d - (n : ℤ) + ((j : ℕ) : ℤ))) →ₗ[ℚ]
            rationalChowGroup (Z i.succ).X d)))
    (hstep_nilp : ∀ (i : Fin r) (d : ℤ),
      firstChernChowOperationIter (Z i.succ) (hZ i.succ)
        (stackFiniteLocallyFree_toEtale (H i.succ (Fin.last i))) (n + 1) d = 0) :
    let Hr : Fin r → SheafOfModules.{u + 1} (structureSheaf (Z (Fin.last r)).X.toSchPseudofunctor) :=
      fun j => stackFiniteLocallyFree_toEtale (H (Fin.last r) j)
    let Φ (N : ℤ) :=
      iteratedProjectiveBundleFormulaMap (hZ 0) (hZ (Fin.last r)) r n
        (q (Fin.last r)) (hqFlat (Fin.last r)) (hqDim (Fin.last r)) Hr N
    (∀ N : ℤ, Function.Bijective (Φ N)) ∧
    (∀ (j : Fin r) (d : ℤ),
      firstChernChowOperationIter (Z (Fin.last r)) (hZ (Fin.last r)) (Hr j) (n + 1) d = 0) ∧
    (∀ (N : ℤ) (x : rationalChowGroup (Z 0).X (N - (r : ℤ) * ((n + 1 : ℕ) : ℤ))),
      Φ N (gradedZeroIncl (Nat.succ_pos n) (rationalChowGroup (Z 0).X) N x) =
        rationalChowReindex (X := (Z (Fin.last r)).X)
          (by push_cast; ring :
            N - (r : ℤ) * ((n + 1 : ℕ) : ℤ) + ((r * n : ℕ) : ℤ) = N - (r : ℤ))
          (rationalChowFlatPullback (hZ (Fin.last r)) (hZ 0) (q (Fin.last r))
            (hqFlat (Fin.last r)) (r * n) (hqDim (Fin.last r))
            (N - (r : ℤ) * ((n + 1 : ℕ) : ℤ)) x)) ∧
    (∀ (N : ℤ) (j : Fin r)
      (α : ∀ k : Fin r → Fin (n + 1),
        rationalChowGroup (Z 0).X
          (N - (r : ℤ) * ((n + 1 : ℕ) : ℤ) + ∑ l : Fin r, ((k l : ℕ) : ℤ) + 1)),
      let α' : ∀ k : Fin r → Fin (n + 1),
          rationalChowGroup (Z 0).X
            ((N + 1) - (r : ℤ) * ((n + 1 : ℕ) : ℤ) + ∑ l : Fin r, ((k l : ℕ) : ℤ)) :=
        fun k => rationalChowReindex (X := (Z 0).X) (by omega) (α k)
      rationalChowReindex (X := (Z (Fin.last r)).X) (by omega : (N + 1) - (r : ℤ) - 1 = N - (r : ℤ))
          (firstChernChowOperation (Z (Fin.last r)) (hZ (Fin.last r)) (Hr j)
            ((N + 1) - (r : ℤ)) (Φ (N + 1) α')) =
        Φ N (gradedHAction (rationalChowGroup (Z 0).X) N j α)) ∧
    (∀ (L : StackFiniteLocallyFreeModule (Z 0).X)
      (Lr : StackFiniteLocallyFreeModule (Z (Fin.last r)).X)
      [TauCeti.SheafOfModules.IsInvertible (R := structureSheaf (Z 0).X.toSchPseudofunctor)
        (stackFiniteLocallyFree_toEtale L)]
      [TauCeti.SheafOfModules.IsInvertible
        (R := structureSheaf (Z (Fin.last r)).X.toSchPseudofunctor)
        (stackFiniteLocallyFree_toEtale Lr)]
      (_hLiso : Nonempty (stackFiniteLocallyFree_toEtale
          (stackFiniteLocallyFree_pullback (q (Fin.last r)).left L) ≅
        stackFiniteLocallyFree_toEtale Lr))
      (N : ℤ)
      (α : ∀ k : Fin r → Fin (n + 1),
        rationalChowGroup (Z 0).X
          (N - (r : ℤ) * ((n + 1 : ℕ) : ℤ) + ∑ l : Fin r, ((k l : ℕ) : ℤ) + 1)),
      let α' : ∀ k : Fin r → Fin (n + 1),
          rationalChowGroup (Z 0).X
            ((N + 1) - (r : ℤ) * ((n + 1 : ℕ) : ℤ) + ∑ l : Fin r, ((k l : ℕ) : ℤ)) :=
        fun k => rationalChowReindex (X := (Z 0).X) (by omega) (α k)
      rationalChowReindex (X := (Z (Fin.last r)).X) (by omega : (N + 1) - (r : ℤ) - 1 = N - (r : ℤ))
          (firstChernChowOperation (Z (Fin.last r)) (hZ (Fin.last r))
            (stackFiniteLocallyFree_toEtale Lr) ((N + 1) - (r : ℤ)) (Φ (N + 1) α')) =
        Φ N (gradedCAction (rationalChowGroup (Z 0).X)
          (fun d => firstChernChowOperation (Z 0) (hZ 0) (stackFiniteLocallyFree_toEtale L) d)
          N α)) := by
  intro Hr Φ
  obtain ⟨hbij, hnilp⟩ :=
    @iteratedTrivialProjectiveBundle_chow_bij_nilp K _ r n Z hZ q hqFlat hqDim hq0
      p hpFlat hpDim hcomp H hH hHpull hstep_bij hstep_nilp
  obtain ⟨hmulti_zero, hmulti_reindex, hmulti_congr, hmulti_comm, hmulti_update_succ⟩ :=
    multiChernIter_laws (hZ (Fin.last r))
  refine ⟨hbij, hnilp, ?_, ?_, ?_⟩
  · -- Compatibility with `gradedZeroIncl`
    intro N x
    dsimp only [Φ, iteratedProjectiveBundleFormulaMap]
    simp only [LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.proj_apply]
    let k0 : Fin r → Fin (n + 1) := fun _ => ⟨0, Nat.succ_pos n⟩
    rw [Finset.sum_eq_single k0]
    · rw [gradedZeroIncl_apply_zero (Nat.succ_pos n) (rationalChowGroup (Z 0).X) N x (by simp)]
      have hcast_eq :
          LinearEquiv.cast (R := ℚ) (M := rationalChowGroup (Z 0).X)
              (by simp : N - (r : ℤ) * ((n + 1 : ℕ) : ℤ) =
                N - (r : ℤ) * ((n + 1 : ℕ) : ℤ) +
                  ∑ _l : Fin r, (((⟨0, Nat.succ_pos n⟩ : Fin (n + 1)) : ℕ) : ℤ)) x =
            rationalChowReindex (X := (Z 0).X)
              (by simp : N - (r : ℤ) * ((n + 1 : ℕ) : ℤ) =
                N - (r : ℤ) * ((n + 1 : ℕ) : ℤ) +
                  ∑ _l : Fin r, (((⟨0, Nat.succ_pos n⟩ : Fin (n + 1)) : ℕ) : ℤ)) x := by
        rw [rationalChowReindex_apply]; rfl
      rw [hcast_eq,
        rationalChowFlatPullback_reindex (hZ (Fin.last r)) (hZ 0) (q (Fin.last r))
          (hqFlat (Fin.last r)) (r * n) (hqDim (Fin.last r)) _ x]
      have hk0_nat : (fun l : Fin r => (k0 l : ℕ)) = (fun _ => 0) := rfl
      rw [hmulti_congr Hr hk0_nat _ _, hmulti_zero Hr _ _,
        rationalChowReindex_trans, rationalChowReindex_trans, rationalChowReindex_trans]
    · intro k _ hk
      rw [gradedZeroIncl_apply_ne (Nat.succ_pos n) (rationalChowGroup (Z 0).X) N x k hk,
        map_zero, map_zero, map_zero]
    · intro hmem; exact (hmem (Finset.mem_univ k0)).elim
  · -- Compatibility with `gradedHAction`
    intro N j α α'
    dsimp only [Φ, iteratedProjectiveBundleFormulaMap]
    simp only [LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.proj_apply, map_sum]
    have hsplitL :
        ∑ k : Fin r → Fin (n + 1),
            rationalChowReindex (X := (Z (Fin.last r)).X) (by omega : (N + 1) - (r : ℤ) - 1 = N - (r : ℤ))
              (firstChernChowOperation (Z (Fin.last r)) (hZ (Fin.last r)) (Hr j)
                (N + 1 - (r : ℤ))
                (rationalChowReindex (X := (Z (Fin.last r)).X)
                  (by push_cast; ring :
                    N + 1 - (r : ℤ) * ((n + 1 : ℕ) : ℤ) + (∑ l : Fin r, ((k l : ℕ) : ℤ)) +
                      ((r * n : ℕ) : ℤ) - (∑ l : Fin r, ((k l : ℕ) : ℤ)) = N + 1 - (r : ℤ))
                  (multiChernIter (Z (Fin.last r)) (hZ (Fin.last r)) Hr (fun l => (k l : ℕ)) _
                    (rationalChowFlatPullback (hZ (Fin.last r)) (hZ 0) (q (Fin.last r))
                      (hqFlat (Fin.last r)) (r * n) (hqDim (Fin.last r)) _ (α' k))))) =
          ∑ k ∈ Finset.univ.filter (fun k : Fin r → Fin (n + 1) => (k j : ℕ) + 1 < n + 1),
            rationalChowReindex (X := (Z (Fin.last r)).X) (by omega : (N + 1) - (r : ℤ) - 1 = N - (r : ℤ))
              (firstChernChowOperation (Z (Fin.last r)) (hZ (Fin.last r)) (Hr j)
                (N + 1 - (r : ℤ))
                (rationalChowReindex (X := (Z (Fin.last r)).X)
                  (by push_cast; ring :
                    N + 1 - (r : ℤ) * ((n + 1 : ℕ) : ℤ) + (∑ l : Fin r, ((k l : ℕ) : ℤ)) +
                      ((r * n : ℕ) : ℤ) - (∑ l : Fin r, ((k l : ℕ) : ℤ)) = N + 1 - (r : ℤ))
                  (multiChernIter (Z (Fin.last r)) (hZ (Fin.last r)) Hr (fun l => (k l : ℕ)) _
                    (rationalChowFlatPullback (hZ (Fin.last r)) (hZ 0) (q (Fin.last r))
                      (hqFlat (Fin.last r)) (r * n) (hqDim (Fin.last r)) _ (α' k))))) := by
      symm
      refine Finset.sum_subset (Finset.filter_subset _ _) fun k _ hk => ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hk
      have hkn : (k j : ℕ) = n := by omega
      rw [firstChernChowOperation_reindex (Z (Fin.last r)) (hZ (Fin.last r)) (Hr j)
          (by push_cast; ring :
            N + 1 - (r : ℤ) * ((n + 1 : ℕ) : ℤ) + (∑ l : Fin r, ((k l : ℕ) : ℤ)) +
              ((r * n : ℕ) : ℤ) - (∑ l : Fin r, ((k l : ℕ) : ℤ)) = N + 1 - (r : ℤ))
          (by push_cast; ring :
            N + 1 - (r : ℤ) * ((n + 1 : ℕ) : ℤ) + (∑ l : Fin r, ((k l : ℕ) : ℤ)) +
              ((r * n : ℕ) : ℤ) - (∑ l : Fin r, ((k l : ℕ) : ℤ)) - 1 = N + 1 - (r : ℤ) - 1) _,
        rationalChowReindex_trans]
      rw [hmulti_update_succ Hr (fun l => (k l : ℕ)) j _ _,
        rationalChowReindex_trans]
      have hvan : ∀ {l : ℕ}
          (G : Fin l → SheafOfModules.{u + 1} (structureSheaf (Z (Fin.last r)).X.toSchPseudofunctor))
          [∀ i, TauCeti.SheafOfModules.IsInvertible
            (R := structureSheaf (Z (Fin.last r)).X.toSchPseudofunctor) (G i)]
          (e : Fin l → ℕ) (j0 : Fin l)
          (_h0 : ∀ d0, firstChernChowOperationIter (Z (Fin.last r)) (hZ (Fin.last r)) (G j0) (e j0) d0 = 0)
          (d0 : ℤ) (w : rationalChowGroup (Z (Fin.last r)).X d0),
          multiChernIter (Z (Fin.last r)) (hZ (Fin.last r)) G e d0 w = 0 := by
        intro l
        induction l with
        | zero => intro _ _ _ j0; exact j0.elim0
        | succ l ihl =>
          intro G hG e j0 h0 d0 w
          have : ∀ i : Fin l, TauCeti.SheafOfModules.IsInvertible
              (R := structureSheaf (Z (Fin.last r)).X.toSchPseudofunctor) (G i.castSucc) :=
            fun i => hG i.castSucc
          have : TauCeti.SheafOfModules.IsInvertible
              (R := structureSheaf (Z (Fin.last r)).X.toSchPseudofunctor) (G (Fin.last l)) :=
            hG (Fin.last l)
          change rationalChowReindex (X := (Z (Fin.last r)).X)
            (by rw [Fin.sum_univ_castSucc]; ring :
              d0 - (e (Fin.last l) : ℤ) - ∑ i : Fin l, (e i.castSucc : ℤ) =
                d0 - ∑ i : Fin (l + 1), (e i : ℤ))
            (multiChernIter (Z (Fin.last r)) (hZ (Fin.last r)) (fun i => G i.castSucc)
              (fun i => e i.castSucc) (d0 - (e (Fin.last l) : ℤ))
              (firstChernChowOperationIter (Z (Fin.last r)) (hZ (Fin.last r))
                (G (Fin.last l)) (e (Fin.last l)) d0 w)) = 0
          revert h0
          refine Fin.lastCases ?_ ?_ j0
          · intro hlast
            rw [hlast d0, LinearMap.zero_apply, map_zero, map_zero]
          · intro j0' hcast
            rw [ihl (fun i => G i.castSucc) (fun i => e i.castSucc) j0' hcast _ _, map_zero]
      have hupd_j : Function.update (fun l : Fin r => (k l : ℕ)) j ((k j : ℕ) + 1) j = n + 1 := by
        rw [Function.update_self, hkn]
      rw [hvan Hr (Function.update (fun l : Fin r => (k l : ℕ)) j ((k j : ℕ) + 1)) j
        (fun d0 => by rw [hupd_j]; exact hnilp j d0) _ _, map_zero]
    have hsplitR :
        ∑ k : Fin r → Fin (n + 1),
            rationalChowReindex (X := (Z (Fin.last r)).X)
              (by push_cast; ring :
                N - (r : ℤ) * ((n + 1 : ℕ) : ℤ) + (∑ l : Fin r, ((k l : ℕ) : ℤ)) +
                  ((r * n : ℕ) : ℤ) - (∑ l : Fin r, ((k l : ℕ) : ℤ)) = N - (r : ℤ))
              (multiChernIter (Z (Fin.last r)) (hZ (Fin.last r)) Hr (fun l => (k l : ℕ)) _
                (rationalChowFlatPullback (hZ (Fin.last r)) (hZ 0) (q (Fin.last r))
                  (hqFlat (Fin.last r)) (r * n) (hqDim (Fin.last r)) _
                  (gradedHAction (rationalChowGroup (Z 0).X) N j α k))) =
          ∑ k ∈ Finset.univ.filter (fun k : Fin r → Fin (n + 1) => 0 < (k j : ℕ)),
            rationalChowReindex (X := (Z (Fin.last r)).X)
              (by push_cast; ring :
                N - (r : ℤ) * ((n + 1 : ℕ) : ℤ) + (∑ l : Fin r, ((k l : ℕ) : ℤ)) +
                  ((r * n : ℕ) : ℤ) - (∑ l : Fin r, ((k l : ℕ) : ℤ)) = N - (r : ℤ))
              (multiChernIter (Z (Fin.last r)) (hZ (Fin.last r)) Hr (fun l => (k l : ℕ)) _
                (rationalChowFlatPullback (hZ (Fin.last r)) (hZ 0) (q (Fin.last r))
                  (hqFlat (Fin.last r)) (r * n) (hqDim (Fin.last r)) _
                  (gradedHAction (rationalChowGroup (Z 0).X) N j α k))) := by
      symm
      refine Finset.sum_subset (Finset.filter_subset _ _) fun k _ hk => ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt, Nat.le_zero] at hk
      rw [gradedHAction_apply_zero (rationalChowGroup (Z 0).X) N j α k hk,
        map_zero, map_zero, map_zero]
    rw [hsplitL, hsplitR]
    refine Finset.sum_nbij'
      (fun k => if h : (k j : ℕ) + 1 < n + 1 then Function.update k j ⟨(k j : ℕ) + 1, h⟩ else k)
      (fun k => if h : 0 < (k j : ℕ) then Function.update k j ⟨(k j : ℕ) - 1, by omega⟩ else k)
      ?_ ?_ ?_ ?_ ?_
    · intro k hk
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
      rw [dite_eq_left hk, Function.update_self]; dsimp only; omega
    · intro k hk
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
      rw [dite_eq_left hk, Function.update_self]; dsimp only; omega
    · intro k hk
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
      rw [dite_eq_left hk]
      have hpos : 0 < ((Function.update k j ⟨(k j : ℕ) + 1, hk⟩ j : Fin (n + 1)) : ℕ) := by
        rw [Function.update_self]; dsimp only; omega
      rw [dite_eq_left hpos, Function.update_idem]
      funext l
      by_cases hl : l = j
      · subst l; simp only [Function.update_self]; ext; dsimp only; omega
      · simp [Function.update_of_ne hl]
    · intro k hk
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
      rw [dite_eq_left hk]
      have hlt : ((Function.update k j ⟨(k j : ℕ) - 1, by omega⟩ j : Fin (n + 1)) : ℕ) + 1 < n + 1 := by
        rw [Function.update_self]; dsimp only; omega
      rw [dite_eq_left hlt, Function.update_idem]
      funext l
      by_cases hl : l = j
      · subst l; simp only [Function.update_self]; ext; dsimp only; omega
      · simp [Function.update_of_ne hl]
    · intro k hk
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
      rw [dite_eq_left hk]
      set k1 : Fin r → Fin (n + 1) := Function.update k j ⟨(k j : ℕ) + 1, hk⟩
      have hk1_pos : 0 < (k1 j : ℕ) := by simp only [k1, Function.update_self]; omega
      have hk1_pred : Function.update k1 j ⟨(k1 j : ℕ) - 1, by omega⟩ = k := by
        funext l
        by_cases hl : l = j
        · subst l; simp only [k1, Function.update_self]; ext; dsimp only; omega
        · simp [k1, Function.update_of_ne hl]
      have hk1_nat : (fun l : Fin r => (k1 l : ℕ)) =
          Function.update (fun l : Fin r => (k l : ℕ)) j ((k j : ℕ) + 1) := by
        funext l
        by_cases hl : l = j
        · subst l; simp [k1]
        · simp [k1, Function.update_of_ne hl]
      have hsum_k1 : ∑ l : Fin r, ((k1 l : ℕ) : ℤ) = (∑ l : Fin r, ((k l : ℕ) : ℤ)) + 1 := by
        have h1 := Finset.add_sum_erase (Finset.univ : Finset (Fin r))
          (fun l => ((k1 l : ℕ) : ℤ)) (Finset.mem_univ j)
        have h2 := Finset.add_sum_erase (Finset.univ : Finset (Fin r))
          (fun l => ((k l : ℕ) : ℤ)) (Finset.mem_univ j)
        have hs : ∑ l ∈ Finset.univ.erase j, ((k1 l : ℕ) : ℤ) =
            ∑ l ∈ Finset.univ.erase j, ((k l : ℕ) : ℤ) :=
          Finset.sum_congr rfl fun l hl => by
            simp [k1, Function.update_of_ne (Finset.ne_of_mem_erase hl)]
        rw [← h1, ← h2, hs]
        simp only [k1, Function.update_self]
        push_cast; ring
      have hdeg_pred : N - (r : ℤ) * ((n + 1 : ℕ) : ℤ) +
          (∑ l : Fin r, ((Function.update k1 j ⟨(k1 j : ℕ) - 1, by omega⟩ l : ℕ) : ℤ)) + 1 =
          N - (r : ℤ) * ((n + 1 : ℕ) : ℤ) + ∑ l : Fin r, ((k1 l : ℕ) : ℤ) := by
        rw [hk1_pred, hsum_k1]; ring
      rw [gradedHAction_apply_pos (rationalChowGroup (Z 0).X) N j α k1 hk1_pos hdeg_pred]
      have hα_eq :
          LinearEquiv.cast (R := ℚ) (M := rationalChowGroup (Z 0).X) hdeg_pred
              (α (Function.update k1 j ⟨(k1 j : ℕ) - 1, by omega⟩)) =
            rationalChowReindex (X := (Z 0).X)
              (by rw [hsum_k1]; ring :
                N - (r : ℤ) * ((n + 1 : ℕ) : ℤ) + (∑ l : Fin r, ((k l : ℕ) : ℤ)) + 1 =
                N - (r : ℤ) * ((n + 1 : ℕ) : ℤ) + ∑ l : Fin r, ((k1 l : ℕ) : ℤ)) (α k) := by
        have hdep : ∀ (a : Fin r → Fin (n + 1)) (ha : a = k)
            (hd : N - (r : ℤ) * ((n + 1 : ℕ) : ℤ) + (∑ l : Fin r, ((a l : ℕ) : ℤ)) + 1 =
              N - (r : ℤ) * ((n + 1 : ℕ) : ℤ) + ∑ l : Fin r, ((k1 l : ℕ) : ℤ)),
            LinearEquiv.cast (R := ℚ) (M := rationalChowGroup (Z 0).X) hd (α a) =
              rationalChowReindex (X := (Z 0).X)
                (by rw [← ha]; exact hd) (α k) := by
          intro a ha hd; subst ha; rw [rationalChowReindex_apply]; rfl
        exact hdep _ hk1_pred hdeg_pred
      rw [hα_eq]
      dsimp only [α']
      rw [firstChernChowOperation_reindex (Z (Fin.last r)) (hZ (Fin.last r)) (Hr j)
          (by push_cast; ring :
            N + 1 - (r : ℤ) * ((n + 1 : ℕ) : ℤ) + (∑ l : Fin r, ((k l : ℕ) : ℤ)) +
              ((r * n : ℕ) : ℤ) - (∑ l : Fin r, ((k l : ℕ) : ℤ)) = N + 1 - (r : ℤ))
          (by push_cast; ring :
            N + 1 - (r : ℤ) * ((n + 1 : ℕ) : ℤ) + (∑ l : Fin r, ((k l : ℕ) : ℤ)) +
              ((r * n : ℕ) : ℤ) - (∑ l : Fin r, ((k l : ℕ) : ℤ)) - 1 = N + 1 - (r : ℤ) - 1) _,
        rationalChowReindex_trans,
        hmulti_update_succ Hr (fun l => (k l : ℕ)) j _ _,
        rationalChowReindex_trans]
      rw [rationalChowFlatPullback_reindex (hZ (Fin.last r)) (hZ 0) (q (Fin.last r))
        (hqFlat (Fin.last r)) (r * n) (hqDim (Fin.last r)) _ (α k),
        rationalChowFlatPullback_reindex (hZ (Fin.last r)) (hZ 0) (q (Fin.last r))
          (hqFlat (Fin.last r)) (r * n) (hqDim (Fin.last r)) _ (α k),
        hmulti_reindex Hr _ _ _,
        hmulti_reindex Hr _ _ _,
        rationalChowReindex_trans, rationalChowReindex_trans,
        hmulti_congr Hr hk1_nat _ _,
        rationalChowReindex_trans]
  · -- Compatibility with `gradedCAction`
    intro L Lr _ _ hLiso N α α'
    dsimp only [Φ, iteratedProjectiveBundleFormulaMap]
    simp only [LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.proj_apply, map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [firstChernChowOperation_reindex (Z (Fin.last r)) (hZ (Fin.last r)) _
      (by push_cast; ring :
        N + 1 - (r : ℤ) * ((n + 1 : ℕ) : ℤ) + (∑ l : Fin r, ((k l : ℕ) : ℤ)) +
          ((r * n : ℕ) : ℤ) - (∑ l : Fin r, ((k l : ℕ) : ℤ)) = N + 1 - (r : ℤ))
      (by push_cast; ring :
        N + 1 - (r : ℤ) * ((n + 1 : ℕ) : ℤ) + (∑ l : Fin r, ((k l : ℕ) : ℤ)) +
          ((r * n : ℕ) : ℤ) - (∑ l : Fin r, ((k l : ℕ) : ℤ)) - 1 = N + 1 - (r : ℤ) - 1) _,
      rationalChowReindex_trans,
      hmulti_comm Hr (stackFiniteLocallyFree_toEtale Lr) (fun l => (k l : ℕ)) _ _,
      rationalChowReindex_trans]
    dsimp only [α']
    rw [rationalChowFlatPullback_reindex (hZ (Fin.last r)) (hZ 0) (q (Fin.last r))
      (hqFlat (Fin.last r)) (r * n) (hqDim (Fin.last r)) _ (α k),
      firstChernChowOperation_reindex (Z (Fin.last r)) (hZ (Fin.last r)) _
        (by omega :
          N - (r : ℤ) * ((n + 1 : ℕ) : ℤ) + (∑ l : Fin r, ((k l : ℕ) : ℤ)) + 1 + ((r * n : ℕ) : ℤ) =
          N + 1 - (r : ℤ) * ((n + 1 : ℕ) : ℤ) + (∑ l : Fin r, ((k l : ℕ) : ℤ)) + ((r * n : ℕ) : ℤ))
        (by omega :
          N - (r : ℤ) * ((n + 1 : ℕ) : ℤ) + (∑ l : Fin r, ((k l : ℕ) : ℤ)) + 1 + ((r * n : ℕ) : ℤ) - 1 =
          N + 1 - (r : ℤ) * ((n + 1 : ℕ) : ℤ) + (∑ l : Fin r, ((k l : ℕ) : ℤ)) + ((r * n : ℕ) : ℤ) - 1) _,
      hmulti_reindex Hr (fun l => (k l : ℕ)) _ _,
      rationalChowReindex_trans]
    have hfp := firstChernChowOperation_flatPullback_reindex (hZ (Fin.last r)) (hZ 0)
      (q (Fin.last r)) (hqFlat (Fin.last r)) (r * n) (hqDim (Fin.last r)) L Lr hLiso
      (by omega : N - (r : ℤ) * ((n + 1 : ℕ) : ℤ) + (∑ l : Fin r, ((k l : ℕ) : ℤ)) + 1 +
          ((r * n : ℕ) : ℤ) - 1 =
        N - (r : ℤ) * ((n + 1 : ℕ) : ℤ) + (∑ l : Fin r, ((k l : ℕ) : ℤ)) + ((r * n : ℕ) : ℤ))
      (by omega : N - (r : ℤ) * ((n + 1 : ℕ) : ℤ) + (∑ l : Fin r, ((k l : ℕ) : ℤ)) + 1 - 1 +
          ((r * n : ℕ) : ℤ) =
        N - (r : ℤ) * ((n + 1 : ℕ) : ℤ) + (∑ l : Fin r, ((k l : ℕ) : ℤ)) + ((r * n : ℕ) : ℤ))
      (α k)
    have hfp' :
        firstChernChowOperation (Z (Fin.last r)) (hZ (Fin.last r))
            (stackFiniteLocallyFree_toEtale Lr)
            (N - (r : ℤ) * ((n + 1 : ℕ) : ℤ) + (∑ l : Fin r, ((k l : ℕ) : ℤ)) + 1 +
              ((r * n : ℕ) : ℤ))
            (rationalChowFlatPullback (hZ (Fin.last r)) (hZ 0) (q (Fin.last r))
              (hqFlat (Fin.last r)) (r * n) (hqDim (Fin.last r)) _ (α k)) =
          rationalChowReindex (X := (Z (Fin.last r)).X)
            (by omega :
              N - (r : ℤ) * ((n + 1 : ℕ) : ℤ) + (∑ l : Fin r, ((k l : ℕ) : ℤ)) + 1 - 1 +
                ((r * n : ℕ) : ℤ) =
              N - (r : ℤ) * ((n + 1 : ℕ) : ℤ) + (∑ l : Fin r, ((k l : ℕ) : ℤ)) + 1 +
                ((r * n : ℕ) : ℤ) - 1)
            (rationalChowFlatPullback (hZ (Fin.last r)) (hZ 0) (q (Fin.last r))
              (hqFlat (Fin.last r)) (r * n) (hqDim (Fin.last r)) _
              (firstChernChowOperation (Z 0) (hZ 0) (stackFiniteLocallyFree_toEtale L) _ (α k))) := by
      have hback := congrArg (rationalChowReindex (X := (Z (Fin.last r)).X)
        (by omega :
          N - (r : ℤ) * ((n + 1 : ℕ) : ℤ) + (∑ l : Fin r, ((k l : ℕ) : ℤ)) + ((r * n : ℕ) : ℤ) =
          N - (r : ℤ) * ((n + 1 : ℕ) : ℤ) + (∑ l : Fin r, ((k l : ℕ) : ℤ)) + 1 +
            ((r * n : ℕ) : ℤ) - 1)) hfp
      rw [rationalChowReindex_trans, rationalChowReindex_rfl, rationalChowReindex_trans] at hback
      exact hback
    rw [hfp', hmulti_reindex Hr (fun l => (k l : ℕ)) _ _,
      rationalChowReindex_trans]
    rw [gradedCAction_apply]
    have hcast_eq :
        LinearEquiv.cast (R := ℚ) (M := rationalChowGroup (Z 0).X)
            (add_sub_cancel_right
              (N - (r : ℤ) * ((n + 1 : ℕ) : ℤ) + ∑ l : Fin r, ((k l : ℕ) : ℤ)) 1)
            (firstChernChowOperation (Z 0) (hZ 0) (stackFiniteLocallyFree_toEtale L) _ (α k)) =
          rationalChowReindex (X := (Z 0).X)
            (add_sub_cancel_right
              (N - (r : ℤ) * ((n + 1 : ℕ) : ℤ) + ∑ l : Fin r, ((k l : ℕ) : ℤ)) 1)
            (firstChernChowOperation (Z 0) (hZ 0) (stackFiniteLocallyFree_toEtale L) _ (α k)) := by
      rw [rationalChowReindex_apply]; rfl
    rw [hcast_eq,
      rationalChowFlatPullback_reindex (hZ (Fin.last r)) (hZ 0) (q (Fin.last r))
        (hqFlat (Fin.last r)) (r * n) (hqDim (Fin.last r)) _ _,
      hmulti_reindex Hr (fun l => (k l : ℕ)) _ _,
      rationalChowReindex_trans]

end IteratedProjectiveBundle

end HodgeAtoms.Stack
