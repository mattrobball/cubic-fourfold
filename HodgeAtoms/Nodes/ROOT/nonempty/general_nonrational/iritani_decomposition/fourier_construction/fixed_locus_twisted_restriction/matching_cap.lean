module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».qrr_flow.grr.index_projection
public import HodgeAtoms.Nodes.«def».qrr_flow.grr.boundary_cycle
import HodgeAtoms.Nodes.«def».qrr_flow.grr.match_character
import HodgeAtoms.Nodes.«def».qrr_flow.grr.match_product
import HodgeAtoms.Nodes.«def».qrr_flow.grr.section_character
import HodgeAtoms.Nodes.«def».qrr_flow.symmetry
import HodgeAtoms.Nodes.«def».dm_stack_chern_character.chern_operation_total_commute
import HodgeAtoms.Nodes.Concepts.clopen_chern_refinement
import HodgeAtoms.Nodes.«def».chow.refined_gysin_segre.chern_operations
import HodgeAtoms.Nodes.Concepts.«7dcdcaef37fa559be7817076».trivial_action_euler.twist_iter
import HodgeAtoms.Nodes.«def».chow.virtual_localization.localized_top_chern_cap_biprod.chern_cap_iso
public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans Classical

namespace HodgeAtoms

open Stack

set_option backward.isDefEq.respectTransparency false

local notation "CH[" X "]" => DirectSum ℤ (fun m => rationalChowGroup (StackOver.X X) m)

theorem bigJFixed_matched_chern {X P W T : StackOver (Spec (.of ℂ))}
    (hX : IsSeparatedDMFiniteType X) (hP : IsSeparatedDMFiniteType P) (x : StackOver.Hom P X)
    (hW : IsSeparatedDMFiniteType W) (hT : IsSeparatedDMFiniteType T)
    (ι : StackOver.Hom W T) (test : StackOver.Hom P T) (d : ℕ)
    (reg : IsStackRegularClosedImmersionOfCodimension d ι.left)
    (E : StackFiniteLocallyFreeModule X.X) (r : ℕ) (hr : ∀ z t, (E.pullback z).rank t = r)
    (σ : ℤ → ℤ)
    (A : ∀ m, rationalChowGroup X.X m →ₗ[ℚ] rationalChowGroup P.X (σ m))
    (hc : ∀ (m : ℤ) (z : rationalChowGroup X.X m) (j : ℕ),
      DirectSum.lof ℚ ℤ _ _ (chernOperationsDMStacks P hP
        (stackFiniteLocallyFree_pullback x.left E) r
        (stackFiniteLocallyFree_pullback_rank x.left E r hr) j _ (A m z)) =
      DirectSum.lof ℚ ℤ _ _ (A _ (chernOperationsDMStacks X hX E r hr j m z)))
    (m : ℤ) (z : rationalChowGroup X.X m) (k : ℕ) :
  let Q := StackOver.twoFibreProduct test ι
  let hQ := twoFibreProduct_dmFiniteType hW hT hP ι test
  let u := StackOver.twoFibreProductFst test ι
  let f : StackOver.Hom Q X := show Q.toOver ⟶ X.toOver from u ≫ x
  let B := fun n => (refinedGysin hW hT hP ι test d reg (σ n)).comp (A n)
  DirectSum.lof ℚ ℤ _ _ (chernOperationsDMStacks Q hQ (stackFiniteLocallyFree_pullback f.left E)
      r (stackFiniteLocallyFree_pullback_rank f.left E r hr) k _ (B m z)) =
    DirectSum.lof ℚ ℤ _ _ (B _ (chernOperationsDMStacks X hX E r hr k m z)) := by
  intro Q hQ u f B
  let G := stackFiniteLocallyFree_pullback x.left E
  have hG := stackFiniteLocallyFree_pullback_rank x.left E r hr
  let H := stackFiniteLocallyFree_pullback u.left G
  have hH := stackFiniteLocallyFree_pullback_rank u.left G r hG
  let R : CH[P] →ₗ[ℚ] CH[Q] := DirectSum.toModule ℚ ℤ _ fun n =>
    (DirectSum.lof ℚ ℤ _ _).comp (refinedGysin hW hT hP ι test d reg n)
  have hR (i : ℤ) (w : rationalChowGroup P.X i) :
      R (DirectSum.lof ℚ ℤ _ _ w) =
        DirectSum.lof ℚ ℤ _ _ (refinedGysin hW hT hP ι test d reg i w) :=
    DirectSum.toModule_lof ℚ (φ := fun n =>
      (DirectSum.lof ℚ ℤ _ _).comp (refinedGysin hW hT hP ι test d reg n)) i w
  have hd : σ m - d - k = σ m - k - d := by omega
  have ht := LinearMap.congr_fun (refinedGysin_chernOperations hW hT hP ι test d reg
    hQ G r hG hH k (σ m) hd) (A m z)
  have eq := congrArg R (hc m z k)
  rw [hR, hR] at eq
  obtain ⟨iso⟩ := qrrFlowGRRBundleComp hQ.1 hP.1 hX.1 u.left x.left f.left rfl E
  rw [← chernOperationsDMStacks_eq_of_toEtale_iso Q hQ H
    (stackFiniteLocallyFree_pullback f.left E) r hH
    (stackFiniteLocallyFree_pullback_rank f.left E r hr) iso k]
  exact (lof_rationalChowReindex hd _).symm.trans
    ((congrArg (DirectSum.lof ℚ ℤ _ _) ht).trans eq)

theorem bigJFixed_match_cap_left {X B P W T : StackOver (Spec (.of ℂ))}
    (hX : IsSeparatedDMFiniteType X) (hB : IsSeparatedDMFiniteType B)
    (hP : IsSeparatedDMFiniteType P) (x : StackOver.Hom P X) (y : StackOver.Hom P B)
    (prod : IsTwoCartesian x.left y.left X.toBase B.toBase)
    (hW : IsSeparatedDMFiniteType W) (hT : IsSeparatedDMFiniteType T)
    (ι : StackOver.Hom W T) (test : StackOver.Hom P T) (d : ℕ)
    (reg : IsStackRegularClosedImmersionOfCodimension d ι.left)
    (a b : ℤ) (α : rationalChowGroup X.X a) (η : rationalChowGroup B.X b) (k : ℕ)
    (E : StackFiniteLocallyFreeModule X.X) (r : ℕ) (hr : ∀ z t, (E.pullback z).rank t = r) :
  let Q := StackOver.twoFibreProduct test ι
  let hQ := twoFibreProduct_dmFiniteType hW hT hP ι test
  let u := StackOver.twoFibreProductFst test ι
  let f : StackOver.Hom Q X := show Q.toOver ⟶ X.toOver from u ≫ x
  let A := refinedGysin hW hT hP ι test d reg (a+b)
    ((bigJFixed_chow_product hX hB hP x y prod a b).exists.choose α η)
  DirectSum.lof ℚ ℤ _ _ (chernOperationsDMStacks Q hQ (stackFiniteLocallyFree_pullback f.left E)
      r (stackFiniteLocallyFree_pullback_rank f.left E r hr) k _ A) =
    DirectSum.lof ℚ ℤ _ _ (refinedGysin hW hT hP ι test d reg _
      ((bigJFixed_chow_product hX hB hP x y prod (a-k) b).exists.choose
        (chernOperationsDMStacks X hX E r hr k a α) η)) := by
  exact bigJFixed_matched_chern hX hP x hW hT ι test d reg E r hr
    (fun n => n+b)
    (fun n => (bigJFixed_chow_product hX hB hP x y prod n b).exists.choose.flip η)
    (fun n z j => qrrProductChernLeft hX hB hP x y prod n b z η j E r hr) a α k

theorem bigJFixed_match_cap_right {X B P W T : StackOver (Spec (.of ℂ))}
    (hX : IsSeparatedDMFiniteType X) (hB : IsSeparatedDMFiniteType B)
    (hP : IsSeparatedDMFiniteType P) (x : StackOver.Hom P X) (y : StackOver.Hom P B)
    (prod : IsTwoCartesian x.left y.left X.toBase B.toBase)
    (hW : IsSeparatedDMFiniteType W) (hT : IsSeparatedDMFiniteType T)
    (ι : StackOver.Hom W T) (test : StackOver.Hom P T) (d : ℕ)
    (reg : IsStackRegularClosedImmersionOfCodimension d ι.left)
    (a b : ℤ) (α : rationalChowGroup X.X a) (η : rationalChowGroup B.X b) (k : ℕ)
    (E : StackFiniteLocallyFreeModule B.X) (r : ℕ) (hr : ∀ z t, (E.pullback z).rank t = r) :
  let Q := StackOver.twoFibreProduct test ι
  let hQ := twoFibreProduct_dmFiniteType hW hT hP ι test
  let u := StackOver.twoFibreProductFst test ι
  let f : StackOver.Hom Q B := show Q.toOver ⟶ B.toOver from u ≫ y
  let A := refinedGysin hW hT hP ι test d reg (a+b)
    ((bigJFixed_chow_product hX hB hP x y prod a b).exists.choose α η)
  DirectSum.lof ℚ ℤ _ _ (chernOperationsDMStacks Q hQ (stackFiniteLocallyFree_pullback f.left E)
      r (stackFiniteLocallyFree_pullback_rank f.left E r hr) k _ A) =
    DirectSum.lof ℚ ℤ _ _ (refinedGysin hW hT hP ι test d reg _
      ((bigJFixed_chow_product hX hB hP x y prod a (b-k)).exists.choose
        α (chernOperationsDMStacks B hB E r hr k b η))) := by
  exact bigJFixed_matched_chern hB hP y hW hT ι test d reg E r hr
    (fun n => a+n)
    (fun n => (bigJFixed_chow_product hX hB hP x y prod a n).exists.choose α)
    (fun n z j => qrrProductChernRight hX hB hP x y prod a n α z j E r hr) b η k

end HodgeAtoms
