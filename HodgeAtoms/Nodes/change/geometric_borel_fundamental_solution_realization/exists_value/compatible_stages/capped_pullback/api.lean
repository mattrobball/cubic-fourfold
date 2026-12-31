module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.borel_marking_symmetry.value_perm.api
public import HodgeAtoms.Nodes.«def».chow.deformation_specialization_exists_public.rationalChowReindex.api
import all HodgeAtoms.Nodes.«def».iritani.borel_marking_symmetry.value_perm.api

public section

open AlgebraicGeometry CategoryTheory HodgeAtoms.Stack

namespace HodgeAtoms

local notation "S" => Spec (CommRingCat.of ℂ)

/-- Transport equality of flat pullbacks of the virtual classes through the whole
cotangent word and orient it for proper base change at specified cycle dimensions. -/
theorem stageCappedCycle_flatPullback
    {C C' : Type*} {n s t b b' : ℕ} {Y Y' B B' : TopCat}
    (A : FiniteBorelDescendantStage C n s b Y B)
    (A' : FiniteBorelDescendantStage C' n t b' Y' B')
    (a : C) (a' : C') (k : Fin n → ℕ)
    {W : StackOver S} (hW : IsSeparatedDMFiniteType W)
    (e e' : ℕ)
    (f : StackOver.Hom W (A.M a)) (hf : IsFlatMorphismDMStacks f.left)
    (hd : IsPureRelativeDimensionDMStacks f.left e)
    (f' : StackOver.Hom W (A'.M a')) (hf' : IsFlatMorphismDMStacks f'.left)
    (hd' : IsPureRelativeDimensionDMStacks f'.left e') :
    let F := rationalChowFlatPullback hW (A.hM a) f hf e hd
    let G := rationalChowFlatPullback hW (A'.hM a') f' hf' e' hd'
    ∀ (hi : A.v a + s + e = A'.v a' + t + e'),
    rationalChowReindex hi (F _ ((Equiv.ofBijective _ (A.homotopy a)).symm (A.cone a))) =
      G _ ((Equiv.ofBijective _ (A'.homotopy a')).symm (A'.cone a')) →
    (∀ (i : Fin n) (j j' : ℤ) (x : rationalChowGroup (A.M a).X j)
        (x' : rationalChowGroup (A'.M a').X j')
        (h : j + e = j' + e') (h' : j - 1 + e = j' - 1 + e'),
      rationalChowReindex h (F j x) = G j' x' →
      rationalChowReindex h' (F _ (A.psi a i j x)) = G _ (A'.psi a' i j' x')) →
    ∀ (r r' : ℤ) (hr : (stageCappedCycle A a k).1 = r)
      (hr' : (stageCappedCycle A' a' k).1 = r') (h : r' + e' = r + e),
      rationalChowReindex h (G r' (hr' ▸ (stageCappedCycle A' a' k).2)) =
        F r (hr ▸ (stageCappedCycle A a k).2) := by
  intro F G hi hinit step
  let L := fun (z : Σ j, rationalChowGroup (A.M a).X j) (i : Fin n) =>
    (⟨z.1 - 1, A.psi a i z.1 z.2⟩ : Σ j, rationalChowGroup (A.M a).X j)
  let R := fun (z : Σ j, rationalChowGroup (A'.M a').X j) (i : Fin n) =>
    (⟨z.1 - 1, A'.psi a' i z.1 z.2⟩ : Σ j, rationalChowGroup (A'.M a').X j)
  have aux (l : List (Fin n)) (z : Σ j, rationalChowGroup (A.M a).X j)
      (w : Σ j, rationalChowGroup (A'.M a').X j)
      (h : z.1 + e = w.1 + e') (hz : rationalChowReindex h (F _ z.2) = G _ w.2) :
      ∀ (r r' : ℤ) (hr : (l.foldl L z).1 = r) (hr' : (l.foldl R w).1 = r')
        (he : r' + e' = r + e),
        rationalChowReindex he (G r' (hr' ▸ (l.foldl R w).2)) =
          F r (hr ▸ (l.foldl L z).2) := by
    induction l generalizing z w with
    | nil =>
      intro r r' hr hr' he
      subst r r'
      change rationalChowReindex h.symm (G _ w.2) = F _ z.2
      rw [← hz, rationalChowReindex_trans, rationalChowReindex_rfl]
    | cons i l ih =>
      have he : z.1 - 1 + e = w.1 - 1 + e' := by omega
      exact ih (L z i) (R w i) he (step i _ _ z.2 w.2 h he hz)
  exact aux (List.ofFn fun i : Fin n => List.replicate (k i) i).flatten
    ⟨_, (Equiv.ofBijective _ (A.homotopy a)).symm (A.cone a)⟩
    ⟨_, (Equiv.ofBijective _ (A'.homotopy a')).symm (A'.cone a')⟩ hi hinit

end HodgeAtoms
