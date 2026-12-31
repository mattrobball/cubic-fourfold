module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.stable_map_equivariant_two_term_resolution.same_quotient
public import StacksFrontier.AlgebraicGeometry.Recovery27.Presentation
import StacksFrontier.AlgebraicGeometry.Chow.ChernClassDerived.TensorTotalComplex

public section
universe u
open CategoryTheory Limits AlgebraicGeometry
open Stacks.AlgebraicGeometry.Grassmannian

namespace HodgeAtoms.Stack

/-- The free module with basis `I` on `X`. -/
local notation3 "fr[" X ", " I "]" => SheafOfModules.free (R := Scheme.ringCatSheaf X) I

/-- A finite family of quotients of free modules gives a quotient of one free module onto the
direct sum. If two pullbacks of the sum agree, so do the two pullbacks of each member. -/
theorem exists_biproduct_quotient {H : Scheme.{u}} {J : Type} [Fintype J] {I : J → Type u}
    {E : J → H.Modules} (π : ∀ j, fr[H, I j] ⟶ E j) (hπ : ∀ j, Epi (π j)) {K : Type u}
    (e : (Σ j, I j) ≃ K) :
    ∃ ρ : fr[H, K] ⟶ (⨁ E : H.Modules), Epi ρ ∧
      ∀ ⦃T : Scheme.{u}⦄ (a b : T ⟶ H), SameQuotient a b ρ → ∀ j, SameQuotient a b (π j) := by
  classical
  let F : (Σ j, I j) → SheafOfModules.sections (⨁ E : H.Modules) := fun p =>
    SheafOfModules.freeHomEquiv _ (π p.1 ≫ biproduct.ι E p.1) p.2
  let ρ : fr[H, K] ⟶ (⨁ E : H.Modules) :=
    (SheafOfModules.freeHomEquiv _).symm fun x => F (e.symm x)
  have key : ∀ {M : SheafOfModules.{u} H.ringCatSheaf} {I' : Type u} (f : I' → K)
      (k : fr[H, K] ⟶ M) (i : I'), M.freeHomEquiv (SheafOfModules.freeMap f ≫ k) i =
        M.freeHomEquiv k (f i) := fun f k i => by
    rw [SheafOfModules.freeHomEquiv_comp_apply, SheafOfModules.freeHomEquiv_freeMap]
    rfl
  have hσ : ∀ j, SheafOfModules.freeMap (R := Scheme.ringCatSheaf H) (fun i => e ⟨j, i⟩) ≫ ρ =
      π j ≫ biproduct.ι E j := by
    intro j
    refine (SheafOfModules.freeHomEquiv _).injective (funext fun i => ?_)
    refine (key _ ρ i).trans ?_
    refine Eq.trans (congrFun ((SheafOfModules.freeHomEquiv _).apply_symm_apply _) (e ⟨j, i⟩)) ?_
    exact congrArg F (e.symm_apply_apply ⟨j, i⟩)
  have hρ : @Epi H.Modules _ _ _ ρ := ⟨fun {Z} f g h => biproduct.hom_ext' _ _ fun j => by
    have h1 : ∀ k : (⨁ E : H.Modules) ⟶ Z, π j ≫ biproduct.ι E j ≫ k =
        SheafOfModules.freeMap (R := Scheme.ringCatSheaf H) (fun i => e ⟨j, i⟩) ≫ ρ ≫ k :=
      fun k => (Category.assoc _ _ _).symm.trans
        ((congrArg (fun m => m ≫ k) (hσ j).symm).trans (Category.assoc _ _ _))
    have : @Epi H.Modules _ _ _ (π j) := hπ j
    exact (cancel_epi (π j)).mp ((h1 f).trans ((congrArg _ h).trans (h1 g).symm))⟩
  refine ⟨ρ, hρ, fun T a b hs j => ?_⟩
  have := hπ j
  exact hs.summand (π j) _ (biproduct.ι E j) (biproduct.π E j) (biproduct.ι_π_self E j) (hσ j)

/-- A finite family of quotients of finite free modules, each finite locally free of a given rank,
gives a quotient presentation whose module is the direct sum. If two pullbacks of the presentation
agree, so do the two pullbacks of each member. -/
theorem exists_quotientPresentation_biproduct {H : Scheme.{u}} {J : Type} [Fintype J] (N : J → ℕ)
    {E : J → H.Modules} (r : J → ℕ) (hr : ∀ j, r j ≤ N j)
    (π : ∀ j, fr[H, ULift.{u} (Fin (N j))] ⟶ E j) (hπ : ∀ j, Epi (π j))
    (hE : ∀ j, Stacks.AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFreeOfRank.{u, u, u}
      (R := H.ringCatSheaf) (E j) (r j)) :
    ∃ (k n : ℕ) (q : QuotientPresentation H k n), Nonempty (q.target ≅ (⨁ E : H.Modules)) ∧
      ∀ ⦃T : Scheme.{u}⦄ (a b : T ⟶ H), SameQuotient a b q.map → ∀ j, SameQuotient a b (π j) := by
  classical
  let e : (Σ j, ULift.{u} (Fin (N j))) ≃ ULift.{u} (Fin (∑ j, N j)) :=
    (Fintype.equivFinOfCardEq (by simp)).trans Equiv.ulift.symm
  obtain ⟨ρ, hρ, h⟩ := exists_biproduct_quotient π hπ e
  have hsum : ∑ j, r j ≤ ∑ j, N j := Finset.sum_le_sum fun j _ => hr j
  have hrank : ∑ j, N j - (∑ j, N j - ∑ j, r j) = ∑ j, r j := by omega
  exact ⟨∑ j, N j - ∑ j, r j, ∑ j, N j,
    ⟨⨁ E, ρ, hρ, hrank.symm ▸ Stacks.Chow.isFiniteLocallyFreeOfRank_biproduct _ rfl E r hE⟩,
    ⟨Iso.refl _⟩, h⟩

end HodgeAtoms.Stack
