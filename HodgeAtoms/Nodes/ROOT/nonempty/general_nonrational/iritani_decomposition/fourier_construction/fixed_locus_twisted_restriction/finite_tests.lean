module
public import Mathlib.AlgebraicGeometry.Noetherian
public import Mathlib.AlgebraicGeometry.Morphisms.Separated
public import TauCeti.GroupTheory.LocallyFinite
import StacksFrontier.AlgebraicGeometry.FormalGeometry.CompletionProper.Devissage
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.scheme_fixed_locus.fixed_point_functor

public section
open AlgebraicGeometry CategoryTheory
namespace HodgeAtoms

/-- Finitely many translations suffice to test invariance on a
Noetherian separated target, uniformly on arbitrary test schemes.
In a locally finite group the tests can form a finite subgroup. -/
theorem bigJFixed_finite_tests {S : Scheme.{0}} (Y : Over S)
    [IsNoetherian Y.left] [IsSeparated Y.hom]
    {G : Type*} [Group G] [TauCeti.Group.IsLocallyFinite G] (τ : G → (Y ⟶ Y)) :
    ∃ H : Subgroup G, Finite H ∧ ∀ (U : Over S) (f : U ⟶ Y),
      (∀ h : H, f ≫ τ h = f) → ∀ g : G, f ≫ τ g = f := by
  classical
  let I := fun g => (Limits.equalizer.ι (τ g) (𝟙 Y)).left.ker
  let J := fun s : Finset G => ⨆ g ∈ s, I g
  have : WellFoundedGT Y.left.IdealSheafData :=
    Stacks.AlgebraicGeometry.Scheme.IdealSheafData.wellFoundedGT_of_isNoetherian _
  obtain ⟨_,⟨s,rfl⟩,maxi⟩ := exists_maximal_of_wellFoundedGT
    (fun A => A ∈ Set.range J) ⟨J ∅,∅,rfl⟩
  let H := Subgroup.closure (s : Set G)
  refine ⟨H,TauCeti.Group.IsLocallyFinite.finite_closure _ s.finite_toSet,?_⟩
  intro U f h g
  have le : J s ≤ J (insert g s) := by
    exact iSup₂_le fun x hx => le_iSup₂_of_le x (Finset.mem_insert_of_mem hx) le_rfl
  have hi : I g ≤ J s :=
    (le_iSup₂_of_le g (Finset.mem_insert_self g s) le_rfl : I g ≤ J (insert g s)).trans
      (maxi ⟨insert g s,rfl⟩ le)
  have hf : J s ≤ f.left.ker := by
    refine iSup₂_le fun x hx => ?_
    have he : f ≫ τ x = f ≫ 𝟙 Y :=
      (h ⟨x,Subgroup.subset_closure hx⟩).trans (Category.comp_id _).symm
    have eq := congrArg Over.Hom.left (Limits.equalizer.lift_ι f he)
    rw [← eq]
    exact Scheme.Hom.le_ker_comp _ _
  let l := IsClosedImmersion.lift (Limits.equalizer.ι (τ g) (𝟙 Y)).left f.left (hi.trans hf)
  have hl : l ≫ (Limits.equalizer.ι (τ g) (𝟙 Y)).left = f.left :=
    IsClosedImmersion.lift_fac _ _ _
  apply Over.OverMorphism.ext
  change f.left ≫ (τ g).left = f.left
  rw [← hl, Category.assoc, ← Over.comp_left, Limits.equalizer.condition,
    Over.comp_left, Over.id_left, Category.comp_id]
end HodgeAtoms
