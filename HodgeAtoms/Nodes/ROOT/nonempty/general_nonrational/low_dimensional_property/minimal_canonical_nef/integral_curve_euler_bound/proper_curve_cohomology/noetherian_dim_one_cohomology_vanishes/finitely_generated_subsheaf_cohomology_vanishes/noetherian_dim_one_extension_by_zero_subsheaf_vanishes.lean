module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Sites.SheafCohomology.ExactSequences
public import Mathlib.Topology.KrullDimension
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.low_dimensional_property.minimal_canonical_nef.integral_curve_euler_bound.proper_curve_cohomology.noetherian_dim_one_cohomology_vanishes.irreducible_extension_by_zero_subsheaf_vanishing
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.low_dimensional_property.minimal_canonical_nef.integral_curve_euler_bound.proper_curve_cohomology.noetherian_dim_one_cohomology_vanishes.finitely_generated_subsheaf_cohomology_vanishes.noetherian_dim_one_extension_by_zero_subsheaf_vanishes.noetherian_dim_one_irreducible_support_reduction

public section

open CategoryTheory TopCat TopologicalSpace

universe u

namespace HodgeAtoms

@[blueprint "ROOT.nonempty.general_nonrational.low_dimensional_property.minimal_canonical_nef.integral_curve_euler_bound.proper_curve_cohomology.noetherian_dim_one_cohomology_vanishes.finitely_generated_subsheaf_cohomology_vanishes.noetherian_dim_one_extension_by_zero_subsheaf_vanishes"]
theorem noetherian_dim_one_extension_by_zero_subsheaf_vanishes
    {T : TopCat.{u}} [NoetherianSpace T]
    (hdim : topologicalKrullDim T ≤ 1)
    (U : TopologicalSpace.Opens T)
    (R : T.Sheaf AddCommGrpCat.{u})
    (m : R ⟶ integerExtensionByZero U) [Mono m]
    (p : ℕ) (hp : 2 ≤ p) :
    Subsingleton (CategoryTheory.Sheaf.H R p) := by
  classical
  have key : ∀ (Z : Closeds T) (X : TopCat.{u}) (f : X → T),
      Topology.IsClosedEmbedding f → Set.range f = (Z : Set T) →
      ∀ (V : Opens X) (S : X.Sheaf AddCommGrpCat.{u})
        (n : S ⟶ integerExtensionByZero V) [Mono n],
        Subsingleton (CategoryTheory.Sheaf.H S p) := by
    intro Z
    induction Z using WellFoundedLT.induction with
    | ind Z ih =>
      intro X f hf hrange V S n _
      have : NoetherianSpace X := hf.isInducing.noetherianSpace
      have hdimX : topologicalKrullDim X ≤ 1 :=
        (hf.isInducing.topologicalKrullDim_le).trans hdim
      by_cases hcomp : ∃ C₁ C₂ : Set X,
          C₁ ∈ irreducibleComponents X ∧ C₂ ∈ irreducibleComponents X ∧ C₁ ≠ C₂
      · refine noetherian_dim_one_irreducible_support_reduction hdimX hcomp V S n p hp ?_
        intro D hD hDproper i U_D S' mD _
        have hlt : (⟨f '' D, hf.isClosedMap _ hD⟩ : Closeds T) < Z := by
          rw [← SetLike.coe_ssubset_coe]
          change f '' D ⊂ (Z : Set T)
          rw [← hrange]
          refine ⟨Set.image_subset_range f D, fun hsub => hDproper ?_⟩
          refine Set.eq_univ_of_forall fun x => ?_
          obtain ⟨y, hy, hxy⟩ := hsub ⟨x, rfl⟩
          exact hf.injective hxy ▸ hy
        exact ih _ hlt (TopCat.of D) (f ∘ Subtype.val)
          (hf.comp hD.isClosedEmbedding_subtypeVal)
          (by simp [Set.range_comp]) U_D S' mD
      · rcases isEmpty_or_nonempty X with hX | hX
        · have hzero : Limits.IsZero S := by
            rw [Limits.IsZero.iff_id_eq_zero]
            apply CategoryTheory.Sheaf.hom_ext
            ext W s
            apply TopCat.Presheaf.section_ext S W.unop _ _
            intro x
            exact isEmptyElim x
          exact CategoryTheory.Sheaf.subsingleton_H_of_isZero hzero p
        · have : IrreducibleSpace X := by
            obtain ⟨x⟩ := hX
            have huniv : irreducibleComponent x = Set.univ := by
              refine Set.eq_univ_of_forall fun y => ?_
              have hEq : irreducibleComponent y = irreducibleComponent x := by
                by_contra hne
                exact hcomp ⟨_, _, irreducibleComponent_mem_irreducibleComponents y,
                  irreducibleComponent_mem_irreducibleComponents x, hne⟩
              exact hEq ▸ mem_irreducibleComponent
            have hirr : IsIrreducible (Set.univ : Set X) :=
              huniv ▸ isIrreducible_irreducibleComponent
            exact { isPreirreducible_univ := hirr.2, toNonempty := ⟨x⟩ }
          exact irreducible_extension_by_zero_subsheaf_vanishing X hdimX V S n p hp
  exact key ⊤ T id Topology.IsClosedEmbedding.id (by simp) U R m

end HodgeAtoms
