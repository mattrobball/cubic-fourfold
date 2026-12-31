module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.piecewise_bf_gluing
public import HodgeAtoms.Nodes.Concepts.behrend_fantechi_virtual_class
public import HodgeAtoms.Nodes.Concepts.behrend_fantechi_virtual_class_presentation_independence
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_open_restriction
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_open_restriction_cone_witness
public import HodgeAtoms.Nodes.Concepts.dm_cotangent_identity_square_iso
import HodgeAtoms.Nodes.Concepts.piecewise_bf_pullback_theory
import HodgeAtoms.Nodes.Concepts.piecewise_bf_rank_eq
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.rational_stack_chow_empty
import HodgeAtoms.Nodes.def.chow.deformation_specialization_exists_public.rationalChowReindex.api
import HodgeAtoms.Nodes.def.chow.refined_gysin_segre.degree_transport

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Opposite
open scoped Bicategory Pseudofunctor.StrongTrans BigOperators

namespace HodgeAtoms.Stack

local notation "DM" X => IsDeligneMumford (StackOver.X X) ∧
  dmFiniteTypeProperStacks.IsSeparatedStack X ∧ dmFiniteTypeProperStacks.IsFiniteTypeStack X

attribute [local instance] smallEtaleHasDerivedCategory

section local_classes
variable {K : Type} [Field K] {W P₁ P₂ B : StackOver (Spec (CommRingCat.of K))} {b : ℤ}
  (hW : DM W) (hB : SmoothAlgebraicStackOfDimension B b)

theorem restricted_bf_classes_agree (hP₁ : DM P₁) (hP₂ : DM P₂)
    (j₁ : StackOver.Hom W P₁)
    (hj₁ : representableOpenImmersion P₁.X.toSchPseudofunctor W.X.toSchPseudofunctor j₁.left)
    (j₂ : StackOver.Hom W P₂)
    (hj₂ : representableOpenImmersion P₂.X.toSchPseudofunctor W.X.toSchPseudofunctor j₂.left)
    (p₁ : StackOver.Hom P₁ B) (p₂ : StackOver.Hom P₂ B)
    (E₁ : RelativePerfectObstructionTheory p₁.left hP₁.1 hB.1)
    (E₂ : RelativePerfectObstructionTheory p₂.left hP₂.1 hB.1) {r₁ r₀ s₁ s₀ : ℕ}
    (w₁ : BehrendFantechiConeWitness (E := E₁) hP₁ hB p₁ r₁ r₀)
    (w₂ : BehrendFantechiConeWitness (E := E₂) hP₂ hB p₂ s₁ s₀)
    (pW : StackOver.Hom W B)
    (e₁ : (j₁.left ≫ p₁.left : W.X.toSchPseudofunctor ⟶ B.X.toSchPseudofunctor) ≅
      pW.left ≫ (𝟙 B.X : StackInGroupoids.Hom B.X B.X))
    (e₂ : (j₂.left ≫ p₂.left : W.X.toSchPseudofunctor ⟶ B.X.toSchPseudofunctor) ≅
      pW.left ≫ (𝟙 B.X : StackInGroupoids.Hom B.X B.X))
    (hcmp : ∀ EU FU : RelativePerfectObstructionTheory pW.left hW.1 hB.1,
      E₁.IsBaseChangeCompatible EU j₁.left (𝟙 B.X) e₁ →
      E₂.IsBaseChangeCompatible FU j₂.left (𝟙 B.X) e₂ →
      ∃ c : DerivedCategory.Q.obj EU.resolution ≅ DerivedCategory.Q.obj FU.resolution,
        c.hom ≫ FU.morphism = EU.morphism ≫
          (dmCotangentIdentitySquareIso hW.1 hB.1 pW.left EU.presentation FU.presentation).hom)
    (k : ℤ) :
    openChowRestriction hW hP₂ j₂ hj₂ k
      (if hk : b + (s₀ : ℤ) - (s₁ : ℤ) = k then
        cast (congrArg (rationalChowGroup P₂.X) hk)
          (behrendFantechiVirtualClass hP₂ hB p₂ E₂ w₂) else 0) =
    openChowRestriction hW hP₁ j₁ hj₁ k
      (if hk : b + (r₀ : ℤ) - (r₁ : ℤ) = k then
        cast (congrArg (rationalChowGroup P₁.X) hk)
          (behrendFantechiVirtualClass hP₁ hB p₁ E₁ w₁) else 0) := by
  classical
  by_cases hne : Nonempty (StackPoints W.X)
  · obtain ⟨EU, hcE, htE⟩ := exists_pullbackTheory_of_openImmersion hP₁ hW hB j₁ hj₁ p₁ pW e₁ E₁ w₁
    obtain ⟨FU, hcF, htF⟩ := exists_pullbackTheory_of_openImmersion hP₂ hW hB j₂ hj₂ p₂ pW e₂ E₂ w₂
    have f₁ := representableOpenImmersion_flat_pure_zero _ hj₁
    have f₂ := representableOpenImmersion_flat_pure_zero _ hj₂
    obtain ⟨-, wE, -⟩ := behrendFantechi_openRestrictionConeWitness hP₁ hW hB j₁ hj₁ f₁.1 f₁.2
      p₁ pW e₁ E₁ EU hcE htE w₁.geometry
    obtain ⟨-, wF, -⟩ := behrendFantechi_openRestrictionConeWitness hP₂ hW hB j₂ hj₂ f₂.1 f₂.2
      p₂ pW e₂ E₂ FU hcF htF w₂.geometry
    have h₁ := behrendFantechiVirtualClass_openRestriction hP₁ hW hB j₁ hj₁ f₁.1 f₁.2
      p₁ pW e₁ E₁ EU hcE htE w₁ wE
    have h₂ := behrendFantechiVirtualClass_openRestriction hP₂ hW hB j₂ hj₂ f₂.1 f₂.2
      p₂ pW e₂ E₂ FU hcF htF w₂ wF
    obtain ⟨c, hc⟩ := hcmp EU FU hcE hcF
    have hR := bf_rank_eq hW hB pW EU FU wE wF c hc
    have h₃ := behrendFantechiVirtualClass_presentationIndependence hW hB pW EU FU wE wF c hc hR
    by_cases hk : b + (r₀ : ℤ) - (r₁ : ℤ) = k
    · subst hk
      have hk' : b + (s₀ : ℤ) - (s₁ : ℤ) = b + (r₀ : ℤ) - (r₁ : ℤ) := by omega
      rw [dite_eq_left hk', dite_eq_left rfl, cast_eq_rationalChowReindex hk', openChowRestriction_reindex, openChowRestriction_apply, openChowRestriction_apply]
      refine (congrArg (rationalChowReindex hk') (h₂.trans h₃.symm)).trans ?_
      rw [rationalChowReindex_trans, rationalChowReindex_rfl]
      exact h₁.symm
    · have hk' : ¬ b + (s₀ : ℤ) - (s₁ : ℤ) = k := by omega
      rw [dite_eq_right hk, dite_eq_right hk', map_zero, map_zero]
  · haveI : IsEmpty (StackPoints W.X) := not_nonempty_iff.mp hne
    haveI := rationalChowGroup_subsingleton_of_isEmpty W.X k
    exact Subsingleton.elim _ _

end local_classes

end HodgeAtoms.Stack
