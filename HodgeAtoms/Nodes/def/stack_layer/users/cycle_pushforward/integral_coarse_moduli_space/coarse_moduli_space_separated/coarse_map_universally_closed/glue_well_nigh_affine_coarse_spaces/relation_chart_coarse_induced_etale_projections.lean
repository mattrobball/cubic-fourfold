module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.stabilizer_preserving
public import Mathlib.AlgebraicGeometry.Limits
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import Mathlib.CategoryTheory.Bicategory.Modification.Pseudo
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Categorical.Basic
public import TauCeti.AlgebraicGeometry.AlgebraicSpace.EtaleEquivRel
public import TauCeti.CategoryTheory.EquivalenceRelation
public import HodgeAtoms.Nodes.«def».stack_layer.algebraic_stack
public import HodgeAtoms.Nodes.«def».stack_layer.discrete_pseudofunctor_hom
public import HodgeAtoms.Nodes.«def».stack_layer.of_alg_space
public import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.pt
public import HodgeAtoms.Nodes.«def».stack_layer.separated_space_hom
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.stackInGroupoidsCategory
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.two_fibre_product_stack
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.two_fibre_product_snd_is_representable_with_smooth
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_common_refinement
import HodgeAtoms.Nodes.«def».stack_layer.stabilizer_preserving.api

public noncomputable section

open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory

namespace HodgeAtoms.Stack

universe u

set_option backward.isDefEq.respectTransparency false in
/-- The two projections of one double chart `W' ×_X W''` are representable, étale and
separated, and stabilizer-preserving: representability with those properties is by base
change of `f''` (resp. `f'`) along `f'` (resp. `f''`), and an automorphism of a pair is a
pair of automorphisms with the same image in `X`, so bijectivity for `f'` and `f''` gives
bijectivity for each projection. -/
@[blueprint "glue_well_nigh_affine_coarse_spaces_relation_chart_coarse_induced_etale_projections"]
theorem glue_wellNighAffine_coarseSpaces_relationChartCoarseInducedEtale_projections
    (X W' W'' : StackInGroupoids.{u})
    (f' : StackInGroupoids.Hom W' X) (f'' : StackInGroupoids.Hom W'' X)
    (hf'_et : IsRepresentableWith (HoldsViaSome @Etale) f')
    (hf'_sep : IsRepresentableWith IsSeparatedHom f')
    (hf'_stab : IsStabilizerPreserving f')
    (hf''_et : IsRepresentableWith (HoldsViaSome @Etale) f'')
    (hf''_sep : IsRepresentableWith IsSeparatedHom f'')
    (hf''_stab : IsStabilizerPreserving f'') :
    IsRepresentableWith (HoldsViaSome @Etale)
        (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f' f'') ∧
      IsRepresentableWith IsSeparatedHom
        (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f' f'') ∧
      IsStabilizerPreserving (X := twoFibreProductStack f' f'') (Y := W')
        (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f' f'') ∧
      IsRepresentableWith (HoldsViaSome @Etale)
        (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f' f'') ∧
      IsRepresentableWith IsSeparatedHom
        (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f' f'') ∧
      IsStabilizerPreserving (X := twoFibreProductStack f' f'') (Y := W'')
        (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f' f'') := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact twoFibreProductFst_isRepresentableWith f' f'' hf''_et
  · exact twoFibreProductFst_isRepresentableWith f' f'' hf''_sep
  · rw [isStabilizerPreserving_iff]
    intro T x
    have h'' := (isStabilizerPreserving_iff f'').mp hf''_stab T x.snd
    constructor
    · intro α β hαβ
      apply CategoricalPullback.hom_ext
      · exact hαβ
      · apply h''.injective
        have hfst : α.fst = β.fst := hαβ
        have hwα := α.w
        have hwβ := β.w
        rw [hfst] at hwα
        apply (cancel_epi x.iso.hom).mp
        rw [← hwα, ← hwβ]
    · intro β
      obtain ⟨γ, hγ⟩ := h''.surjective
        (x.iso.inv ≫ (f'.app (.mk (op T))).toFunctor.map β ≫ x.iso.hom)
      refine ⟨⟨β, γ, ?_⟩, rfl⟩
      have hγ' : (f''.app (.mk (op T))).toFunctor.map γ =
          x.iso.inv ≫ (f'.app (.mk (op T))).toFunctor.map β ≫ x.iso.hom := hγ
      rw [hγ', ← Category.assoc x.iso.hom x.iso.inv, Iso.hom_inv_id, Category.id_comp]
  · exact twoFibreProductSnd_isRepresentableWith f' f'' hf'_et
  · exact twoFibreProductSnd_isRepresentableWith f' f'' hf'_sep
  · rw [isStabilizerPreserving_iff]
    intro T x
    have h' := (isStabilizerPreserving_iff f').mp hf'_stab T x.fst
    constructor
    · intro α β hαβ
      apply CategoricalPullback.hom_ext
      · apply h'.injective
        have hsnd : α.snd = β.snd := hαβ
        have hwα := α.w
        have hwβ := β.w
        rw [hsnd] at hwα
        apply (cancel_mono x.iso.hom).mp
        exact hwα.trans hwβ.symm
      · exact hαβ
    · intro γ
      obtain ⟨β, hβ⟩ := h'.surjective
        (x.iso.hom ≫ (f''.app (.mk (op T))).toFunctor.map γ ≫ x.iso.inv)
      refine ⟨⟨β, γ, ?_⟩, rfl⟩
      have hβ' : (f'.app (.mk (op T))).toFunctor.map β =
          x.iso.hom ≫ (f''.app (.mk (op T))).toFunctor.map γ ≫ x.iso.inv := hβ
      rw [hβ']
      simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]

end HodgeAtoms.Stack
