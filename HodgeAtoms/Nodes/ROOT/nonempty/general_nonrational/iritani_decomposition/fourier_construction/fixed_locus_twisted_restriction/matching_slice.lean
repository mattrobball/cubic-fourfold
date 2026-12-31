module

public import HodgeAtoms.Nodes.«def».chow.principal_cartier_chow_intersection
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.slice_property.of_slice_equivalence
public import HodgeAtoms.Nodes.«def».stack_layer.torus_fixed_diagram
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_self_intersection.flat_pullback_equiv
import HodgeAtoms.Nodes.«def».chow.virtual_localization.closed_immersion_substack_chow_iso
import HodgeAtoms.Nodes.«def».chow.represented_slice_comparison
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.equivalence_invariance
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.equivalence_invariance.inverse
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part2.equiv_is_proper_flat_pure_dim_zero

public section
open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
namespace HodgeAtoms
local notation "S" => Spec (CommRingCat.of ℂ)
set_option quotPrecheck false in
local notation "OnBase" F:max => StackOver.ofSlice (F).val (F).property.1 (F).property.2

/-- Present the proper matching stack on the slice site. Its equivalence
pushes Chow classes bijectively, with inverse given by flat pullback. -/
theorem bigJFixed_matching_slice (M : StackOver S) (hM : IsSeparatedDMFiniteType M)
    (prM : dmFiniteTypeProperStacks.IsProperStack M) :
    ∃ (X : FppfSliceStack S) (e : StackOver.Hom (OnBase X) M),
      e.left.IsFiberwiseEquiv ∧
      ∃ hX : IsSeparatedDMFiniteType (OnBase X),
        dmFiniteTypeProperStacks.IsProperStack (OnBase X) ∧
        ∃ (hp : IsProperMorphismDMStacks hX hM e) (hf : IsFlatMorphismDMStacks e.left)
          (hd : IsPureRelativeDimensionDMStacks e.left 0),
          ∀ k, Function.Bijective (chowProperPushforward ℂ k hX hM e hp) ∧
            ∀ ξ, chowProperPushforward ℂ k hX hM e hp
              (rationalChowReindex (Int.add_zero k)
                (rationalChowFlatPullback hX hM e hf 0 hd k ξ)) = ξ := by
  let X : FppfSliceStack S := ⟨M.sliceProperty.fullsubcategory,
    fun U => M.sliceProperty_isGroupoid U, M.sliceProperty_isStack⟩
  obtain ⟨e,he⟩ := StackOver.ofSlice_sliceProperty_equiv M
  obtain ⟨inv,hi⟩ := equivalence_invariance_inverse e he
  have hX := isSeparatedDMFiniteType_of_isFiberwiseEquiv inv hi hM
  have prX := (equivalence_invariance e he).2.2.2.2.1.mpr prM
  obtain ⟨hp,hf,hd⟩ := equiv_isProper_flat_pureDimensionZero hX hM e he
  exact ⟨X,e,he,hX,prX,hp,hf,hd,fun k =>
    ⟨chowProperPushforward_bijective_of_fiberwiseEquiv hX hM e he k,
     chowProperPushforward_flatPullback_of_equiv hX hM e he hp hf hd k⟩⟩
end HodgeAtoms
