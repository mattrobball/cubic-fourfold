module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.base_equiv_class
public import HodgeAtoms.Nodes.Concepts.virtual_class_equivalence_transport.descent_is_iso
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.dm_derived_pullback_comparison_public.dmDerivedPullbackIdentityIso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_presentation_public.ofSmoothAtlas
import HodgeAtoms.Nodes.Concepts.relative_behrend_fantechi_cone_presentation_public.relativeBehrendFantechiConePresentation
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.cone_hypotheses_of_ranks
import HodgeAtoms.Nodes.def.chow.deformation_specialization_exists_public.rationalChowReindex.api
public section
open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack
attribute [local instance] smallEtaleHasDerivedCategory

/-- Transport a relative obstruction theory on a fixed source across an
identification of the relative cotangent objects, keeping both ranks. -/
theorem bigJFixed_change_cotangent {X B B' : StackInGroupoids.{0}}
    {p : StackInGroupoids.Hom X B} {p' : StackInGroupoids.Hom X B'}
    {hX : IsDeligneMumford X} {hB : IsAlgebraicStack B} (hB' : IsAlgebraicStack B')
    (E : RelativePerfectObstructionTheory p hX hB)
    (P : RelativeDmCotangentPresentation p')
    (cmp : ∀ P : RelativeDmCotangentPresentation p', P.cotangentObject hX hB' ≅ E.presentation.cotangentObject hX hB)
    {r₁ r₀ : ℕ} (hr : E.HasRanks r₁ r₀) :
    ∃ (E' : RelativePerfectObstructionTheory p' hX hB')
      (_ : E'.HasRanks r₁ r₀)
      (e : DerivedCategory.Q.obj E'.resolution ≅ DerivedCategory.Q.obj E.resolution),
      e.hom ≫ E.morphism = E'.morphism ≫ (cmp E'.presentation).hom := by
  have aux {C D : Type 2} [Category.{1} C] [Category.{1} D] (H : C ⥤ D)
      {U V W : C} (f : U ⟶ V) (a : W ≅ V) (hf : Epi (H.map f)) :
      Epi (H.map (f ≫ a.inv)) := by
    rw [Functor.map_comp]
    infer_instance
  let a := cmp P
  let E' : RelativePerfectObstructionTheory p' hX hB' :=
    { presentation := P
      resolution := E.resolution
      boundedBelow := E.boundedBelow
      boundedAbove := E.boundedAbove
      finiteLocallyFreeMinusOne := E.finiteLocallyFreeMinusOne
      finiteLocallyFreeZero := E.finiteLocallyFreeZero
      morphism := E.morphism ≫ a.inv
      isoH0 := by
        have := E.isoH0
        rw [Functor.map_comp]
        infer_instance
      epiHMinus1 := aux (DerivedCategory.homologyFunctor _ (-1)) E.morphism a E.epiHMinus1 }
  refine ⟨E', hr, Iso.refl _, ?_⟩
  change 𝟙 _ ≫ E.morphism = (E.morphism ≫ a.inv) ≫ a.hom
  rw [Category.id_comp, Category.assoc, Iso.inv_hom_id, Category.comp_id]

end HodgeAtoms.Stack
