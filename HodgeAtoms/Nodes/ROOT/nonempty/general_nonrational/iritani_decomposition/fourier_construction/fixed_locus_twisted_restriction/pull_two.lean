module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.sum_two
public import HodgeAtoms.Nodes.Concepts.dm_bounded_bundle_pullback
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.etale_bundle_pullback
public import HodgeAtoms.Nodes.def.locally_free_section_zero_substack.stack_finite_locally_free_to_etale_tensor
public import HodgeAtoms.Nodes.def.chow.virtual_localization.moving_pullback_cone_comparison.obstruction_bundle_summand.etale_dual
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.behrend_fantechi_zero_section_class.point_zero_obstruction_and_cone.zero_finite_locally_free
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.behrend_fantechi_zero_section_class.point_zero_obstruction_and_cone.isZero_ihom_of_isZero
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.projective_bundle_geometry_d_etale
import StacksFrontier.Deformation.ToposThickening.TrivializedThickeningComparison
import StacksFrontier.Cotangent.SheavesOfRings.RingedToposTransitivityTriangleDerived
import HodgeAtoms.Nodes.def.chow.vector_bundle_flat_pullback_injective.chart_hyperplane_section.etale_retraction_bridge
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.flf_dual_pullback
import HodgeAtoms.Nodes.Concepts.stable_map_virtual_localization_formula.restriction.presentation
public section
namespace HodgeAtoms.Stack
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)
attribute [local instance] smallEtaleHasDerivedCategory
set_option quotPrecheck false
local notation "FLF[" M "]" => SheafOfModules.isFiniteLocallyFree
  (ringCatSheaf (structureSheafCommRing (StackInGroupoids.toSchPseudofunctor _))) M
local notation "EtaleOf" E:max =>
  (SheafOfModules.restrictScalars (structureSheafComparison _).hom).obj
    (stackFiniteLocallyFree_toEtale E)
local notation "Two[" K ", " E₁ ", " E₀ "]" =>
  ((K).IsStrictlyGE (-1) ∧ (K).IsStrictlyLE 0 ∧ FLF[(K).X (-1)] ∧ FLF[(K).X 0] ∧
    Nonempty (EtaleOf E₁ ≅ ((K).X (-1)).dual) ∧ Nonempty (EtaleOf E₀ ≅ ((K).X 0).dual))


/-- A two-term bundle presentation pulls back to a two-term presentation
with the specified dual terms, without connectedness assumptions. -/
theorem bigJFixed_pull_two {D X : StackInGroupoids.{0}} (inc : StackInGroupoids.Hom D X)
    (hX : IsDeligneMumford X) (hD : IsDeligneMumford D)
    {K : CochainComplex (DifferentialStackModules X) ℤ}
    {B₁ B₀ : StackFiniteLocallyFreeModule X} (h : Two[K,B₁,B₀]) :
    ∃ K' : CochainComplex (DifferentialStackModules D) ℤ,
      Two[K',stackFiniteLocallyFree_pullback inc B₁,stackFiniteLocallyFree_pullback inc B₀] ∧
      Nonempty (DerivedCategory.Q.obj K' ≅
        (dmStackDerivedPullback inc hX hD).obj (DerivedCategory.Q.obj K)) := by
  obtain ⟨hl,hr,f₁,f₀,e₁,e₀⟩ := h
  have hf (i : ℤ) : FLF[K.X i] := by
    by_cases h : i = -1
    · subst i; exact f₁
    by_cases g : i = 0
    · subst i; exact f₀
    apply isFiniteLocallyFree_of_isZero.{1,1,1}
      (R := ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor))
    rcases lt_or_ge i (-1) with hi|hi
    · exact K.isZero_of_isStrictlyGE (-1) i hi
    · exact K.isZero_of_isStrictlyLE 0 i (by omega)
  obtain ⟨C,cl,cr,ev,iso⟩ := exists_termwise_dmStackDerivedPullback inc hX hD (-1) 0 K hf
  have term (i : ℤ) (B : StackFiniteLocallyFreeModule X)
      (e : Nonempty (EtaleOf B ≅ (K.X i).dual)) :
      FLF[C.X i] ∧ Nonempty (EtaleOf (stackFiniteLocallyFree_pullback inc B) ≅ (C.X i).dual) := by
    obtain ⟨v⟩ := ev i
    obtain ⟨p⟩ := bigJFixed_etale_bundle_pullback inc hX hD B
    obtain ⟨d⟩ := bigJFixed_flf_dual_pullback inc hX hD (K.X i) (hf i)
    exact ⟨(SheafOfModules.isFiniteLocallyFree.{1,1,1}
      (ringCatSheaf (structureSheafCommRing D.toSchPseudofunctor))).prop_of_iso v.symm
        (dmModulePullback_isFiniteLocallyFree inc hX hD _ (hf i)),
      ⟨p.symm ≪≫ (dmModulePullback inc hX hD).mapIso e.some ≪≫ d ≪≫
        SheafOfModules.dualIso.{1} (R := structureSheafCommRing D.toSchPseudofunctor) v.symm⟩⟩
  obtain ⟨a,b⟩ := term (-1) B₁ e₁
  obtain ⟨c,d⟩ := term 0 B₀ e₀
  exact ⟨C,⟨cl,cr,a,c,b,d⟩,iso⟩

end HodgeAtoms.Stack
