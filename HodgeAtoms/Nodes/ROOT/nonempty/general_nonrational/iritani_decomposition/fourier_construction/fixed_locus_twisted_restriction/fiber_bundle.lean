module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.chart_kernel_sequences
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.point_transport
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.fiber_perfect
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.cone_cover
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.behrend_fantechi_zero_section_class.point_zero_obstruction_and_cone.zero_finite_locally_free
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.kernel_bundle
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.local_bundle
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.perfect_amplitude_qc_bounded

public section
open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated DerivedCategory
open AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)
namespace HodgeAtoms.Stack
attribute [local instance] smallEtaleHasDerivedCategory
set_option backward.isDefEq.respectTransparency false


open scoped ZeroObject
open DerivedCategory.HomologySequence

/-- A comparison of two perfect complexes of amplitude in degrees minus
one and zero which induces an isomorphism on H⁰ and a surjection on H⁻¹
has homotopy fibre a vector bundle in degree minus one. -/
theorem bigJFixed_fiber_bundle {X : StackInGroupoids.{0}} (hX : IsDeligneMumford X)
    {K A B : DerivedCategory (DifferentialStackModules X)}
    {a : K ⟶ A} {j : A ⟶ B} {d : B ⟶ K⟦(1 : ℤ)⟧}
    (ht : Triangle.mk a j d ∈ distTriang _)
    (ha : PerfectAmplitudeComplex X hX A) (hb : PerfectAmplitudeComplex X hX B)
    (h₀ : IsIso ((homologyFunctor _ 0).map j))
    (h₁ : Epi ((homologyFunctor _ (-1)).map j)) :
    ∃ M : DifferentialStackModules X, SheafOfModules.isFiniteLocallyFree
      (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)) M ∧
      Nonempty ((singleFunctor _ (-1)).obj M ≅ K) := by
  have hr := bigJFixed_fiber_perfect hX ht ha hb (inferInstanceAs (Epi ((homologyFunctor _ 0).map j)))
  have bounds := (perfectAmplitudeComplex_qc_bounded hX K hr).2
  have hg : K.IsGE (-1) := by
    rw [DerivedCategory.isGE_iff]
    intro n hn
    exact bounds n (by omega) (by omega)
  have hl : K.IsLE (-1) := by
    rw [DerivedCategory.isLE_iff]
    intro n hn
    by_cases h : n = 0
    · subst n
      let T := Triangle.mk a j d
      apply (exact₁ T ht (-1) 0).isZero_X₂
      · apply (cancel_epi ((homologyFunctor _ (-1)).map j)).mp
        rw [comp_zero]
        exact comp_δ T ht (-1) 0
      · apply (cancel_mono ((homologyFunctor _ 0).map j)).mp
        rw [zero_comp]
        change (homologyFunctor _ 0).map a ≫ (homologyFunctor _ 0).map j = 0
        rw [← Functor.map_comp, show a ≫ j = 0 from comp_distTriang_mor_zero₁₂ _ ht,
          Functor.map_zero]
    exact bounds n (by omega) (by omega)
  obtain ⟨M,⟨e⟩⟩ := exists_iso_singleFunctor_obj_of_isGE_of_isLE K (-1)
  let s : ((singleFunctor _ 0).obj M)⟦(1 : ℤ)⟧ ≅ K :=
    ((singleFunctors (DifferentialStackModules X)).shiftIso 1 (-1) 0 (by decide)).app M ≪≫ e.symm
  have tri : Triangle.mk (0 : (singleFunctor _ 0).obj M ⟶
      (singleFunctor (DifferentialStackModules X) 0).obj 0) 0 s.inv ∈ distTriang _ :=
    (Triangle.distinguished_iff_of_isZero₂ _
      ((singleFunctor (DifferentialStackModules X) 0).map_isZero (isZero_zero _))).mpr (inferInstanceAs (IsIso s.inv))
  refine ⟨M,?_,⟨e.symm⟩⟩
  have hzero := isFiniteLocallyFree_of_isZero.{1,1,1}
    (isZero_zero (DifferentialStackModules X))
  obtain ⟨ι,V,v,hv,hjoint,hpres⟩ := hr
  refine bigJFixed_local_bundle hX M ι V v hv hjoint ?_
  intro i
  obtain ⟨M,A,u,p,z,seq,hm,ha⟩ :=
    bigJFixed_chart_kernel_sequences hX hzero tri (v i) (hv i) (hpres i)
  exact bigJFixed_kernel_bundle (schemeStack_isDeligneMumford (V i))
    (ShortComplex.mk u p z) seq hm ha

end HodgeAtoms.Stack
