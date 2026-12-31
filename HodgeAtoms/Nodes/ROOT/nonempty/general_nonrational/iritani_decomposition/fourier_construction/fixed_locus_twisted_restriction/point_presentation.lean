module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.fiber_chart
public import HodgeAtoms.Nodes.Concepts.stable_map_virtual_localization_formula.cycle.connected_ranks
import HodgeAtoms.Nodes.def.chow.stack_points_scheme
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.local_presentation_restriction_pullback_isFiniteLocallyFree
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.local_presentation_restriction_cochain_comparison_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.local_presentation_restriction
import HodgeAtoms.Nodes.def.stack_layer.users.relative_duality.induced_etale_ringed_topos_morphism
import TauCeti.Algebra.Category.ModuleCat.Sheaf.LocallyFree
public section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped CategoryTheory.Pseudofunctor.StrongTrans Bicategory
namespace HodgeAtoms.Stack
attribute [local instance] smallEtaleHasDerivedCategory
set_option backward.isDefEq.respectTransparency false

/-- At each geometric point the pulled perfect complex has an actual two-term
presentation, with constant ranks for both terms. -/
theorem bigJFixed_point_presentation {X : StackInGroupoids.{0}} (hX : IsDeligneMumford X)
    (M : DerivedCategory (DifferentialStackModules X)) (hM : PerfectAmplitudeComplex X hX M)
    (x : GeometricPoint X) :
    let Y := schemeStack (Spec (CommRingCat.of x.K))
    ∃ (E : CochainComplex (DifferentialStackModules Y) ℤ) (r₁ r₀ : ℕ),
      (E.IsStrictlyGE (-1) ∧ E.IsStrictlyLE 0 ∧
      SheafOfModules.isFiniteLocallyFree _ (E.X (-1)) ∧
      SheafOfModules.isFiniteLocallyFree _ (E.X 0) ∧
      EtaleModuleHasRank
        ((SheafOfModules.restrictScalars.{1} (structureSheafComparison Y).inv).obj (E.X (-1))) r₁ ∧
      EtaleModuleHasRank
        ((SheafOfModules.restrictScalars.{1} (structureSheafComparison Y).inv).obj (E.X 0)) r₀) ∧
      Nonempty (DerivedCategory.Q.obj E ≅
        (dmStackDerivedPullback x.point hX (schemeStack_isDeligneMumford _)).obj M) := by
  intro Y
  obtain ⟨V,v,d,⟨hV,instV,P,hz,hf,⟨i⟩⟩,⟨e⟩⟩ := bigJFixed_fiber_chart hX M hM x
  letI : HasDerivedCategory.{1} (DifferentialStackModules (schemeStack V)) := instV
  let S := Spec (CommRingCat.of x.K)
  have hY := schemeStack_isDeligneMumford S
  let R := structureSheafCommRing (schemeStack V).toSchPseudofunctor
  let T := structureSheafCommRing Y.toSchPseudofunctor
  let φ := inducedEtaleRingedToposMorphism (schemeStackMap d) hV hY
  letI : (CategoryTheory.Sheaf.modulePullback R T φ).Additive := chartPullback_additive hV hY d
  let E : CochainComplex (DifferentialStackModules Y) ℤ :=
    ((CategoryTheory.Sheaf.modulePullback R T φ).mapHomologicalComplex (ComplexShape.up ℤ)).obj P
  have zero (n : ℤ) (h : n ≠ -1) (k : n ≠ 0) : IsZero (E.X n) :=
    CategoryTheory.Functor.map_isZero (CategoryTheory.Sheaf.modulePullback R T φ) (hz n h k)
  have free (n : ℤ) (h : n = -1 ∨ n = 0) :
      SheafOfModules.isFiniteLocallyFree (ringCatSheaf T) (E.X n) :=
    localPresentation_restriction_pullback_isFiniteLocallyFree hV hY
      (schemeStackMap d) (P.X n) (hf n h)
  haveI : ConnectedSpace (StackPoints Y) := by
    have c := isHomeomorph_stackPointsOfScheme_id S
    exact c.surjective.connectedSpace c.continuous
  obtain ⟨r₁,h₁⟩ := exists_etaleModuleHasRank_of_connected hY _ (free (-1) (.inl rfl))
  obtain ⟨r₀,h₀⟩ := exists_etaleModuleHasRank_of_connected hY _ (free 0 (.inr rfl))
  refine ⟨E,r₁,r₀,⟨?_,?_,free (-1) (.inl rfl),free 0 (.inr rfl),h₁,h₀⟩,?_⟩
  · constructor
    intro n hn
    rw [ComplexShape.notMem_range_embeddingUpIntGE_iff] at hn
    exact zero n (by omega) (by omega)
  · constructor
    intro n hn
    rw [ComplexShape.notMem_range_embeddingUpIntLE_iff] at hn
    exact zero n (by omega) (by omega)
  · let c := (CategoryTheory.Sheaf.ringedToposPullbackCochainComparison R T φ).app P
    have : IsIso c := localPresentation_restriction_cochain_comparison_iso R T φ P hz hf
    exact ⟨(asIso c).symm ≪≫ (dmStackDerivedPullback (schemeStackMap d) hV hY).mapIso i.symm ≪≫
      ((dmDerivedPullbackCompIso v (schemeStackMap d) hX hV hY).app M).symm ≪≫
      (dmEtaleDerivedTwoMorphism hX hY e).app M⟩

end HodgeAtoms.Stack
