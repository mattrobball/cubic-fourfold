module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.point_rank_cell
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.chart_bundle_rank
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.point_presentation
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.gw_nodal_grr.universal_curve_pushforward_perfect.resolution.chart_frames
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.smooth_virtual_class.behrend_fantechi_open_restriction_datum.etale_module_pullback_rank
import HodgeAtoms.Nodes.def.locally_free_section_zero_substack.stack_projective_bundle.stack_projective_bundle_test_module_native.etale_module_has_rank.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.local_presentation_restriction_pullback_isFiniteLocallyFree
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.local_presentation_restriction_cochain_comparison_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.local_presentation_restriction
import HodgeAtoms.Nodes.def.stack_layer.users.relative_duality.induced_etale_ringed_topos_morphism
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.dm_derived_pullback_comparison
import TauCeti.Algebra.Category.ModuleCat.Sheaf.LocallyFree

public section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped ZeroObject Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack
attribute [local instance] smallEtaleHasDerivedCategory
attribute [local instance] CategoryTheory.uliftCategory
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false

local notation "D[" X "]" => DerivedCategory (DifferentialStackModules X)

variable {Q : StackInGroupoids.{0}}

/-- On a chart carrying a two-term presentation of a complex, the rank of the complex at the
geometric points of the chart is a locally constant function of the image point in the chart. -/
theorem bigJFixed_chart_point_rank (hQ : IsDeligneMumford Q) (A : D[Q]) {V : Scheme.{0}}
    (v : StackInGroupoids.Hom (schemeStack V) Q) (hv : HasLocalPresentation hQ A v) :
    ∃ g : V → ℤ, IsLocallyConstant g ∧ ∀ (K : Type) [Field K] [IsAlgClosed K]
      (d : Spec (CommRingCat.of K) ⟶ V) (t : Spec (CommRingCat.of K)),
      bigJFixed_point_rank hQ (GeometricPoint.mk K ((schemeStackMap d).vcomp v)) A = g (d t) := by
  obtain ⟨hV, instV, P, hz, hf, ⟨i⟩⟩ := hv
  let : HasDerivedCategory.{1} (DifferentialStackModules (schemeStack V)) := instV
  obtain ⟨ρ₁, hρ₁, h₁⟩ := bigJFixed_chart_bundle_rank hV (P.X (-1)) (hf (-1) (.inl rfl))
  obtain ⟨ρ₀, hρ₀, h₀⟩ := bigJFixed_chart_bundle_rank hV (P.X 0) (hf 0 (.inr rfl))
  refine ⟨fun s => (ρ₀ s : ℤ) - ρ₁ s,
    IsLocallyConstant.comp₂ hρ₀ hρ₁ (fun a b : ℕ => (a : ℤ) - b), ?_⟩
  intro K _ _ d t
  let S := Spec (CommRingCat.of K)
  have hY := schemeStack_isDeligneMumford S
  let R := structureSheafCommRing (schemeStack V).toSchPseudofunctor
  let T := structureSheafCommRing (schemeStack S).toSchPseudofunctor
  let φ := inducedEtaleRingedToposMorphism (schemeStackMap d) hV hY
  let : (CategoryTheory.Sheaf.modulePullback R T φ).Additive := chartPullback_additive hV hY d
  let E : CochainComplex (DifferentialStackModules (schemeStack S)) ℤ :=
    ((CategoryTheory.Sheaf.modulePullback R T φ).mapHomologicalComplex (ComplexShape.up ℤ)).obj P
  have zero (n : ℤ) (h : n ≠ -1) (k : n ≠ 0) : IsZero (E.X n) :=
    CategoryTheory.Functor.map_isZero (CategoryTheory.Sheaf.modulePullback R T φ) (hz n h k)
  have free (n : ℤ) (h : n = -1 ∨ n = 0) :
      SheafOfModules.isFiniteLocallyFree (ringCatSheaf T) (E.X n) :=
    localPresentation_restriction_pullback_isFiniteLocallyFree hV hY
      (schemeStackMap d) (P.X n) (hf n h)
  have k₁ := h₁ S d (ρ₁ (d t)) (fun p => by rw [Subsingleton.elim p t])
  have k₀ := h₀ S d (ρ₀ (d t)) (fun p => by rw [Subsingleton.elim p t])
  have ge : E.IsStrictlyGE (-1) := by
    constructor
    intro n hn
    rw [ComplexShape.notMem_range_embeddingUpIntGE_iff] at hn
    exact zero n (by omega) (by omega)
  have le : E.IsStrictlyLE 0 := by
    constructor
    intro n hn
    rw [ComplexShape.notMem_range_embeddingUpIntLE_iff] at hn
    exact zero n (by omega) (by omega)
  let c := (CategoryTheory.Sheaf.ringedToposPullbackCochainComparison R T φ).app P
  have : IsIso c := localPresentation_restriction_cochain_comparison_iso R T φ P hz hf
  exact bigJFixed_point_rank_eq hQ (GeometricPoint.mk K ((schemeStackMap d).vcomp v)) A E
    (ρ₁ (d t)) (ρ₀ (d t)) ⟨ge, le, free (-1) (.inl rfl), free 0 (.inr rfl), k₁, k₀⟩
    ⟨(asIso c).symm ≪≫ (dmStackDerivedPullback (schemeStackMap d) hV hY).mapIso i.symm ≪≫
      ((dmDerivedPullbackCompIso v (schemeStackMap d) hQ hV hY).app A).symm⟩

end HodgeAtoms.Stack
