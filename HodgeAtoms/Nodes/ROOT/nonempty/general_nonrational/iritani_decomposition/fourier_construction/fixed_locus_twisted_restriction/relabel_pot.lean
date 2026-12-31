module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.base_equiv_class
public import HodgeAtoms.Nodes.Concepts.virtual_class_equivalence_transport.descent_is_iso
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.dm_derived_pullback_comparison_public.dmDerivedPullbackIdentityIso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_presentation_public.ofSmoothAtlas
import HodgeAtoms.Nodes.Concepts.relative_behrend_fantechi_cone_presentation_public.relativeBehrendFantechiConePresentation
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.cone_hypotheses_of_ranks
import HodgeAtoms.Nodes.def.chow.deformation_specialization_exists_public.rationalChowReindex.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.change_cotangent
public section
open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack
attribute [local instance] smallEtaleHasDerivedCategory

/-- Relabelling only the smooth base preserves the relative obstruction
resolution and the virtual class. The arrow is transported by cotangent descent. -/
theorem bigJFixed_relabel_pot {K : Type} [Field K]
    {X B B' : StackOver (Spec (CommRingCat.of K))} {b : ℤ} {r₁ r₀ : ℕ}
    (hX : IsSeparatedDMFiniteType X) (hB : SmoothAlgebraicStackOfDimension B b)
    (hB' : SmoothAlgebraicStackOfDimension B' b) (p : StackOver.Hom X B) (p' : StackOver.Hom X B')
    (w : StackOver.Hom B B') (hw : w.left.IsFiberwiseEquiv)
    (c : ((𝟙 X.X.toSchPseudofunctor) ≫ p'.left : X.X.toSchPseudofunctor ⟶ B'.X.toSchPseudofunctor) ≅
      p.left ≫ w.left)
    (E : RelativePerfectObstructionTheory (X := X.X) (Y := B.X) p.left hX.1 hB.1)
    (W : BehrendFantechiConeWitness (E := E) hX hB p r₁ r₀) :
    ∃ (E' : RelativePerfectObstructionTheory (X := X.X) (Y := B'.X) p'.left hX.1 hB'.1)
      (W' : BehrendFantechiConeWitness (E := E') hX hB' p' r₁ r₀)
      (e : DerivedCategory.Q.obj E'.resolution ≅ DerivedCategory.Q.obj E.resolution),
      behrendFantechiVirtualClass hX hB p E W = behrendFantechiVirtualClass hX hB' p' E' W' ∧
      e.hom ≫ E.morphism = E'.morphism ≫
        (dmDerivedPullbackIdentityIso X.X hX.1).inv.app (E'.presentation.cotangentObject hX.1 hB'.1) ≫
        (RelativeDmCotangentDescent hX.1 hX.1 hB'.1 hB.1 p'.left p.left (𝟙 X.X.toSchPseudofunctor) w.left c
          E'.presentation E.presentation).val := by
  let P := RelativeDmCotangentPresentation.ofSmoothAtlas (X := X.X) (S := B'.X) (f := p'.left) hX.1 hB'.1
    hB'.1.nonempty_smoothAtlas.some
  let cmp (A : RelativeDmCotangentPresentation (X := X.X) (S := B'.X) p'.left) :
      A.cotangentObject hX.1 hB'.1 ≅ E.presentation.cotangentObject hX.1 hB.1 := by
    let d := (RelativeDmCotangentDescent hX.1 hX.1 hB'.1 hB.1 p'.left p.left (𝟙 X.X.toSchPseudofunctor) w.left c
      A E.presentation).val
    have hd : IsIso d := isIso_relativeDmCotangentDescent_of_equiv hX.1 hX.1 hB'.1 hB.1
      p'.left p.left (𝟙 X.X.toSchPseudofunctor) (StackInGroupoids.Hom.isFiberwiseEquiv_id X.X) w.left hw c A E.presentation
    exact (dmDerivedPullbackIdentityIso X.X hX.1).symm.app (A.cotangentObject hX.1 hB'.1) ≪≫ asIso d
  obtain ⟨E',hr,e,he⟩ := bigJFixed_change_cotangent hB'.1 E P cmp W.geometry.ranks
  obtain ⟨W'⟩ := relativeBehrendFantechiConePresentation hX hB' p' E'
    (RelativePerfectObstructionTheory.coneHypotheses_of_hasRanks hX hB' p' E' hr)
  refine ⟨E', W', e, ?_, he⟩
  · have he := behrendFantechiVirtualClass_eq_of_baseEquiv hX hB hB' p p' w hw
      ⟨c.symm ≪≫ Bicategory.leftUnitor (B := SchPseudofunctor.{0}) p'.left⟩ E E' W W'
      ⟨e.symm⟩ rfl rfl
    simpa only [rationalChowReindex_rfl] using he
end HodgeAtoms.Stack
