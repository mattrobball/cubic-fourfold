module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.perfect_amplitude_complex
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.definition_bundle_public.dmFiniteTypeProperStacks
public import Mathlib.AlgebraicGeometry.Noetherian
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.obstruction_theory_cone_embedding.dual_picard_chart_cover
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.obstruction_theory_cone_embedding.dual_picard_chart_glue
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.obstruction_theory_cone_embedding.dual_picard_chart_section
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.obstruction_theory_cone_embedding.dual_picard_chart_coproduct_noetherian

public section

open CategoryTheory Limits AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Pseudofunctor.StrongTrans Bicategory

namespace HodgeAtoms

universe u

/-- Choose the coproduct chart and its structure map while keeping the actual
trivializations of the perfect complex on its summands. -/
theorem exists_noetherian_coproduct_presentation_chart
    {Base : Scheme.{u}} [IsLocallyNoetherian Base] (X : StackOver Base)
    (hX : IsDeligneMumford X.X)
    (finiteX : dmFiniteTypeProperStacks.IsLocallyOfFiniteTypeStack X)
    [HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1}
      (TauCeti.SheafOfModules.ringCatSheaf (structureSheafCommRing X.X.toSchPseudofunctor)))]
    {E : DerivedCategory (SheafOfModules.{u + 1}
      (TauCeti.SheafOfModules.ringCatSheaf (structureSheafCommRing X.X.toSchPseudofunctor)))}
    (hE : PerfectAmplitudeComplex X.X hX E) :
    ∃ (I : Type u) (V : I → Scheme.{u})
      (w : ∀ i, (schemeStack (V i)).toSchPseudofunctor ⟶ X.X.toSchPseudofunctor)
      (v : (schemeStack (∐ V)).toSchPseudofunctor ⟶ X.X.toSchPseudofunctor)
      (s : (∐ V) ⟶ Base),
      IsRepresentableWith (HoldsViaSome @Etale) v ∧
      IsRepresentableWith (HoldsViaSome @Surjective) v ∧
      IsRepresentableWith (HoldsViaSome @Smooth) v ∧
      Nonempty (v ≫ X.toBase ≅ HodgeAtoms.schemeStackMap s) ∧
      IsLocallyNoetherian (∐ V) ∧
      (∀ i, Nonempty (HodgeAtoms.schemeStackMap (Sigma.ι V i) ≫ v ≅ w i)) ∧
      (∀ i, IsRepresentableWith (HoldsViaSome @Etale) (w i)) ∧
      (∀ i, HasLocalPresentation hX E (w i)) := by
  obtain ⟨I, V, w, hw, hc, hp⟩ := hE
  obtain ⟨v, hv, hs, hi⟩ := exists_etale_surjective_coproduct_chart
    hX.isAlgebraicStack V w hw (stackPoints_cover_of_schemePoint_cover V w hc)
  obtain ⟨s, ⟨e⟩⟩ := exists_toBase_section X.toBase v
  have hsm : IsRepresentableWith (HoldsViaSome @Smooth) v := by
    refine ⟨hv.1, hv.2.1, fun T t => ?_⟩
    obtain ⟨R, a, ha⟩ := hv.2.2 T t
    have : Etale (yoneda.preimage (a.a ≫ R.toBase)) := ha
    exact ⟨R, a, inferInstanceAs (Smooth (yoneda.preimage (a.a ≫ R.toBase)))⟩
  exact ⟨I, V, w, v, s, hv, hs, hsm, ⟨e⟩,
    isLocallyNoetherian_chartScheme finiteX v hsm s e, hi, hw, hp⟩

end HodgeAtoms
