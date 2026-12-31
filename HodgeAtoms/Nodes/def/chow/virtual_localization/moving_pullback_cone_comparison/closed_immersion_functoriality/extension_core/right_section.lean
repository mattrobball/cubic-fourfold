module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.def.chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.strict_representative
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.conormal_frame.api
import HodgeAtoms.Nodes.def.chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.chart_pairing
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.chart_evaluation
import HodgeAtoms.Nodes.def.locally_free_section_zero_substack.stack_tautological_line_subbundle.stackFiniteLocallyFree_toEtaleSection.api
import HodgeAtoms.Nodes.def.locally_free_section_zero_substack.stack_finite_locally_free_to_etale_map.api
public section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces MonoidalCategory
open scoped Bicategory Pseudofunctor.StrongTrans
open TauCeti.SheafOfModules (ringCatSheaf)
open HomologicalComplex

namespace HodgeAtoms.Stack

set_option quotPrecheck false in
local notation "Mod(" X ")" => SheafOfModules.{1} (ringCatSheaf (structureSheafCommRing X))

attribute [local instance] smallEtaleHasDerivedCategory etaleSite_hasPullbacks

theorem coneSpecialization_rightSection {X S : StackInGroupoids.{0}}
    {p : X.toSchPseudofunctor ⟶ S.toSchPseudofunctor}
    (hX : IsDeligneMumford X) (W : RelativeConeEmbeddingChart p)
    (U A : StackFiniteLocallyFreeModule X) (j : U.carrier ⟶ A.carrier) :
    let Z := (normalSheafChartEtaleObject W).object
    let pt := Functor.elementsMk Z.V.obj (op W.U) (𝟙 W.U)
    ∀ (x : U.carrier.val.obj (op W.point))
      (u : ModuleCat.sectionsSubmodule (etaleSectionsFunctor A.carrier Z)),
      u.1 pt = j.val.app (op W.point) x →
    ∃ s : ModuleCat.sectionsSubmodule (etaleSectionsFunctor U.carrier Z), s.1 pt = x ∧
      (stackFiniteLocallyFree_toEtaleMap j).val.app (op Z)
        (stackFiniteLocallyFree_toEtaleSection U (op Z) s) =
          stackFiniteLocallyFree_toEtaleSection A (op Z) u := by
  intro Z pt x u hu
  obtain ⟨k,_,ev⟩ := regularSpecialization_chartSectionEval hX W
  obtain ⟨e,_,he⟩ := ev U
  obtain ⟨a,_,ha⟩ := ev A
  obtain ⟨s,hs⟩ := (stackFiniteLocallyFree_toEtaleSection_bijective U (op Z)).surjective (e.symm x)
  have h : s.1 pt = x := (he s).symm.trans ((congrArg e hs).trans (e.apply_symm_apply _))
  let t : ModuleCat.sectionsSubmodule (etaleSectionsFunctor A.carrier Z) :=
    ⟨fun l => j.val.app (op (etaleElemToCoGroth Z l)) (s.1 l), by
      intro i i' f
      exact (congrArg (fun k => k.hom (s.1 i))
        (j.val.naturality (etaleElemHomToCoGroth Z f).op)).symm.trans
        (congrArg (j.val.app (op (etaleElemToCoGroth Z i'))) (s.2 f))⟩
  refine ⟨s,h,(stackFiniteLocallyFree_toEtaleMap_section j (op Z) s t (fun _ => rfl)).trans
    (a.injective ((ha t).trans (Eq.trans ?_ (ha u).symm)))⟩
  exact (congrArg (j.val.app (op W.point)) h).trans hu.symm

end HodgeAtoms.Stack
