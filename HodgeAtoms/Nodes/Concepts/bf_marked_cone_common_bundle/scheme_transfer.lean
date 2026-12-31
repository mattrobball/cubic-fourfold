module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.def.stack_layer.users.flat_pullback.native_flat_morphism
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.pure_relative_dimension
public import TauCeti.AlgebraicGeometry.Morphisms.PureRelativeDimension
import HodgeAtoms.Nodes.Concepts.bf_marked_cone_common_bundle_locally_split_compare
import HodgeAtoms.Nodes.Concepts.bf_marked_cone_common_bundle_locally_split_descent
import HodgeAtoms.Nodes.def.chow.equivariant_chow_mixed_functoriality_public.property_transfer
import HodgeAtoms.Nodes.def.chow.trivial_action_mixed_stage_projection
import HodgeAtoms.Nodes.Concepts.relative_behrend_fantechi_cone_presentation_public.quotient_chart.etale_chart
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.expected_dimension_and_chow_degree.cone_dimension.atlas_facts

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

set_option backward.isDefEq.respectTransparency false in
/-- Transfer geometry from schemes by identifying the image of the identity
point under a pair of chart equivalences. -/
theorem flatPure_of_chartEquivalences {A B : StackInGroupoids.{u}}
    {P Q : Scheme.{u}} (k : StackInGroupoids.Hom A B)
    (a : StackInGroupoids.Hom (schemeStack P) A)
    (b : StackInGroupoids.Hom (schemeStack Q) B)
    (ha : a.IsFiberwiseEquiv) (hb : b.IsFiberwiseEquiv)
    (f : P ⟶ Q) [LocallyOfFiniteType f] [Flat f] {d : ℕ} [PureRelativeDimension d f]
    (h : ∀ z : P ⟶ Q, ((b.app ⟨op P⟩).toFunctor.obj ⟨⟨z⟩⟩ ≅
      (k.app ⟨op P⟩).toFunctor.obj ((a.app ⟨op P⟩).toFunctor.obj ⟨⟨𝟙 P⟩⟩)) → z = f) :
    IsFlatMorphismDMStacks k ∧ IsPureRelativeDimensionDMStacks k d := by
  let y := (k.app ⟨op P⟩).toFunctor.obj ((a.app ⟨op P⟩).toFunctor.obj ⟨⟨𝟙 P⟩⟩)
  have : (b.app ⟨op P⟩).toFunctor.IsEquivalence :=
    (StackInGroupoids.Hom.isFiberwiseEquiv_iff b).mp hb P
  obtain ⟨⟨⟨z⟩⟩, ⟨i⟩⟩ := Functor.EssSurj.mem_essImage (b.app ⟨op P⟩).toFunctor y
  have hz := h z i
  subst z
  have he : (StackInGroupoids.yonedaEquiv P B).functor.obj (a.vcomp k) ≅
      (StackInGroupoids.yonedaEquiv P B).functor.obj ((schemeStackMap f).vcomp b) := by
    change y ≅ (b.app ⟨op P⟩).toFunctor.obj
      (((schemeStackMap f).app ⟨op P⟩).toFunctor.obj ⟨⟨𝟙 P⟩⟩)
    rw [schemeStackMap_app_id]
    exact i.symm
  obtain ⟨w⟩ := exists_iso_of_yonedaEquiv_iso (a.vcomp k) ((schemeStackMap f).vcomp b) he
  have sq : IsTwoCartesian a (schemeStackMap f) k b :=
    isTwoCartesian_of_isFiberwiseEquiv ha hb w.hom.as
      (fun U => by rw [← Pseudofunctor.StrongTrans.isoApp_hom]; infer_instance)
  have het := isRepresentableWith_of_fiberwiseEquiv_holdsViaSome
    (P := @Etale) (fun _ => inferInstance) b hb
  have hsur := isRepresentableWith_of_fiberwiseEquiv_holdsViaSome
    (P := @Surjective) (fun _ => inferInstance) b hb
  exact isFlat_and_pure_of_isTwoCartesian_of_locallyLiftable sq
    (locallyLiftable_of_isRepresentableWith b het hsur)
    schemeStackMap_isFlatMorphismDMStacks schemeStackMap_isPureRelativeDimensionDMStacks

end HodgeAtoms.Stack
