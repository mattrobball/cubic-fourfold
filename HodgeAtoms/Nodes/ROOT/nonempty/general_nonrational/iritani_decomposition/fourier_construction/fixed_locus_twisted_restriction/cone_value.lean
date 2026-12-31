module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.normal_cone_canonical_chart_law
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.normal_cone_section_value
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.normal_cone_section_value.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.section_value_at_cone_point.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.smooth_ambient_cone_geometry.normal_cone_functorial_map.linear_form

public noncomputable section
open CategoryTheory AlgebraicGeometry Limits Opposite
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.normal_cone_from_graded_ideal
open HodgeAtoms.Stack HodgeAtoms.Stack.SmoothAmbientConeGeometry
open scoped AlgebraicGeometry
namespace HodgeAtoms

/-- Evaluation of an ambient equation on the normal cone reads the
degree-one element in the associated graded chart. -/
theorem bigJFixed_cone_value {U P : Scheme.{0}} (i : U ⟶ P) [AlgebraicGeometry.IsClosedImmersion i]
    (h : IsAffineOpen (⊤ : P.Opens)) (T : Over U) (c : T ⟶ Over.mk i.normalConeToBase) :
    let W : P.affineOpens := ⟨⊤, h⟩
    let D := Scheme.AffineZariskiSite.relativeGluingData (gradedStructureMap_coequifibered i.ker)
    ∀ (χ : T.left ⟶ Spec (CommRingCat.of (i.ker.ideal W).AssociatedGraded)),
      c.left ≫ (normalConeAmbientGluingIso i).hom.left ≫ pullback.fst D.toBase i = χ ≫ D.cover.f W →
      ∀ (x : ↥(i.ker.ideal W ^ 1)) (hx : (x : Γ(P, ⊤)) ∈ i.ker.sections ⊤),
      normalConeSectionValue i T c (Scheme.Modules.Hom.app i.conormalObjIsoPullbackKer.inv ⊤
        (i.pullbackSections i.ker.sheaf ⊤ (i.ker.sectionMk x hx))) =
      χ.appTop ((Scheme.ΓSpecIso _).inv (Ideal.AssociatedGraded.mk _ 1 x)) := by
  intro W D χ hc x hx
  have he := degreeOne_embedding_class i (isNormalConeDegreeOneEmbedding_canonical i)
    T c W χ hc le_rfl x hx
  dsimp only at he
  rw [normalConeCanonicalDegreeOne_app, Category.assoc, Iso.inv_hom_id, Category.comp_id] at he
  erw [Scheme.Hom.pullbackSectionsLE_top T.hom i.conormal.obj] at he
  rw [normalConeSectionValue_def, conePointSectionValue_eq]
  exact he

end HodgeAtoms
