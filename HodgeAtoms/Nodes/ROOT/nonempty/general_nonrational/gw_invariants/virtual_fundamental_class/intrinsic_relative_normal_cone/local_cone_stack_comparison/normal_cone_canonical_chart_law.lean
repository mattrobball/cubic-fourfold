module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.normal_cone_from_graded_ideal.ambient_gluing.normalConeAmbientGluingIso
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.is_normal_cone_degree_one_embedding
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.normal_cone_canonical_degree_one
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.normal_cone_degree_one_native_comparison

public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite Limits TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- The canonical degree-one map is a degree-one embedding for the comparison of the normal
cone with the cone glued from affine charts. -/
theorem isNormalConeDegreeOneEmbedding_canonical {U P : Scheme.{u}} (i : U ⟶ P)
    [IsClosedImmersion i] :
    IsNormalConeDegreeOneEmbedding i (HodgeAtoms.normalConeAmbientGluingIso i)
      (normalConeCanonicalDegreeOne i) := by
  refine ⟨fun T => normalConeCanonicalDegreeOne_injective i T, ?_⟩
  intro C D T c W χ hc x
  let e0 := Classical.choice (HodgeAtoms.normalConeOverIsoAmbientGluing i)
  let can := HodgeAtoms.normalConeAmbientGluingIso i
  let c0 : T ⟶ Over.mk i.normalConeToBase := c ≫ can.hom ≫ e0.inv
  have hback : c0 ≫ (e0 ≪≫ can.symm).hom = c := by
    simp only [c0, Iso.trans_hom, Iso.symm_hom, Category.assoc, Iso.inv_hom_id_assoc,
      Iso.hom_inv_id, Category.comp_id]
  have hfwd : c0 ≫ e0.hom = c ≫ can.hom := by
    simp only [c0, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  have hval : (normalConeDegreeOneEmbedding i e0).choose.app (op T) c0 =
      (normalConeCanonicalDegreeOne i).app (op T) c := by
    have hnat := normalConeDegreeOneNativeComparison i T c0
    dsimp only at hnat
    rw [hnat, normalConeCanonicalDegreeOne_app]
    exact congrArg (fun z => relativeSpecSymmetricAlgebraPullbackHomEquiv i.conormal T z ≫
        (Scheme.Modules.pullbackObjUnitIso T.hom).inv)
      ((Category.assoc _ _ _).symm.trans
        (congrArg (· ≫ (MorphismProperty.Over.forget _ _ U).map i.normalConeToNormalSheafOver)
          hback))
  have hc0 : c0.left ≫ e0.hom.left ≫ pullback.fst D.toBase i = χ ≫ D.cover.f W := by
    have hleft : c0.left ≫ e0.hom.left = c.left ≫ can.hom.left :=
      congrArg CommaMorphism.left hfwd
    exact (Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ pullback.fst D.toBase i) hleft).trans
        ((Category.assoc _ _ _).trans hc))
  have h := (normalConeDegreeOneEmbedding i e0).choose_spec.2 T c0 W χ hc0 x
  dsimp only at h ⊢
  rw [hval] at h
  exact h

end HodgeAtoms.Stack
