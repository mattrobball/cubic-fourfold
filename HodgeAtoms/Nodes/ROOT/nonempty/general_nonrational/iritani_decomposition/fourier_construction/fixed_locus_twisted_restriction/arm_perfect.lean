module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.dual_compose
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.unit_triangle
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.trace_duality.direct_perfect
public section
open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

attribute [local instance] smallEtaleHasDerivedCategory _root_.Child1
local notation "D[" X "]" => DerivedCategory (DifferentialStackModules X)

/-- Sections of the pulled-back tangent bundle on an arm are perfect
on the small étale site of the base. -/
theorem bigJFixed_arm_perfect {U X Y : StackInGroupoids.{0}}
    (hU : IsDeligneMumford U) (hX : IsDeligneMumford X) (hY : IsDeligneMumford Y)
    (r : StackInGroupoids.Hom U X) (G : StackInGroupoids.Hom U Y)
    (s : StackInGroupoids.Hom X (schemeStack (Spec (CommRingCat.of ℂ))))
    (hr : IsRepresentableWith (fun _ _ _ => True) r) (hc : hasAffineNodalSchemeCharts r)
    (tr : SchemeNodalTraceFamily.{0}) (htr : IsNormalizedSchemeTraceFamily tr)
    {K : D[Y]} (hK : IsBundleComplex K) :
    let W := (unboundedTotalDirectImage (inducedEtaleRingedToposMorphism r hX hU)).obj
      ((dmStackDerivedPullback G hY hU).obj (complexDual K))
    ∃ P : (etaleLocallyPerfect X.toSchPseudofunctor).FullSubcategory,
      Nonempty (W ≅ (etaleDerivedModuleEquivalence X hX).functor.obj P.obj.obj) := by
  obtain ⟨V,hV,⟨e⟩⟩ := isBundleComplex_pullback hU hY G (complexDual_isBundleComplex hK)
  obtain ⟨P,⟨i⟩⟩ := nodalDirectImage_perfect_of_affineCharts r s hU hX hr hc tr htr V hV
  exact ⟨P,⟨(unboundedTotalDirectImage (inducedEtaleRingedToposMorphism r hX hU)).mapIso e ≪≫ i⟩⟩

end HodgeAtoms.Stack
