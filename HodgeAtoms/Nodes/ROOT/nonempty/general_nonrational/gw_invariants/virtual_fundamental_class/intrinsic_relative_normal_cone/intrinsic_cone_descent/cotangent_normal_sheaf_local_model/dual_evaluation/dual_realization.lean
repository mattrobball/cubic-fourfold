module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.dual_evaluation
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.dual_evaluation.pullback_cochain_dual
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.derived_pullback_direct_image_adjunction.ringed_topos_pullback_cochain_comparison
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.dual_evaluation.natural

/-! # The derived dual of a pulled back complex, realized by the pullback of the signed dual -/

public section

open CategoryTheory MonoidalCategory MonoidalClosed Opposite
open CategoryTheory.Sheaf
open TauCeti.SheafOfModules (ringCatSheaf)

set_option synthInstance.maxSize 512

namespace HodgeAtoms.Stack

universe u w

section evaluation

variable {C : Type u} [SmallCategory C] {J : GrothendieckTopology C}
  [J.HasSheafCompose (forget₂ CommRingCat RingCat.{u})]
  [HasWeakSheafify J AddCommGrpCat.{u}] [J.WEqualsLocallyBijective AddCommGrpCat.{u}]
  (R : Sheaf J CommRingCat.{u}) [HasDerivedCategory.{w} (SheafOfModules.{u} (ringCatSheaf R))]

/-- The map from the signed dual of a complex of modules to its derived dual induced by
evaluation. -/
@[blueprint "derived_dual_evaluation_map"]
noncomputable def derivedDualEvaluation
    (P : CochainComplex (SheafOfModules.{u} (ringCatSheaf R)) ℤ) :
    letI := derived_monoidal_structure R
    letI := (derivedSheafMonoidalClosed R).some
    DerivedCategory.Q.obj ((sheafCochainDual R).obj (op P)) ⟶
      (ihom (DerivedCategory.Q.obj P)).obj (𝟙_ (DerivedCategory (SheafOfModules.{u} (ringCatSheaf R)))) :=
  (exists_isDerivedCochainDualEvaluation R P).choose

/-- The map `derivedDualEvaluation` is induced by evaluation. -/
theorem isDerivedCochainDualEvaluation_derivedDualEvaluation
    (P : CochainComplex (SheafOfModules.{u} (ringCatSheaf R)) ℤ) :
    isDerivedCochainDualEvaluation R P (derivedDualEvaluation R P) :=
  (exists_isDerivedCochainDualEvaluation R P).choose_spec

end evaluation

variable {C D : Type w} [SmallCategory.{w} C] [SmallCategory.{w} D]
  {J : GrothendieckTopology C} {K : GrothendieckTopology D}
  [J.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
  [K.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
  [HasWeakSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
  [HasWeakSheafify K AddCommGrpCat.{w}] [K.WEqualsLocallyBijective AddCommGrpCat.{w}]
  (R : Sheaf J CommRingCat.{w}) (S : Sheaf K CommRingCat.{w}) (g : RingedToposMorphism R S)
  [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf R))]
  [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf S))]

/-- For a morphism of ringed topoi and a complex `P`, the map from the termwise pullback of the
signed dual of `P` to the derived dual of the derived pullback of `P`: the comparison with the signed
dual of the termwise pullback, followed by the evaluation map and by the dual of the comparison of
the derived with the termwise pullback. -/
@[blueprint "pulled_back_dual_realization"]
noncomputable def pullbackDualRealization [(modulePullback R S g).Additive]
    (P : CochainComplex (SheafOfModules.{w} (ringCatSheaf R)) ℤ) :
    letI := derived_monoidal_structure S
    letI := (derivedSheafMonoidalClosed S).some
    DerivedCategory.Q.obj (((modulePullback R S g).mapHomologicalComplex (ComplexShape.up ℤ)).obj
        ((sheafCochainDual R).obj (op P))) ⟶
      (ihom ((ringedToposTotalLeftPullback R S g).obj (DerivedCategory.Q.obj P))).obj
        (𝟙_ (DerivedCategory (SheafOfModules.{w} (ringCatSheaf S)))) :=
  letI := derived_monoidal_structure S
  letI := (derivedSheafMonoidalClosed S).some
  DerivedCategory.Q.map (pullbackCochainDualComparison R S g P) ≫
    derivedDualEvaluation S (((modulePullback R S g).mapHomologicalComplex (ComplexShape.up ℤ)).obj P) ≫
      (pre ((ringedToposPullbackCochainComparison R S g).app P)).app (𝟙_ _)

end HodgeAtoms.Stack
