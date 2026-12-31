module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.dual_evaluation.dual_realization
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.dual_evaluation.dual_realization
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.dual_evaluation.natural
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.dual_evaluation.cochain_square

/-! # Interface of the realization of the derived dual of a pulled back complex -/

public section

open CategoryTheory MonoidalCategory MonoidalClosed Opposite
open CategoryTheory.Sheaf
open TauCeti.SheafOfModules (ringCatSheaf)

set_option synthInstance.maxSize 512

namespace HodgeAtoms.Stack

universe w

/-- Two squares of maps into duals, pasted along a map of the dualized objects. -/
private theorem realization_natural_glue {A : Type*} [Category* A] [MonoidalCategory A]
    [MonoidalClosed A] {M M' N N' X X' Y Y' : A} {a : M ⟶ M'} {b : M' ⟶ N'} {c : M ⟶ N}
    {d : N ⟶ N'} (h₁ : a ≫ b = c ≫ d) {e : N ⟶ (ihom Y).obj (𝟙_ A)} {e' : N' ⟶ (ihom Y').obj (𝟙_ A)}
    {y : Y' ⟶ Y} (h₂ : d ≫ e' = e ≫ (pre y).app (𝟙_ A)) {q : X ⟶ Y} {q' : X' ⟶ Y'} {x : X' ⟶ X}
    (h₃ : x ≫ q = q' ≫ y) :
    a ≫ b ≫ e' ≫ (pre q').app (𝟙_ A) = (c ≫ e ≫ (pre q).app (𝟙_ A)) ≫ (pre x).app (𝟙_ A) := by
  have h₄ : (pre y).app (𝟙_ A) ≫ (pre q').app (𝟙_ A) =
      (pre q).app (𝟙_ A) ≫ (pre x).app (𝟙_ A) := by
    rw [← NatTrans.comp_app, ← NatTrans.comp_app, ← pre_map, ← pre_map, h₃]
  rw [reassoc_of% h₁, reassoc_of% h₂, h₄]
  simp only [Category.assoc]

variable {C D : Type w} [SmallCategory.{w} C] [SmallCategory.{w} D]
  {J : GrothendieckTopology C} {K : GrothendieckTopology D}
  [J.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
  [K.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
  [HasWeakSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
  [HasWeakSheafify K AddCommGrpCat.{w}] [K.WEqualsLocallyBijective AddCommGrpCat.{w}]
  (R : Sheaf J CommRingCat.{w}) (S : Sheaf K CommRingCat.{w}) (g : RingedToposMorphism R S)
  [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf R))]
  [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf S))]

/-- The realization of the derived dual, written out. -/
theorem pullbackDualRealization_eq [(modulePullback R S g).Additive]
    (P : CochainComplex (SheafOfModules.{w} (ringCatSheaf R)) ℤ) :
    letI := derived_monoidal_structure S
    letI := (derivedSheafMonoidalClosed S).some
    pullbackDualRealization R S g P =
      DerivedCategory.Q.map (pullbackCochainDualComparison R S g P) ≫
        derivedDualEvaluation S
          (((modulePullback R S g).mapHomologicalComplex (ComplexShape.up ℤ)).obj P) ≫
          (pre ((ringedToposPullbackCochainComparison R S g).app P)).app (𝟙_ _) := by
  rfl

/-- The realization of the derived dual of a pulled back complex is natural in the complex. -/
theorem pullbackDualRealization_naturality [(modulePullback R S g).Additive]
    {P P' : CochainComplex (SheafOfModules.{w} (ringCatSheaf R)) ℤ} (φ : P' ⟶ P) :
    letI := derived_monoidal_structure S
    letI := (derivedSheafMonoidalClosed S).some
    DerivedCategory.Q.map (((modulePullback R S g).mapHomologicalComplex (ComplexShape.up ℤ)).map
        ((sheafCochainDual R).map φ.op)) ≫ pullbackDualRealization R S g P' =
      pullbackDualRealization R S g P ≫
        (pre ((ringedToposTotalLeftPullback R S g).map (DerivedCategory.Q.map φ))).app (𝟙_ _) := by
  let _ := derived_monoidal_structure S
  let _ := (derivedSheafMonoidalClosed S).some
  let F := (modulePullback R S g).mapHomologicalComplex (ComplexShape.up ℤ)
  rw [pullbackDualRealization_eq, pullbackDualRealization_eq]
  refine realization_natural_glue (y := DerivedCategory.Q.map (F.map φ))
    (d := DerivedCategory.Q.map ((sheafCochainDual S).map (F.map φ).op)) ?_ ?_ ?_
  · exact (DerivedCategory.Q.map_comp _ _).symm.trans
      ((congrArg DerivedCategory.Q.map (pullbackCochainDualComparison_naturality R S g φ)).trans
        (DerivedCategory.Q.map_comp _ _))
  · exact isDerivedCochainDualEvaluation_naturality S (F.map φ) _
      (isDerivedCochainDualEvaluation_derivedDualEvaluation S _) _
      (isDerivedCochainDualEvaluation_derivedDualEvaluation S _)
  · exact (ringedToposPullbackCochainComparison R S g).naturality φ

end HodgeAtoms.Stack
