module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.cotangent_tower_pullback_comparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.derived_pullback_direct_image_adjunction.ringed_topos_pullback_cochain_comparison
public import HodgeConjecture.Mathlib.Algebra.Homology.MapExtend
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_symmetric_monoidal.child1
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.ringed_topos_cotangent_complex_public.cotangentCochainComplexOfSheafMap

public noncomputable section

open CategoryTheory
open CategoryTheory.Sheaf
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms.Stack

universe w

variable {C D : Type w} [SmallCategory C] [SmallCategory D]
  {J : GrothendieckTopology C} {K : GrothendieckTopology D}
  [J.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
  [K.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
  [HasWeakSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
  [HasWeakSheafify K AddCommGrpCat.{w}] [K.WEqualsLocallyBijective AddCommGrpCat.{w}]
  {A B : Sheaf J CommRingCat.{w}} {R : Sheaf K CommRingCat.{w}}
  [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf B))]
  [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf R))]

/-- The map from the derived pullback of the cotangent complex of `t : A ⟶ B` to the first
term of the tower row: transpose `κ` across module pullback and direct image, apply the
alternating face complex, and compose with the derived-to-degreewise pullback comparison. -/
@[blueprint "cotangent_tower_pullback_derived_map"]
def cotangentTowerPullbackDerivedMap (t : A ⟶ B) (g : RingedToposMorphism B R)
    (κ : CotangentTowerPullbackMap t g) :
    (ringedToposTotalLeftPullback B R g).obj
      (DerivedCategory.Q.obj (cotangentCochainComplexOfSheafMap t)) ⟶
      DerivedCategory.Q.obj
        (cotangentTowerRow ((ringedInverseImage g.geometric).map t) g.structureMap).X₁ := by
  let F := modulePullback B R g
  let adj : F ⊣ moduleDirectImage g := modulePullbackDirectImageAdjunction B R g
  let H := modulePullback_preserves_kflat_and_quasi_iso B R g
  letI : F.Additive := H.choose
  let s := cotangentSimplicialModuleOfSheafMap t
  let l : s ⋙ F ⟶ towerFirstSimplicial t g :=
    (adj.whiskerRight _).homEquiv s (towerFirstSimplicial t g) |>.symm κ
  let E := AlgebraicTopology.alternatingFaceMapComplexCompMapHomologicalComplexIso F
  let L := (AlgebraicTopology.alternatingFaceMapComplex _).obj s
  let m := (E.app s).hom ≫ (AlgebraicTopology.alternatingFaceMapComplex _).map l
  let n := (HomologicalComplex.mapExtendCanonicalIso F L ComplexShape.embeddingDownNat).hom ≫
    (ComplexShape.embeddingDownNat.extendFunctor _).map m
  exact (CategoryTheory.Sheaf.ringedToposPullbackCochainComparison B R g).app
      (cotangentCochainComplexOfSheafMap.{w} t) ≫ DerivedCategory.Q.map n

/-- `ζ` is the derived comparison induced by a simplicial pullback comparison `κ`. -/
def IsCotangentTowerPullbackDerivedMap (t : A ⟶ B) (g : RingedToposMorphism B R)
    (ζ : (ringedToposTotalLeftPullback B R g).obj
      (DerivedCategory.Q.obj (cotangentCochainComplexOfSheafMap t)) ⟶
      DerivedCategory.Q.obj
        (cotangentTowerRow ((ringedInverseImage g.geometric).map t) g.structureMap).X₁) : Prop :=
  ∃ κ : CotangentTowerPullbackMap t g,
    IsCotangentTowerPullbackComparison t g κ ∧ ζ = cotangentTowerPullbackDerivedMap t g κ

end HodgeAtoms.Stack
