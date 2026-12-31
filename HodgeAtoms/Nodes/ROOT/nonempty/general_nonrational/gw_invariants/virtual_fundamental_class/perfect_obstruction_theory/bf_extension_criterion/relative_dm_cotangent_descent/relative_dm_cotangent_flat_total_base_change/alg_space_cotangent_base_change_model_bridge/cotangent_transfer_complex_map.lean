module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.ringed_topos_cotangent_base_change
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.ringed_topos_cotangent_base_change.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.module_pullback_flat.inverse_image_preserves_flat
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.unbounded_flat_k_flat_resolutions_public.bounded_above_flat
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_symmetric_monoidal.child5_is_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_symmetric_monoidal.child5_comparison.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.smooth_target_relative_differential.cotangent_variable_differentials
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.isFiniteLocallyFree_flat
import Mathlib.RingTheory.Flat.EquationalCriterion
import Mathlib.Algebra.Category.ModuleCat.Presheaf.Free
public import Mathlib.CategoryTheory.Sites.Point.Basic
public import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.ModuleStalkFunctor
public import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.SitePointStalkAdditive

public noncomputable section

namespace HodgeAtoms.Stack

open CategoryTheory CategoryTheory.Limits Opposite
open CategoryTheory.Sheaf
open TauCeti.SheafOfModules (ringCatSheaf)

universe w

set_option backward.isDefEq.respectTransparency false in
/-- The morphism of cochain complexes of sheaves of modules that presents the cotangent
comparison `ringedToposCotangentMap`: the termwise module pullback of the cotangent complex of `φ`,
transposed along the pullback-direct image adjunction and extended along the chain-complex
embedding. -/
def cotangentTransferComplexMap
    {C D : Type w} [SmallCategory C] [SmallCategory D]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D}
    [J.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [K.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [HasWeakSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
    [HasWeakSheafify K AddCommGrpCat.{w}] [K.WEqualsLocallyBijective AddCommGrpCat.{w}]
    {A B : Sheaf J CommRingCat.{w}} {A' B' : Sheaf K CommRingCat.{w}}
    (φ : A ⟶ B) (φ' : A' ⟶ B') (g : RingedToposMorphism B B')
    (a : (ringedInverseImage g.geometric).obj A ⟶ A')
    (comm : (ringedInverseImage g.geometric).map φ ≫ g.structureMap = a ≫ φ')
    [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf B))]
    [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf B'))] :=
  let F := modulePullback B B' g
  let adj : F ⊣ moduleDirectImage g :=
    CategoryTheory.Sheaf.modulePullbackDirectImageAdjunction B B' g
  let H := modulePullback_preserves_kflat_and_quasi_iso B B' g
  letI : F.Additive := H.choose
  let k := (ringedToposCotangentSimplicialMap_exists φ φ' g a comm).choose
  let s := cotangentSimplicialModuleOfSheafMap.{w} φ
  let t := cotangentSimplicialModuleOfSheafMap.{w} φ'
  let l : s ⋙ F ⟶ t := (adj.whiskerRight _).homEquiv s t |>.symm k
  let E := AlgebraicTopology.alternatingFaceMapComplexCompMapHomologicalComplexIso F
  let L := (AlgebraicTopology.alternatingFaceMapComplex _).obj s
  let m := (E.app s).hom ≫ (AlgebraicTopology.alternatingFaceMapComplex _).map l
  let n := (HomologicalComplex.mapExtendCanonicalIso F L ComplexShape.embeddingDownNat).hom ≫
    (ComplexShape.embeddingDownNat.extendFunctor _).map m
  n

set_option backward.isDefEq.respectTransparency false in
/-- If the comparison cochain map is a quasi-isomorphism, so is the cochain map `n` of
the hypothesis of `isIso_ringedToposCotangentMap_of_quasiIso`. -/
theorem quasiIso_chain_of_transferMap
    {C D : Type w} [SmallCategory C] [SmallCategory D]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D}
    [J.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [K.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [HasWeakSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
    [HasWeakSheafify K AddCommGrpCat.{w}] [K.WEqualsLocallyBijective AddCommGrpCat.{w}]
    {A B : Sheaf J CommRingCat.{w}} {A' B' : Sheaf K CommRingCat.{w}}
    (φ : A ⟶ B) (φ' : A' ⟶ B') (g : RingedToposMorphism B B')
    (a : (ringedInverseImage g.geometric).obj A ⟶ A')
    (comm : (ringedInverseImage g.geometric).map φ ≫ g.structureMap = a ≫ φ')
    [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf B))]
    [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf B'))]
    (h : QuasiIso (cotangentTransferComplexMap φ φ' g a comm)) :
      let F := modulePullback B B' g
      let adj : F ⊣ moduleDirectImage g :=
        CategoryTheory.Sheaf.modulePullbackDirectImageAdjunction B B' g
      let H := modulePullback_preserves_kflat_and_quasi_iso B B' g
      letI : F.Additive := H.choose
      let k := (ringedToposCotangentSimplicialMap_exists φ φ' g a comm).choose
      let s := cotangentSimplicialModuleOfSheafMap.{w} φ
      let t := cotangentSimplicialModuleOfSheafMap.{w} φ'
      let l : s ⋙ F ⟶ t := (adj.whiskerRight _).homEquiv s t |>.symm k
      let E := AlgebraicTopology.alternatingFaceMapComplexCompMapHomologicalComplexIso F
      let L := (AlgebraicTopology.alternatingFaceMapComplex _).obj s
      let m := (E.app s).hom ≫ (AlgebraicTopology.alternatingFaceMapComplex _).map l
      let n := (HomologicalComplex.mapExtendCanonicalIso F L ComplexShape.embeddingDownNat).hom ≫
        (ComplexShape.embeddingDownNat.extendFunctor _).map m
      QuasiIso n := by
  first
    | exact h
    | (unfold cotangentTransferComplexMap at h; exact h)

set_option backward.isDefEq.respectTransparency false in
/-- If the stalk at `p` of the let-bound cochain map `n` of
`quasiIso_stalk_ringedToposCotangent_of_fundamental_quasiIso` is a
quasi-isomorphism, so is the stalk of `cotangentTransferComplexMap`. -/
theorem quasiIso_stalk_transferMap_of_let
    {C D : Type w} [SmallCategory C] [SmallCategory D]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D}
    [J.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [K.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [HasWeakSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
    [HasWeakSheafify K AddCommGrpCat.{w}] [K.WEqualsLocallyBijective AddCommGrpCat.{w}]
    {A B : Sheaf J CommRingCat.{w}} {A' B' : Sheaf K CommRingCat.{w}}
    (φ : A ⟶ B) (φ' : A' ⟶ B') (g : RingedToposMorphism B B')
    (a : (ringedInverseImage g.geometric).obj A ⟶ A')
    (comm : (ringedInverseImage g.geometric).map φ ≫ g.structureMap = a ≫ φ')
    [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf B))]
    [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf B'))]
    (p : K.Point.{w})
    (h : let F := modulePullback B B' g
      let adj : F ⊣ moduleDirectImage g :=
        CategoryTheory.Sheaf.modulePullbackDirectImageAdjunction B B' g
      let H := modulePullback_preserves_kflat_and_quasi_iso B B' g
      letI : F.Additive := H.choose
      let k := (ringedToposCotangentSimplicialMap_exists φ φ' g a comm).choose
      let s := cotangentSimplicialModuleOfSheafMap.{w} φ
      let t := cotangentSimplicialModuleOfSheafMap.{w} φ'
      let l : s ⋙ F ⟶ t := (adj.whiskerRight _).homEquiv s t |>.symm k
      let E := AlgebraicTopology.alternatingFaceMapComplexCompMapHomologicalComplexIso F
      let L := (AlgebraicTopology.alternatingFaceMapComplex _).obj s
      let m := (E.app s).hom ≫ (AlgebraicTopology.alternatingFaceMapComplex _).map l
      let n := (HomologicalComplex.mapExtendCanonicalIso F L ComplexShape.embeddingDownNat).hom ≫
        (ComplexShape.embeddingDownNat.extendFunctor _).map m
      QuasiIso (((Stacks.sheafModuleFiberOfCommRing p B').mapHomologicalComplex
        (ComplexShape.up ℤ)).map n)) :
    QuasiIso (((Stacks.sheafModuleFiberOfCommRing p B').mapHomologicalComplex
      (ComplexShape.up ℤ)).map (cotangentTransferComplexMap φ φ' g a comm)) := by
  first
    | exact h
    | (unfold cotangentTransferComplexMap; exact h)

end HodgeAtoms.Stack
