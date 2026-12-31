module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.module_direct_image
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_symmetric_monoidal.child1
public import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.section_order_chart_data_pulled_module_compat.module_pullback_unit_underlying_map
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_symmetric_monoidal.child1.api

public section

open CategoryTheory Opposite
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms.Stack

universe w

/-- Unfolding formula for the underlying presheaf morphism of
`Sheaf.modulePullbackUnitUnderlyingMap`. -/
theorem modulePullbackTypeUnit_hom_eq
    {C D : Type w} [Category.{w} C] [Category.{w} D]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D}
    [J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
    [K.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
    [HasWeakSheafify K AddCommGrpCat.{w}]
    [K.WEqualsLocallyBijective AddCommGrpCat.{w}]
    (R : Sheaf J CommRingCat.{w}) (S : Sheaf K CommRingCat.{w})
    (φ : Sheaf.RingedToposMorphism R S)
    (M : SheafOfModules.{w} (ringCatSheaf R)) :
    let α := (sheafCompose K (forget₂ CommRingCat RingCat.{w})).map φ.structureMap ≫
      (Functor.sheafPushforwardContinuousId RingCat.{w} K).inv.app (ringCatSheaf S)
    letI : (PresheafOfModules.pushforward.{w} (F := 𝟭 D) α.hom).IsRightAdjoint :=
      Functor.isRightAdjoint_of_leftAdjointObjIsDefined_eq_top
        (PresheafOfModules.pullbackObjIsDefined_eq_top (F := 𝟭 D) α.hom)
    letI : (SheafOfModules.pushforward.{w} α).IsRightAdjoint :=
      (SheafOfModules.PullbackConstruction.adjunction.{w}
        (F := 𝟭 D) (J := K) (K := K) α).isRightAdjoint
    (Sheaf.modulePullbackUnitUnderlyingMap φ M).hom =
      Functor.whiskerRight ((PresheafOfModules.toPresheaf _).map
        ((SheafOfModules.pullbackPushforwardAdjunction.{w} α).unit.app
          ((Sheaf.moduleInverseImage φ.geometric R).obj M)).val)
        (CategoryTheory.forget AddCommGrpCat.{w}) := by
  exact congrArg InducedCategory.Hom.hom (Sheaf.modulePullbackUnitUnderlyingMap_apply φ M)

/-- Applying `φ.geometric.R` to the underlying sheaf-of-types map of a module-sheaf morphism `f`
agrees with taking the underlying sheaf-of-types map of `(Sheaf.moduleDirectImage φ).map f`. -/
theorem directImage_under_map
    {C D : Type w} [Category.{w} C] [Category.{w} D]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D}
    [J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
    [K.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
    {R : Sheaf J CommRingCat.{w}} {S : Sheaf K CommRingCat.{w}}
    (φ : Sheaf.RingedToposMorphism R S)
    {A B : SheafOfModules.{w} (ringCatSheaf S)} (f : A ⟶ B) :
    φ.geometric.R.map ((SheafOfModules.toSheaf (ringCatSheaf S) ⋙
        sheafCompose K (CategoryTheory.forget AddCommGrpCat.{w})).map f) =
      (SheafOfModules.toSheaf (ringCatSheaf R) ⋙
        sheafCompose J (CategoryTheory.forget AddCommGrpCat.{w})).map
          ((Sheaf.moduleDirectImage φ).map f) := rfl

section Helpers

set_option backward.isDefEq.respectTransparency false

/-- On sections at `V`, the unit of `moduleInverseImageDirectImageAdjunction` is the geometric
adjunction unit on the underlying sheaf of types. -/
private theorem moduleInverseImageDirectImageAdjunction_unit_apply
    {C D : Type w} [Category.{w} C] [Category.{w} D]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D}
    [J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
    [K.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
    {R : Sheaf J CommRingCat.{w}} {S : Sheaf K CommRingCat.{w}}
    (φ : Sheaf.RingedToposMorphism R S)
    (M : SheafOfModules.{w} (ringCatSheaf R)) (V : Cᵒᵖ) (x : M.val.obj V) :
    (((Sheaf.moduleInverseImageDirectImageAdjunction φ).unit.app M).val.app V).hom x =
      (φ.geometric.adj.unit.app ((SheafOfModules.toSheaf (ringCatSheaf R) ⋙
        sheafCompose J (CategoryTheory.forget AddCommGrpCat.{w})).obj M)).hom.app V x := by
  dsimp only [Sheaf.moduleInverseImageDirectImageAdjunction]
  rw [Adjunction.mkOfUnitCounit_unit]
  rfl

/-- Abstract evaluation of the identity-structure direct image of a morphism into a pushed-forward
module sheaf, avoiding unfolding the target module sheaf inside `φ.geometric.R.map`. -/
private theorem moduleDirectImage_idStruct_pushforward_map_apply
    {C D : Type w} [Category.{w} C] [Category.{w} D]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D}
    [J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
    [K.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
    {R : Sheaf J CommRingCat.{w}} {S : Sheaf K CommRingCat.{w}}
    (φ : Sheaf.RingedToposMorphism R S)
    {A : SheafOfModules.{w} (ringCatSheaf ((Sheaf.ringedInverseImage φ.geometric).obj R))}
    {N : SheafOfModules.{w} (ringCatSheaf S)}
    (h : A ⟶ (SheafOfModules.pushforward.{w} (Sheaf.modulePullbackRingMap φ)).obj N)
    (u : (SheafOfModules.toSheaf (ringCatSheaf ((Sheaf.ringedInverseImage φ.geometric).obj R)) ⋙
        sheafCompose K (CategoryTheory.forget AddCommGrpCat.{w})).obj A ⟶
      (SheafOfModules.toSheaf (ringCatSheaf S) ⋙
        sheafCompose K (CategoryTheory.forget AddCommGrpCat.{w})).obj N)
    (hu : u.hom = Functor.whiskerRight ((PresheafOfModules.toPresheaf _).map h.val)
      (CategoryTheory.forget AddCommGrpCat.{w}))
    (V : Cᵒᵖ)
    (y : ((Sheaf.moduleDirectImage
      { geometric := φ.geometric,
        structureMap := 𝟙 ((Sheaf.ringedInverseImage φ.geometric).obj R) }).obj A).val.obj V) :
    (((Sheaf.moduleDirectImage
      { geometric := φ.geometric,
        structureMap := 𝟙 ((Sheaf.ringedInverseImage φ.geometric).obj R) }).map h).val.app V).hom y =
    (φ.geometric.R.map u).hom.app V y := by
  have hu' : u = (SheafOfModules.toSheaf _ ⋙
      sheafCompose K (CategoryTheory.forget AddCommGrpCat.{w})).map h := by
    apply InducedCategory.hom_ext
    exact hu
  rw [hu']
  rfl

end Helpers

section IrreducibleUnit

attribute [local irreducible] SheafOfModules.pullback SheafOfModules.pushforward
  Sheaf.moduleInverseImage

/-- Sectionwise evaluation of the unit of `modulePullbackCompAdjunction` via
`Adjunction.comp_unit_app`. -/
private theorem modulePullbackCompAdjunction_unit_app_apply
    {C D : Type w} [Category.{w} C] [Category.{w} D]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D}
    [K.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
    [HasWeakSheafify K AddCommGrpCat.{w}]
    [K.WEqualsLocallyBijective AddCommGrpCat.{w}]
    (R : Sheaf J CommRingCat.{w}) (S : Sheaf K CommRingCat.{w})
    (φ : Sheaf.RingedToposMorphism R S)
    (M : SheafOfModules.{w} (ringCatSheaf R)) (V : Cᵒᵖ) (x : M.val.obj V) :
    letI : (PresheafOfModules.pushforward.{w} (F := 𝟭 D)
        (Sheaf.modulePullbackRingMap φ).hom).IsRightAdjoint :=
      Functor.isRightAdjoint_of_leftAdjointObjIsDefined_eq_top
        (PresheafOfModules.pullbackObjIsDefined_eq_top (F := 𝟭 D)
          (Sheaf.modulePullbackRingMap φ).hom)
    letI : (SheafOfModules.pushforward.{w} (Sheaf.modulePullbackRingMap φ)).IsRightAdjoint :=
      (SheafOfModules.PullbackConstruction.adjunction.{w}
        (F := 𝟭 D) (J := K) (K := K) (Sheaf.modulePullbackRingMap φ)).isRightAdjoint
    (((Sheaf.modulePullbackCompAdjunction R S φ).unit.app M).val.app V).hom x =
      (((Sheaf.moduleDirectImage
        { geometric := φ.geometric,
          structureMap := 𝟙 ((Sheaf.ringedInverseImage φ.geometric).obj R) }).map
        ((SheafOfModules.pullbackPushforwardAdjunction.{w} (Sheaf.modulePullbackRingMap φ)).unit.app
          ((Sheaf.moduleInverseImage φ.geometric R).obj M))).val.app V).hom
        ((((Sheaf.moduleInverseImageDirectImageAdjunction φ).unit.app M).val.app V).hom x) := by
  letI : (PresheafOfModules.pushforward.{w} (F := 𝟭 D)
      (Sheaf.modulePullbackRingMap φ).hom).IsRightAdjoint :=
    Functor.isRightAdjoint_of_leftAdjointObjIsDefined_eq_top
      (PresheafOfModules.pullbackObjIsDefined_eq_top (F := 𝟭 D)
        (Sheaf.modulePullbackRingMap φ).hom)
  letI : (SheafOfModules.pushforward.{w} (Sheaf.modulePullbackRingMap φ)).IsRightAdjoint :=
    (SheafOfModules.PullbackConstruction.adjunction.{w}
      (F := 𝟭 D) (J := K) (K := K) (Sheaf.modulePullbackRingMap φ)).isRightAdjoint
  dsimp only [Sheaf.modulePullbackCompAdjunction]
  exact congrArg (fun m => (m.val.app V).hom x)
    (Adjunction.comp_unit_app (Sheaf.moduleInverseImageDirectImageAdjunction φ)
      (SheafOfModules.pullbackPushforwardAdjunction.{w} (Sheaf.modulePullbackRingMap φ)) M)

end IrreducibleUnit

section PullbackUnitAdj

attribute [local irreducible] SheafOfModules.pullback Sheaf.moduleInverseImage

/-- The geometric-adjunction transpose of `Sheaf.modulePullbackUnitUnderlyingMap φ M` is the
underlying sheaf-of-types map of the `modulePullbackDirectImageAdjunction` unit at `M`. -/
theorem modulePullbackTypeUnit_adj
    {C D : Type w} [Category.{w} C] [Category.{w} D]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D}
    [J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
    [K.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
    [HasWeakSheafify K AddCommGrpCat.{w}]
    [K.WEqualsLocallyBijective AddCommGrpCat.{w}]
    (R : Sheaf J CommRingCat.{w}) (S : Sheaf K CommRingCat.{w})
    (φ : Sheaf.RingedToposMorphism R S)
    (M : SheafOfModules.{w} (ringCatSheaf R)) :
    (φ.geometric.adj.homEquiv _ _) (Sheaf.modulePullbackUnitUnderlyingMap φ M) =
      (SheafOfModules.toSheaf (ringCatSheaf R) ⋙
        sheafCompose J (CategoryTheory.forget AddCommGrpCat.{w})).map
          ((Sheaf.modulePullbackDirectImageAdjunction R S φ).unit.app M) := by
  let _ : (PresheafOfModules.pushforward.{w} (F := 𝟭 D)
      (Sheaf.modulePullbackRingMap φ).hom).IsRightAdjoint :=
    Functor.isRightAdjoint_of_leftAdjointObjIsDefined_eq_top
      (PresheafOfModules.pullbackObjIsDefined_eq_top (F := 𝟭 D)
        (Sheaf.modulePullbackRingMap φ).hom)
  let _ : (SheafOfModules.pushforward.{w} (Sheaf.modulePullbackRingMap φ)).IsRightAdjoint :=
    (SheafOfModules.PullbackConstruction.adjunction.{w}
      (F := 𝟭 D) (J := K) (K := K) (Sheaf.modulePullbackRingMap φ)).isRightAdjoint
  have hu := Sheaf.modulePullback_unit_underlying φ M
  dsimp only at hu
  rw [Adjunction.homEquiv_unit, Sheaf.modulePullbackUnitUnderlyingMap_apply]
  exact hu.symm

/-- Naturality of `Sheaf.modulePullbackUnitUnderlyingMap` in the module sheaf `M`. -/
theorem modulePullbackTypeUnit_nat
    {C D : Type w} [Category.{w} C] [Category.{w} D]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D}
    [J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
    [K.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
    [HasWeakSheafify K AddCommGrpCat.{w}]
    [K.WEqualsLocallyBijective AddCommGrpCat.{w}]
    (R : Sheaf J CommRingCat.{w}) (S : Sheaf K CommRingCat.{w})
    (φ : Sheaf.RingedToposMorphism R S)
    {M₁ M₂ : SheafOfModules.{w} (ringCatSheaf R)} (θ : M₁ ⟶ M₂) :
    φ.geometric.L.map ((SheafOfModules.toSheaf (ringCatSheaf R) ⋙
        sheafCompose J (CategoryTheory.forget AddCommGrpCat.{w})).map θ) ≫
      Sheaf.modulePullbackUnitUnderlyingMap φ M₂ =
    Sheaf.modulePullbackUnitUnderlyingMap φ M₁ ≫
      (SheafOfModules.toSheaf (ringCatSheaf S) ⋙
        sheafCompose K (CategoryTheory.forget AddCommGrpCat.{w})).map
          ((Sheaf.modulePullback R S φ).map θ) := by
  let underR := SheafOfModules.toSheaf (ringCatSheaf R) ⋙
    sheafCompose J (CategoryTheory.forget AddCommGrpCat.{w})
  apply (φ.geometric.adj.homEquiv _ _).injective
  rw [Adjunction.homEquiv_naturality_left, Adjunction.homEquiv_naturality_right,
    modulePullbackTypeUnit_adj R S φ M₁, modulePullbackTypeUnit_adj R S φ M₂,
    directImage_under_map φ]
  have h := congrArg (fun m => underR.map m)
    ((Sheaf.modulePullbackDirectImageAdjunction R S φ).unit.naturality θ)
  simp only [Functor.id_map, Functor.comp_map, Functor.map_comp] at h
  exact h

end PullbackUnitAdj

end HodgeAtoms.Stack
