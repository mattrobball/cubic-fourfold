module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.rational_section_pullback_tensor_power.module_pullback_type_unit
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_symmetric_monoidal.child2_epsilon
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.rational_section_pullback_tensor_power.direct_image_pure_tensor

public section

open CategoryTheory CategoryTheory.Sheaf MonoidalCategory
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms.Stack

universe w

/-- The comparison for scalar extension preserves the unit section, using
the module unit isomorphism whose inverse transposes to the direct-image unit. -/
@[blueprint "HodgeAtoms.Stack.modulePullbackUnitUnderlyingMap_one"]
theorem modulePullbackUnitUnderlyingMap_one
    {C D : Type w} [Category.{w} C] [Category.{w} D]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D}
    [J.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [K.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [HasWeakSheafify J AddCommGrpCat.{w}] [HasWeakSheafify K AddCommGrpCat.{w}]
    [J.WEqualsLocallyBijective AddCommGrpCat.{w}] [K.WEqualsLocallyBijective AddCommGrpCat.{w}]
    {R : Sheaf J CommRingCat.{w}} {S : Sheaf K CommRingCat.{w}}
    (φ : RingedToposMorphism R S)
    (e : 𝟙_ (SheafOfModules.{w} (ringCatSheaf S)) ≅
      (modulePullback R S φ).obj (𝟙_ (SheafOfModules.{w} (ringCatSheaf R))))
    (he : (modulePullbackDirectImageAdjunction R S φ).unit.app (𝟙_ _) ≫
      (moduleDirectImage φ).map e.inv = moduleDirectImageLaxMonoidalEpsilon φ)
    (t : 𝟙_ (Sheaf K (Type w)) ⟶ φ.geometric.L.obj (𝟙_ (Sheaf J (Type w)))) :
    let U := SheafOfModules.toSheaf (ringCatSheaf R) ⋙ sheafCompose J (forget AddCommGrpCat.{w})
    let W := SheafOfModules.toSheaf (ringCatSheaf S) ⋙ sheafCompose K (forget AddCommGrpCat.{w})
    let r : 𝟙_ (Sheaf J (Type w)) ⟶ U.obj (𝟙_ _) := ObjectProperty.homMk
      { app := fun V => TypeCat.ofHom fun _ => (1 : (ringCatSheaf R).obj.obj V)
        naturality := fun _ _ f => by ext _; exact (map_one ((ringCatSheaf R).obj.map f).hom).symm }
    let s : 𝟙_ (Sheaf K (Type w)) ⟶ W.obj (𝟙_ _) := ObjectProperty.homMk
      { app := fun V => TypeCat.ofHom fun _ => (1 : (ringCatSheaf S).obj.obj V)
        naturality := fun _ _ f => by ext _; exact (map_one ((ringCatSheaf S).obj.map f).hom).symm }
    t ≫ φ.geometric.L.map r ≫ modulePullbackUnitUnderlyingMap φ (𝟙_ _) = s ≫ W.map e.hom := by
  intro U W r s
  let : Limits.PreservesLimitsOfSize.{0, 0} φ.geometric.R :=
    φ.geometric.adj.rightAdjoint_preservesLimits
  let : Limits.PreservesFiniteProducts φ.geometric.R := inferInstance
  let : φ.geometric.R.Monoidal := Functor.Monoidal.ofChosenFiniteProducts φ.geometric.R
  let adj := φ.geometric.adj
  let ε := Functor.LaxMonoidal.ε φ.geometric.R
  let a := (adj.homEquiv _ _).symm ε
  have ha : t ≫ a = 𝟙 _ := Subsingleton.elim _ _
  have h : φ.geometric.L.map r ≫ modulePullbackUnitUnderlyingMap φ (𝟙_ _) ≫ W.map e.inv =
      a ≫ s := by
    apply (adj.homEquiv _ _).injective
    rw [Adjunction.homEquiv_naturality_left, Adjunction.homEquiv_naturality_right,
      Adjunction.homEquiv_naturality_right, show adj.homEquiv _ _ a = ε from
        (adj.homEquiv _ _).apply_symm_apply ε]
    have hu := modulePullbackTypeUnit_adj R S φ (𝟙_ _)
    have hd := directImage_under_map φ e.inv
    let u := (modulePullbackDirectImageAdjunction R S φ).unit.app
      (𝟙_ (SheafOfModules.{w} (ringCatSheaf R)))
    let v := (moduleDirectImage φ).map e.inv
    have hε : U.map u ≫ U.map v = U.map (moduleDirectImageLaxMonoidalEpsilon φ) :=
      (U.map_comp u v).symm.trans (congrArg U.map he)
    rw [hu, hd]
    refine (congrArg (fun m => r ≫ m) hε).trans ?_
    apply InducedCategory.hom_ext
    ext V x
    exact moduleDirectImageLaxMonoidalEpsilon_one R S φ V
  calc
    _ = t ≫ (φ.geometric.L.map r ≫ modulePullbackUnitUnderlyingMap φ (𝟙_ _) ≫
        W.map e.inv) ≫ W.map e.hom := by
      have hw : W.map e.inv ≫ W.map e.hom = 𝟙 _ :=
        (W.map_comp e.inv e.hom).symm.trans ((congrArg W.map e.inv_hom_id).trans (W.map_id _))
      rw [Category.assoc, Category.assoc, hw, Category.comp_id]
    _ = _ := by rw [h, Category.assoc a, ← Category.assoc t, ha, Category.id_comp]

end HodgeAtoms.Stack
