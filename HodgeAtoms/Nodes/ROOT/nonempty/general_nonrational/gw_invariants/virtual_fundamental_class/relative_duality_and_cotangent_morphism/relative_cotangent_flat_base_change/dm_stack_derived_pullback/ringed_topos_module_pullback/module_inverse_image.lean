module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.underlying_inverse_image_identification
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Defs
public import Mathlib.Algebra.Group.MinimalAxioms

/-!
# Inverse image of sheaves of modules

The data are the transported sectionwise operations. The coefficient ring is
exactly `ringedInverseImage`, with its existing underlying-set comparison.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory
open Functor.LaxMonoidal Functor.Monoidal
open TauCeti.SheafOfModules (ringCatSheaf)

universe w

namespace CategoryTheory.Sheaf

attribute [local instance high] SemiCartesianMonoidalCategory.toMonoidalCategory

variable {C D : Type w} [Category.{w} C] [Category.{w} D]
variable {J : GrothendieckTopology C} {K : GrothendieckTopology D}

/-- The existing underlying module sheaf is an internal additive group, with its section operations. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.module_inverse_image.internal_additive_structure", instance_reducible]
noncomputable def moduleSheafAdditiveObject (A : Sheaf J CommRingCat.{w})
    (M : SheafOfModules.{w} (ringCatSheaf A)) : AddGrpObj ((SheafOfModules.toSheaf (ringCatSheaf A) ⋙ sheafCompose J (forget AddCommGrpCat.{w})).obj M) where
  zero := ObjectProperty.homMk {
    app V := ↾(fun _ => 0 : PUnit → M.val.obj V)
    naturality V W g := by ext x; exact (M.val.map g).hom.map_zero.symm }
  add := ObjectProperty.homMk {
    app V := ↾(fun x => x.1 + x.2 : M.val.obj V × M.val.obj V → M.val.obj V)
    naturality V W g := by ext x; exact ((M.val.map g).hom.map_add x.1 x.2).symm }
  neg := ObjectProperty.homMk {
    app V := ↾(fun x => -x : M.val.obj V → M.val.obj V)
    naturality V W g := by ext x; exact ((M.val.map g).hom.map_neg x).symm }
  zero_add := by ext V x; exact zero_add (M := M.val.obj V) x.2
  add_zero := by ext V x; exact add_zero (M := M.val.obj V) x.1
  add_assoc := by ext V x; exact add_assoc (G := M.val.obj V) x.1.1 x.1.2 x.2
  left_neg := by ext V x; exact neg_add_cancel (G := M.val.obj V) x
  right_neg := by ext V x; exact add_neg_cancel (G := M.val.obj V) x

/-- Scalar multiplication of a module sheaf, as a morphism of its existing underlying sheaves. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.module_inverse_image.internal_scalar_action"]
noncomputable def moduleSheafScalarAction (A : Sheaf J CommRingCat.{w})
    (M : SheafOfModules.{w} (ringCatSheaf A)) : ((sheafCompose J (forget CommRingCat.{w})).obj A) ⊗ (SheafOfModules.toSheaf (ringCatSheaf A) ⋙ sheafCompose J (forget AddCommGrpCat.{w})).obj M ⟶ (SheafOfModules.toSheaf (ringCatSheaf A) ⋙ sheafCompose J (forget AddCommGrpCat.{w})).obj M :=
  ObjectProperty.homMk {
    app V := ↾(fun x => (x.1 • x.2 : M.val.obj V) :
      (ringCatSheaf A).obj.obj V × M.val.obj V → M.val.obj V)
    naturality V W g := by
      ext x
      exact (M.val.map_smul g x.1 x.2).symm }

/-- Addition, zero, negation, and scalar action on the inverse-image underlying sheaf. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.module_inverse_image.transported_operations"]
noncomputable def moduleInverseImageOperations (f : GeometricMorphism J K)
    (A : Sheaf J CommRingCat.{w}) (M : SheafOfModules.{w} (ringCatSheaf A)) :
    let X := f.L.obj ((SheafOfModules.toSheaf (ringCatSheaf A) ⋙ sheafCompose J (forget AddCommGrpCat.{w})).obj M)
    (X ⊗ X ⟶ X) × (𝟙_ (Sheaf K (Type w)) ⟶ X) × (X ⟶ X) ×
      (((sheafCompose K (forget CommRingCat.{w})).obj ((ringedInverseImage f).obj A)) ⊗ X ⟶ X) := by
  letI : @BraidedCategory (Sheaf J (Type w)) _
      CartesianMonoidalCategory.toSemiCartesianMonoidalCategory.toMonoidalCategory :=
    BraidedCategory.ofCartesianMonoidalCategory
  letI : @BraidedCategory (Sheaf K (Type w)) _
      CartesianMonoidalCategory.toSemiCartesianMonoidalCategory.toMonoidalCategory :=
    BraidedCategory.ofCartesianMonoidalCategory
  letI : PreservesFiniteLimits f.L := f.preservesFiniteLimits
  letI : f.L.Braided := Functor.Braided.ofChosenFiniteProducts f.L
  let X := (SheafOfModules.toSheaf (ringCatSheaf A) ⋙ sheafCompose J (forget AddCommGrpCat.{w})).obj M
  letI : AddGrpObj X := moduleSheafAdditiveObject A M
  letI : AddGrpObj (f.L.obj X) := CategoryTheory.Functor.addGrpObjObj (F := f.L)
  let e := (RingedToposMorphism.underlyingInverseImageIdentification f).app A
  exact ⟨AddMonObj.add (X := f.L.obj X), AddMonObj.zero (X := f.L.obj X),
    AddGrpObj.neg (X := f.L.obj X),
    (e.inv ▷ f.L.obj X) ≫ Functor.LaxMonoidal.μ f.L
      ((sheafCompose J (forget CommRingCat.{w})).obj A) X ≫ f.L.map (moduleSheafScalarAction A M)⟩

/-- The actual abelian-group structure on sections of the inverse-image sheaf. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.module_inverse_image.section_additive_structure", instance_reducible]
noncomputable def moduleInverseImageAddCommGroup (f : GeometricMorphism J K)
    (A : Sheaf J CommRingCat.{w}) (M : SheafOfModules.{w} (ringCatSheaf A)) (V : Dᵒᵖ) :
    AddCommGroup ((f.L.obj ((SheafOfModules.toSheaf (ringCatSheaf A) ⋙ sheafCompose J (forget AddCommGrpCat.{w})).obj M)).obj.obj V) := by
  let O := moduleInverseImageOperations f A M
  letI : Add ((f.L.obj ((SheafOfModules.toSheaf (ringCatSheaf A) ⋙ sheafCompose J (forget AddCommGrpCat.{w})).obj M)).obj.obj V) := ⟨fun a b => O.1.hom.app V (a, b)⟩
  letI : Zero ((f.L.obj ((SheafOfModules.toSheaf (ringCatSheaf A) ⋙ sheafCompose J (forget AddCommGrpCat.{w})).obj M)).obj.obj V) := ⟨O.2.1.hom.app V PUnit.unit⟩
  letI : Neg ((f.L.obj ((SheafOfModules.toSheaf (ringCatSheaf A) ⋙ sheafCompose J (forget AddCommGrpCat.{w})).obj M)).obj.obj V) := ⟨fun a => O.2.2.1.hom.app V a⟩
  have h :
      let X := f.L.obj ((SheafOfModules.toSheaf (ringCatSheaf A) ⋙ sheafCompose J (forget AddCommGrpCat.{w})).obj M)
      let O := moduleInverseImageOperations f A M
      let plus := fun a b : X.obj.obj V => O.1.hom.app V (a, b)
      let z : X.obj.obj V := O.2.1.hom.app V PUnit.unit
      let minus := fun a : X.obj.obj V => O.2.2.1.hom.app V a
      (∀ a b c, plus (plus a b) c = plus a (plus b c)) ∧
        (∀ a, plus z a = a) ∧ (∀ a, plus (minus a) a = z) ∧
        (∀ a b, plus a b = plus b a)
    := by
    let : @BraidedCategory (Sheaf J (Type w)) _
        CartesianMonoidalCategory.toSemiCartesianMonoidalCategory.toMonoidalCategory :=
      BraidedCategory.ofCartesianMonoidalCategory
    let : @BraidedCategory (Sheaf K (Type w)) _
        CartesianMonoidalCategory.toSemiCartesianMonoidalCategory.toMonoidalCategory :=
      BraidedCategory.ofCartesianMonoidalCategory
    let : PreservesFiniteLimits f.L := f.preservesFiniteLimits
    let : f.L.Braided := Functor.Braided.ofChosenFiniteProducts f.L
    let X := (SheafOfModules.toSheaf (ringCatSheaf A) ⋙ sheafCompose J (forget AddCommGrpCat.{w})).obj M
    let : AddGrpObj X := moduleSheafAdditiveObject A M
    let : IsCommAddMonObj X := {
      add_comm := by ext W x; exact add_comm (G := M.val.obj W) x.2 x.1 }
    let : AddGrpObj (f.L.obj X) := CategoryTheory.Functor.addGrpObjObj (F := f.L)
    let : IsCommAddMonObj (f.L.obj X) := {
      add_comm := by
        dsimp
        rw [← Functor.LaxBraided.braided_assoc, ← Functor.map_comp,
          IsCommAddMonObj.add_comm] }
    dsimp only
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro a b c
      exact ConcreteCategory.congr_hom (CC := fun X => X)
        (NatTrans.congr_app (congrArg InducedCategory.Hom.hom
          (AddMonObj.add_assoc (f.L.obj X))) V) ((a, b), c)
    · intro a
      exact ConcreteCategory.congr_hom (CC := fun X => X)
        (NatTrans.congr_app (congrArg InducedCategory.Hom.hom
          (AddMonObj.zero_add (f.L.obj X))) V) (PUnit.unit, a)
    · intro a
      exact ConcreteCategory.congr_hom (CC := fun X => X)
        (NatTrans.congr_app (congrArg InducedCategory.Hom.hom
          (AddGrpObj.left_neg (f.L.obj X))) V) a
    · intro a b
      exact ConcreteCategory.congr_hom (CC := fun X => X)
        (NatTrans.congr_app (congrArg InducedCategory.Hom.hom
          (IsCommAddMonObj.add_comm (f.L.obj X))) V) (b, a)
  exact { AddGroup.ofLeftAxioms h.1 h.2.1 h.2.2.1 with add_comm := h.2.2.2 }



/-- The abelian presheaf has exactly the inverse-image underlying sets and restrictions. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.module_inverse_image.abelian_presheaf"]
noncomputable def moduleInverseImageAbelianPresheaf (f : GeometricMorphism J K)
    (A : Sheaf J CommRingCat.{w}) (M : SheafOfModules.{w} (ringCatSheaf A)) :
    Dᵒᵖ ⥤ AddCommGrpCat.{w} where
  obj V :=
    letI := moduleInverseImageAddCommGroup f A M V
    AddCommGrpCat.of ((f.L.obj ((SheafOfModules.toSheaf (ringCatSheaf A) ⋙ sheafCompose J (forget AddCommGrpCat.{w})).obj M)).obj.obj V)
  map {V W} g := by
    letI := moduleInverseImageAddCommGroup f A M V
    letI := moduleInverseImageAddCommGroup f A M W
    exact AddCommGrpCat.ofHom (AddMonoidHom.mk'
      (fun x => (f.L.obj ((SheafOfModules.toSheaf (ringCatSheaf A) ⋙ sheafCompose J (forget AddCommGrpCat.{w})).obj M)).obj.map g x) (by
        intro a b
        exact ConcreteCategory.congr_hom (CC := fun X => X)
          ((moduleInverseImageOperations f A M).1.hom.naturality g).symm (a, b)))
  map_id V := by
    apply ConcreteCategory.hom_ext
    intro x
    exact ConcreteCategory.congr_hom (CC := fun X => X) ((f.L.obj ((SheafOfModules.toSheaf (ringCatSheaf A) ⋙ sheafCompose J (forget AddCommGrpCat.{w})).obj M)).obj.map_id V) x
  map_comp g h := by
    apply ConcreteCategory.hom_ext
    intro x
    exact ConcreteCategory.congr_hom (CC := fun X => X) ((f.L.obj ((SheafOfModules.toSheaf (ringCatSheaf A) ⋙ sheafCompose J (forget AddCommGrpCat.{w})).obj M)).obj.map_comp g h) x


/-- The map on underlying abelian presheaves is exactly the inverse image of the underlying map. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.module_inverse_image.abelian_map"]
noncomputable def moduleInverseImageAbelianMap (f : GeometricMorphism J K)
    (A : Sheaf J CommRingCat.{w})
    {M N : SheafOfModules.{w} (ringCatSheaf A)} (h : M ⟶ N) :
    moduleInverseImageAbelianPresheaf f A M ⟶ moduleInverseImageAbelianPresheaf f A N where
  app V := by
    let : @BraidedCategory (Sheaf J (Type w)) _
        CartesianMonoidalCategory.toSemiCartesianMonoidalCategory.toMonoidalCategory :=
      BraidedCategory.ofCartesianMonoidalCategory
    let : @BraidedCategory (Sheaf K (Type w)) _
        CartesianMonoidalCategory.toSemiCartesianMonoidalCategory.toMonoidalCategory :=
      BraidedCategory.ofCartesianMonoidalCategory
    let : PreservesFiniteLimits f.L := f.preservesFiniteLimits
    let : f.L.Braided := Functor.Braided.ofChosenFiniteProducts f.L
    let φ := (SheafOfModules.toSheaf (ringCatSheaf A) ⋙ sheafCompose J (forget AddCommGrpCat.{w})).map h
    have ha : (moduleInverseImageOperations f A M).1 ≫ f.L.map φ =
        (f.L.map φ ⊗ₘ f.L.map φ) ≫ (moduleInverseImageOperations f A N).1 := by
      dsimp only [moduleInverseImageOperations]
      erw [Category.assoc, ← f.L.map_comp, Functor.LaxMonoidal.μ_natural_assoc,
        ← f.L.map_comp]
      congr 1
      apply f.L.congr_map
      apply InducedCategory.hom_ext
      ext W x
      exact (h.val.app W).hom.map_add x.1 x.2
    letI := moduleInverseImageAddCommGroup f A M V
    letI := moduleInverseImageAddCommGroup f A N V
    exact AddCommGrpCat.ofHom (AddMonoidHom.mk'
    (fun x => (f.L.map ((SheafOfModules.toSheaf (ringCatSheaf A) ⋙ sheafCompose J (forget AddCommGrpCat.{w})).map h)).hom.app V x)
    (by
      intro a b
      exact ConcreteCategory.congr_hom (CC := fun X => X)
        (NatTrans.congr_app (congrArg InducedCategory.Hom.hom ha) V) (a, b)))
  naturality V W g := by
    apply ConcreteCategory.hom_ext
    intro x
    exact ConcreteCategory.congr_hom (CC := fun X => X)
      ((f.L.map ((SheafOfModules.toSheaf (ringCatSheaf A) ⋙ sheafCompose J (forget AddCommGrpCat.{w})).map h)).hom.naturality g) x



end CategoryTheory.Sheaf
