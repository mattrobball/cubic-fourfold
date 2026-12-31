module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».structure_sheaf_linear_picard_stack
public import Mathlib.CategoryTheory.Bicategory.Functor.LocallyDiscrete
public import TauCeti.CategoryTheory.Bicategory.Functor.LocallyDiscrete
import TauCeti.CategoryTheory.Sites.Descent.Over

public noncomputable section

open CategoryTheory Opposite Bicategory

namespace HodgeAtoms.Stack

universe u v u' v' w a b

/-- A linear Picard stack restricts to a slice site, fieldwise along
`Over.forget U`, with the restricted ring sheaf. -/
@[blueprint "HodgeAtoms.Stack.chartPicardRestrictedLinear"]
def chartPicardRestrictedLinear
    {C : Type u} [Category.{v} C] {J : GrothendieckTopology C} (U : C)
    {O : Sheaf J CommRingCat.{w}} (P : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{a, b})
    (L : StructureSheafLinearPicardStack J O P) :
    StructureSheafLinearPicardStack (J.over U) (O.over U) (P.over U) := by
  let F := (Over.forget U).op.toPseudofunctor
  letI : ∀ x : LocallyDiscrete Cᵒᵖ, MonoidalCategory (P.obj x) :=
    fun x => L.monoidal (unop x.as)
  letI : ∀ {x y : LocallyDiscrete Cᵒᵖ} (f : x ⟶ y),
      (P.map f).toFunctor.Monoidal := fun {x y} f => L.restrictionMonoidal f
  have hIdArrow (c : LocallyDiscrete (Over U)ᵒᵖ) : F.map (𝟙 c) = 𝟙 (F.obj c) := by
    change ((Over.forget U).op.map (𝟙 c.as)).toLoc =
      𝟙 (LocallyDiscrete.mk ((Over.forget U).op.obj c.as))
    simp
  have hMapIdArrow (c : LocallyDiscrete (Over U)ᵒᵖ) :
      F.mapId c = eqToIso (hIdArrow c) := by
    apply Iso.ext
    exact Subsingleton.elim _ _
  have hIdMap (c : LocallyDiscrete (Over U)ᵒᵖ) :
      P.map (F.map (𝟙 c)) = P.map (𝟙 (F.obj c)) := congrArg P.map (hIdArrow c)
  have hMapId (c : LocallyDiscrete (Over U)ᵒᵖ) :
      P.map₂Iso (F.mapId c) = eqToIso (hIdMap c) := by
    rw [hMapIdArrow, CategoryTheory.PrelaxFunctor.map₂Iso_eqToIso]
  have hCompArrow {c d e' : LocallyDiscrete (Over U)ᵒᵖ} (f : c ⟶ d) (g : d ⟶ e') :
      F.map (f ≫ g) = F.map f ≫ F.map g := by
    change ((Over.forget U).op.map (f.as ≫ g.as)).toLoc =
      ((Over.forget U).op.map f.as).toLoc ≫ ((Over.forget U).op.map g.as).toLoc
    simp
  have hMapCompArrow {c d e' : LocallyDiscrete (Over U)ᵒᵖ} (f : c ⟶ d) (g : d ⟶ e') :
      F.mapComp f g = eqToIso (hCompArrow f g) := by
    apply Iso.ext
    exact Subsingleton.elim _ _
  have hCompMap {c d e' : LocallyDiscrete (Over U)ᵒᵖ} (f : c ⟶ d) (g : d ⟶ e') :
      P.map (F.map (f ≫ g)) = P.map (F.map f ≫ F.map g) :=
    congrArg P.map (hCompArrow f g)
  have hMapComp {c d e' : LocallyDiscrete (Over U)ᵒᵖ} (f : c ⟶ d) (g : d ⟶ e') :
      P.map₂Iso (F.mapComp f g) = eqToIso (hCompMap f g) := by
    rw [hMapCompArrow, CategoryTheory.PrelaxFunctor.map₂Iso_eqToIso]
  have transportMonoidal {X Y : LocallyDiscrete Cᵒᵖ} (p q : X ⟶ Y) (h : p = q) :
      NatTrans.IsMonoidal ((eqToIso (congrArg (fun f : X ⟶ Y => P.map f) h)).hom.toNatTrans) := by
    subst q
    change NatTrans.IsMonoidal (𝟙 (P.map p).toFunctor)
    infer_instance
  exact {
    groupoid := fun c => L.groupoid c.left
    isStack := by
      haveI := L.isStack
      infer_instance
    monoidal := fun c => L.monoidal c.left
    symmetric := fun c => L.symmetric c.left
    tensorInvertible := fun c x => L.tensorInvertible c.left x
    restrictionMonoidal := fun {c d} f => L.restrictionMonoidal (F.map f)
    restrictionIdMonoidal := fun c => by
      let X : LocallyDiscrete (Over U)ᵒᵖ := ⟨op c⟩
      letI : MonoidalCategory (P.obj (F.obj X)) := L.monoidal c.left
      letI : (P.map (F.map (𝟙 X))).toFunctor.LaxMonoidal :=
        (L.restrictionMonoidal (F.map (𝟙 X))).toLaxMonoidal
      letI : (P.map (𝟙 (F.obj X))).toFunctor.LaxMonoidal :=
        (L.restrictionMonoidal (𝟙 (F.obj X))).toLaxMonoidal
      letI : (Cat.Hom.toFunctor (𝟙 (P.obj (F.obj X)))).LaxMonoidal :=
        Functor.LaxMonoidal.id
      change NatTrans.IsMonoidal
        ((P.map₂Iso (F.mapId X) ≪≫ P.mapId (F.obj X)).hom.toNatTrans)
      rw [hMapId]
      letI : (P.map (F.map (𝟙 X))).toFunctor.Monoidal :=
        L.restrictionMonoidal (F.map (𝟙 X))
      letI : (P.map (𝟙 (F.obj X))).toFunctor.Monoidal :=
        L.restrictionMonoidal (𝟙 (F.obj X))
      letI : NatTrans.IsMonoidal ((eqToIso (hIdMap X)).hom.toNatTrans) :=
        transportMonoidal _ _ (hIdArrow X)
      letI : NatTrans.IsMonoidal (P.mapId (F.obj X)).hom.toNatTrans :=
        L.restrictionIdMonoidal c.left
      change NatTrans.IsMonoidal
        (((eqToIso (hIdMap X)).hom.toNatTrans) ≫ (P.mapId (F.obj X)).hom.toNatTrans)
      infer_instance
    restrictionCompMonoidal := fun {c d e₁} f g => by
      let X : LocallyDiscrete (Over U)ᵒᵖ := ⟨op c⟩
      let Y : LocallyDiscrete (Over U)ᵒᵖ := ⟨op d⟩
      let Z : LocallyDiscrete (Over U)ᵒᵖ := ⟨op e₁⟩
      letI : MonoidalCategory (P.obj (F.obj X)) := L.monoidal c.left
      letI : MonoidalCategory (P.obj (F.obj Y)) := L.monoidal d.left
      letI : MonoidalCategory (P.obj (F.obj Z)) := L.monoidal e₁.left
      letI : (P.map (F.map (f.op.toLoc ≫ g.op.toLoc))).toFunctor.LaxMonoidal :=
        (L.restrictionMonoidal (F.map (f.op.toLoc ≫ g.op.toLoc))).toLaxMonoidal
      letI : (P.map (F.map f.op.toLoc)).toFunctor.LaxMonoidal :=
        (L.restrictionMonoidal (F.map f.op.toLoc)).toLaxMonoidal
      letI : (P.map (F.map g.op.toLoc)).toFunctor.LaxMonoidal :=
        (L.restrictionMonoidal (F.map g.op.toLoc)).toLaxMonoidal
      letI : (P.map (F.map f.op.toLoc ≫ F.map g.op.toLoc)).toFunctor.LaxMonoidal :=
        (L.restrictionMonoidal (F.map f.op.toLoc ≫ F.map g.op.toLoc)).toLaxMonoidal
      letI : (P.map (F.map f.op.toLoc) ≫ P.map (F.map g.op.toLoc)).toFunctor.LaxMonoidal :=
        Functor.LaxMonoidal.comp (P.map (F.map f.op.toLoc)).toFunctor
          (P.map (F.map g.op.toLoc)).toFunctor
      change NatTrans.IsMonoidal
        ((P.map₂Iso (F.mapComp f.op.toLoc g.op.toLoc) ≪≫
          P.mapComp (F.map f.op.toLoc) (F.map g.op.toLoc)).hom.toNatTrans)
      rw [hMapComp]
      letI : (P.map (F.map f.op.toLoc)).toFunctor.Monoidal :=
        L.restrictionMonoidal (F.map f.op.toLoc)
      letI : (P.map (F.map g.op.toLoc)).toFunctor.Monoidal :=
        L.restrictionMonoidal (F.map g.op.toLoc)
      letI : NatTrans.IsMonoidal
          (P.mapComp (F.map f.op.toLoc) (F.map g.op.toLoc)).hom.toNatTrans :=
        L.restrictionCompMonoidal ((Over.forget U).map f) ((Over.forget U).map g)
      letI : NatTrans.IsMonoidal
          ((eqToIso (hCompMap f.op.toLoc g.op.toLoc)).hom.toNatTrans) :=
        transportMonoidal _ _ (hCompArrow f.op.toLoc g.op.toLoc)
      change NatTrans.IsMonoidal
        (((eqToIso (hCompMap f.op.toLoc g.op.toLoc)).hom.toNatTrans) ≫
          (P.mapComp (F.map f.op.toLoc) (F.map g.op.toLoc)).hom.toNatTrans)
      infer_instance
    scalar := fun c s => L.scalar c.left s
    scalarMonoidal := fun c s => L.scalarMonoidal c.left s
    scalarBraided := fun c s => L.scalarBraided c.left s
    scalarMul := fun c s t => L.scalarMul c.left s t
    scalarAdd := fun c s t => L.scalarAdd c.left s t
    scalarOne := fun c => L.scalarOne c.left
    scalarZero := fun c => L.scalarZero c.left
    scalarMulMonoidal := fun c s t => L.scalarMulMonoidal c.left s t
    scalarOneMonoidal := fun c => L.scalarOneMonoidal c.left
    scalarAdd_unit := fun c s t => L.scalarAdd_unit c.left s t
    scalarAdd_tensor := fun c s t x y => L.scalarAdd_tensor c.left s t x y
    scalarZero_unit := fun c => L.scalarZero_unit c.left
    scalarZero_tensor := fun c x y => L.scalarZero_tensor c.left x y
    mul_assoc := fun c s t r x => L.mul_assoc c.left s t r x
    one_mul := fun c s x => L.one_mul c.left s x
    mul_one := fun c s x => L.mul_one c.left s x
    add_assoc := fun c s t r x => L.add_assoc c.left s t r x
    zero_add := fun c s x => L.zero_add c.left s x
    add_zero := fun c s x => L.add_zero c.left s x
    add_comm := fun c s t x => L.add_comm c.left s t x
    mul_add := fun c s t r x => L.mul_add c.left s t r x
    add_mul := fun c s t r x => L.add_mul c.left s t r x
    mul_zero := fun c s x => L.mul_zero c.left s x
    zero_mul := fun c s x => L.zero_mul c.left s x
    scalarRestriction := fun f s => L.scalarRestriction f.left s
    scalarRestrictionMonoidal := fun f s => L.scalarRestrictionMonoidal f.left s
    restriction_mul := fun f s t x => L.restriction_mul f.left s t x
    restriction_add := fun f s t x => L.restriction_add f.left s t x
    restriction_one := fun f x => L.restriction_one f.left x
    restriction_zero := fun f x => L.restriction_zero f.left x
    restriction_id := fun c s x => by
      let X : LocallyDiscrete (Over U)ᵒᵖ := ⟨op c⟩
      let d := c.left
      let comparison := P.map₂Iso (F.mapId X) ≪≫ P.mapId (F.obj X)
      change _ ≫ _ ≫ (L.scalar d s).map (comparison.hom.toNatTrans.app x) =
        comparison.hom.toNatTrans.app ((L.scalar d s).obj x)
      have transport (k : d ⟶ d) (hk : k = 𝟙 d) (hs : O.obj.map k.op s = s) :
          let α := eqToIso (congrArg (fun l : d ⟶ d => P.map l.op.toLoc) hk) ≪≫
            P.mapId ⟨op d⟩
          (L.scalarRestriction k s).hom.app x ≫
              eqToHom (congrArg (fun t => (L.scalar d t).obj
                ((P.map k.op.toLoc).toFunctor.obj x)) hs) ≫
              (L.scalar d s).map (α.hom.toNatTrans.app x) =
            α.hom.toNatTrans.app ((L.scalar d s).obj x) := by
        subst k
        let β := P.mapId ⟨op d⟩
        change _ ≫ _ ≫ (L.scalar d s).map ((Iso.refl _ ≪≫ β).hom.toNatTrans.app x) =
          (Iso.refl _ ≪≫ β).hom.toNatTrans.app ((L.scalar d s).obj x)
        rw [Iso.refl_trans]
        exact L.restriction_id d s x
      dsimp only [comparison]
      rw [hMapId]
      exact transport ((Over.forget U).map (𝟙 c)) ((Over.forget U).map_id c)
        (((Over.forget U).op ⋙ O.obj).map_id_apply (op c) s)
    restriction_comp := fun {c d e₁} f g s x => by
      let comparison := P.map₂Iso (F.mapComp f.op.toLoc g.op.toLoc) ≪≫
        P.mapComp (F.map f.op.toLoc) (F.map g.op.toLoc)
      change _ ≫ _ ≫ (L.scalar e₁.left _).map
          (comparison.hom.toNatTrans.app x) =
        comparison.hom.toNatTrans.app ((L.scalar c.left s).obj x) ≫ _
      have transport (k : e₁.left ⟶ c.left)
          (hk : k = (Over.forget U).map g ≫ (Over.forget U).map f)
          (hs : O.obj.map k.op s = O.obj.map ((Over.forget U).map g).op
            (O.obj.map ((Over.forget U).map f).op s)) :
          let α := eqToIso (congrArg
            (fun l : e₁.left ⟶ c.left => P.map l.op.toLoc) hk) ≪≫
            P.mapComp ((Over.forget U).map f).op.toLoc ((Over.forget U).map g).op.toLoc
          (L.scalarRestriction k s).hom.app x ≫
              eqToHom (congrArg (fun t => (L.scalar e₁.left t).obj
                ((P.map k.op.toLoc).toFunctor.obj x)) hs) ≫
              (L.scalar e₁.left
                (O.obj.map ((Over.forget U).map g).op
                  (O.obj.map ((Over.forget U).map f).op s))).map
                (α.hom.toNatTrans.app x) =
            α.hom.toNatTrans.app ((L.scalar c.left s).obj x) ≫
              (P.map ((Over.forget U).map g).op.toLoc).toFunctor.map
                ((L.scalarRestriction ((Over.forget U).map f) s).hom.app x) ≫
              (L.scalarRestriction ((Over.forget U).map g)
                (O.obj.map ((Over.forget U).map f).op s)).hom.app
                ((P.map ((Over.forget U).map f).op.toLoc).toFunctor.obj x) := by
        subst k
        let β := P.mapComp ((Over.forget U).map f).op.toLoc ((Over.forget U).map g).op.toLoc
        change _ ≫ _ ≫ (L.scalar e₁.left _).map
            ((Iso.refl _ ≪≫ β).hom.toNatTrans.app x) =
          (Iso.refl _ ≪≫ β).hom.toNatTrans.app ((L.scalar c.left s).obj x) ≫ _
        rw [Iso.refl_trans]
        exact L.restriction_comp ((Over.forget U).map f) ((Over.forget U).map g) s x
      dsimp only [comparison]
      rw [hMapComp]
      exact transport ((Over.forget U).map (g ≫ f)) ((Over.forget U).map_comp g f)
        (((Over.forget U).op ⋙ O.obj).map_comp_apply f.op g.op s)
  }

/-- The scalar endofunctor of the restricted linear Picard structure is the
original scalar endofunctor at the underlying object. -/
@[blueprint "HodgeAtoms.Stack.chartPicardRestrictedLinear_scalar"]
theorem chartPicardRestrictedLinear_scalar
    {C : Type u} [Category.{v} C] {J : GrothendieckTopology C} (U : C)
    {O : Sheaf J CommRingCat.{w}} (P : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{a, b})
    (L : StructureSheafLinearPicardStack J O P) (c : Over U)
    (s : (O.over U).obj.obj (op c)) :
    (chartPicardRestrictedLinear U P L).scalar c s = L.scalar c.left s := by
  exact rfl

/-- The monoidal structure of the restricted linear Picard structure is the
original monoidal structure at the underlying object. -/
@[blueprint "HodgeAtoms.Stack.chartPicardRestrictedLinear_monoidal"]
theorem chartPicardRestrictedLinear_monoidal
    {C : Type u} [Category.{v} C] {J : GrothendieckTopology C} (U : C)
    {O : Sheaf J CommRingCat.{w}} (P : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{a, b})
    (L : StructureSheafLinearPicardStack J O P) (c : Over U) :
    (chartPicardRestrictedLinear U P L).monoidal c = L.monoidal c.left := by
  exact rfl

/-- The scalar comparison of the restricted linear structure with the original one. -/
@[blueprint "HodgeAtoms.Stack.chartPicardRestrictedScalar"]
def chartPicardRestrictedScalar
    {C : Type u} [Category.{v} C] {J : GrothendieckTopology C} (U : C)
    {O : Sheaf J CommRingCat.{w}} (P : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{a, b})
    (L : StructureSheafLinearPicardStack J O P) (V : Over U) (s : (O.over U).obj.obj (op V)) :
    (chartPicardRestrictedLinear U P L).scalar V s ≅ L.scalar V.left s :=
  eqToIso (chartPicardRestrictedLinear_scalar U P L V s)

/-- The unit comparison of the restricted linear structure with the original one. -/
@[blueprint "HodgeAtoms.Stack.chartPicardRestrictedUnit"]
def chartPicardRestrictedUnit
    {C : Type u} [Category.{v} C] {J : GrothendieckTopology C} (U : C)
    {O : Sheaf J CommRingCat.{w}} (P : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{a, b})
    (L : StructureSheafLinearPicardStack J O P) (V : Over U) :
    @MonoidalCategoryStruct.tensorUnit ((P.over U).obj ⟨op V⟩) _
        ((chartPicardRestrictedLinear U P L).monoidal V).toMonoidalCategoryStruct ≅
      @MonoidalCategoryStruct.tensorUnit (P.obj ⟨op V.left⟩) _
        (L.monoidal V.left).toMonoidalCategoryStruct :=
  Iso.refl _

/-- The scalar and unit comparisons respect the zero law of the two linear structures. -/
@[blueprint "HodgeAtoms.Stack.chartPicardRestrictedLinear_scalarZero"]
theorem chartPicardRestrictedLinear_scalarZero
    {C : Type u} [Category.{v} C] {J : GrothendieckTopology C} (U : C)
    {O : Sheaf J CommRingCat.{w}} (P : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{a, b})
    (L : StructureSheafLinearPicardStack J O P) (V : Over U) (x : P.obj ⟨op V.left⟩) :
    (chartPicardRestrictedScalar U P L V 0).hom.app x ≫ (L.scalarZero V.left).hom.app x =
      ((chartPicardRestrictedLinear U P L).scalarZero V).hom.app x ≫
        (chartPicardRestrictedUnit U P L V).hom := by
  exact (Category.id_comp _).trans (Category.comp_id _).symm

/-- If `L'` is a linear structure transported from `L` along an equivalence of sites, then
scalar multiplication for the restriction of `L` to a slice agrees, after pulling back along the
counit of the equivalence, with scalar multiplication for `L'`. -/
@[blueprint "HodgeAtoms.Stack.chartPicardRestrictedLinear_comparison"]
theorem chartPicardRestrictedLinear_comparison
    {C : Type u} [Category.{v} C] {D : Type u'} [Category.{v'} D]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D} (e : C ≌ D)
    (R : Sheaf J CommRingCat.{w}) (O : Sheaf K CommRingCat.{w})
    (ρ : R.obj ≅ e.functor.op ⋙ O.obj)
    (P : LocallyDiscrete Dᵒᵖ ⥤ᵖ Cat.{a, b}) (L : StructureSheafLinearPicardStack K O P)
    (L' : StructureSheafLinearPicardStack J R (e.functor.op.toPseudofunctor.comp P))
    (hL' : ∀ (T : C) (s : R.obj.obj (op T)),
      Nonempty (L'.scalar T s ≅ L.scalar (e.functor.obj T) (ρ.hom.app (op T) s)))
    (U : D) (V : Over U) (s : (O.over U).obj.obj (op V)) :
    let x := e.inverse.obj V.left
    let value := ρ.inv.app (op x) (O.obj.map (e.counitIso.hom.app V.left).op s)
    let compared := (P.map (e.counitIso.hom.app V.left).op.toLoc).toFunctor
    Nonempty ((chartPicardRestrictedLinear U P L).scalar V s ⋙ compared ≅
      compared ⋙ L'.scalar x value) := by
  intro x value compared
  obtain ⟨h⟩ := hL' x value
  have hvalue : ρ.hom.app (op x) value = O.obj.map (e.counitIso.hom.app V.left).op s :=
    (ρ.app (op x)).inv_hom_id_apply _
  exact ⟨Functor.isoWhiskerRight (chartPicardRestrictedScalar U P L V s) compared ≪≫
    L.scalarRestriction (e.counitIso.hom.app V.left) s ≪≫
    Functor.isoWhiskerLeft compared
      (eqToIso (congrArg (L.scalar (e.functor.obj x)) hvalue.symm) ≪≫ h.symm)⟩

end HodgeAtoms.Stack
