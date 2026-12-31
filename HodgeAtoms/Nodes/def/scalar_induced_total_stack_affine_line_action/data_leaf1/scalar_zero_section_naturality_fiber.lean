module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.def.scalar_induced_total_stack_affine_line_action.data_leaf1.scalar_zero_section_functoriality

@[expose] public noncomputable section

open CategoryTheory Bicategory Opposite Limits
open scoped Pseudofunctor.StrongTrans
open Pseudofunctor.CoGrothendieck (ι forget cartesianLift)

universe vc uc v u w

namespace HodgeAtoms.Stack

variable {C : Type uc} [Category.{vc} C]
  (R : Cᵒᵖ ⥤ CommRingCat.{w})
  (X : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat.{v, u})

variable {R X}
  {P : Pseudofunctor (LocallyDiscrete X.CoGrothendieckᵒᵖ) Cat.{v, u}}
  {J : GrothendieckTopology X.CoGrothendieck}
  {O : Sheaf J CommRingCat.{w}}
  (L : StructureSheafLinearPicardStack J O P)

set_option quotPrecheck false

set_option backward.isDefEq.respectTransparency false in
/-- Fibre part of the zero-section restriction square: for `f : T' ⟶ T`
and `k : x ⟶ y` in `X(T)`, the left composite
`z_{T'}(f_X^* k) ≫ (scalarZeroRestrictionApp L f y).hom` and the right
composite `(scalarZeroRestrictionApp L f x).hom ≫ f_E^*(z_T k)` have
equal fibre morphisms after transport along their base equality. -/
@[blueprint "scalar_zero_section_naturality_fiber"]
theorem scalarZeroRestriction_naturality_fiber {O : Sheaf J CommRingCat.{w}}
    (L : StructureSheafLinearPicardStack J O P) {T T' : C} (f : T' ⟶ T)
    {x y : X.obj ⟨op T⟩} (k : x ⟶ y)
    (hbase :
      ((((X.map f.op.toLoc).toFunctor ⋙ scalarZeroApp L T').map k ≫
          (scalarZeroRestrictionApp L f y).hom).base =
        ((scalarZeroRestrictionApp L f x).hom ≫
          (scalarZeroApp L T ⋙ ((totalStack P).map f.op.toLoc).toFunctor).map k).base)) :
    ((((X.map f.op.toLoc).toFunctor ⋙ scalarZeroApp L T').map k ≫
        (scalarZeroRestrictionApp L f y).hom).fiber =
      (((scalarZeroRestrictionApp L f x).hom ≫
        (scalarZeroApp L T ⋙ ((totalStack P).map f.op.toLoc).toFunctor).map k).fiber ≫
        eqToHom (hbase ▸ rfl))) := by
  letI := L.monoidal
  letI := (L.restrictionMonoidal : ∀ {c d : LocallyDiscrete X.CoGrothendieckᵒᵖ}
    (f : c ⟶ d), (P.map f).toFunctor.Monoidal)
  letI := (L.restrictionCompMonoidal : ∀ {c d e : X.CoGrothendieck} (f : d ⟶ c) (g : e ⟶ d),
    NatTrans.IsMonoidal
      (show (P.map (f.op.toLoc ≫ g.op.toLoc)).toFunctor ⟶
          (P.map f.op.toLoc).toFunctor ⋙ (P.map g.op.toLoc).toFunctor
        from (P.mapComp f.op.toLoc g.op.toLoc).hom.toNatTrans))
  have hm2 : (scalarZeroApp L T ⋙ ((totalStack P).map f.op.toLoc).toFunctor).map k =
      totalStackMapHom P f (scalarZeroMap L T k) := by
    with_unfolding_all rfl
  have hZmap : ((X.map f.op.toLoc).toFunctor ⋙ scalarZeroApp L T').map k =
      scalarZeroMap L T' ((X.map f.op.toLoc).toFunctor.map k) := rfl
  have hfiberZ : ∀ {S : C} {a b : X.obj ⟨op S⟩} (u : a ⟶ b),
      (scalarZeroMap L S u).fiber =
        Functor.LaxMonoidal.ε (P.map ((ι X S).map u).op.toLoc).toFunctor := fun u => rfl
  have hbaseZ : ∀ {S : C} {a b : X.obj ⟨op S⟩} (u : a ⟶ b),
      (scalarZeroMap L S u).base = u := fun u => rfl
  have hResBase : ∀ w : X.obj ⟨op T⟩,
      (scalarZeroRestrictionApp L f w).hom.base = 𝟙 _ := fun w => rfl
  have hRes : ∀ w : X.obj ⟨op T⟩, (scalarZeroRestrictionApp L f w).hom.fiber =
      Functor.LaxMonoidal.ε (P.map (cartesianLift (F := X) w f).op.toLoc).toFunctor ≫
        (((ι X T').op.toPseudofunctor.comp P).mapId
          ⟨op ((X.map f.op.toLoc).toFunctor.obj w)⟩).inv.toNatTrans.app
          ((P.map (cartesianLift (F := X) w f).op.toLoc).toFunctor.obj
            (MonoidalCategoryStruct.tensorUnit (P.obj ⟨op ((ι X T).obj w)⟩))) := by
    intro w
    with_unfolding_all rfl
  have hDfiber : (totalStackMapHom P f (scalarZeroMap L T k)).fiber =
      (P.map (cartesianLift (F := X) x f).op.toLoc).toFunctor.map
          (Functor.LaxMonoidal.ε (P.map ((ι X T).map k).op.toLoc).toFunctor) ≫
        (pbComp (cartesianLift (F := X) x f) ((ι X T).map k)
          (MonoidalCategoryStruct.tensorUnit (P.obj ⟨op ((ι X T).obj y)⟩))).inv ≫
        pbEq (cartesianLift_comp_ι_map f k)
          (MonoidalCategoryStruct.tensorUnit (P.obj ⟨op ((ι X T).obj y)⟩)) ≫
        (pbComp ((ι X T').map ((X.map f.op.toLoc).toFunctor.map k))
          (cartesianLift (F := X) y f)
          (MonoidalCategoryStruct.tensorUnit (P.obj ⟨op ((ι X T).obj y)⟩))).hom := by
    with_unfolding_all rfl
  have hTargetFiber : ((scalarZeroApp L T ⋙ ((totalStack P).map f.op.toLoc).toFunctor).obj y).fiber =
      (P.map (cartesianLift (F := X) y f).op.toLoc).toFunctor.obj
        (MonoidalCategoryStruct.tensorUnit (P.obj ⟨op ((ι X T).obj y)⟩)) := by
    with_unfolding_all rfl
  have hfiberZ' : (((X.map f.op.toLoc).toFunctor ⋙ scalarZeroApp L T').map k).fiber =
      Functor.LaxMonoidal.ε
        (P.map ((ι X T').map ((X.map f.op.toLoc).toFunctor.map k)).op.toLoc).toFunctor := by
    with_unfolding_all rfl
  have hbaseZ' : (((X.map f.op.toLoc).toFunctor ⋙ scalarZeroApp L T').map k).base =
      (X.map f.op.toLoc).toFunctor.map k := by
    with_unfolding_all rfl
  have hfiberTotal : ((scalarZeroApp L T ⋙ ((totalStack P).map f.op.toLoc).toFunctor).map k).fiber =
      (totalStackMapHom P f (scalarZeroMap L T k)).fiber := by
    with_unfolding_all rfl
  have hbaseTotal : ((scalarZeroApp L T ⋙ ((totalStack P).map f.op.toLoc).toFunctor).map k).base =
      (X.map f.op.toLoc).toFunctor.map k := by
    with_unfolding_all rfl
  have hεcomp : ∀ {a b c : X.CoGrothendieck} (α : a ⟶ b) (β : b ⟶ c),
      Functor.LaxMonoidal.ε (P.map (α ≫ β).op.toLoc).toFunctor ≫
          (pbComp α β (MonoidalCategoryStruct.tensorUnit (P.obj ⟨op c⟩))).hom =
        Functor.LaxMonoidal.ε (P.map α.op.toLoc).toFunctor ≫
          (P.map α.op.toLoc).toFunctor.map
            (Functor.LaxMonoidal.ε (P.map β.op.toLoc).toFunctor) := by
    intro a b c α β
    have hunit : Functor.LaxMonoidal.ε (P.map (β.op.toLoc ≫ α.op.toLoc)).toFunctor ≫
          (P.mapComp β.op.toLoc α.op.toLoc).hom.toNatTrans.app
            (MonoidalCategoryStruct.tensorUnit (P.obj ⟨op c⟩)) =
        Functor.LaxMonoidal.ε ((P.map β.op.toLoc).toFunctor ⋙
          (P.map α.op.toLoc).toFunctor) := NatTrans.IsMonoidal.unit
    rw [Functor.LaxMonoidal.comp_ε] at hunit
    exact hunit
  have hεeq : ∀ {a b : X.CoGrothendieck} {α β : a ⟶ b} (h : α = β),
      Functor.LaxMonoidal.ε (P.map α.op.toLoc).toFunctor ≫
          pbEq h (MonoidalCategoryStruct.tensorUnit (P.obj ⟨op b⟩)) =
        Functor.LaxMonoidal.ε (P.map β.op.toLoc).toFunctor := by
    intro a b α β h
    cases h
    simp [pbEq]
  have hεcompR : ∀ {a b c : X.CoGrothendieck} (α : a ⟶ b) (β : b ⟶ c)
      {Z : P.obj ⟨op a⟩} (z : (P.map α.op.toLoc).toFunctor.obj
        ((P.map β.op.toLoc).toFunctor.obj
          (MonoidalCategoryStruct.tensorUnit (P.obj ⟨op c⟩))) ⟶ Z),
      Functor.LaxMonoidal.ε (P.map α.op.toLoc).toFunctor ≫
          ((P.map α.op.toLoc).toFunctor.map
            (Functor.LaxMonoidal.ε (P.map β.op.toLoc).toFunctor) ≫ z) =
        Functor.LaxMonoidal.ε (P.map (α ≫ β).op.toLoc).toFunctor ≫
          ((pbComp α β (MonoidalCategoryStruct.tensorUnit (P.obj ⟨op c⟩))).hom ≫ z) := by
    intro a b c α β Z z
    rw [← Category.assoc, ← Category.assoc, hεcomp α β]
  have hεcompL : ∀ {Z : P.obj ⟨op ((ι X T').obj ((X.map f.op.toLoc).toFunctor.obj x))⟩}
      (z : (P.map ((ι X T').map ((X.map f.op.toLoc).toFunctor.map k)).op.toLoc).toFunctor.obj
        ((P.map (cartesianLift (F := X) y f).op.toLoc).toFunctor.obj
          (MonoidalCategoryStruct.tensorUnit (P.obj ⟨op ((ι X T).obj y)⟩))) ⟶ Z),
      Functor.LaxMonoidal.ε
          (P.map ((ι X T').map ((X.map f.op.toLoc).toFunctor.map k)).op.toLoc).toFunctor ≫
        ((((ι X T').op.toPseudofunctor.comp P).map
            ((X.map f.op.toLoc).toFunctor.map k).op.toLoc).toFunctor.map
            (Functor.LaxMonoidal.ε (P.map (cartesianLift (F := X) y f).op.toLoc).toFunctor) ≫ z) =
        Functor.LaxMonoidal.ε
          (P.map (((ι X T').map ((X.map f.op.toLoc).toFunctor.map k)) ≫
            cartesianLift (F := X) y f).op.toLoc).toFunctor ≫
          ((pbComp ((ι X T').map ((X.map f.op.toLoc).toFunctor.map k))
            (cartesianLift (F := X) y f)
            (MonoidalCategoryStruct.tensorUnit (P.obj ⟨op ((ι X T).obj y)⟩))).hom ≫ z) := by
    intro Z z
    show Functor.LaxMonoidal.ε
          (P.map ((ι X T').map ((X.map f.op.toLoc).toFunctor.map k)).op.toLoc).toFunctor ≫
        ((P.map ((ι X T').map ((X.map f.op.toLoc).toFunctor.map k)).op.toLoc).toFunctor.map
          (Functor.LaxMonoidal.ε (P.map (cartesianLift (F := X) y f).op.toLoc).toFunctor) ≫ z) =
      Functor.LaxMonoidal.ε
          (P.map (((ι X T').map ((X.map f.op.toLoc).toFunctor.map k)) ≫
            cartesianLift (F := X) y f).op.toLoc).toFunctor ≫
          ((pbComp ((ι X T').map ((X.map f.op.toLoc).toFunctor.map k))
            (cartesianLift (F := X) y f)
            (MonoidalCategoryStruct.tensorUnit (P.obj ⟨op ((ι X T).obj y)⟩))).hom ≫ z)
    rw [← Category.assoc, ← Category.assoc]
    exact congrArg (· ≫ z) (hεcomp ((ι X T').map ((X.map f.op.toLoc).toFunctor.map k))
      (cartesianLift (F := X) y f)).symm
  have hpbCancelR : ∀ {a b c : X.CoGrothendieck} (α : a ⟶ b) (β : b ⟶ c)
      {Z : P.obj ⟨op a⟩}
      (z : (P.map (α ≫ β).op.toLoc).toFunctor.obj
        (MonoidalCategoryStruct.tensorUnit (P.obj ⟨op c⟩)) ⟶ Z),
      (pbComp α β (MonoidalCategoryStruct.tensorUnit (P.obj ⟨op c⟩))).hom ≫
          ((pbComp α β (MonoidalCategoryStruct.tensorUnit (P.obj ⟨op c⟩))).inv ≫ z) = z := by
    intro a b c α β Z z
    rw [← Category.assoc, Iso.hom_inv_id, Category.id_comp]
  have hεeqR : ∀ {a b : X.CoGrothendieck} {α β : a ⟶ b} (h : α = β)
      {Z : P.obj ⟨op a⟩}
      (z : (P.map β.op.toLoc).toFunctor.obj
        (MonoidalCategoryStruct.tensorUnit (P.obj ⟨op b⟩)) ⟶ Z),
      Functor.LaxMonoidal.ε (P.map α.op.toLoc).toFunctor ≫ (pbEq h _ ≫ z) =
        Functor.LaxMonoidal.ε (P.map β.op.toLoc).toFunctor ≫ z := by
    intro a b α β h Z z
    rw [← Category.assoc, hεeq h]
  have hnatR : ∀ {p q : P.obj ⟨op ((ι X T').obj ((X.map f.op.toLoc).toFunctor.obj x))⟩}
      (φ : p ⟶ q)
      {Z : P.obj ⟨op ((ι X T').obj ((X.map f.op.toLoc).toFunctor.obj x))⟩}
      (z : (((ι X T').op.toPseudofunctor.comp P).map
          (𝟙 ((X.map f.op.toLoc).toFunctor.obj x)).op.toLoc).toFunctor.obj q ⟶ Z),
      (((ι X T').op.toPseudofunctor.comp P).mapId
          ⟨op ((X.map f.op.toLoc).toFunctor.obj x)⟩).inv.toNatTrans.app p ≫
        ((((ι X T').op.toPseudofunctor.comp P).map
            (𝟙 ((X.map f.op.toLoc).toFunctor.obj x)).op.toLoc).toFunctor.map φ ≫ z) =
      φ ≫ ((((ι X T').op.toPseudofunctor.comp P).mapId
          ⟨op ((X.map f.op.toLoc).toFunctor.obj x)⟩).inv.toNatTrans.app q ≫ z) := by
    intro p q φ Z z
    rw [← Category.assoc, ← Category.assoc]
    congr 1
    exact ((((ι X T').op.toPseudofunctor.comp P).mapId
      ⟨op ((X.map f.op.toLoc).toFunctor.obj x)⟩).inv.toNatTrans.naturality φ).symm
  have hsuffix :
      (((ι X T').op.toPseudofunctor.comp P).map
          ((X.map f.op.toLoc).toFunctor.map k).op.toLoc).toFunctor.map
          ((((ι X T').op.toPseudofunctor.comp P).mapId
            ⟨op ((X.map f.op.toLoc).toFunctor.obj y)⟩).inv.toNatTrans.app
            ((P.map (cartesianLift (F := X) y f).op.toLoc).toFunctor.obj
              (MonoidalCategoryStruct.tensorUnit (P.obj ⟨op ((ι X T).obj y)⟩)))) ≫
        (((ι X T').op.toPseudofunctor.comp P).mapComp
            (𝟙 ((X.map f.op.toLoc).toFunctor.obj y)).op.toLoc
            ((X.map f.op.toLoc).toFunctor.map k).op.toLoc).inv.toNatTrans.app
          ((P.map (cartesianLift (F := X) y f).op.toLoc).toFunctor.obj
            (MonoidalCategoryStruct.tensorUnit (P.obj ⟨op ((ι X T).obj y)⟩))) =
      ((((ι X T').op.toPseudofunctor.comp P).mapId
            ⟨op ((X.map f.op.toLoc).toFunctor.obj x)⟩).inv.toNatTrans.app
          ((((ι X T').op.toPseudofunctor.comp P).map
            ((X.map f.op.toLoc).toFunctor.map k).op.toLoc).toFunctor.obj
            ((P.map (cartesianLift (F := X) y f).op.toLoc).toFunctor.obj
              (MonoidalCategoryStruct.tensorUnit (P.obj ⟨op ((ι X T).obj y)⟩)))) ≫
        ((((ι X T').op.toPseudofunctor.comp P).mapComp
            ((X.map f.op.toLoc).toFunctor.map k).op.toLoc
            (𝟙 ((X.map f.op.toLoc).toFunctor.obj x)).op.toLoc).inv.toNatTrans.app
          ((P.map (cartesianLift (F := X) y f).op.toLoc).toFunctor.obj
            (MonoidalCategoryStruct.tensorUnit (P.obj ⟨op ((ι X T).obj y)⟩))) ≫
          eqToHom (congrArg (fun b : (X.map f.op.toLoc).toFunctor.obj x ⟶
                (X.map f.op.toLoc).toFunctor.obj y =>
              (((ι X T').op.toPseudofunctor.comp P).map b.op.toLoc).toFunctor.obj
                ((P.map (cartesianLift (F := X) y f).op.toLoc).toFunctor.obj
                  (MonoidalCategoryStruct.tensorUnit (P.obj ⟨op ((ι X T).obj y)⟩))))
            (show (𝟙 ((X.map f.op.toLoc).toFunctor.obj x) ≫
                (X.map f.op.toLoc).toFunctor.map k) =
              ((X.map f.op.toLoc).toFunctor.map k ≫
                𝟙 ((X.map f.op.toLoc).toFunctor.obj y)) from hbase.symm)))) := by
    simp only [Pseudofunctor.mapComp_id_left_inv_app, Pseudofunctor.mapComp_id_right_inv_app,
      op_id, Quiver.Hom.id_toLoc, ← Category.assoc, ← Functor.map_comp,
      Cat.Hom.inv_hom_id_toNatTrans_app, Functor.map_id, Category.id_comp, Category.comp_id,
      PrelaxFunctor.map₂_eqToHom, Strict.leftUnitor_eqToIso, Strict.rightUnitor_eqToIso,
      eqToIso.inv, eqToIso.hom, eqToHom_trans, Cat.Hom.id_obj, Cat.Hom₂.eqToHom_toNatTrans,
      eqToHom_app, CategoryTheory.Functor.map_id]
  rw [Pseudofunctor.CoGrothendieck.categoryStruct_comp_fiber,
    Pseudofunctor.CoGrothendieck.categoryStruct_comp_fiber]
  simp only [hfiberZ', hfiberTotal, hDfiber, hRes]
  show Functor.LaxMonoidal.ε
        (P.map ((ι X T').map ((X.map f.op.toLoc).toFunctor.map k)).op.toLoc).toFunctor ≫
      (((ι X T').op.toPseudofunctor.comp P).map
          ((X.map f.op.toLoc).toFunctor.map k).op.toLoc).toFunctor.map
          (Functor.LaxMonoidal.ε (P.map (cartesianLift (F := X) y f).op.toLoc).toFunctor ≫
            (((ι X T').op.toPseudofunctor.comp P).mapId
              ⟨op ((X.map f.op.toLoc).toFunctor.obj y)⟩).inv.toNatTrans.app
              ((P.map (cartesianLift (F := X) y f).op.toLoc).toFunctor.obj
                (MonoidalCategoryStruct.tensorUnit (P.obj ⟨op ((ι X T).obj y)⟩)))) ≫
        (((ι X T').op.toPseudofunctor.comp P).mapComp
            (𝟙 ((X.map f.op.toLoc).toFunctor.obj y)).op.toLoc
            ((X.map f.op.toLoc).toFunctor.map k).op.toLoc).inv.toNatTrans.app
          ((P.map (cartesianLift (F := X) y f).op.toLoc).toFunctor.obj
            (MonoidalCategoryStruct.tensorUnit (P.obj ⟨op ((ι X T).obj y)⟩))) =
    ((Functor.LaxMonoidal.ε (P.map (cartesianLift (F := X) x f).op.toLoc).toFunctor ≫
        (((ι X T').op.toPseudofunctor.comp P).mapId
          ⟨op ((X.map f.op.toLoc).toFunctor.obj x)⟩).inv.toNatTrans.app
          ((P.map (cartesianLift (F := X) x f).op.toLoc).toFunctor.obj
            (MonoidalCategoryStruct.tensorUnit (P.obj ⟨op ((ι X T).obj x)⟩)))) ≫
      (((ι X T').op.toPseudofunctor.comp P).map
          (𝟙 ((X.map f.op.toLoc).toFunctor.obj x)).op.toLoc).toFunctor.map
          ((P.map (cartesianLift (F := X) x f).op.toLoc).toFunctor.map
              (Functor.LaxMonoidal.ε (P.map ((ι X T).map k).op.toLoc).toFunctor) ≫
            (pbComp (cartesianLift (F := X) x f) ((ι X T).map k)
              (MonoidalCategoryStruct.tensorUnit (P.obj ⟨op ((ι X T).obj y)⟩))).inv ≫
            pbEq (cartesianLift_comp_ι_map f k)
              (MonoidalCategoryStruct.tensorUnit (P.obj ⟨op ((ι X T).obj y)⟩)) ≫
            (pbComp ((ι X T').map ((X.map f.op.toLoc).toFunctor.map k))
              (cartesianLift (F := X) y f)
              (MonoidalCategoryStruct.tensorUnit (P.obj ⟨op ((ι X T).obj y)⟩))).hom) ≫
        (((ι X T').op.toPseudofunctor.comp P).mapComp
            ((X.map f.op.toLoc).toFunctor.map k).op.toLoc
            (𝟙 ((X.map f.op.toLoc).toFunctor.obj x)).op.toLoc).inv.toNatTrans.app
          ((P.map (cartesianLift (F := X) y f).op.toLoc).toFunctor.obj
            (MonoidalCategoryStruct.tensorUnit (P.obj ⟨op ((ι X T).obj y)⟩)))) ≫
      eqToHom (congrArg (fun b : (X.map f.op.toLoc).toFunctor.obj x ⟶
            (X.map f.op.toLoc).toFunctor.obj y =>
          (((ι X T').op.toPseudofunctor.comp P).map b.op.toLoc).toFunctor.obj
            ((P.map (cartesianLift (F := X) y f).op.toLoc).toFunctor.obj
              (MonoidalCategoryStruct.tensorUnit (P.obj ⟨op ((ι X T).obj y)⟩))))
        (show (𝟙 ((X.map f.op.toLoc).toFunctor.obj x) ≫
            (X.map f.op.toLoc).toFunctor.map k) =
          ((X.map f.op.toLoc).toFunctor.map k ≫
            𝟙 ((X.map f.op.toLoc).toFunctor.obj y)) from hbase.symm))
  rw [CategoryTheory.Functor.map_comp]
  simp only [Category.assoc, hεcompL, hnatR, hεcompR, hpbCancelR,
    hεeqR (cartesianLift_comp_ι_map f k)]
  congr 1
  congr 1

end HodgeAtoms.Stack
