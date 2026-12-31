module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Category.Ring.Limits
public import Mathlib.Algebra.Category.Ring.Adjunctions
public import Mathlib.Algebra.Ring.MinimalAxioms
public import Mathlib.CategoryTheory.Monoidal.Ring
public import Mathlib.CategoryTheory.Sites.CartesianMonoidal
public import Mathlib.CategoryTheory.Sites.Whiskering

/-!
# Sheaves of commutative rings as commutative ring objects

For a small site `(C, J)`, the category `Sheaf J CommRingCat` is equivalent to
`CommRingObjCat (Sheaf J (Type w))`. The functor takes a sheaf of rings to its underlying sheaf
of sets with the sectionwise operations; the inverse reads the ring structure on each set of
sections off the structure morphisms and uses `Presheaf.isSheaf_of_isSheaf_comp` for the
sheaf condition. The equivalence is compatible with the forgetful functors to sheaves of sets
and acts on morphisms by the underlying morphisms of sheaves.
-/

@[expose] public section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits

universe u w

namespace CategoryTheory.Sheaf

variable {C : Type u} [SmallCategory C] (J : GrothendieckTopology C)

attribute [local instance high] SemiCartesianMonoidalCategory.toMonoidalCategory

@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.sheaf_comm_ring_object_comparison"]
noncomputable def sheafCommRingEquivCommRingObj :
    letI : @BraidedCategory (Sheaf J (Type w)) _
      CartesianMonoidalCategory.toSemiCartesianMonoidalCategory.toMonoidalCategory :=
        BraidedCategory.ofCartesianMonoidalCategory
    Sheaf J CommRingCat.{w} ≌ CommRingObjCat (Sheaf J (Type w)) := by
    letI : @BraidedCategory (Sheaf J (Type w)) _
      CartesianMonoidalCategory.toSemiCartesianMonoidalCategory.toMonoidalCategory :=
        BraidedCategory.ofCartesianMonoidalCategory
    -- The free ring on one generator corepresents the underlying-set functor.
    -- This gives sheaf composition independently of the universe of the site.
    letI : (forget CommRingCat.{w}).IsCorepresentable :=
      ((CommRingCat.adj.corepresentableBy PUnit).ofIso
        (Functor.isoWhiskerLeft (forget CommRingCat.{w}) Coyoneda.punitIso ≪≫
          (forget CommRingCat.{w}).rightUnitor)).isCorepresentable
    -- A limiting underlying cone makes its type of sections w-small, so the
    -- installed ring limit construction applies even to diagrams in universe u.
    letI : ReflectsLimitsOfSize.{u, u} (forget CommRingCat.{w}) := {
      reflectsLimitsOfShape := fun {D} _ => {
        reflectsLimit := fun {F} => {
          reflects := fun {c} hc => ⟨by
            letI : HasLimit (F ⋙ forget CommRingCat.{w}) := ⟨_, hc⟩
            letI : Small.{w} (F ⋙ forget CommRingCat.{w}).sections :=
              (Types.hasLimit_iff_small_sections _).1 inferInstance
            letI : PreservesLimit F (forget CommRingCat.{w}) :=
              preservesLimit_of_preserves_limit_cone (CommRingCat.limitConeIsLimit F)
                (Types.Small.limitConeIsLimit _)
            letI := reflectsLimit_of_reflectsIsomorphisms F (forget CommRingCat.{w})
            exact isLimitOfReflects (forget CommRingCat.{w}) hc⟩ } } }
    let commRingObjOfSheaf (F : Sheaf J CommRingCat.{w}) :
        CommRingObjCat (Sheaf J (Type w)) :=
        { X := (sheafCompose J (forget CommRingCat.{w})).obj F
          commRingObj :=
            { zero := ObjectProperty.homMk
                { app U := ↾(fun _ => 0 : PUnit → F.obj.obj U)
                  naturality := by
                    intro U V f; ext x; exact (F.obj.map f).hom.map_zero.symm }
              add := ObjectProperty.homMk
                { app U := ↾(fun p => p.1 + p.2 : F.obj.obj U × F.obj.obj U → F.obj.obj U)
                  naturality := by
                    intro U V f; ext x; exact ((F.obj.map f).hom.map_add x.1 x.2).symm }
              neg := ObjectProperty.homMk
                { app U := ↾(fun x => -x : F.obj.obj U → F.obj.obj U)
                  naturality := by
                    intro U V f; ext x; exact ((F.obj.map f).hom.map_neg x).symm }
              one := ObjectProperty.homMk
                { app U := ↾(fun _ => 1 : PUnit → F.obj.obj U)
                  naturality := by
                    intro U V f; ext x; exact (F.obj.map f).hom.map_one.symm }
              mul := ObjectProperty.homMk
                { app U := ↾(fun p => p.1 * p.2 : F.obj.obj U × F.obj.obj U → F.obj.obj U)
                  naturality := by
                    intro U V f; ext x; exact ((F.obj.map f).hom.map_mul x.1 x.2).symm }
              zero_add := by ext U x; exact zero_add (M := F.obj.obj U) x.2
              add_zero := by ext U x; exact add_zero (M := F.obj.obj U) x.1
              add_assoc := by ext U x; exact add_assoc (G := F.obj.obj U) x.1.1 x.1.2 x.2
              left_neg := by ext U x; exact neg_add_cancel (G := F.obj.obj U) x
              right_neg := by ext U x; exact add_neg_cancel (G := F.obj.obj U) x
              add_comm := by ext U x; exact add_comm (G := F.obj.obj U) x.2 x.1
              one_mul := by ext U x; exact one_mul (M := F.obj.obj U) x.2
              mul_one := by ext U x; exact mul_one (M := F.obj.obj U) x.1
              mul_assoc := by ext U x; exact mul_assoc (G := F.obj.obj U) x.1.1 x.1.2 x.2
              mul_add := by ext U x; exact mul_add (R := F.obj.obj U) x.1 x.2.1 x.2.2
              add_mul := by ext U x; exact add_mul (R := F.obj.obj U) x.1.1 x.1.2 x.2
              mul_comm := by ext U x; exact mul_comm (G := F.obj.obj U) x.2 x.1 } }
    let commRingObjFunctor :
        Sheaf J CommRingCat.{w} ⥤ CommRingObjCat (Sheaf J (Type w)) := {
      obj F := commRingObjOfSheaf F
      map {F G} f := by
        letI := (commRingObjOfSheaf F).commRingObj
        letI := (commRingObjOfSheaf G).commRingObj
        exact
          { hom := (sheafCompose J (forget CommRingCat.{w})).map f
            isRingHom :=
              { zero_hom := by ext U x; exact (f.hom.app U).hom.map_zero
                add_hom := by ext U x; exact (f.hom.app U).hom.map_add x.1 x.2
                one_hom := by ext U x; exact (f.hom.app U).hom.map_one
                mul_hom := by ext U x; exact (f.hom.app U).hom.map_mul x.1 x.2 } }
      map_id F := by ext1; exact (sheafCompose J (forget CommRingCat.{w})).map_id F
      map_comp f g := by ext1; exact (sheafCompose J (forget CommRingCat.{w})).map_comp f g
      }
    let commRingObjSectionsCommRing (R : CommRingObjCat (Sheaf J (Type w))) (U : Cᵒᵖ) :
        CommRing (R.X.obj.obj U) :=
      letI : Add (R.X.obj.obj U) :=
        ⟨fun a b => ConcreteCategory.hom ((AddMonObj.add (X := R.X)).hom.app U) (a, b)⟩
      letI : Mul (R.X.obj.obj U) :=
        ⟨fun a b => ConcreteCategory.hom ((MonObj.mul (X := R.X)).hom.app U) (a, b)⟩
      letI : Neg (R.X.obj.obj U) :=
        ⟨fun a => ConcreteCategory.hom ((AddGrpObj.neg (X := R.X)).hom.app U) a⟩
      letI : Zero (R.X.obj.obj U) :=
        ⟨ConcreteCategory.hom ((AddMonObj.zero (X := R.X)).hom.app U) PUnit.unit⟩
      letI : One (R.X.obj.obj U) :=
        ⟨ConcreteCategory.hom ((MonObj.one (X := R.X)).hom.app U) PUnit.unit⟩
      CommRing.ofMinimalAxioms
        (fun a b c => ConcreteCategory.congr_hom (CC := fun X ↦ X)
          (NatTrans.congr_app (congrArg InducedCategory.Hom.hom (AddMonObj.add_assoc R.X)) U)
          (((a, b), c) : (R.X.obj.obj U × R.X.obj.obj U) × R.X.obj.obj U))
        (fun a => ConcreteCategory.congr_hom (CC := fun X ↦ X)
          (NatTrans.congr_app (congrArg InducedCategory.Hom.hom (AddMonObj.zero_add R.X)) U)
          ((PUnit.unit, a) : PUnit × R.X.obj.obj U))
        (fun a => ConcreteCategory.congr_hom (CC := fun X ↦ X)
          (NatTrans.congr_app (congrArg InducedCategory.Hom.hom (AddGrpObj.left_neg R.X)) U) a)
        (fun a b c => ConcreteCategory.congr_hom (CC := fun X ↦ X)
          (NatTrans.congr_app (congrArg InducedCategory.Hom.hom (MonObj.mul_assoc R.X)) U)
          (((a, b), c) : (R.X.obj.obj U × R.X.obj.obj U) × R.X.obj.obj U))
        (fun a b => ConcreteCategory.congr_hom (CC := fun X ↦ X)
          (NatTrans.congr_app (congrArg InducedCategory.Hom.hom (IsCommMonObj.mul_comm R.X)) U)
          ((b, a) : R.X.obj.obj U × R.X.obj.obj U))
        (fun a => ConcreteCategory.congr_hom (CC := fun X ↦ X)
          (NatTrans.congr_app (congrArg InducedCategory.Hom.hom (MonObj.one_mul R.X)) U)
          ((PUnit.unit, a) : PUnit × R.X.obj.obj U))
        (fun a b c => ConcreteCategory.congr_hom (CC := fun X ↦ X)
          (NatTrans.congr_app (congrArg InducedCategory.Hom.hom (RingObj.mul_add R.X)) U)
          ((a, (b, c)) : R.X.obj.obj U × (R.X.obj.obj U × R.X.obj.obj U)))
    let sheafOfCommRingObj (R : CommRingObjCat (Sheaf J (Type w))) :
        Sheaf J CommRingCat.{w} := {
      obj :=
        { obj U := letI := commRingObjSectionsCommRing R U; CommRingCat.of (R.X.obj.obj U)
          map {U V} f :=
            letI := commRingObjSectionsCommRing R U
            letI := commRingObjSectionsCommRing R V
            CommRingCat.ofHom
              { toFun := fun x => ConcreteCategory.hom (R.X.obj.map f) x
                map_zero' := ConcreteCategory.congr_hom (CC := fun X ↦ X)
                  ((AddMonObj.zero (X := R.X)).hom.naturality f).symm PUnit.unit
                map_add' a b := ConcreteCategory.congr_hom (CC := fun X ↦ X)
                  ((AddMonObj.add (X := R.X)).hom.naturality f).symm (a, b)
                map_one' := ConcreteCategory.congr_hom (CC := fun X ↦ X)
                  ((MonObj.one (X := R.X)).hom.naturality f).symm PUnit.unit
                map_mul' a b := ConcreteCategory.congr_hom (CC := fun X ↦ X)
                  ((MonObj.mul (X := R.X)).hom.naturality f).symm (a, b) }
          map_id U := by
            ext x; exact ConcreteCategory.congr_hom (CC := fun X ↦ X) (R.X.obj.map_id U) x
          map_comp f g := by
            ext x; exact ConcreteCategory.congr_hom (CC := fun X ↦ X) (R.X.obj.map_comp f g) x }
      property := Presheaf.isSheaf_of_isSheaf_comp J _ (forget CommRingCat.{w}) R.X.property
      }
    let commRingObjInverse :
        CommRingObjCat (Sheaf J (Type w)) ⥤ Sheaf J CommRingCat.{w} := {
      obj R := sheafOfCommRingObj R
      map {R R'} g := ObjectProperty.homMk
        { app U :=
            letI := commRingObjSectionsCommRing R U
            letI := commRingObjSectionsCommRing R' U
            CommRingCat.ofHom
              { toFun := fun x => ConcreteCategory.hom (g.hom.hom.app U) x
                map_zero' := ConcreteCategory.congr_hom (CC := fun X ↦ X) (NatTrans.congr_app
                  (congrArg InducedCategory.Hom.hom (IsAddMonHom.zero_hom g.hom)) U) PUnit.unit
                map_add' a b := ConcreteCategory.congr_hom (CC := fun X ↦ X) (NatTrans.congr_app
                  (congrArg InducedCategory.Hom.hom (IsAddMonHom.add_hom g.hom)) U) (a, b)
                map_one' := ConcreteCategory.congr_hom (CC := fun X ↦ X) (NatTrans.congr_app
                  (congrArg InducedCategory.Hom.hom (IsMonHom.one_hom g.hom)) U) PUnit.unit
                map_mul' a b := ConcreteCategory.congr_hom (CC := fun X ↦ X) (NatTrans.congr_app
                  (congrArg InducedCategory.Hom.hom (IsMonHom.mul_hom g.hom)) U) (a, b) }
          naturality U V f := by
            ext x; exact ConcreteCategory.congr_hom (CC := fun X ↦ X) (g.hom.hom.naturality f) x }
      map_id R := by ext U x; rfl
      map_comp f g := by ext U x; rfl
      }
    exact {
    functor := commRingObjFunctor
    inverse := commRingObjInverse
    unitIso := NatIso.ofComponents
      (fun F => ObjectProperty.isoMk _ (NatIso.ofComponents
        (fun U => RingEquiv.toCommRingCatIso (R := F.obj.obj U)
          (S := ((commRingObjInverse).obj ((commRingObjFunctor).obj F)).obj.obj U)
          { Equiv.refl (F.obj.obj U) with
            map_mul' := fun _ _ => rfl
            map_add' := fun _ _ => rfl })
        (by intros; ext; rfl)))
      (by intros; ext U x; rfl)
    counitIso := NatIso.ofComponents
      (fun R =>
        { hom :=
            { hom := ObjectProperty.homMk (𝟙 R.X.obj)
              isRingHom :=
                { zero_hom := by ext U x; rfl
                  add_hom := by ext U x; rfl
                  one_hom := by ext U x; rfl
                  mul_hom := by ext U x; rfl } }
          inv :=
            { hom := ObjectProperty.homMk (𝟙 R.X.obj)
              isRingHom :=
                { zero_hom := by ext U x; rfl
                  add_hom := by ext U x; rfl
                  one_hom := by ext U x; rfl
                  mul_hom := by ext U x; rfl } }
          hom_inv_id := by ext U x; rfl
          inv_hom_id := by ext U x; rfl })
      (by intros; ext U x; rfl)
    functor_unitIso_comp F := by ext U x; rfl
    }
end CategoryTheory.Sheaf
