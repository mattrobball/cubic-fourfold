module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.cat_universe_lift
public import Mathlib.CategoryTheory.Yoneda
public import Mathlib.CategoryTheory.Bicategory.NaturalTransformation.Pseudo
import TauCeti.CategoryTheory.Sites.Descent.Yoneda
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.discreteCat
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.instSubsingletonHom_CategoryObjLocallyDiscreteOppositeCatPre
public import TauCeti.CategoryTheory.Sites.Descent.Discrete

@[expose] public noncomputable section

open CategoryTheory Opposite Bicategory

namespace HodgeAtoms.Stack

universe w v u u'

/-- The classifying map of an object: for a pseudofunctor `M` on a category `C` and an object
`ξ` of the fibre of `M` over `S`, there is a strong transformation from the discrete
pseudofunctor of the representable presheaf `Hom(-, S)` (hom universe lifted) to `M` whose
value at the identity point of `S` is isomorphic to `ξ`. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.universal_curve_evaluations_and_forgetting.universal_family_identification.classifying_map"]
theorem exists_classifying_strongTrans {C : Type u} [Category.{v} C]
    (M : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{max v w, v + 1}) (S : C) (ξ : M.obj ⟨op S⟩) :
    ∃ cl : ((CategoryTheory.Pseudofunctor.ofPresheaf.{v + 1} (yoneda.obj S)).comp catULift.{w}).StrongTrans M,
      Nonempty ((cl.app ⟨op S⟩).toFunctor.obj
        (show ((CategoryTheory.Pseudofunctor.ofPresheaf.{v + 1} (yoneda.obj S)).comp catULift.{w}).obj ⟨op S⟩ from
          ULiftHom.objUp ⟨⟨𝟙 S⟩⟩) ≅ ξ) := by
  let clApp (T : LocallyDiscrete Cᵒᵖ) :
      ((CategoryTheory.Pseudofunctor.ofPresheaf.{v + 1} (yoneda.obj S)).comp catULift.{w}).obj T ⟶ M.obj T := by
    cases T with
    | mk X =>
      letI : Category.{v, v + 1} (ULift.{v + 1, v} (Discrete (X.unop ⟶ S))) :=
        ((CategoryTheory.Pseudofunctor.ofPresheaf.{v + 1} (yoneda.obj S)).obj ⟨X⟩).str
      letI : Category.{max v w, v + 1}
          (ULiftHom.{w} (ULift.{v + 1} (Discrete (X.unop ⟶ S)))) :=
        (((CategoryTheory.Pseudofunctor.ofPresheaf.{v + 1} (yoneda.obj S)).comp catULift.{w}).obj ⟨X⟩).str
      change Cat.of (ULiftHom.{w} (ULift.{v + 1} (Discrete (X.unop ⟶ S)))) ⟶
        M.obj ⟨X⟩
      exact (ULiftHom.down.{v, v + 1, w}
        (C := ULift.{v + 1} (Discrete (X.unop ⟶ S))) ⋙ ULift.downFunctor ⋙
        Discrete.functor (fun f : X.unop ⟶ S =>
          (M.map (f.op ≫ eqToHom (Opposite.op_unop X)).toLoc).toFunctor.obj ξ)).toCatHom
  let classifyingPoint (T : LocallyDiscrete Cᵒᵖ)
      (a : ((CategoryTheory.Pseudofunctor.ofPresheaf.{v + 1} (yoneda.obj S)).comp catULift.{w}).obj T) : T.as.unop ⟶ S :=
    (eqToHom (Opposite.op_unop T.as)).unop ≫
      (ULift.down (ULiftHom.objDown.{v + 1, w} a)).as
  have clApp_obj (T : LocallyDiscrete Cᵒᵖ)
      (a : ((CategoryTheory.Pseudofunctor.ofPresheaf.{v + 1} (yoneda.obj S)).comp catULift.{w}).obj T) :
      (clApp T).toFunctor.obj a =
        (M.map (classifyingPoint T a).op.toLoc).toFunctor.obj ξ := by
    cases T with
    | mk X => rfl
  have point_comp {T T' : LocallyDiscrete Cᵒᵖ} (g : T ⟶ T')
      (a : ((CategoryTheory.Pseudofunctor.ofPresheaf.{v + 1} (yoneda.obj S)).comp catULift.{w}).obj T) :
      (classifyingPoint T a).op.toLoc ≫ g =
        (classifyingPoint T' ((((CategoryTheory.Pseudofunctor.ofPresheaf.{v + 1} (yoneda.obj S)).comp catULift.{w}).map g).toFunctor.obj a)).op.toLoc := by
    simp [classifyingPoint, CategoryTheory.Pseudofunctor.ofPresheaf, catULift, discreteCat] <;> rfl
  let clNaturality {T T' : LocallyDiscrete Cᵒᵖ} (g : T ⟶ T') :
      (((CategoryTheory.Pseudofunctor.ofPresheaf.{v + 1} (yoneda.obj S)).comp catULift.{w}).map g) ≫ clApp T' ≅
        clApp T ≫ M.map g := by
    cases T with
    | mk X =>
      cases T' with
      | mk X' =>
        letI : Category.{v, v + 1} (ULift.{v + 1, v} (Discrete (X.unop ⟶ S))) :=
          ((CategoryTheory.Pseudofunctor.ofPresheaf.{v + 1} (yoneda.obj S)).obj ⟨X⟩).str
        letI : Category.{max v w, v + 1}
            (ULiftHom.{w} (ULift.{v + 1} (Discrete (X.unop ⟶ S)))) :=
          (((CategoryTheory.Pseudofunctor.ofPresheaf.{v + 1} (yoneda.obj S)).comp catULift.{w}).obj ⟨X⟩).str
        letI : IsDiscrete (ULiftHom.{w} (ULift.{v + 1} (Discrete (X.unop ⟶ S)))) := {
          subsingleton := fun A B => ⟨fun f g => by
            apply ULift.ext
            cases f.down
            cases g.down
            rfl⟩
          eq_of_hom := fun {A B} f => by
            have h : A.objDown.down.as = B.objDown.down.as := f.down.eq
            exact congrArg ULiftHom.objUp (congrArg ULift.up (congrArg Discrete.mk h))
        }
        letI : IsDiscrete
            (↑(((CategoryTheory.Pseudofunctor.ofPresheaf.{v + 1} (yoneda.obj S)).comp catULift.{w}).obj ⟨X⟩)) := by
          change IsDiscrete (ULiftHom.{w} (ULift.{v + 1} (Discrete (X.unop ⟶ S))))
          exact inferInstance
        refine Cat.Hom.isoMk <| IsDiscrete.natIso fun a => ?_
        change (M.map (classifyingPoint ⟨X'⟩
            ((((CategoryTheory.Pseudofunctor.ofPresheaf.{v + 1} (yoneda.obj S)).comp catULift.{w}).map g).toFunctor.obj a)).op.toLoc).toFunctor.obj ξ ≅
          (M.map g).toFunctor.obj
            ((M.map (classifyingPoint ⟨X⟩ a).op.toLoc).toFunctor.obj ξ)
        exact (Cat.Hom.toNatIso (M.mapComp'
          (classifyingPoint ⟨X⟩ a).op.toLoc g
          (classifyingPoint ⟨X'⟩ ((((CategoryTheory.Pseudofunctor.ofPresheaf.{v + 1} (yoneda.obj S)).comp catULift.{w}).map g).toFunctor.obj a)).op.toLoc
          (point_comp g a))).app ξ
  have clNaturality_hom_app {T T' : LocallyDiscrete Cᵒᵖ} (g : T ⟶ T')
      (a : ((CategoryTheory.Pseudofunctor.ofPresheaf.{v + 1} (yoneda.obj S)).comp catULift.{w}).obj T) :
      (clNaturality g).hom.toNatTrans.app a =
        (M.mapComp' (classifyingPoint T a).op.toLoc g
          (classifyingPoint T' ((((CategoryTheory.Pseudofunctor.ofPresheaf.{v + 1} (yoneda.obj S)).comp catULift.{w}).map g).toFunctor.obj a)).op.toLoc
          (point_comp g a)).hom.toNatTrans.app ξ := by
    cases T with
    | mk X =>
      cases T' with
      | mk X' => rfl
  letI {T : LocallyDiscrete Cᵒᵖ} :
      CategoryTheory.IsDiscrete
        (↑(((CategoryTheory.Pseudofunctor.ofPresheaf.{v + 1} (yoneda.obj S)).comp catULift.{w}).obj T)) := by
    cases T with
    | mk X =>
      letI : Category.{v, v + 1} (ULift.{v + 1, v} (Discrete (X.unop ⟶ S))) :=
        ((CategoryTheory.Pseudofunctor.ofPresheaf.{v + 1} (yoneda.obj S)).obj ⟨X⟩).str
      letI : Category.{max v w, v + 1}
          (ULiftHom.{w} (ULift.{v + 1} (Discrete (X.unop ⟶ S)))) :=
        (((CategoryTheory.Pseudofunctor.ofPresheaf.{v + 1} (yoneda.obj S)).comp catULift.{w}).obj ⟨X⟩).str
      change CategoryTheory.IsDiscrete
        (ULiftHom.{w} (ULift.{v + 1} (Discrete (X.unop ⟶ S))))
      exact {
        subsingleton := fun A B => ⟨fun f g => by
          apply ULift.ext
          cases f.down
          cases g.down
          rfl⟩
        eq_of_hom := fun {A B} f => by
          have h : A.objDown.down.as = B.objDown.down.as := f.down.eq
          exact congrArg ULiftHom.objUp (congrArg ULift.up (congrArg Discrete.mk h))
      }
  have clApp_map {T : LocallyDiscrete Cᵒᵖ}
      {a b : ((CategoryTheory.Pseudofunctor.ofPresheaf.{v + 1} (yoneda.obj S)).comp catULift.{w}).obj T} (φ : a ⟶ b) :
      (clApp T).toFunctor.map φ = eqToHom (by rw [CategoryTheory.IsDiscrete.eq_of_hom φ]) := by
    obtain rfl := CategoryTheory.IsDiscrete.eq_of_hom φ
    have hφ : φ = 𝟙 a := Subsingleton.elim _ _
    rw [hφ]
    simp
  let cl : ((CategoryTheory.Pseudofunctor.ofPresheaf.{v + 1} (yoneda.obj S)).comp catULift.{w}).StrongTrans M :=
    { app := clApp
      naturality := clNaturality
      naturality_naturality := fun η =>
        Pseudofunctor.naturality_naturality_of_locallyDiscrete _ _ _ _ η
      naturality_id := by
        intro T
        ext a
        simp only [Cat.Hom₂.comp_app, Cat.whiskerLeft_app, Cat.whiskerRight_app,
          Cat.leftUnitor_hom_app, Cat.rightUnitor_inv_app]
        rw [clNaturality_hom_app (g := 𝟙 T) (a := a)]
        rw [clApp_map (φ :=
          (((CategoryTheory.Pseudofunctor.ofPresheaf.{v + 1} (yoneda.obj S)).comp catULift.{w}).mapId T).hom.toNatTrans.app a)]
        refine (CategoryTheory.Pseudofunctor.mapComp'_comp_id_hom_app_mapId_hom_app M _ _ _ ξ).trans ?_
        rw [eqToHom_trans, eqToHom_trans]
      naturality_comp := by
        intro T₀ T₁ T₂ g₁ g₂
        ext a
        simp only [Cat.Hom₂.comp_app, Cat.whiskerLeft_app, Cat.whiskerRight_app,
          Cat.associator_hom_toNatTrans, Cat.associator_inv_toNatTrans,
          Functor.associator_hom_app, Functor.associator_inv_app]
        rw [clApp_map (T := T₂) (φ :=
            (((CategoryTheory.Pseudofunctor.ofPresheaf.{v + 1} (yoneda.obj S)).comp catULift.{w}).mapComp g₁ g₂).hom.toNatTrans.app a),
          clNaturality_hom_app (g := g₁ ≫ g₂) (a := a),
          clNaturality_hom_app (g := g₂) (a :=
            (((CategoryTheory.Pseudofunctor.ofPresheaf.{v + 1} (yoneda.obj S)).comp catULift.{w}).map g₁).toFunctor.obj a),
          clNaturality_hom_app (g := g₁) (a := a),
          ← CategoryTheory.Pseudofunctor.mapComp'_eq_mapComp]
        refine (CategoryTheory.Pseudofunctor.mapComp'₀₁₃_hom_comp_whiskerLeft_mapComp'_hom_app
          M _ g₁ g₂ _ (g₁ ≫ g₂) _ (point_comp g₁ a) rfl
          (point_comp (g₁ ≫ g₂) a) ξ).trans ?_
        have hmap :
            (classifyingPoint T₂
              ((((CategoryTheory.Pseudofunctor.ofPresheaf.{v + 1} (yoneda.obj S)).comp catULift.{w}).map g₂).toFunctor.obj
                ((((CategoryTheory.Pseudofunctor.ofPresheaf.{v + 1} (yoneda.obj S)).comp catULift.{w}).map g₁).toFunctor.obj a))).op.toLoc =
            (classifyingPoint T₂
              ((((CategoryTheory.Pseudofunctor.ofPresheaf.{v + 1} (yoneda.obj S)).comp catULift.{w}).map (g₁ ≫ g₂)).toFunctor.obj
                a)).op.toLoc := by
          calc
            _ = (classifyingPoint T₁
                  ((((CategoryTheory.Pseudofunctor.ofPresheaf.{v + 1} (yoneda.obj S)).comp catULift.{w}).map g₁).toFunctor.obj
                    a)).op.toLoc ≫ g₂ := (point_comp g₂ _).symm
            _ = ((classifyingPoint T₀ a).op.toLoc ≫ g₁) ≫ g₂ := by
                  rw [← point_comp g₁ a]
            _ = (classifyingPoint T₀ a).op.toLoc ≫ (g₁ ≫ g₂) := by
                  simp only [Category.assoc]
            _ = (classifyingPoint T₂
                  ((((CategoryTheory.Pseudofunctor.ofPresheaf.{v + 1} (yoneda.obj S)).comp catULift.{w}).map (g₁ ≫ g₂)).toFunctor.obj
                    a)).op.toLoc := point_comp (g₁ ≫ g₂) a
        rw [CategoryTheory.Pseudofunctor.mapComp'_hom_toNatTrans_app_of_eq M _ g₂ _ _
          (point_comp g₂ ((((CategoryTheory.Pseudofunctor.ofPresheaf.{v + 1} (yoneda.obj S)).comp catULift.{w}).map g₁).toFunctor.obj a))
          hmap]
        simp only [clApp_obj, Functor.comp_obj, Cat.Hom.comp_toFunctor]
        simp only [Category.id_comp, Category.comp_id, Category.assoc]
        simp }
  refine ⟨cl, ?_⟩
  let identityPoint : ((CategoryTheory.Pseudofunctor.ofPresheaf.{v + 1} (yoneda.obj S)).comp catULift.{w}).obj ⟨op S⟩ :=
    ULiftHom.objUp.{v + 1, w} ⟨⟨𝟙 S⟩⟩
  change Nonempty ((clApp ⟨op S⟩).toFunctor.obj
    (show ((CategoryTheory.Pseudofunctor.ofPresheaf.{v + 1} (yoneda.obj S)).comp catULift.{w}).obj ⟨op S⟩ from
      identityPoint) ≅ ξ)
  refine ⟨?_⟩
  rw [clApp_obj (T := ⟨op S⟩) (a := identityPoint)]
  rw [show classifyingPoint ⟨op S⟩ identityPoint = 𝟙 S by
    simp [classifyingPoint, identityPoint] <;> rfl]
  exact (Cat.Hom.toNatIso (M.mapId ⟨op S⟩)).app ξ

end HodgeAtoms.Stack
