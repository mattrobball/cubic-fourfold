module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.derived_picard_scalar_extension.scalar_action_laws
public import Mathlib.CategoryTheory.Grothendieck
public import Mathlib.CategoryTheory.SingleObj
public import Mathlib.CategoryTheory.ConcreteCategory.Forget

public noncomputable section

universe w v u v₁ u₁

open CategoryTheory Opposite

namespace HodgeAtoms.Stack

section ScalarActionDiagramData

variable {C : Type u} [Category.{v} C] (O : Cᵒᵖ ⥤ RingCat.{w})
  (P : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat.{v₁, u₁}) (D : ScalarAction O P)

/-- The Grothendieck construction of the multiplicative monoids of sections of `O`,
written without importing `scalarMonoids`. -/
abbrev scalarActionGroth :=
  Grothendieck (O ⋙ forget₂ RingCat SemiRingCat ⋙ forget₂ SemiRingCat MonCat ⋙ MonCat.toCat)

lemma eqToHom_singleObj {M : Type*} [Monoid M] {x y : SingleObj M} (h : x = y) :
    (eqToHom h : x ⟶ y) = (1 : M) := by
  cases h
  rfl

/-- The fibre of a composite morphism in the Grothendieck construction of section monoids. -/
lemma scalarAction_fiber_comp {X Y Z : scalarActionGroth O} (F : X ⟶ Y) (G : Y ⟶ Z) :
    (show O.obj (op Z.base.unop) from (F ≫ G).fiber) =
      (show O.obj (op Z.base.unop) from G.fiber) *
        (O.map G.base) (show O.obj (op Y.base.unop) from F.fiber) := by
  rw [Grothendieck.comp_fiber]
  rw [eqToHom_singleObj]
  erw [Category.id_comp]
  rfl

/-- The fibre of an identity morphism in the Grothendieck construction is `1`. -/
lemma scalarAction_fiber_id (X : scalarActionGroth O) :
    (show X ⟶ X from 𝟙 X).fiber = (1 : O.obj (op X.base.unop)) := by
  rw [Grothendieck.id_fiber]
  exact eqToHom_singleObj _

/-- The transition functor of the abstract scalar diagram along `F`: restrict along the
base of `F`, then scale by the fibre of `F`. -/
abbrev scalarActionT {X Y : scalarActionGroth O} (F : X ⟶ Y) :
    P.obj ⟨op X.base.unop⟩ ⥤ P.obj ⟨op Y.base.unop⟩ :=
  scalarActionRestr P F.base.unop ⋙ D.scal Y.base.unop F.fiber

/-- The identity comparison for the abstract scalar diagram transitions. -/
def scalarActionTid (X : scalarActionGroth O) :
    scalarActionT O P D (𝟙 X) ≅ 𝟭 (P.obj ⟨op X.base.unop⟩) :=
  (Functor.isoWhiskerRight
    (Cat.Hom.toNatIso (P.mapId ⟨op X.base.unop⟩)) (D.scal X.base.unop 1)) ≪≫
  (Functor.leftUnitor _) ≪≫
  (D.one X.base.unop)

/-- The composition comparison for the abstract scalar diagram transitions. -/
def scalarActionTcomp {X Y Z : scalarActionGroth O} (F : X ⟶ Y) (G : Y ⟶ Z) :
    scalarActionT O P D (F ≫ G) ≅ scalarActionT O P D F ⋙ scalarActionT O P D G :=
  (eqToIso (congrArg
    (fun a => scalarActionRestr P (G.base.unop ≫ F.base.unop) ⋙ D.scal Z.base.unop a)
    (scalarAction_fiber_comp O F G))) ≪≫
  (Functor.isoWhiskerRight
    (Cat.Hom.toNatIso (P.mapComp F.base.toLoc G.base.toLoc)) _) ≪≫
  (Functor.associator _ _ _) ≪≫
  (Functor.isoWhiskerLeft _ (Functor.isoWhiskerLeft _
    (D.mul Z.base.unop G.fiber ((O.map G.base) F.fiber)))) ≪≫
  (Functor.isoWhiskerLeft _ (Functor.associator _ _ _).symm) ≪≫
  (Functor.isoWhiskerLeft _ (Functor.isoWhiskerRight
    (D.rho G.base.unop F.fiber).symm _)) ≪≫
  (Functor.isoWhiskerLeft _ (Functor.associator _ _ _)) ≪≫
  (Functor.associator _ _ _).symm


/-- Hom component of a composite natural isomorphism. -/
theorem natIso_trans_hom_app' {C D : Type*} [Category C] [Category D]
    {F G H : C ⥤ D} (e₁ : F ≅ G) (e₂ : G ≅ H) (X : C) :
    (e₁ ≪≫ e₂).hom.app X = e₁.hom.app X ≫ e₂.hom.app X := by
  change ((e₁ ≪≫ e₂).app X).hom = (e₁.app X).hom ≫ (e₂.app X).hom
  rw [NatIso.trans_app]
  rfl

/-- Inv component of a composite natural isomorphism. -/
theorem natIso_trans_inv_app' {C D : Type*} [Category C] [Category D]
    {F G H : C ⥤ D} (e₁ : F ≅ G) (e₂ : G ≅ H) (X : C) :
    (e₁ ≪≫ e₂).inv.app X = e₂.inv.app X ≫ e₁.inv.app X := by
  change ((e₁ ≪≫ e₂).app X).inv = (e₂.app X).inv ≫ (e₁.app X).inv
  rw [NatIso.trans_app, Iso.trans_inv]


/-- Hom component of a symmetric natural isomorphism. -/
theorem isoSymm_hom_app' {C D : Type*} [Category C] [Category D]
    {F G : C ⥤ D} (e : F ≅ G) (X : C) :
    (e.symm).hom.app X = e.inv.app X := rfl

/-- Inv component of a symmetric natural isomorphism. -/
theorem isoSymm_inv_app' {C D : Type*} [Category C] [Category D]
    {F G : C ⥤ D} (e : F ≅ G) (X : C) :
    (e.symm).inv.app X = e.hom.app X := rfl

/-- Component of the hom of `scalarActionTcomp`. -/
theorem scalarActionTcomp_hom_app {X Y Z : scalarActionGroth O} (F : X ⟶ Y) (G : Y ⟶ Z)
    (x : P.obj ⟨op X.base.unop⟩) :
    (scalarActionTcomp O P D F G).hom.app x =
      eqToHom (congrArg
        (fun a => (scalarActionRestr P (G.base.unop ≫ F.base.unop) ⋙
          D.scal Z.base.unop a).obj x)
        (scalarAction_fiber_comp O F G)) ≫
      (D.scal Z.base.unop ((show O.obj (op Z.base.unop) from G.fiber) * (O.map G.base) (show O.obj (op Y.base.unop) from F.fiber))).map
        ((P.mapComp F.base.toLoc G.base.toLoc).hom.toNatTrans.app x) ≫
      𝟙 _ ≫
      (D.mul Z.base.unop G.fiber ((O.map G.base) F.fiber)).hom.app
        ((scalarActionRestr P G.base.unop).obj ((scalarActionRestr P F.base.unop).obj x)) ≫
      𝟙 _ ≫
      (D.scal Z.base.unop G.fiber).map
        ((D.rho G.base.unop F.fiber).inv.app ((scalarActionRestr P F.base.unop).obj x)) ≫
      𝟙 _ ≫ 𝟙 _ := by
  unfold scalarActionTcomp
  erw [natIso_trans_hom_app']
  erw [natIso_trans_hom_app']
  erw [natIso_trans_hom_app']
  erw [natIso_trans_hom_app']
  erw [natIso_trans_hom_app']
  erw [natIso_trans_hom_app']
  erw [natIso_trans_hom_app']
  erw [Functor.associator_hom_app, Functor.associator_hom_app, Functor.associator_hom_app,
    CategoryTheory.eqToIso.hom, CategoryTheory.eqToHom_app, Functor.isoWhiskerRight_hom,
    Functor.isoWhiskerLeft_hom, Functor.whiskerRight_app, Functor.whiskerLeft_app,
    isoSymm_hom_app', isoSymm_hom_app', Cat.Hom.toNatIso_hom] <;> rfl <;> rfl

/-- Component of the inv of `scalarActionTcomp`. -/
theorem scalarActionTcomp_inv_app {X Y Z : scalarActionGroth O} (F : X ⟶ Y) (G : Y ⟶ Z)
    (x : P.obj ⟨op X.base.unop⟩) :
    (scalarActionTcomp O P D F G).inv.app x =
      ((((((𝟙 _ ≫ 𝟙 _) ≫
        (D.scal Z.base.unop G.fiber).map
          ((D.rho G.base.unop F.fiber).hom.app ((scalarActionRestr P F.base.unop).obj x))) ≫
        𝟙 _) ≫
        (D.mul Z.base.unop G.fiber ((O.map G.base) F.fiber)).inv.app
          ((scalarActionRestr P G.base.unop).obj ((scalarActionRestr P F.base.unop).obj x))) ≫
        𝟙 _) ≫
        (D.scal Z.base.unop ((show O.obj (op Z.base.unop) from G.fiber) * (O.map G.base) (show O.obj (op Y.base.unop) from F.fiber))).map
          ((P.mapComp F.base.toLoc G.base.toLoc).inv.toNatTrans.app x)) ≫
        eqToHom (congrArg
          (fun a => (scalarActionRestr P (G.base.unop ≫ F.base.unop) ⋙
            D.scal Z.base.unop a).obj x)
          (scalarAction_fiber_comp O F G)).symm := by
  unfold scalarActionTcomp
  erw [natIso_trans_inv_app']
  erw [natIso_trans_inv_app']
  erw [natIso_trans_inv_app']
  erw [natIso_trans_inv_app']
  erw [natIso_trans_inv_app']
  erw [natIso_trans_inv_app']
  erw [natIso_trans_inv_app']
  erw [Functor.associator_inv_app, Functor.associator_inv_app, Functor.associator_inv_app,
    CategoryTheory.eqToIso.inv, CategoryTheory.eqToHom_app, Functor.isoWhiskerRight_inv,
    Functor.isoWhiskerLeft_inv, Functor.whiskerRight_app, Functor.whiskerLeft_app,
    isoSymm_inv_app', isoSymm_inv_app', Cat.Hom.toNatIso_inv] <;> rfl <;> rfl

/-- Component of the hom of `scalarActionTid`. -/
theorem scalarActionTid_hom_app (X : scalarActionGroth O) (x : P.obj ⟨op X.base.unop⟩) :
    (scalarActionTid O P D X).hom.app x =
      (D.scal X.base.unop 1).map ((P.mapId ⟨op X.base.unop⟩).hom.toNatTrans.app x) ≫
        𝟙 _ ≫ (D.one X.base.unop).hom.app x := by
  unfold scalarActionTid
  erw [natIso_trans_hom_app']
  erw [natIso_trans_hom_app']
  erw [Functor.leftUnitor_hom_app, Functor.isoWhiskerRight_hom, Functor.whiskerRight_app,
    Cat.Hom.toNatIso_hom] <;> rfl

/-- Component of the inv of `scalarActionTid`. -/
theorem scalarActionTid_inv_app (X : scalarActionGroth O) (x : P.obj ⟨op X.base.unop⟩) :
    (scalarActionTid O P D X).inv.app x =
      ((D.one X.base.unop).inv.app x ≫ 𝟙 _) ≫
        (D.scal X.base.unop 1).map ((P.mapId ⟨op X.base.unop⟩).inv.toNatTrans.app x) := by
  unfold scalarActionTid
  erw [natIso_trans_inv_app']
  erw [natIso_trans_inv_app']
  erw [Functor.leftUnitor_inv_app, Functor.isoWhiskerRight_inv, Functor.whiskerRight_app,
    Cat.Hom.toNatIso_inv] <;> rfl

/-- Hom component of `Cat.Hom.isoMk`. -/
theorem cat_isoMk_hom_app' {C D : Type u} [Category.{v} C] [Category.{v} D]
    {F G : C ⥤ D} (e : F ≅ G) (X : C) :
    (Cat.Hom.isoMk e).hom.toNatTrans.app X = e.hom.app X := by
  rw [← Cat.Hom.toNatIso_hom, Cat.Hom.toNatIso_isoMk]

/-- Inv component of `Cat.Hom.isoMk`. -/
theorem cat_isoMk_inv_app' {C D : Type u} [Category.{v} C] [Category.{v} D]
    {F G : C ⥤ D} (e : F ≅ G) (X : C) :
    (Cat.Hom.isoMk e).inv.toNatTrans.app X = e.inv.app X := by
  rw [← Cat.Hom.toNatIso_inv, Cat.Hom.toNatIso_isoMk]

/-- Associativity chase for the abstract scalar diagram, over free scalars. -/
theorem scalarAction_assoc_chase {c₀ c₁ c₂ c₃ : C} (φ : c₁ ⟶ c₀) (γ : c₂ ⟶ c₁)
    (η : c₃ ⟶ c₂) (s : O.obj (op c₁)) (t : O.obj (op c₂)) (r : O.obj (op c₃))
    (x : P.obj ⟨op c₀⟩) (sfg : O.obj (op c₂)) (sgh s1 s2 : O.obj (op c₃))
    (hsfg : sfg = t * O.map γ.op s) (hsgh : sgh = r * O.map η.op t)
    (hs1 : s1 = r * O.map η.op sfg) (hs2 : s2 = sgh * O.map (η ≫ γ).op s)
    (hC : (((scalarActionRestr P φ ⋙ D.scal c₁ s) ⋙
        (scalarActionRestr P γ ⋙ D.scal c₂ t)) ⋙
        (scalarActionRestr P η ⋙ D.scal c₃ r)).obj x =
      ((scalarActionRestr P φ ⋙ D.scal c₁ s) ⋙
        ((scalarActionRestr P γ ⋙ D.scal c₂ t) ⋙
          (scalarActionRestr P η ⋙ D.scal c₃ r))).obj x)
    (hR : (scalarActionRestr P (η ≫ (γ ≫ φ)) ⋙ D.scal c₃ s1).obj x =
      (scalarActionRestr P ((η ≫ γ) ≫ φ) ⋙ D.scal c₃ s2).obj x) :
    (eqToHom (congrArg (fun a => (scalarActionRestr P (η ≫ (γ ≫ φ)) ⋙ D.scal c₃ a).obj x) hs1) ≫
      (D.scal c₃ (r * O.map η.op sfg)).map
        ((P.mapComp (γ ≫ φ).op.toLoc η.op.toLoc).hom.toNatTrans.app x) ≫
      𝟙 _ ≫
      (D.mul c₃ r (O.map η.op sfg)).hom.app
        ((scalarActionRestr P η).obj ((scalarActionRestr P (γ ≫ φ)).obj x)) ≫
      𝟙 _ ≫
      (D.scal c₃ r).map ((D.rho η sfg).inv.app ((scalarActionRestr P (γ ≫ φ)).obj x)) ≫
      𝟙 _ ≫ 𝟙 _) ≫
    (D.scal c₃ r).map ((scalarActionRestr P η).map
      (eqToHom (congrArg (fun a => (scalarActionRestr P (γ ≫ φ) ⋙ D.scal c₂ a).obj x) hsfg) ≫
        (D.scal c₂ (t * O.map γ.op s)).map
          ((P.mapComp φ.op.toLoc γ.op.toLoc).hom.toNatTrans.app x) ≫
        𝟙 _ ≫
        (D.mul c₂ t (O.map γ.op s)).hom.app
          ((scalarActionRestr P γ).obj ((scalarActionRestr P φ).obj x)) ≫
        𝟙 _ ≫
        (D.scal c₂ t).map ((D.rho γ s).inv.app ((scalarActionRestr P φ).obj x)) ≫
        𝟙 _ ≫ 𝟙 _)) ≫
    eqToHom hC ≫
    (𝟙 _ ≫ 𝟙 _ ≫
      (D.scal c₃ r).map ((D.rho η t).hom.app
        ((scalarActionRestr P γ).obj ((D.scal c₁ s).obj ((scalarActionRestr P φ).obj x)))) ≫
      𝟙 _ ≫
      (D.mul c₃ r (O.map η.op t)).inv.app
        ((scalarActionRestr P η).obj ((scalarActionRestr P γ).obj
          ((D.scal c₁ s).obj ((scalarActionRestr P φ).obj x)))) ≫
      𝟙 _ ≫
      (D.scal c₃ (r * O.map η.op t)).map
        ((P.mapComp γ.op.toLoc η.op.toLoc).inv.toNatTrans.app
          ((D.scal c₁ s).obj ((scalarActionRestr P φ).obj x))) ≫
      eqToHom (congrArg (fun a => (scalarActionRestr P (η ≫ γ) ⋙ D.scal c₃ a).obj
        ((D.scal c₁ s).obj ((scalarActionRestr P φ).obj x))) hsgh).symm) ≫
    (𝟙 _ ≫ 𝟙 _ ≫
      (D.scal c₃ sgh).map ((D.rho (η ≫ γ) s).hom.app ((scalarActionRestr P φ).obj x)) ≫
      𝟙 _ ≫
      (D.mul c₃ sgh (O.map (η ≫ γ).op s)).inv.app
        ((scalarActionRestr P (η ≫ γ)).obj ((scalarActionRestr P φ).obj x)) ≫
      𝟙 _ ≫
      (D.scal c₃ (sgh * O.map (η ≫ γ).op s)).map
        ((P.mapComp φ.op.toLoc (η ≫ γ).op.toLoc).inv.toNatTrans.app x) ≫
      eqToHom (congrArg (fun a => (scalarActionRestr P ((η ≫ γ) ≫ φ) ⋙
        D.scal c₃ a).obj x) hs2).symm) =
    eqToHom hR := by
  subst hsfg
  subst hsgh
  subst hs1
  subst hs2
  simp only [Category.assoc, Category.comp_id, Category.id_comp, CategoryTheory.eqToHom_refl,
    ← Functor.map_comp]
  have ha : (D.rho η (t * O.map γ.op s)).inv.app
        ((scalarActionRestr P (γ ≫ φ)).obj x) ≫
      (scalarActionRestr P η).map
        ((D.scal c₂ (t * O.map γ.op s)).map
          ((P.mapComp φ.op.toLoc γ.op.toLoc).hom.toNatTrans.app x)) =
    (D.scal c₃ (O.map η.op (t * O.map γ.op s))).map
        ((scalarActionRestr P η).map
          ((P.mapComp φ.op.toLoc γ.op.toLoc).hom.toNatTrans.app x)) ≫
      (D.rho η (t * O.map γ.op s)).inv.app
        ((scalarActionRestr P γ).obj ((scalarActionRestr P φ).obj x)) :=
    ((D.rho η (t * O.map γ.op s)).inv.naturality
      ((P.mapComp φ.op.toLoc γ.op.toLoc).hom.toNatTrans.app x)).symm
  have hseg : ((D.rho η (t * O.map γ.op s)).inv.app ((scalarActionRestr P (γ ≫ φ)).obj x)) ≫ (scalarActionRestr P η).map ((D.scal c₂ (t * O.map γ.op s)).map ((P.mapComp φ.op.toLoc γ.op.toLoc).hom.toNatTrans.app x) ≫ (D.mul c₂ t (O.map γ.op s)).hom.app ((scalarActionRestr P γ).obj ((scalarActionRestr P φ).obj x)) ≫ (D.scal c₂ t).map ((D.rho γ s).inv.app ((scalarActionRestr P φ).obj x))) ≫ (D.rho η t).hom.app ((scalarActionRestr P γ).obj ((D.scal c₁ s).obj ((scalarActionRestr P φ).obj x))) = (D.scal c₃ (O.map η.op (t * O.map γ.op s))).map ((scalarActionRestr P η).map ((P.mapComp φ.op.toLoc γ.op.toLoc).hom.toNatTrans.app x)) ≫ (D.rho η (t * O.map γ.op s)).inv.app ((scalarActionRestr P γ).obj ((scalarActionRestr P φ).obj x)) ≫ (scalarActionRestr P η).map ((D.mul c₂ t (O.map γ.op s)).hom.app ((scalarActionRestr P γ).obj ((scalarActionRestr P φ).obj x))) ≫ (scalarActionRestr P η).map ((D.scal c₂ t).map ((D.rho γ s).inv.app ((scalarActionRestr P φ).obj x))) ≫ (D.rho η t).hom.app ((scalarActionRestr P γ).obj ((D.scal c₁ s).obj ((scalarActionRestr P φ).obj x))) := by
    rw [Functor.map_comp, Functor.map_comp]
    erw [← Category.assoc (((D.rho η (t * O.map γ.op s)).inv.app ((scalarActionRestr P (γ ≫ φ)).obj x))) ((scalarActionRestr P η).map ((D.scal c₂ (t * O.map γ.op s)).map ((P.mapComp φ.op.toLoc γ.op.toLoc).hom.toNatTrans.app x)) ≫ (scalarActionRestr P η).map ((D.mul c₂ t (O.map γ.op s)).hom.app ((scalarActionRestr P γ).obj ((scalarActionRestr P φ).obj x))) ≫ (scalarActionRestr P η).map ((D.scal c₂ t).map ((D.rho γ s).inv.app ((scalarActionRestr P φ).obj x))))]
    erw [← Category.assoc (((D.rho η (t * O.map γ.op s)).inv.app ((scalarActionRestr P (γ ≫ φ)).obj x))) ((scalarActionRestr P η).map ((D.scal c₂ (t * O.map γ.op s)).map ((P.mapComp φ.op.toLoc γ.op.toLoc).hom.toNatTrans.app x)))]
    erw [ha]
    simp only [Category.assoc]
    refine Eq.trans (congrArg (· ≫ _) (Category.assoc _ _ _)) ?_
    erw [Category.assoc, Category.assoc, Category.assoc]
    rfl
  have hseg' : (D.scal c₃ r).map ((D.rho η (t * O.map γ.op s)).inv.app
        ((scalarActionRestr P (γ ≫ φ)).obj x)) ≫
      (D.scal c₃ r).map ((scalarActionRestr P η).map
        ((D.scal c₂ (t * O.map γ.op s)).map
            ((P.mapComp φ.op.toLoc γ.op.toLoc).hom.toNatTrans.app x) ≫
          (D.mul c₂ t (O.map γ.op s)).hom.app
            ((scalarActionRestr P γ).obj ((scalarActionRestr P φ).obj x)) ≫
          (D.scal c₂ t).map ((D.rho γ s).inv.app ((scalarActionRestr P φ).obj x)))) ≫
      (D.scal c₃ r).map ((D.rho η t).hom.app
        ((scalarActionRestr P γ).obj ((D.scal c₁ s).obj ((scalarActionRestr P φ).obj x)))) =
    (D.scal c₃ r).map ((D.scal c₃ (O.map η.op (t * O.map γ.op s))).map
        ((scalarActionRestr P η).map
          ((P.mapComp φ.op.toLoc γ.op.toLoc).hom.toNatTrans.app x))) ≫
      (D.scal c₃ r).map ((D.rho η (t * O.map γ.op s)).inv.app
        ((scalarActionRestr P γ).obj ((scalarActionRestr P φ).obj x))) ≫
      (D.scal c₃ r).map ((scalarActionRestr P η).map
        ((D.mul c₂ t (O.map γ.op s)).hom.app
            ((scalarActionRestr P γ).obj ((scalarActionRestr P φ).obj x)) ≫
          (D.scal c₂ t).map ((D.rho γ s).inv.app ((scalarActionRestr P φ).obj x)))) ≫
      (D.scal c₃ r).map ((D.rho η t).hom.app
        ((scalarActionRestr P γ).obj ((D.scal c₁ s).obj ((scalarActionRestr P φ).obj x)))) := by
    rw [← Functor.map_comp, ← Functor.map_comp, ← Functor.map_comp, ← Functor.map_comp,
      ← Functor.map_comp, Functor.map_comp (scalarActionRestr P η) ((D.mul c₂ t (O.map γ.op s)).hom.app ((scalarActionRestr P γ).obj ((scalarActionRestr P φ).obj x))) ((D.scal c₂ t).map ((D.rho γ s).inv.app ((scalarActionRestr P φ).obj x)))]
    erw [Category.assoc]
    exact congrArg _ hseg
  have hseg'' : ((D.scal c₃ r).map ((D.rho η (t * O.map γ.op s)).inv.app ((scalarActionRestr P (γ ≫ φ)).obj x)) ≫ (D.scal c₃ r).map ((scalarActionRestr P η).map ((D.scal c₂ (t * O.map γ.op s)).map ((P.mapComp φ.op.toLoc γ.op.toLoc).hom.toNatTrans.app x) ≫ (D.mul c₂ t (O.map γ.op s)).hom.app ((scalarActionRestr P γ).obj ((scalarActionRestr P φ).obj x)) ≫ (D.scal c₂ t).map ((D.rho γ s).inv.app ((scalarActionRestr P φ).obj x))))) ≫ (D.scal c₃ r).map ((D.rho η t).hom.app ((scalarActionRestr P γ).obj ((D.scal c₁ s).obj ((scalarActionRestr P φ).obj x)))) = (((D.scal c₃ r).map ((D.scal c₃ (O.map η.op (t * O.map γ.op s))).map ((scalarActionRestr P η).map ((P.mapComp φ.op.toLoc γ.op.toLoc).hom.toNatTrans.app x))) ≫ (D.scal c₃ r).map ((D.rho η (t * O.map γ.op s)).inv.app ((scalarActionRestr P γ).obj ((scalarActionRestr P φ).obj x)))) ≫ (D.scal c₃ r).map ((scalarActionRestr P η).map (((D.mul c₂ t (O.map γ.op s)).hom.app ((scalarActionRestr P γ).obj ((scalarActionRestr P φ).obj x)) ≫ (D.scal c₂ t).map ((D.rho γ s).inv.app ((scalarActionRestr P φ).obj x)))))) ≫ (D.scal c₃ r).map ((D.rho η t).hom.app ((scalarActionRestr P γ).obj ((D.scal c₁ s).obj ((scalarActionRestr P φ).obj x)))) := by
    rw [Category.assoc, hseg', ← Category.assoc, ← Category.assoc]
  conv_lhs =>
    pattern (D.scal c₃ r).map ((D.rho η (t * O.map γ.op s)).inv.app ((scalarActionRestr P (γ ≫ φ)).obj x)) ≫ (D.scal c₃ r).map ((scalarActionRestr P η).map ((D.scal c₂ (t * O.map γ.op s)).map ((P.mapComp φ.op.toLoc γ.op.toLoc).hom.toNatTrans.app x) ≫ (D.mul c₂ t (O.map γ.op s)).hom.app ((scalarActionRestr P γ).obj ((scalarActionRestr P φ).obj x)) ≫ (D.scal c₂ t).map ((D.rho γ s).inv.app ((scalarActionRestr P φ).obj x)))) ≫ (D.scal c₃ r).map ((D.rho η t).hom.app ((scalarActionRestr P γ).obj ((D.scal c₁ s).obj ((scalarActionRestr P φ).obj x)))) ≫ _
    rw [← Category.assoc, ← Category.assoc]
    congr
    rw [hseg'']
    skip
  have hb : (D.mul c₃ r (O.map η.op (t * O.map γ.op s))).hom.app ((scalarActionRestr P η).obj ((scalarActionRestr P (γ ≫ φ)).obj x)) ≫ (D.scal c₃ r).map ((D.scal c₃ (O.map η.op (t * O.map γ.op s))).map ((scalarActionRestr P η).map ((P.mapComp φ.op.toLoc γ.op.toLoc).hom.toNatTrans.app x))) =
    (D.scal c₃ (r * O.map η.op (t * O.map γ.op s))).map
        ((scalarActionRestr P η).map
          ((P.mapComp φ.op.toLoc γ.op.toLoc).hom.toNatTrans.app x)) ≫
      (D.mul c₃ r (O.map η.op (t * O.map γ.op s))).hom.app
        ((scalarActionRestr P η).obj
          ((scalarActionRestr P γ).obj ((scalarActionRestr P φ).obj x))) :=
    ((D.mul c₃ r (O.map η.op (t * O.map γ.op s))).hom.naturality
      ((scalarActionRestr P η).map
        ((P.mapComp φ.op.toLoc γ.op.toLoc).hom.toNatTrans.app x))).symm
  conv_lhs =>
    arg 2
    arg 2
    erw [Category.assoc]
    erw [Category.assoc]
    erw [Category.assoc]
  conv_lhs =>
    arg 2
    erw [← Category.assoc]
    congr
    erw [hb]
    skip
  have hS : (D.rho η (t * O.map γ.op s)).inv.app ((scalarActionRestr P γ).obj ((scalarActionRestr P φ).obj x)) ≫ (scalarActionRestr P η).map (((D.mul c₂ t (O.map γ.op s)).hom.app ((scalarActionRestr P γ).obj ((scalarActionRestr P φ).obj x))) ≫ (D.scal c₂ t).map ((D.rho γ s).inv.app ((scalarActionRestr P φ).obj x))) ≫ (D.rho η t).hom.app ((scalarActionRestr P γ).obj ((D.scal c₁ s).obj ((scalarActionRestr P φ).obj x))) = eqToHom (congrArg (fun a => (D.scal c₃ a).obj ((scalarActionRestr P η).obj ((scalarActionRestr P γ).obj ((scalarActionRestr P φ).obj x)))) (map_mul (O.map η.op).hom t (O.map γ.op s))) ≫ (D.mul c₃ (O.map η.op t) (O.map η.op (O.map γ.op s))).hom.app ((scalarActionRestr P η).obj ((scalarActionRestr P γ).obj ((scalarActionRestr P φ).obj x))) ≫ (D.scal c₃ (O.map η.op t)).map ((D.rho η (O.map γ.op s)).inv.app ((scalarActionRestr P γ).obj ((scalarActionRestr P φ).obj x))) ≫ (D.scal c₃ (O.map η.op t)).map ((scalarActionRestr P η).map ((D.rho γ s).inv.app ((scalarActionRestr P φ).obj x))) := by
    rw [Functor.map_comp]
    rw [← Category.assoc, Category.assoc, Category.assoc]
    rw [show (scalarActionRestr P η).map ((D.scal c₂ t).map ((D.rho γ s).inv.app ((scalarActionRestr P φ).obj x))) ≫ (D.rho η t).hom.app ((scalarActionRestr P γ).obj ((D.scal c₁ s).obj ((scalarActionRestr P φ).obj x))) =
        (D.rho η t).hom.app ((D.scal c₂ (O.map γ.op s)).obj ((scalarActionRestr P γ).obj ((scalarActionRestr P φ).obj x))) ≫ (D.scal c₃ (O.map η.op t)).map ((scalarActionRestr P η).map ((D.rho γ s).inv.app ((scalarActionRestr P φ).obj x))) from (D.rho η t).hom.naturality
          ((D.rho γ s).inv.app ((scalarActionRestr P φ).obj x))]
    have hinsert : (D.scal c₃ (O.map η.op t)).map ((scalarActionRestr P η).map ((D.rho γ s).inv.app ((scalarActionRestr P φ).obj x))) =
        (D.scal c₃ (O.map η.op t)).map ((D.rho η (O.map γ.op s)).hom.app ((scalarActionRestr P γ).obj ((scalarActionRestr P φ).obj x))) ≫ (D.scal c₃ (O.map η.op t)).map ((D.rho η (O.map γ.op s)).inv.app ((scalarActionRestr P γ).obj ((scalarActionRestr P φ).obj x))) ≫ (D.scal c₃ (O.map η.op t)).map ((scalarActionRestr P η).map ((D.rho γ s).inv.app ((scalarActionRestr P φ).obj x))) := by
      rw [← Functor.map_comp, ← Functor.map_comp]
      exact congrArg (D.scal c₃ (O.map η.op t)).map (by
        rw [← Category.assoc,
          show (D.rho η (O.map γ.op s)).hom.app
              ((scalarActionRestr P γ).obj ((scalarActionRestr P φ).obj x)) ≫
            (D.rho η (O.map γ.op s)).inv.app
              ((scalarActionRestr P γ).obj ((scalarActionRestr P φ).obj x)) = 𝟙 _ from
          Iso.hom_inv_id_app _ _, Category.id_comp])
    rw [hinsert]
    have hmerge : (((scalarActionRestr P η).map ((D.mul c₂ t (O.map γ.op s)).hom.app ((scalarActionRestr P γ).obj ((scalarActionRestr P φ).obj x))) ≫ (D.rho η t).hom.app ((D.scal c₂ (O.map γ.op s)).obj ((scalarActionRestr P γ).obj ((scalarActionRestr P φ).obj x)))) ≫ (D.scal c₃ (O.map η.op t)).map ((D.rho η (O.map γ.op s)).hom.app ((scalarActionRestr P γ).obj ((scalarActionRestr P φ).obj x)))) ≫ ((D.scal c₃ (O.map η.op t)).map ((D.rho η (O.map γ.op s)).inv.app ((scalarActionRestr P γ).obj ((scalarActionRestr P φ).obj x))) ≫ (D.scal c₃ (O.map η.op t)).map ((scalarActionRestr P η).map ((D.rho γ s).inv.app ((scalarActionRestr P φ).obj x)))) =
        ((D.rho η (t * O.map γ.op s)).hom.app ((scalarActionRestr P γ).obj ((scalarActionRestr P φ).obj x)) ≫ eqToHom (congrArg (fun a => (D.scal c₃ a).obj ((scalarActionRestr P η).obj ((scalarActionRestr P γ).obj ((scalarActionRestr P φ).obj x)))) (map_mul (O.map η.op).hom t (O.map γ.op s))) ≫ (D.mul c₃ (O.map η.op t) (O.map η.op (O.map γ.op s))).hom.app ((scalarActionRestr P η).obj ((scalarActionRestr P γ).obj ((scalarActionRestr P φ).obj x)))) ≫ ((D.scal c₃ (O.map η.op t)).map ((D.rho η (O.map γ.op s)).inv.app ((scalarActionRestr P γ).obj ((scalarActionRestr P φ).obj x))) ≫ (D.scal c₃ (O.map η.op t)).map ((scalarActionRestr P η).map ((D.rho γ s).inv.app ((scalarActionRestr P φ).obj x)))) :=
      (congrArg (· ≫ ((D.scal c₃ (O.map η.op t)).map ((D.rho η (O.map γ.op s)).inv.app ((scalarActionRestr P γ).obj ((scalarActionRestr P φ).obj x))) ≫ (D.scal c₃ (O.map η.op t)).map ((scalarActionRestr P η).map ((D.rho γ s).inv.app ((scalarActionRestr P φ).obj x))))) (Category.assoc (f := (scalarActionRestr P η).map ((D.mul c₂ t (O.map γ.op s)).hom.app ((scalarActionRestr P γ).obj ((scalarActionRestr P φ).obj x)))) (g := (D.rho η t).hom.app ((D.scal c₂ (O.map γ.op s)).obj ((scalarActionRestr P γ).obj ((scalarActionRestr P φ).obj x)))) (h := (D.scal c₃ (O.map η.op t)).map ((D.rho η (O.map γ.op s)).hom.app ((scalarActionRestr P γ).obj ((scalarActionRestr P φ).obj x)))))).trans
        (congrArg (· ≫ ((D.scal c₃ (O.map η.op t)).map ((D.rho η (O.map γ.op s)).inv.app ((scalarActionRestr P γ).obj ((scalarActionRestr P φ).obj x))) ≫ (D.scal c₃ (O.map η.op t)).map ((scalarActionRestr P η).map ((D.rho γ s).inv.app ((scalarActionRestr P φ).obj x)))))
          (D.rho_mul η t (O.map γ.op s)
            ((scalarActionRestr P γ).obj ((scalarActionRestr P φ).obj x))).symm)
    conv_lhs =>
      pattern (scalarActionRestr P η).map ((D.mul c₂ t (O.map γ.op s)).hom.app ((scalarActionRestr P γ).obj ((scalarActionRestr P φ).obj x))) ≫ (D.rho η t).hom.app ((D.scal c₂ (O.map γ.op s)).obj ((scalarActionRestr P γ).obj ((scalarActionRestr P φ).obj x))) ≫ (D.scal c₃ (O.map η.op t)).map ((D.rho η (O.map γ.op s)).hom.app ((scalarActionRestr P γ).obj ((scalarActionRestr P φ).obj x))) ≫ _
      rw [← Category.assoc, ← Category.assoc, hmerge]
    conv_lhs =>
      pattern (D.rho η (t * O.map γ.op s)).inv.app ((scalarActionRestr P γ).obj ((scalarActionRestr P φ).obj x)) ≫ ((D.rho η (t * O.map γ.op s)).hom.app ((scalarActionRestr P γ).obj ((scalarActionRestr P φ).obj x)) ≫ eqToHom (congrArg (fun a => (D.scal c₃ a).obj ((scalarActionRestr P η).obj ((scalarActionRestr P γ).obj ((scalarActionRestr P φ).obj x)))) (map_mul (O.map η.op).hom t (O.map γ.op s))) ≫ (D.mul c₃ (O.map η.op t) (O.map η.op (O.map γ.op s))).hom.app ((scalarActionRestr P η).obj ((scalarActionRestr P γ).obj ((scalarActionRestr P φ).obj x)))) ≫ _
      rw [← Category.assoc]
      congr
      rw [← Category.assoc]
      congr
      rw [show (D.rho η (t * O.map γ.op s)).inv.app ((scalarActionRestr P γ).obj ((scalarActionRestr P φ).obj x)) ≫ (D.rho η (t * O.map γ.op s)).hom.app ((scalarActionRestr P γ).obj ((scalarActionRestr P φ).obj x)) = 𝟙 _ from Iso.inv_hom_id_app _ _]
      skip
      skip
    rw [Category.id_comp, Category.assoc]
    congr
  have hS' : (D.scal c₃ r).map ((D.rho η (t * O.map γ.op s)).inv.app ((scalarActionRestr P γ).obj ((scalarActionRestr P φ).obj x))) ≫
        (D.scal c₃ r).map ((scalarActionRestr P η).map (((D.mul c₂ t (O.map γ.op s)).hom.app ((scalarActionRestr P γ).obj ((scalarActionRestr P φ).obj x)) ≫ (D.scal c₂ t).map ((D.rho γ s).inv.app ((scalarActionRestr P φ).obj x))))) ≫
        (D.scal c₃ r).map ((D.rho η t).hom.app ((scalarActionRestr P γ).obj ((D.scal c₁ s).obj ((scalarActionRestr P φ).obj x)))) =
      (D.scal c₃ r).map (eqToHom (congrArg (fun a => (D.scal c₃ a).obj ((scalarActionRestr P η).obj ((scalarActionRestr P γ).obj ((scalarActionRestr P φ).obj x)))) (map_mul (O.map η.op).hom t (O.map γ.op s)))) ≫ (D.scal c₃ r).map ((D.mul c₃ (O.map η.op t) (O.map η.op (O.map γ.op s))).hom.app ((scalarActionRestr P η).obj ((scalarActionRestr P γ).obj ((scalarActionRestr P φ).obj x)))) ≫
        (D.scal c₃ r).map ((D.scal c₃ (O.map η.op t)).map ((D.rho η (O.map γ.op s)).inv.app ((scalarActionRestr P γ).obj ((scalarActionRestr P φ).obj x)))) ≫ (D.scal c₃ r).map ((D.scal c₃ (O.map η.op t)).map ((scalarActionRestr P η).map ((D.rho γ s).inv.app ((scalarActionRestr P φ).obj x)))) := by
    rw [← Functor.map_comp, ← Functor.map_comp, ← Functor.map_comp, ← Functor.map_comp,
      ← Functor.map_comp]
    exact congrArg _ hS
  have hseg'' : ((D.scal c₃ r).map ((D.rho η (t * O.map γ.op s)).inv.app ((scalarActionRestr P γ).obj ((scalarActionRestr P φ).obj x))) ≫ (D.scal c₃ r).map ((scalarActionRestr P η).map (((D.mul c₂ t (O.map γ.op s)).hom.app ((scalarActionRestr P γ).obj ((scalarActionRestr P φ).obj x)) ≫ (D.scal c₂ t).map ((D.rho γ s).inv.app ((scalarActionRestr P φ).obj x)))))) ≫ (D.scal c₃ r).map ((D.rho η t).hom.app ((scalarActionRestr P γ).obj ((D.scal c₁ s).obj ((scalarActionRestr P φ).obj x)))) = (((D.scal c₃ r).map (eqToHom (congrArg (fun a => (D.scal c₃ a).obj ((scalarActionRestr P η).obj ((scalarActionRestr P γ).obj ((scalarActionRestr P φ).obj x)))) (map_mul (O.map η.op).hom t (O.map γ.op s)))) ≫ (D.scal c₃ r).map ((D.mul c₃ (O.map η.op t) (O.map η.op (O.map γ.op s))).hom.app ((scalarActionRestr P η).obj ((scalarActionRestr P γ).obj ((scalarActionRestr P φ).obj x))))) ≫ (D.scal c₃ r).map ((D.scal c₃ (O.map η.op t)).map ((D.rho η (O.map γ.op s)).inv.app ((scalarActionRestr P γ).obj ((scalarActionRestr P φ).obj x))))) ≫ (D.scal c₃ r).map ((D.scal c₃ (O.map η.op t)).map ((scalarActionRestr P η).map ((D.rho γ s).inv.app ((scalarActionRestr P φ).obj x)))) := by
    rw [Category.assoc, hS', ← Category.assoc, ← Category.assoc]
  conv_lhs =>
    pattern (D.scal c₃ r).map ((D.rho η (t * O.map γ.op s)).inv.app ((scalarActionRestr P γ).obj ((scalarActionRestr P φ).obj x))) ≫ (D.scal c₃ r).map ((scalarActionRestr P η).map (((D.mul c₂ t (O.map γ.op s)).hom.app ((scalarActionRestr P γ).obj ((scalarActionRestr P φ).obj x)) ≫ (D.scal c₂ t).map ((D.rho γ s).inv.app ((scalarActionRestr P φ).obj x))))) ≫ (D.scal c₃ r).map ((D.rho η t).hom.app ((scalarActionRestr P γ).obj ((D.scal c₁ s).obj ((scalarActionRestr P φ).obj x)))) ≫ _
    rw [← Category.assoc, ← Category.assoc, ← Category.assoc]
    congr
    rw [hseg'']
    skip
  have hinside : (P.mapComp γ.op.toLoc η.op.toLoc).inv.toNatTrans.app ((D.scal c₁ s).obj ((scalarActionRestr P φ).obj x)) ≫ (D.rho (η ≫ γ) s).hom.app ((scalarActionRestr P φ).obj x) ≫ eqToHom (congrArg (fun a => (D.scal c₃ a).obj ((scalarActionRestr P (η ≫ γ)).obj ((scalarActionRestr P φ).obj x))) (O.map_comp_apply γ.op η.op s)) ≫ (D.scal c₃ (O.map η.op (O.map γ.op s))).map ((P.mapComp γ.op.toLoc η.op.toLoc).hom.toNatTrans.app ((scalarActionRestr P φ).obj x)) = (scalarActionRestr P η).map ((D.rho γ s).hom.app ((scalarActionRestr P φ).obj x)) ≫ (D.rho η (O.map γ.op s)).hom.app ((scalarActionRestr P γ).obj ((scalarActionRestr P φ).obj x)) := by
    have step1 : (P.mapComp γ.op.toLoc η.op.toLoc).inv.toNatTrans.app ((D.scal c₁ s).obj ((scalarActionRestr P φ).obj x)) ≫ (D.rho (η ≫ γ) s).hom.app ((scalarActionRestr P φ).obj x) ≫ eqToHom (congrArg (fun a => (D.scal c₃ a).obj ((scalarActionRestr P (η ≫ γ)).obj ((scalarActionRestr P φ).obj x))) (O.map_comp_apply γ.op η.op s)) ≫ (D.scal c₃ (O.map η.op (O.map γ.op s))).map ((P.mapComp γ.op.toLoc η.op.toLoc).hom.toNatTrans.app ((scalarActionRestr P φ).obj x)) =
        (P.mapComp γ.op.toLoc η.op.toLoc).inv.toNatTrans.app ((D.scal c₁ s).obj ((scalarActionRestr P φ).obj x)) ≫ ((P.mapComp γ.op.toLoc η.op.toLoc).hom.toNatTrans.app ((D.scal c₁ s).obj ((scalarActionRestr P φ).obj x)) ≫ (scalarActionRestr P η).map ((D.rho γ s).hom.app ((scalarActionRestr P φ).obj x)) ≫ (D.rho η (O.map γ.op s)).hom.app ((scalarActionRestr P γ).obj ((scalarActionRestr P φ).obj x))) := by
      congr 1
      exact D.rho_comp γ η s ((scalarActionRestr P φ).obj x)
    have hinvshow : (P.mapComp γ.op.toLoc η.op.toLoc).inv.toNatTrans.app ((D.scal c₁ s).obj ((scalarActionRestr P φ).obj x)) ≫ (P.mapComp γ.op.toLoc η.op.toLoc).hom.toNatTrans.app ((D.scal c₁ s).obj ((scalarActionRestr P φ).obj x)) = 𝟙 _ := by simp
    rw [step1]
    simp only [← Category.assoc, hinvshow, Category.id_comp]
  have hnat : (D.mul c₃ r (O.map η.op t)).inv.app ((scalarActionRestr P η).obj ((scalarActionRestr P γ).obj ((D.scal c₁ s).obj ((scalarActionRestr P φ).obj x)))) ≫ (D.scal c₃ (r * (O.map η.op t))).map ((P.mapComp γ.op.toLoc η.op.toLoc).inv.toNatTrans.app ((D.scal c₁ s).obj ((scalarActionRestr P φ).obj x))) =
      ((D.scal c₃ (O.map η.op t) ⋙ D.scal c₃ r).map ((P.mapComp γ.op.toLoc η.op.toLoc).inv.toNatTrans.app ((D.scal c₁ s).obj ((scalarActionRestr P φ).obj x)))) ≫
        (D.mul c₃ r (O.map η.op t)).inv.app ((scalarActionRestr P (η ≫ γ)).obj ((D.scal c₁ s).obj ((scalarActionRestr P φ).obj x))) :=
    ((D.mul c₃ r (O.map η.op t)).inv.naturality ((P.mapComp γ.op.toLoc η.op.toLoc).inv.toNatTrans.app ((D.scal c₁ s).obj ((scalarActionRestr P φ).obj x)))).symm
  simp only [Category.assoc]
  conv_lhs =>
    pattern (D.mul c₃ r (O.map η.op t)).inv.app ((scalarActionRestr P η).obj ((scalarActionRestr P γ).obj ((D.scal c₁ s).obj ((scalarActionRestr P φ).obj x)))) ≫ (D.scal c₃ (r * (O.map η.op t))).map ((P.mapComp γ.op.toLoc η.op.toLoc).inv.toNatTrans.app ((D.scal c₁ s).obj ((scalarActionRestr P φ).obj x))) ≫ _
    rw [← Category.assoc, hnat]
  simp only [Functor.comp_map]
  simp only [← Category.assoc, ← Functor.map_comp]
  have hE : (D.scal c₃ (O.map η.op t)).map (((D.rho η (O.map γ.op s)).inv.app ((scalarActionRestr P γ).obj ((scalarActionRestr P φ).obj x)) ≫ (scalarActionRestr P η).map ((D.rho γ s).inv.app ((scalarActionRestr P φ).obj x))) ≫ (P.mapComp γ.op.toLoc η.op.toLoc).inv.toNatTrans.app ((D.scal c₁ s).obj ((scalarActionRestr P φ).obj x))) =
      (D.scal c₃ (O.map η.op t)).map ((D.scal c₃ (O.map η.op (O.map γ.op s))).map ((P.mapComp γ.op.toLoc η.op.toLoc).inv.toNatTrans.app ((scalarActionRestr P φ).obj x)) ≫
        eqToHom (congrArg (fun a => (D.scal c₃ a).obj ((scalarActionRestr P (η ≫ γ)).obj ((scalarActionRestr P φ).obj x))) (O.map_comp_apply γ.op η.op s)).symm ≫
        (D.rho (η ≫ γ) s).inv.app ((scalarActionRestr P φ).obj x)) :=
    congrArg _ ((Category.assoc (f := (D.rho η (O.map γ.op s)).inv.app ((scalarActionRestr P γ).obj ((scalarActionRestr P φ).obj x))) (g := (scalarActionRestr P η).map ((D.rho γ s).inv.app ((scalarActionRestr P φ).obj x))) (h := (P.mapComp γ.op.toLoc η.op.toLoc).inv.toNatTrans.app ((D.scal c₁ s).obj ((scalarActionRestr P φ).obj x)))).trans (D.rho_comp_inv γ η s ((scalarActionRestr P φ).obj x)))
  simp only [Category.assoc, Functor.comp_obj]
  conv_lhs =>
    arg 2
    arg 2
    arg 2
    arg 2
    erw [CategoryTheory.eqToHom_refl, Category.id_comp, CategoryTheory.eqToHom_refl, Category.comp_id]
  have hCZ : (D.scal c₃ r).map (eqToHom (congrArg (fun a => (D.scal c₃ a).obj ((scalarActionRestr P η).obj ((scalarActionRestr P γ).obj ((scalarActionRestr P φ).obj x)))) (map_mul (O.map η.op).hom t (O.map γ.op s))) ≫ (D.mul c₃ (O.map η.op t) (O.map η.op (O.map γ.op s))).hom.app ((scalarActionRestr P η).obj ((scalarActionRestr P γ).obj ((scalarActionRestr P φ).obj x))) ≫ (D.scal c₃ (O.map η.op t)).map ((D.rho η (O.map γ.op s)).inv.app ((scalarActionRestr P γ).obj ((scalarActionRestr P φ).obj x)) ≫ (scalarActionRestr P η).map ((D.rho γ s).inv.app ((scalarActionRestr P φ).obj x)))) ≫ (((D.scal c₃ r).map ((D.scal c₃ (O.map η.op t)).map ((P.mapComp γ.op.toLoc η.op.toLoc).inv.toNatTrans.app ((D.scal c₁ s).obj ((scalarActionRestr P φ).obj x)))) ≫ (D.mul c₃ r (O.map η.op t)).inv.app ((scalarActionRestr P (η ≫ γ)).obj ((D.scal c₁ s).obj ((scalarActionRestr P φ).obj x)))) ≫ ((D.scal c₃ (r * O.map η.op t)).map ((D.rho (η ≫ γ) s).hom.app ((scalarActionRestr P φ).obj x)) ≫ (D.mul c₃ (r * O.map η.op t) (O.map (η ≫ γ).op s)).inv.app ((scalarActionRestr P (η ≫ γ)).obj ((scalarActionRestr P φ).obj x)) ≫ (D.scal c₃ (r * O.map η.op t * O.map (η ≫ γ).op s)).map ((P.mapComp φ.op.toLoc (η ≫ γ).op.toLoc).inv.toNatTrans.app x))) =
      ((D.scal c₃ r).map (eqToHom (congrArg (fun a => (D.scal c₃ a).obj ((scalarActionRestr P η).obj ((scalarActionRestr P γ).obj ((scalarActionRestr P φ).obj x)))) (map_mul (O.map η.op).hom t (O.map γ.op s))) ≫ (D.mul c₃ (O.map η.op t) (O.map η.op (O.map γ.op s))).hom.app ((scalarActionRestr P η).obj ((scalarActionRestr P γ).obj ((scalarActionRestr P φ).obj x))) ≫ (D.scal c₃ (O.map η.op t)).map ((D.rho η (O.map γ.op s)).inv.app ((scalarActionRestr P γ).obj ((scalarActionRestr P φ).obj x)) ≫ (scalarActionRestr P η).map ((D.rho γ s).inv.app ((scalarActionRestr P φ).obj x)))) ≫ (D.scal c₃ r).map ((D.scal c₃ (O.map η.op t)).map ((P.mapComp γ.op.toLoc η.op.toLoc).inv.toNatTrans.app ((D.scal c₁ s).obj ((scalarActionRestr P φ).obj x))))) ≫ ((D.mul c₃ r (O.map η.op t)).inv.app ((scalarActionRestr P (η ≫ γ)).obj ((D.scal c₁ s).obj ((scalarActionRestr P φ).obj x))) ≫ ((D.scal c₃ (r * O.map η.op t)).map ((D.rho (η ≫ γ) s).hom.app ((scalarActionRestr P φ).obj x)) ≫ (D.mul c₃ (r * O.map η.op t) (O.map (η ≫ γ).op s)).inv.app ((scalarActionRestr P (η ≫ γ)).obj ((scalarActionRestr P φ).obj x)) ≫ (D.scal c₃ (r * O.map η.op t * O.map (η ≫ γ).op s)).map ((P.mapComp φ.op.toLoc (η ≫ γ).op.toLoc).inv.toNatTrans.app x))) :=
    (congrArg ((D.scal c₃ r).map (eqToHom (congrArg (fun a => (D.scal c₃ a).obj ((scalarActionRestr P η).obj ((scalarActionRestr P γ).obj ((scalarActionRestr P φ).obj x)))) (map_mul (O.map η.op).hom t (O.map γ.op s))) ≫ (D.mul c₃ (O.map η.op t) (O.map η.op (O.map γ.op s))).hom.app ((scalarActionRestr P η).obj ((scalarActionRestr P γ).obj ((scalarActionRestr P φ).obj x))) ≫ (D.scal c₃ (O.map η.op t)).map ((D.rho η (O.map γ.op s)).inv.app ((scalarActionRestr P γ).obj ((scalarActionRestr P φ).obj x)) ≫ (scalarActionRestr P η).map ((D.rho γ s).inv.app ((scalarActionRestr P φ).obj x)))) ≫ ·)
      (Category.assoc _ _ _)).trans (Category.assoc _ _ _).symm
  have hCD : (D.scal c₃ r).map (eqToHom (congrArg (fun a => (D.scal c₃ a).obj ((scalarActionRestr P η).obj ((scalarActionRestr P γ).obj ((scalarActionRestr P φ).obj x)))) (map_mul (O.map η.op).hom t (O.map γ.op s))) ≫ (D.mul c₃ (O.map η.op t) (O.map η.op (O.map γ.op s))).hom.app ((scalarActionRestr P η).obj ((scalarActionRestr P γ).obj ((scalarActionRestr P φ).obj x))) ≫ (D.scal c₃ (O.map η.op t)).map ((D.rho η (O.map γ.op s)).inv.app ((scalarActionRestr P γ).obj ((scalarActionRestr P φ).obj x)) ≫ (scalarActionRestr P η).map ((D.rho γ s).inv.app ((scalarActionRestr P φ).obj x)))) ≫ (D.scal c₃ r).map ((D.scal c₃ (O.map η.op t)).map ((P.mapComp γ.op.toLoc η.op.toLoc).inv.toNatTrans.app ((D.scal c₁ s).obj ((scalarActionRestr P φ).obj x)))) =
      (D.scal c₃ r).map (eqToHom (congrArg (fun a => (D.scal c₃ a).obj ((scalarActionRestr P η).obj ((scalarActionRestr P γ).obj ((scalarActionRestr P φ).obj x)))) (map_mul (O.map η.op).hom t (O.map γ.op s)))) ≫ (D.scal c₃ r).map ((D.mul c₃ (O.map η.op t) (O.map η.op (O.map γ.op s))).hom.app ((scalarActionRestr P η).obj ((scalarActionRestr P γ).obj ((scalarActionRestr P φ).obj x)))) ≫ (D.scal c₃ r).map ((D.scal c₃ (O.map η.op t)).map ((D.scal c₃ (O.map η.op (O.map γ.op s))).map ((P.mapComp γ.op.toLoc η.op.toLoc).inv.toNatTrans.app ((scalarActionRestr P φ).obj x)))) ≫ (D.scal c₃ r).map ((D.scal c₃ (O.map η.op t)).map (eqToHom (congrArg (fun a => (D.scal c₃ a).obj ((scalarActionRestr P (η ≫ γ)).obj ((scalarActionRestr P φ).obj x))) (O.map_comp_apply γ.op η.op s)).symm)) ≫ (D.scal c₃ r).map ((D.scal c₃ (O.map η.op t)).map ((D.rho (η ≫ γ) s).inv.app ((scalarActionRestr P φ).obj x))) := by
    rw [← Functor.map_comp, Category.assoc, Category.assoc, ← Functor.map_comp, hE]
    simp only [Functor.map_comp]
    erw [Functor.map_comp, Functor.map_comp, Functor.map_comp]
    rfl
  have hAZ : ((D.scal c₃ r).map (eqToHom (congrArg (fun a => (D.scal c₃ a).obj ((scalarActionRestr P η).obj ((scalarActionRestr P γ).obj ((scalarActionRestr P φ).obj x)))) (map_mul (O.map η.op).hom t (O.map γ.op s)))) ≫ (D.scal c₃ r).map ((D.mul c₃ (O.map η.op t) (O.map η.op (O.map γ.op s))).hom.app ((scalarActionRestr P η).obj ((scalarActionRestr P γ).obj ((scalarActionRestr P φ).obj x)))) ≫ (D.scal c₃ r).map ((D.scal c₃ (O.map η.op t)).map ((D.scal c₃ (O.map η.op (O.map γ.op s))).map ((P.mapComp γ.op.toLoc η.op.toLoc).inv.toNatTrans.app ((scalarActionRestr P φ).obj x)))) ≫ (D.scal c₃ r).map ((D.scal c₃ (O.map η.op t)).map (eqToHom (congrArg (fun a => (D.scal c₃ a).obj ((scalarActionRestr P (η ≫ γ)).obj ((scalarActionRestr P φ).obj x))) (O.map_comp_apply γ.op η.op s)).symm)) ≫ (D.scal c₃ r).map ((D.scal c₃ (O.map η.op t)).map ((D.rho (η ≫ γ) s).inv.app ((scalarActionRestr P φ).obj x)))) ≫ ((D.mul c₃ r (O.map η.op t)).inv.app ((scalarActionRestr P (η ≫ γ)).obj ((D.scal c₁ s).obj ((scalarActionRestr P φ).obj x))) ≫ ((D.scal c₃ (r * O.map η.op t)).map ((D.rho (η ≫ γ) s).hom.app ((scalarActionRestr P φ).obj x)) ≫ (D.mul c₃ (r * O.map η.op t) (O.map (η ≫ γ).op s)).inv.app ((scalarActionRestr P (η ≫ γ)).obj ((scalarActionRestr P φ).obj x)) ≫ (D.scal c₃ (r * O.map η.op t * O.map (η ≫ γ).op s)).map ((P.mapComp φ.op.toLoc (η ≫ γ).op.toLoc).inv.toNatTrans.app x))) =
      (D.scal c₃ r).map (eqToHom (congrArg (fun a => (D.scal c₃ a).obj ((scalarActionRestr P η).obj ((scalarActionRestr P γ).obj ((scalarActionRestr P φ).obj x)))) (map_mul (O.map η.op).hom t (O.map γ.op s)))) ≫ (D.scal c₃ r).map ((D.mul c₃ (O.map η.op t) (O.map η.op (O.map γ.op s))).hom.app ((scalarActionRestr P η).obj ((scalarActionRestr P γ).obj ((scalarActionRestr P φ).obj x)))) ≫ (D.scal c₃ r).map ((D.scal c₃ (O.map η.op t)).map ((D.scal c₃ (O.map η.op (O.map γ.op s))).map ((P.mapComp γ.op.toLoc η.op.toLoc).inv.toNatTrans.app ((scalarActionRestr P φ).obj x)))) ≫ (D.scal c₃ r).map ((D.scal c₃ (O.map η.op t)).map (eqToHom (congrArg (fun a => (D.scal c₃ a).obj ((scalarActionRestr P (η ≫ γ)).obj ((scalarActionRestr P φ).obj x))) (O.map_comp_apply γ.op η.op s)).symm)) ≫ ((D.scal c₃ r).map ((D.scal c₃ (O.map η.op t)).map ((D.rho (η ≫ γ) s).inv.app ((scalarActionRestr P φ).obj x))) ≫ ((D.mul c₃ r (O.map η.op t)).inv.app ((scalarActionRestr P (η ≫ γ)).obj ((D.scal c₁ s).obj ((scalarActionRestr P φ).obj x))) ≫ ((D.scal c₃ (r * O.map η.op t)).map ((D.rho (η ≫ γ) s).hom.app ((scalarActionRestr P φ).obj x)) ≫ (D.mul c₃ (r * O.map η.op t) (O.map (η ≫ γ).op s)).inv.app ((scalarActionRestr P (η ≫ γ)).obj ((scalarActionRestr P φ).obj x)) ≫ (D.scal c₃ (r * O.map η.op t * O.map (η ≫ γ).op s)).map ((P.mapComp φ.op.toLoc (η ≫ γ).op.toLoc).inv.toNatTrans.app x)))) :=
    (Category.assoc _ _ _).trans (congrArg _ ((Category.assoc _ _ _).trans (congrArg _ ((Category.assoc _ _ _).trans (congrArg _ (Category.assoc _ _ _))))))
  have hcancel : (D.scal c₃ r).map ((D.scal c₃ (O.map η.op t)).map ((D.rho (η ≫ γ) s).inv.app ((scalarActionRestr P φ).obj x))) ≫ (D.mul c₃ r (O.map η.op t)).inv.app ((scalarActionRestr P (η ≫ γ)).obj ((D.scal c₁ s).obj ((scalarActionRestr P φ).obj x))) ≫ (D.scal c₃ (r * O.map η.op t)).map ((D.rho (η ≫ γ) s).hom.app ((scalarActionRestr P φ).obj x)) =
      (D.mul c₃ r (O.map η.op t)).inv.app ((D.scal c₃ (O.map (η ≫ γ).op s)).obj ((scalarActionRestr P (η ≫ γ)).obj ((scalarActionRestr P φ).obj x))) := by
    have hnat2 := (D.mul c₃ r (O.map η.op t)).inv.naturality ((D.rho (η ≫ γ) s).inv.app ((scalarActionRestr P φ).obj x))
    simp only [Functor.comp_obj] at hnat2
    rw [← Category.assoc, ← Functor.comp_map]
    erw [hnat2]
    rw [Category.assoc, ← Functor.map_comp, Iso.inv_hom_id_app]
    erw [CategoryTheory.Functor.map_id, Category.comp_id]
  have hcancel' : (D.scal c₃ r).map ((D.scal c₃ (O.map η.op t)).map ((D.rho (η ≫ γ) s).inv.app ((scalarActionRestr P φ).obj x))) ≫ ((D.mul c₃ r (O.map η.op t)).inv.app ((scalarActionRestr P (η ≫ γ)).obj ((D.scal c₁ s).obj ((scalarActionRestr P φ).obj x))) ≫ ((D.scal c₃ (r * O.map η.op t)).map ((D.rho (η ≫ γ) s).hom.app ((scalarActionRestr P φ).obj x)) ≫ ((D.mul c₃ (r * O.map η.op t) (O.map (η ≫ γ).op s)).inv.app ((scalarActionRestr P (η ≫ γ)).obj ((scalarActionRestr P φ).obj x)) ≫ (D.scal c₃ (r * O.map η.op t * O.map (η ≫ γ).op s)).map ((P.mapComp φ.op.toLoc (η ≫ γ).op.toLoc).inv.toNatTrans.app x)))) =
      (D.mul c₃ r (O.map η.op t)).inv.app ((D.scal c₃ (O.map (η ≫ γ).op s)).obj ((scalarActionRestr P (η ≫ γ)).obj ((scalarActionRestr P φ).obj x))) ≫ ((D.mul c₃ (r * O.map η.op t) (O.map (η ≫ γ).op s)).inv.app ((scalarActionRestr P (η ≫ γ)).obj ((scalarActionRestr P φ).obj x)) ≫ (D.scal c₃ (r * O.map η.op t * O.map (η ≫ γ).op s)).map ((P.mapComp φ.op.toLoc (η ≫ γ).op.toLoc).inv.toNatTrans.app x)) :=
    (congrArg _ (Category.assoc _ _ _).symm).trans ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ ((D.mul c₃ (r * O.map η.op t) (O.map (η ≫ γ).op s)).inv.app ((scalarActionRestr P (η ≫ γ)).obj ((scalarActionRestr P φ).obj x)) ≫ (D.scal c₃ (r * O.map η.op t * O.map (η ≫ γ).op s)).map ((P.mapComp φ.op.toLoc (η ≫ γ).op.toLoc).inv.toNatTrans.app x))) hcancel))
  refine Eq.trans (congrArg (fun w => (D.scal c₃ (r * O.map η.op (t * O.map γ.op s))).map ((P.mapComp (γ ≫ φ).op.toLoc η.op.toLoc).hom.toNatTrans.app x) ≫ (((D.scal c₃ (r * O.map η.op (t * O.map γ.op s))).map ((scalarActionRestr P η).map ((P.mapComp φ.op.toLoc γ.op.toLoc).hom.toNatTrans.app x)) ≫ (D.mul c₃ r (O.map η.op (t * O.map γ.op s))).hom.app ((scalarActionRestr P η).obj ((scalarActionRestr P γ).obj ((scalarActionRestr P φ).obj x)))) ≫ w)) hCZ) ?_
  refine Eq.trans (congrArg (fun w => (D.scal c₃ (r * O.map η.op (t * O.map γ.op s))).map ((P.mapComp (γ ≫ φ).op.toLoc η.op.toLoc).hom.toNatTrans.app x) ≫ (((D.scal c₃ (r * O.map η.op (t * O.map γ.op s))).map ((scalarActionRestr P η).map ((P.mapComp φ.op.toLoc γ.op.toLoc).hom.toNatTrans.app x)) ≫ (D.mul c₃ r (O.map η.op (t * O.map γ.op s))).hom.app ((scalarActionRestr P η).obj ((scalarActionRestr P γ).obj ((scalarActionRestr P φ).obj x)))) ≫ (w ≫ ((D.mul c₃ r (O.map η.op t)).inv.app ((scalarActionRestr P (η ≫ γ)).obj ((D.scal c₁ s).obj ((scalarActionRestr P φ).obj x))) ≫ ((D.scal c₃ (r * O.map η.op t)).map ((D.rho (η ≫ γ) s).hom.app ((scalarActionRestr P φ).obj x)) ≫ (D.mul c₃ (r * O.map η.op t) (O.map (η ≫ γ).op s)).inv.app ((scalarActionRestr P (η ≫ γ)).obj ((scalarActionRestr P φ).obj x)) ≫ (D.scal c₃ (r * O.map η.op t * O.map (η ≫ γ).op s)).map ((P.mapComp φ.op.toLoc (η ≫ γ).op.toLoc).inv.toNatTrans.app x)))))) hCD) ?_
  refine Eq.trans (congrArg (fun w => (D.scal c₃ (r * O.map η.op (t * O.map γ.op s))).map ((P.mapComp (γ ≫ φ).op.toLoc η.op.toLoc).hom.toNatTrans.app x) ≫ (((D.scal c₃ (r * O.map η.op (t * O.map γ.op s))).map ((scalarActionRestr P η).map ((P.mapComp φ.op.toLoc γ.op.toLoc).hom.toNatTrans.app x)) ≫ (D.mul c₃ r (O.map η.op (t * O.map γ.op s))).hom.app ((scalarActionRestr P η).obj ((scalarActionRestr P γ).obj ((scalarActionRestr P φ).obj x)))) ≫ w)) hAZ) ?_
  refine Eq.trans (congrArg (fun w => (D.scal c₃ (r * O.map η.op (t * O.map γ.op s))).map ((P.mapComp (γ ≫ φ).op.toLoc η.op.toLoc).hom.toNatTrans.app x) ≫ (((D.scal c₃ (r * O.map η.op (t * O.map γ.op s))).map ((scalarActionRestr P η).map ((P.mapComp φ.op.toLoc γ.op.toLoc).hom.toNatTrans.app x)) ≫ (D.mul c₃ r (O.map η.op (t * O.map γ.op s))).hom.app ((scalarActionRestr P η).obj ((scalarActionRestr P γ).obj ((scalarActionRestr P φ).obj x)))) ≫ ((D.scal c₃ r).map (eqToHom (congrArg (fun a => (D.scal c₃ a).obj ((scalarActionRestr P η).obj ((scalarActionRestr P γ).obj ((scalarActionRestr P φ).obj x)))) (map_mul (O.map η.op).hom t (O.map γ.op s)))) ≫ (D.scal c₃ r).map ((D.mul c₃ (O.map η.op t) (O.map η.op (O.map γ.op s))).hom.app ((scalarActionRestr P η).obj ((scalarActionRestr P γ).obj ((scalarActionRestr P φ).obj x)))) ≫ (D.scal c₃ r).map ((D.scal c₃ (O.map η.op t)).map ((D.scal c₃ (O.map η.op (O.map γ.op s))).map ((P.mapComp γ.op.toLoc η.op.toLoc).inv.toNatTrans.app ((scalarActionRestr P φ).obj x)))) ≫ (D.scal c₃ r).map ((D.scal c₃ (O.map η.op t)).map (eqToHom (congrArg (fun a => (D.scal c₃ a).obj ((scalarActionRestr P (η ≫ γ)).obj ((scalarActionRestr P φ).obj x))) (O.map_comp_apply γ.op η.op s)).symm)) ≫ w))) hcancel') ?_
  have hT1 : ∀ {a₁ a₂ : O.obj (op c₃)} (h : a₁ = a₂) (w : P.obj ⟨op c₃⟩),
      (D.mul c₃ (O.map η.op t) a₂).hom.app w ≫
        (D.scal c₃ (O.map η.op t)).map (eqToHom (congrArg (fun a => (D.scal c₃ a).obj w) h).symm) =
      eqToHom (congrArg (fun a => (D.scal c₃ ((O.map η.op t) * a)).obj w) h.symm) ≫
        (D.mul c₃ (O.map η.op t) a₁).hom.app w := by
    intro a₁ a₂ h w
    cases h
    simp [CategoryTheory.eqToHom_refl]
  have hT2 : ∀ {ι : Type w} (F : ι → (P.obj ⟨op c₃⟩ ⥤ P.obj ⟨op c₃⟩)) {a₁ a₂ : ι} (h : a₁ = a₂)
      {X Y : P.obj ⟨op c₃⟩} (f : X ⟶ Y),
      eqToHom (congrArg (fun a => ((F a).obj X)) h) ≫ (F a₂).map f =
      (F a₁).map f ≫ eqToHom (congrArg (fun a => ((F a).obj Y)) h) := by
    intro ι F a₁ a₂ h X Y f
    cases h
    simp [CategoryTheory.eqToHom_refl]
  have hT3 : ∀ {ι : Type w} (φ : ι → O.obj (op c₃)) {a₁ a₂ : ι} (h : a₁ = a₂)
      (w : P.obj ⟨op c₃⟩) (s : O.obj (op c₃)),
      (D.scal c₃ s).map (eqToHom (congrArg (fun a => (D.scal c₃ (φ a)).obj w) h)) ≫
        (D.mul c₃ s (φ a₂)).inv.app w =
      (D.mul c₃ s (φ a₁)).inv.app w ≫
        eqToHom (congrArg (fun a => (D.scal c₃ (s * (φ a))).obj w) h) := by
    intro ι φ a₁ a₂ h w s
    cases h
    simp [CategoryTheory.eqToHom_refl]
  have hnat3 := (D.mul c₃ (O.map η.op t) (O.map η.op (O.map γ.op s))).hom.naturality
    ((P.mapComp γ.op.toLoc η.op.toLoc).inv.toNatTrans.app ((scalarActionRestr P φ).obj x))
  simp only [Functor.comp_map] at hnat3
  have htrans := hT1 (O.map_comp_apply γ.op η.op s)
    ((scalarActionRestr P (η ≫ γ)).obj ((scalarActionRestr P φ).obj x))
  have hSegAinner : (D.mul c₃ (O.map η.op t) (O.map η.op (O.map γ.op s))).hom.app ((scalarActionRestr P η).obj ((scalarActionRestr P γ).obj ((scalarActionRestr P φ).obj x))) ≫ (D.scal c₃ (O.map η.op t)).map ((D.scal c₃ (O.map η.op (O.map γ.op s))).map ((P.mapComp γ.op.toLoc η.op.toLoc).inv.toNatTrans.app ((scalarActionRestr P φ).obj x))) ≫ (D.scal c₃ (O.map η.op t)).map (eqToHom (congrArg (fun a => (D.scal c₃ a).obj ((scalarActionRestr P (η ≫ γ)).obj ((scalarActionRestr P φ).obj x))) (O.map_comp_apply γ.op η.op s)).symm) ≫ (D.mul c₃ (O.map η.op t) (O.map (η ≫ γ).op s)).inv.app ((scalarActionRestr P (η ≫ γ)).obj ((scalarActionRestr P φ).obj x)) =
      (D.scal c₃ ((O.map η.op t) * (O.map η.op (O.map γ.op s)))).map ((P.mapComp γ.op.toLoc η.op.toLoc).inv.toNatTrans.app ((scalarActionRestr P φ).obj x)) ≫ eqToHom (congrArg (fun a => (D.scal c₃ ((O.map η.op t) * a)).obj ((scalarActionRestr P (η ≫ γ)).obj ((scalarActionRestr P φ).obj x))) (O.map_comp_apply γ.op η.op s).symm) :=
    (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ ((D.scal c₃ (O.map η.op t)).map (eqToHom (congrArg (fun a => (D.scal c₃ a).obj ((scalarActionRestr P (η ≫ γ)).obj ((scalarActionRestr P φ).obj x))) (O.map_comp_apply γ.op η.op s)).symm) ≫ (D.mul c₃ (O.map η.op t) (O.map (η ≫ γ).op s)).inv.app ((scalarActionRestr P (η ≫ γ)).obj ((scalarActionRestr P φ).obj x)))) hnat3.symm).trans ((Category.assoc _ _ _).trans ((congrArg ((D.scal c₃ ((O.map η.op t) * (O.map η.op (O.map γ.op s)))).map ((P.mapComp γ.op.toLoc η.op.toLoc).inv.toNatTrans.app ((scalarActionRestr P φ).obj x)) ≫ ·) (Category.assoc _ _ _).symm).trans ((congrArg ((D.scal c₃ ((O.map η.op t) * (O.map η.op (O.map γ.op s)))).map ((P.mapComp γ.op.toLoc η.op.toLoc).inv.toNatTrans.app ((scalarActionRestr P φ).obj x)) ≫ ·) (congrArg (· ≫ (D.mul c₃ (O.map η.op t) (O.map (η ≫ γ).op s)).inv.app ((scalarActionRestr P (η ≫ γ)).obj ((scalarActionRestr P φ).obj x))) htrans)).trans ((congrArg ((D.scal c₃ ((O.map η.op t) * (O.map η.op (O.map γ.op s)))).map ((P.mapComp γ.op.toLoc η.op.toLoc).inv.toNatTrans.app ((scalarActionRestr P φ).obj x)) ≫ ·) (Category.assoc _ _ _)).trans ((congrArg ((D.scal c₃ ((O.map η.op t) * (O.map η.op (O.map γ.op s)))).map ((P.mapComp γ.op.toLoc η.op.toLoc).inv.toNatTrans.app ((scalarActionRestr P φ).obj x)) ≫ ·) (congrArg (eqToHom (congrArg (fun a => (D.scal c₃ ((O.map η.op t) * a)).obj ((scalarActionRestr P (η ≫ γ)).obj ((scalarActionRestr P φ).obj x))) (O.map_comp_apply γ.op η.op s).symm) ≫ ·) (Iso.hom_inv_id_app _ _))).trans (congrArg ((D.scal c₃ ((O.map η.op t) * (O.map η.op (O.map γ.op s)))).map ((P.mapComp γ.op.toLoc η.op.toLoc).inv.toNatTrans.app ((scalarActionRestr P φ).obj x)) ≫ ·) (Category.comp_id _))))))))
  have hSegA : (D.scal c₃ r).map ((D.mul c₃ (O.map η.op t) (O.map η.op (O.map γ.op s))).hom.app ((scalarActionRestr P η).obj ((scalarActionRestr P γ).obj ((scalarActionRestr P φ).obj x)))) ≫ (D.scal c₃ r).map ((D.scal c₃ (O.map η.op t)).map ((D.scal c₃ (O.map η.op (O.map γ.op s))).map ((P.mapComp γ.op.toLoc η.op.toLoc).inv.toNatTrans.app ((scalarActionRestr P φ).obj x)))) ≫ (D.scal c₃ r).map ((D.scal c₃ (O.map η.op t)).map (eqToHom (congrArg (fun a => (D.scal c₃ a).obj ((scalarActionRestr P (η ≫ γ)).obj ((scalarActionRestr P φ).obj x))) (O.map_comp_apply γ.op η.op s)).symm)) ≫ (D.scal c₃ r).map ((D.mul c₃ (O.map η.op t) (O.map (η ≫ γ).op s)).inv.app ((scalarActionRestr P (η ≫ γ)).obj ((scalarActionRestr P φ).obj x))) =
      (D.scal c₃ r).map ((D.scal c₃ ((O.map η.op t) * (O.map η.op (O.map γ.op s)))).map ((P.mapComp γ.op.toLoc η.op.toLoc).inv.toNatTrans.app ((scalarActionRestr P φ).obj x))) ≫ (D.scal c₃ r).map (eqToHom (congrArg (fun a => (D.scal c₃ ((O.map η.op t) * a)).obj ((scalarActionRestr P (η ≫ γ)).obj ((scalarActionRestr P φ).obj x))) (O.map_comp_apply γ.op η.op s).symm)) := by
    rw [← Category.assoc, ← Category.assoc, ← Functor.map_comp, ← Functor.map_comp,
      ← Functor.map_comp, Category.assoc, Category.assoc]
    rw [congrArg (D.scal c₃ r).map hSegAinner, Functor.map_comp]
  have hnatB := (D.mul c₃ r (O.map η.op (t * O.map γ.op s))).hom.naturality ((P.mapComp γ.op.toLoc η.op.toLoc).inv.toNatTrans.app ((scalarActionRestr P φ).obj x))
  have hSegB : (D.mul c₃ r (O.map η.op (t * O.map γ.op s))).hom.app ((scalarActionRestr P η).obj ((scalarActionRestr P γ).obj ((scalarActionRestr P φ).obj x))) ≫ (D.scal c₃ r).map (eqToHom (congrArg (fun a => (D.scal c₃ a).obj ((scalarActionRestr P η).obj ((scalarActionRestr P γ).obj ((scalarActionRestr P φ).obj x)))) (map_mul (O.map η.op).hom t (O.map γ.op s)))) ≫ (D.scal c₃ r).map ((D.scal c₃ ((O.map η.op t) * (O.map η.op (O.map γ.op s)))).map ((P.mapComp γ.op.toLoc η.op.toLoc).inv.toNatTrans.app ((scalarActionRestr P φ).obj x))) ≫ (D.scal c₃ r).map (eqToHom (congrArg (fun a => (D.scal c₃ ((O.map η.op t) * a)).obj ((scalarActionRestr P (η ≫ γ)).obj ((scalarActionRestr P φ).obj x))) (O.map_comp_apply γ.op η.op s).symm)) =
      (D.scal c₃ (r * O.map η.op (t * O.map γ.op s))).map ((P.mapComp γ.op.toLoc η.op.toLoc).inv.toNatTrans.app ((scalarActionRestr P φ).obj x)) ≫ (D.mul c₃ r (O.map η.op (t * O.map γ.op s))).hom.app ((scalarActionRestr P (η ≫ γ)).obj ((scalarActionRestr P φ).obj x)) ≫ (D.scal c₃ r).map (eqToHom (((congrArg (fun a => (D.scal c₃ a).obj ((scalarActionRestr P (η ≫ γ)).obj ((scalarActionRestr P φ).obj x))) (map_mul (O.map η.op).hom t (O.map γ.op s))).trans (congrArg (fun a => (D.scal c₃ ((O.map η.op t) * a)).obj ((scalarActionRestr P (η ≫ γ)).obj ((scalarActionRestr P φ).obj x))) (O.map_comp_apply γ.op η.op s).symm)))) :=
    ((congrArg (((D.mul c₃ r (O.map η.op (t * O.map γ.op s))).hom.app ((scalarActionRestr P η).obj ((scalarActionRestr P γ).obj ((scalarActionRestr P φ).obj x))) ≫ ·)) ((Category.assoc _ _ _).symm))).trans (((congrArg (((D.mul c₃ r (O.map η.op (t * O.map γ.op s))).hom.app ((scalarActionRestr P η).obj ((scalarActionRestr P γ).obj ((scalarActionRestr P φ).obj x))) ≫ ·)) ((congrArg ((· ≫ (D.scal c₃ r).map (eqToHom (congrArg (fun a => (D.scal c₃ ((O.map η.op t) * a)).obj ((scalarActionRestr P (η ≫ γ)).obj ((scalarActionRestr P φ).obj x))) (O.map_comp_apply γ.op η.op s).symm)))) ((Functor.map_comp (D.scal c₃ r) (eqToHom (congrArg (fun a => (D.scal c₃ a).obj ((scalarActionRestr P η).obj ((scalarActionRestr P γ).obj ((scalarActionRestr P φ).obj x)))) (map_mul (O.map η.op).hom t (O.map γ.op s)))) ((D.scal c₃ ((O.map η.op t) * (O.map η.op (O.map γ.op s)))).map ((P.mapComp γ.op.toLoc η.op.toLoc).inv.toNatTrans.app ((scalarActionRestr P φ).obj x)))).symm))))).trans (((congrArg (((D.mul c₃ r (O.map η.op (t * O.map γ.op s))).hom.app ((scalarActionRestr P η).obj ((scalarActionRestr P γ).obj ((scalarActionRestr P φ).obj x))) ≫ ·)) ((Functor.map_comp (D.scal c₃ r) (eqToHom (congrArg (fun a => (D.scal c₃ a).obj ((scalarActionRestr P η).obj ((scalarActionRestr P γ).obj ((scalarActionRestr P φ).obj x)))) (map_mul (O.map η.op).hom t (O.map γ.op s))) ≫ (D.scal c₃ ((O.map η.op t) * (O.map η.op (O.map γ.op s)))).map ((P.mapComp γ.op.toLoc η.op.toLoc).inv.toNatTrans.app ((scalarActionRestr P φ).obj x))) (eqToHom (congrArg (fun a => (D.scal c₃ ((O.map η.op t) * a)).obj ((scalarActionRestr P (η ≫ γ)).obj ((scalarActionRestr P φ).obj x))) (O.map_comp_apply γ.op η.op s).symm))).symm))).trans (((congrArg (((D.mul c₃ r (O.map η.op (t * O.map γ.op s))).hom.app ((scalarActionRestr P η).obj ((scalarActionRestr P γ).obj ((scalarActionRestr P φ).obj x))) ≫ ·)) ((congrArg ((D.scal c₃ r).map) ((congrArg ((· ≫ eqToHom (congrArg (fun a => (D.scal c₃ ((O.map η.op t) * a)).obj ((scalarActionRestr P (η ≫ γ)).obj ((scalarActionRestr P φ).obj x))) (O.map_comp_apply γ.op η.op s).symm))) ((hT2 (D.scal c₃) (map_mul (O.map η.op).hom t (O.map γ.op s)) ((P.mapComp γ.op.toLoc η.op.toLoc).inv.toNatTrans.app ((scalarActionRestr P φ).obj x)))))))))).trans (((congrArg (((D.mul c₃ r (O.map η.op (t * O.map γ.op s))).hom.app ((scalarActionRestr P η).obj ((scalarActionRestr P γ).obj ((scalarActionRestr P φ).obj x))) ≫ ·)) ((congrArg ((D.scal c₃ r).map) ((Category.assoc _ _ _)))))).trans (((congrArg (((D.mul c₃ r (O.map η.op (t * O.map γ.op s))).hom.app ((scalarActionRestr P η).obj ((scalarActionRestr P γ).obj ((scalarActionRestr P φ).obj x))) ≫ ·)) ((congrArg ((D.scal c₃ r).map) ((congrArg (((D.scal c₃ (O.map η.op (t * O.map γ.op s))).map ((P.mapComp γ.op.toLoc η.op.toLoc).inv.toNatTrans.app ((scalarActionRestr P φ).obj x)) ≫ ·)) ((eqToHom_trans _ _)))))))).trans (((congrArg (((D.mul c₃ r (O.map η.op (t * O.map γ.op s))).hom.app ((scalarActionRestr P η).obj ((scalarActionRestr P γ).obj ((scalarActionRestr P φ).obj x))) ≫ ·)) ((Functor.map_comp (D.scal c₃ r) ((D.scal c₃ (O.map η.op (t * O.map γ.op s))).map ((P.mapComp γ.op.toLoc η.op.toLoc).inv.toNatTrans.app ((scalarActionRestr P φ).obj x))) (eqToHom (((congrArg (fun a => (D.scal c₃ a).obj ((scalarActionRestr P (η ≫ γ)).obj ((scalarActionRestr P φ).obj x))) (map_mul (O.map η.op).hom t (O.map γ.op s))).trans (congrArg (fun a => (D.scal c₃ ((O.map η.op t) * a)).obj ((scalarActionRestr P (η ≫ γ)).obj ((scalarActionRestr P φ).obj x))) (O.map_comp_apply γ.op η.op s).symm)))))))).trans (((Category.assoc _ _ _).symm).trans (((congrArg ((· ≫ (D.scal c₃ r).map (eqToHom (((congrArg (fun a => (D.scal c₃ a).obj ((scalarActionRestr P (η ≫ γ)).obj ((scalarActionRestr P φ).obj x))) (map_mul (O.map η.op).hom t (O.map γ.op s))).trans (congrArg (fun a => (D.scal c₃ ((O.map η.op t) * a)).obj ((scalarActionRestr P (η ≫ γ)).obj ((scalarActionRestr P φ).obj x))) (O.map_comp_apply γ.op η.op s).symm)))))) ((congrArg (((D.mul c₃ r (O.map η.op (t * O.map γ.op s))).hom.app ((scalarActionRestr P η).obj ((scalarActionRestr P γ).obj ((scalarActionRestr P φ).obj x))) ≫ ·)) ((Functor.comp_map (D.scal c₃ (O.map η.op (t * O.map γ.op s))) (D.scal c₃ r) ((P.mapComp γ.op.toLoc η.op.toLoc).inv.toNatTrans.app ((scalarActionRestr P φ).obj x))).symm))))).trans (((congrArg ((· ≫ (D.scal c₃ r).map (eqToHom (((congrArg (fun a => (D.scal c₃ a).obj ((scalarActionRestr P (η ≫ γ)).obj ((scalarActionRestr P φ).obj x))) (map_mul (O.map η.op).hom t (O.map γ.op s))).trans (congrArg (fun a => (D.scal c₃ ((O.map η.op t) * a)).obj ((scalarActionRestr P (η ≫ γ)).obj ((scalarActionRestr P φ).obj x))) (O.map_comp_apply γ.op η.op s).symm)))))) ((hnatB).symm))).trans ((Category.assoc _ _ _)))))))))))
  have hSegC : (D.mul c₃ r (O.map η.op (t * O.map γ.op s))).hom.app ((scalarActionRestr P (η ≫ γ)).obj ((scalarActionRestr P φ).obj x)) ≫ (D.scal c₃ r).map (eqToHom (((congrArg (fun a => (D.scal c₃ a).obj ((scalarActionRestr P (η ≫ γ)).obj ((scalarActionRestr P φ).obj x))) (map_mul (O.map η.op).hom t (O.map γ.op s))).trans (congrArg (fun a => (D.scal c₃ ((O.map η.op t) * a)).obj ((scalarActionRestr P (η ≫ γ)).obj ((scalarActionRestr P φ).obj x))) (O.map_comp_apply γ.op η.op s).symm)))) ≫ (D.mul c₃ r ((O.map η.op t) * (O.map (η ≫ γ).op s))).inv.app ((scalarActionRestr P (η ≫ γ)).obj ((scalarActionRestr P φ).obj x)) ≫ eqToHom (congrArg (fun a => (D.scal c₃ a).obj ((scalarActionRestr P (η ≫ γ)).obj ((scalarActionRestr P φ).obj x))) (mul_assoc r (O.map η.op t) (O.map (η ≫ γ).op s))).symm =
      eqToHom (((congrArg (fun a => (D.scal c₃ (r * a)).obj ((scalarActionRestr P (η ≫ γ)).obj ((scalarActionRestr P φ).obj x))) (map_mul (O.map η.op).hom t (O.map γ.op s))).trans (congrArg (fun a => (D.scal c₃ (r * ((O.map η.op t) * a))).obj ((scalarActionRestr P (η ≫ γ)).obj ((scalarActionRestr P φ).obj x))) (O.map_comp_apply γ.op η.op s).symm)).trans (congrArg (fun a => (D.scal c₃ a).obj ((scalarActionRestr P (η ≫ γ)).obj ((scalarActionRestr P φ).obj x))) (mul_assoc r (O.map η.op t) (O.map (η ≫ γ).op s))).symm) :=
    ((congrArg ((fun z => (D.mul c₃ r (O.map η.op (t * O.map γ.op s))).hom.app ((scalarActionRestr P (η ≫ γ)).obj ((scalarActionRestr P φ).obj x)) ≫ (z ≫ ((D.mul c₃ r ((O.map η.op t) * (O.map (η ≫ γ).op s))).inv.app ((scalarActionRestr P (η ≫ γ)).obj ((scalarActionRestr P φ).obj x)) ≫ eqToHom (congrArg (fun a => (D.scal c₃ a).obj ((scalarActionRestr P (η ≫ γ)).obj ((scalarActionRestr P φ).obj x))) (mul_assoc r (O.map η.op t) (O.map (η ≫ γ).op s))).symm)))) ((congrArg ((D.scal c₃ r).map) ((eqToHom_trans (congrArg (fun a => (D.scal c₃ a).obj ((scalarActionRestr P (η ≫ γ)).obj ((scalarActionRestr P φ).obj x))) (map_mul (O.map η.op).hom t (O.map γ.op s))) (congrArg (fun a => (D.scal c₃ ((O.map η.op t) * a)).obj ((scalarActionRestr P (η ≫ γ)).obj ((scalarActionRestr P φ).obj x))) (O.map_comp_apply γ.op η.op s).symm)).symm))))).trans (((congrArg ((fun z => (D.mul c₃ r (O.map η.op (t * O.map γ.op s))).hom.app ((scalarActionRestr P (η ≫ γ)).obj ((scalarActionRestr P φ).obj x)) ≫ (z ≫ ((D.mul c₃ r ((O.map η.op t) * (O.map (η ≫ γ).op s))).inv.app ((scalarActionRestr P (η ≫ γ)).obj ((scalarActionRestr P φ).obj x)) ≫ eqToHom (congrArg (fun a => (D.scal c₃ a).obj ((scalarActionRestr P (η ≫ γ)).obj ((scalarActionRestr P φ).obj x))) (mul_assoc r (O.map η.op t) (O.map (η ≫ γ).op s))).symm)))) ((Functor.map_comp (D.scal c₃ r) (eqToHom (congrArg (fun a => (D.scal c₃ a).obj ((scalarActionRestr P (η ≫ γ)).obj ((scalarActionRestr P φ).obj x))) (map_mul (O.map η.op).hom t (O.map γ.op s)))) (eqToHom (congrArg (fun a => (D.scal c₃ ((O.map η.op t) * a)).obj ((scalarActionRestr P (η ≫ γ)).obj ((scalarActionRestr P φ).obj x))) (O.map_comp_apply γ.op η.op s).symm)))))).trans (((Category.assoc ((D.mul c₃ r (O.map η.op (t * O.map γ.op s))).hom.app ((scalarActionRestr P (η ≫ γ)).obj ((scalarActionRestr P φ).obj x))) ((D.scal c₃ r).map (eqToHom (congrArg (fun a => (D.scal c₃ a).obj ((scalarActionRestr P (η ≫ γ)).obj ((scalarActionRestr P φ).obj x))) (map_mul (O.map η.op).hom t (O.map γ.op s)))) ≫ (D.scal c₃ r).map (eqToHom (congrArg (fun a => (D.scal c₃ ((O.map η.op t) * a)).obj ((scalarActionRestr P (η ≫ γ)).obj ((scalarActionRestr P φ).obj x))) (O.map_comp_apply γ.op η.op s).symm))) ((D.mul c₃ r ((O.map η.op t) * (O.map (η ≫ γ).op s))).inv.app ((scalarActionRestr P (η ≫ γ)).obj ((scalarActionRestr P φ).obj x)) ≫ eqToHom (congrArg (fun a => (D.scal c₃ a).obj ((scalarActionRestr P (η ≫ γ)).obj ((scalarActionRestr P φ).obj x))) (mul_assoc r (O.map η.op t) (O.map (η ≫ γ).op s))).symm)).symm).trans (((congrArg ((· ≫ ((D.mul c₃ r ((O.map η.op t) * (O.map (η ≫ γ).op s))).inv.app ((scalarActionRestr P (η ≫ γ)).obj ((scalarActionRestr P φ).obj x)) ≫ eqToHom (congrArg (fun a => (D.scal c₃ a).obj ((scalarActionRestr P (η ≫ γ)).obj ((scalarActionRestr P φ).obj x))) (mul_assoc r (O.map η.op t) (O.map (η ≫ γ).op s))).symm))) ((Category.assoc ((D.mul c₃ r (O.map η.op (t * O.map γ.op s))).hom.app ((scalarActionRestr P (η ≫ γ)).obj ((scalarActionRestr P φ).obj x))) ((D.scal c₃ r).map (eqToHom (congrArg (fun a => (D.scal c₃ a).obj ((scalarActionRestr P (η ≫ γ)).obj ((scalarActionRestr P φ).obj x))) (map_mul (O.map η.op).hom t (O.map γ.op s))))) ((D.scal c₃ r).map (eqToHom (congrArg (fun a => (D.scal c₃ ((O.map η.op t) * a)).obj ((scalarActionRestr P (η ≫ γ)).obj ((scalarActionRestr P φ).obj x))) (O.map_comp_apply γ.op η.op s).symm)))).symm))).trans (((Category.assoc ((D.mul c₃ r (O.map η.op (t * O.map γ.op s))).hom.app ((scalarActionRestr P (η ≫ γ)).obj ((scalarActionRestr P φ).obj x)) ≫ (D.scal c₃ r).map (eqToHom (congrArg (fun a => (D.scal c₃ a).obj ((scalarActionRestr P (η ≫ γ)).obj ((scalarActionRestr P φ).obj x))) (map_mul (O.map η.op).hom t (O.map γ.op s))))) ((D.scal c₃ r).map (eqToHom (congrArg (fun a => (D.scal c₃ ((O.map η.op t) * a)).obj ((scalarActionRestr P (η ≫ γ)).obj ((scalarActionRestr P φ).obj x))) (O.map_comp_apply γ.op η.op s).symm))) ((D.mul c₃ r ((O.map η.op t) * (O.map (η ≫ γ).op s))).inv.app ((scalarActionRestr P (η ≫ γ)).obj ((scalarActionRestr P φ).obj x)) ≫ eqToHom (congrArg (fun a => (D.scal c₃ a).obj ((scalarActionRestr P (η ≫ γ)).obj ((scalarActionRestr P φ).obj x))) (mul_assoc r (O.map η.op t) (O.map (η ≫ γ).op s))).symm))).trans (((congrArg ((((D.mul c₃ r (O.map η.op (t * O.map γ.op s))).hom.app ((scalarActionRestr P (η ≫ γ)).obj ((scalarActionRestr P φ).obj x)) ≫ (D.scal c₃ r).map (eqToHom (congrArg (fun a => (D.scal c₃ a).obj ((scalarActionRestr P (η ≫ γ)).obj ((scalarActionRestr P φ).obj x))) (map_mul (O.map η.op).hom t (O.map γ.op s))))) ≫ ·)) ((Category.assoc ((D.scal c₃ r).map (eqToHom (congrArg (fun a => (D.scal c₃ ((O.map η.op t) * a)).obj ((scalarActionRestr P (η ≫ γ)).obj ((scalarActionRestr P φ).obj x))) (O.map_comp_apply γ.op η.op s).symm))) ((D.mul c₃ r ((O.map η.op t) * (O.map (η ≫ γ).op s))).inv.app ((scalarActionRestr P (η ≫ γ)).obj ((scalarActionRestr P φ).obj x))) (eqToHom (congrArg (fun a => (D.scal c₃ a).obj ((scalarActionRestr P (η ≫ γ)).obj ((scalarActionRestr P φ).obj x))) (mul_assoc r (O.map η.op t) (O.map (η ≫ γ).op s))).symm)).symm))).trans (((congrArg ((((D.mul c₃ r (O.map η.op (t * O.map γ.op s))).hom.app ((scalarActionRestr P (η ≫ γ)).obj ((scalarActionRestr P φ).obj x)) ≫ (D.scal c₃ r).map (eqToHom (congrArg (fun a => (D.scal c₃ a).obj ((scalarActionRestr P (η ≫ γ)).obj ((scalarActionRestr P φ).obj x))) (map_mul (O.map η.op).hom t (O.map γ.op s))))) ≫ ·)) ((congrArg ((· ≫ eqToHom (congrArg (fun a => (D.scal c₃ a).obj ((scalarActionRestr P (η ≫ γ)).obj ((scalarActionRestr P φ).obj x))) (mul_assoc r (O.map η.op t) (O.map (η ≫ γ).op s))).symm)) ((hT3 (fun a => (O.map η.op t) * a) (O.map_comp_apply γ.op η.op s).symm ((scalarActionRestr P (η ≫ γ)).obj ((scalarActionRestr P φ).obj x)) r)))))).trans (((Category.assoc ((D.mul c₃ r (O.map η.op (t * O.map γ.op s))).hom.app ((scalarActionRestr P (η ≫ γ)).obj ((scalarActionRestr P φ).obj x)) ≫ (D.scal c₃ r).map (eqToHom (congrArg (fun a => (D.scal c₃ a).obj ((scalarActionRestr P (η ≫ γ)).obj ((scalarActionRestr P φ).obj x))) (map_mul (O.map η.op).hom t (O.map γ.op s))))) ((D.mul c₃ r ((O.map η.op t) * (O.map η.op (O.map γ.op s)))).inv.app ((scalarActionRestr P (η ≫ γ)).obj ((scalarActionRestr P φ).obj x)) ≫ eqToHom (congrArg (fun a => (D.scal c₃ (r * ((O.map η.op t) * a))).obj ((scalarActionRestr P (η ≫ γ)).obj ((scalarActionRestr P φ).obj x))) (O.map_comp_apply γ.op η.op s).symm)) (eqToHom (congrArg (fun a => (D.scal c₃ a).obj ((scalarActionRestr P (η ≫ γ)).obj ((scalarActionRestr P φ).obj x))) (mul_assoc r (O.map η.op t) (O.map (η ≫ γ).op s))).symm)).symm).trans (((congrArg ((· ≫ eqToHom (congrArg (fun a => (D.scal c₃ a).obj ((scalarActionRestr P (η ≫ γ)).obj ((scalarActionRestr P φ).obj x))) (mul_assoc r (O.map η.op t) (O.map (η ≫ γ).op s))).symm)) ((Category.assoc ((D.mul c₃ r (O.map η.op (t * O.map γ.op s))).hom.app ((scalarActionRestr P (η ≫ γ)).obj ((scalarActionRestr P φ).obj x)) ≫ (D.scal c₃ r).map (eqToHom (congrArg (fun a => (D.scal c₃ a).obj ((scalarActionRestr P (η ≫ γ)).obj ((scalarActionRestr P φ).obj x))) (map_mul (O.map η.op).hom t (O.map γ.op s))))) ((D.mul c₃ r ((O.map η.op t) * (O.map η.op (O.map γ.op s)))).inv.app ((scalarActionRestr P (η ≫ γ)).obj ((scalarActionRestr P φ).obj x))) (eqToHom (congrArg (fun a => (D.scal c₃ (r * ((O.map η.op t) * a))).obj ((scalarActionRestr P (η ≫ γ)).obj ((scalarActionRestr P φ).obj x))) (O.map_comp_apply γ.op η.op s).symm))).symm))).trans (((congrArg ((· ≫ eqToHom (congrArg (fun a => (D.scal c₃ a).obj ((scalarActionRestr P (η ≫ γ)).obj ((scalarActionRestr P φ).obj x))) (mul_assoc r (O.map η.op t) (O.map (η ≫ γ).op s))).symm)) ((congrArg ((· ≫ eqToHom (congrArg (fun a => (D.scal c₃ (r * ((O.map η.op t) * a))).obj ((scalarActionRestr P (η ≫ γ)).obj ((scalarActionRestr P φ).obj x))) (O.map_comp_apply γ.op η.op s).symm))) ((Category.assoc ((D.mul c₃ r (O.map η.op (t * O.map γ.op s))).hom.app ((scalarActionRestr P (η ≫ γ)).obj ((scalarActionRestr P φ).obj x))) ((D.scal c₃ r).map (eqToHom (congrArg (fun a => (D.scal c₃ a).obj ((scalarActionRestr P (η ≫ γ)).obj ((scalarActionRestr P φ).obj x))) (map_mul (O.map η.op).hom t (O.map γ.op s))))) ((D.mul c₃ r ((O.map η.op t) * (O.map η.op (O.map γ.op s)))).inv.app ((scalarActionRestr P (η ≫ γ)).obj ((scalarActionRestr P φ).obj x))))))))).trans (((congrArg ((· ≫ eqToHom (congrArg (fun a => (D.scal c₃ a).obj ((scalarActionRestr P (η ≫ γ)).obj ((scalarActionRestr P φ).obj x))) (mul_assoc r (O.map η.op t) (O.map (η ≫ γ).op s))).symm)) ((congrArg ((· ≫ eqToHom (congrArg (fun a => (D.scal c₃ (r * ((O.map η.op t) * a))).obj ((scalarActionRestr P (η ≫ γ)).obj ((scalarActionRestr P φ).obj x))) (O.map_comp_apply γ.op η.op s).symm))) ((congrArg (((D.mul c₃ r (O.map η.op (t * O.map γ.op s))).hom.app ((scalarActionRestr P (η ≫ γ)).obj ((scalarActionRestr P φ).obj x)) ≫ ·)) ((hT3 (fun a => a) (map_mul (O.map η.op).hom t (O.map γ.op s)) ((scalarActionRestr P (η ≫ γ)).obj ((scalarActionRestr P φ).obj x)) r)))))))).trans (((congrArg ((· ≫ eqToHom (congrArg (fun a => (D.scal c₃ a).obj ((scalarActionRestr P (η ≫ γ)).obj ((scalarActionRestr P φ).obj x))) (mul_assoc r (O.map η.op t) (O.map (η ≫ γ).op s))).symm)) ((congrArg ((· ≫ eqToHom (congrArg (fun a => (D.scal c₃ (r * ((O.map η.op t) * a))).obj ((scalarActionRestr P (η ≫ γ)).obj ((scalarActionRestr P φ).obj x))) (O.map_comp_apply γ.op η.op s).symm))) ((Category.assoc ((D.mul c₃ r (O.map η.op (t * O.map γ.op s))).hom.app ((scalarActionRestr P (η ≫ γ)).obj ((scalarActionRestr P φ).obj x))) ((D.mul c₃ r (O.map η.op (t * O.map γ.op s))).inv.app ((scalarActionRestr P (η ≫ γ)).obj ((scalarActionRestr P φ).obj x))) (eqToHom (congrArg (fun a => (D.scal c₃ (r * a)).obj ((scalarActionRestr P (η ≫ γ)).obj ((scalarActionRestr P φ).obj x))) (map_mul (O.map η.op).hom t (O.map γ.op s))))).symm))))).trans (((congrArg ((· ≫ eqToHom (congrArg (fun a => (D.scal c₃ a).obj ((scalarActionRestr P (η ≫ γ)).obj ((scalarActionRestr P φ).obj x))) (mul_assoc r (O.map η.op t) (O.map (η ≫ γ).op s))).symm)) ((congrArg ((· ≫ eqToHom (congrArg (fun a => (D.scal c₃ (r * ((O.map η.op t) * a))).obj ((scalarActionRestr P (η ≫ γ)).obj ((scalarActionRestr P φ).obj x))) (O.map_comp_apply γ.op η.op s).symm))) ((congrArg ((· ≫ eqToHom (congrArg (fun a => (D.scal c₃ (r * a)).obj ((scalarActionRestr P (η ≫ γ)).obj ((scalarActionRestr P φ).obj x))) (map_mul (O.map η.op).hom t (O.map γ.op s))))) ((Iso.hom_inv_id_app (D.mul c₃ r (O.map η.op (t * O.map γ.op s))) ((scalarActionRestr P (η ≫ γ)).obj ((scalarActionRestr P φ).obj x)))))))))).trans (((congrArg ((· ≫ eqToHom (congrArg (fun a => (D.scal c₃ a).obj ((scalarActionRestr P (η ≫ γ)).obj ((scalarActionRestr P φ).obj x))) (mul_assoc r (O.map η.op t) (O.map (η ≫ γ).op s))).symm)) ((congrArg ((· ≫ eqToHom (congrArg (fun a => (D.scal c₃ (r * ((O.map η.op t) * a))).obj ((scalarActionRestr P (η ≫ γ)).obj ((scalarActionRestr P φ).obj x))) (O.map_comp_apply γ.op η.op s).symm))) ((Category.id_comp _)))))).trans (((congrArg ((· ≫ eqToHom (congrArg (fun a => (D.scal c₃ a).obj ((scalarActionRestr P (η ≫ γ)).obj ((scalarActionRestr P φ).obj x))) (mul_assoc r (O.map η.op t) (O.map (η ≫ γ).op s))).symm)) ((eqToHom_trans (congrArg (fun a => (D.scal c₃ (r * a)).obj ((scalarActionRestr P (η ≫ γ)).obj ((scalarActionRestr P φ).obj x))) (map_mul (O.map η.op).hom t (O.map γ.op s))) (congrArg (fun a => (D.scal c₃ (r * ((O.map η.op t) * a))).obj ((scalarActionRestr P (η ≫ γ)).obj ((scalarActionRestr P φ).obj x))) (O.map_comp_apply γ.op η.op s).symm))))).trans ((eqToHom_trans ((congrArg (fun a => (D.scal c₃ (r * a)).obj ((scalarActionRestr P (η ≫ γ)).obj ((scalarActionRestr P φ).obj x))) (map_mul (O.map η.op).hom t (O.map γ.op s))).trans (congrArg (fun a => (D.scal c₃ (r * ((O.map η.op t) * a))).obj ((scalarActionRestr P (η ≫ γ)).obj ((scalarActionRestr P φ).obj x))) (O.map_comp_apply γ.op η.op s).symm)) (congrArg (fun a => (D.scal c₃ a).obj ((scalarActionRestr P (η ≫ γ)).obj ((scalarActionRestr P φ).obj x))) (mul_assoc r (O.map η.op t) (O.map (η ≫ γ).op s))).symm))))))))))))))))
  have hSegD : (D.scal c₃ (r * O.map η.op (t * O.map γ.op s))).map ((P.mapComp (γ ≫ φ).op.toLoc η.op.toLoc).hom.toNatTrans.app x) ≫ (D.scal c₃ (r * O.map η.op (t * O.map γ.op s))).map ((scalarActionRestr P η).map ((P.mapComp φ.op.toLoc γ.op.toLoc).hom.toNatTrans.app x)) ≫ (D.scal c₃ (r * O.map η.op (t * O.map γ.op s))).map ((P.mapComp γ.op.toLoc η.op.toLoc).inv.toNatTrans.app ((scalarActionRestr P φ).obj x)) ≫ eqToHom (((congrArg (fun a => (D.scal c₃ (r * a)).obj ((scalarActionRestr P (η ≫ γ)).obj ((scalarActionRestr P φ).obj x))) (map_mul (O.map η.op).hom t (O.map γ.op s))).trans (congrArg (fun a => (D.scal c₃ (r * ((O.map η.op t) * a))).obj ((scalarActionRestr P (η ≫ γ)).obj ((scalarActionRestr P φ).obj x))) (O.map_comp_apply γ.op η.op s).symm)).trans (congrArg (fun a => (D.scal c₃ a).obj ((scalarActionRestr P (η ≫ γ)).obj ((scalarActionRestr P φ).obj x))) (mul_assoc r (O.map η.op t) (O.map (η ≫ γ).op s))).symm) ≫ (D.scal c₃ (r * O.map η.op t * O.map (η ≫ γ).op s)).map ((P.mapComp φ.op.toLoc (η ≫ γ).op.toLoc).inv.toNatTrans.app x) =
      eqToHom hR := by
    erw [show eqToHom (((congrArg (fun a => (D.scal c₃ (r * a)).obj ((scalarActionRestr P (η ≫ γ)).obj ((scalarActionRestr P φ).obj x))) (map_mul (O.map η.op).hom t (O.map γ.op s))).trans (congrArg (fun a => (D.scal c₃ (r * ((O.map η.op t) * a))).obj ((scalarActionRestr P (η ≫ γ)).obj ((scalarActionRestr P φ).obj x))) (O.map_comp_apply γ.op η.op s).symm)).trans (congrArg (fun a => (D.scal c₃ a).obj ((scalarActionRestr P (η ≫ γ)).obj ((scalarActionRestr P φ).obj x))) (mul_assoc r (O.map η.op t) (O.map (η ≫ γ).op s))).symm) = (eqToHom (congrArg (fun a => (D.scal c₃ (r * a)).obj ((scalarActionRestr P (η ≫ γ)).obj ((scalarActionRestr P φ).obj x))) (map_mul (O.map η.op).hom t (O.map γ.op s))) ≫ eqToHom (congrArg (fun a => (D.scal c₃ (r * ((O.map η.op t) * a))).obj ((scalarActionRestr P (η ≫ γ)).obj ((scalarActionRestr P φ).obj x))) (O.map_comp_apply γ.op η.op s).symm)) ≫ eqToHom (congrArg (fun a => (D.scal c₃ a).obj ((scalarActionRestr P (η ≫ γ)).obj ((scalarActionRestr P φ).obj x))) (mul_assoc r (O.map η.op t) (O.map (η ≫ γ).op s))).symm from ((congrArg (· ≫ eqToHom (congrArg (fun a => (D.scal c₃ a).obj ((scalarActionRestr P (η ≫ γ)).obj ((scalarActionRestr P φ).obj x))) (mul_assoc r (O.map η.op t) (O.map (η ≫ γ).op s))).symm) (eqToHom_trans _ _)).trans (eqToHom_trans _ _)).symm]
    rw [← Category.assoc, ← Category.assoc]
    erw [Category.assoc (eqToHom (congrArg (fun a => (D.scal c₃ (r * a)).obj ((scalarActionRestr P (η ≫ γ)).obj ((scalarActionRestr P φ).obj x))) (map_mul (O.map η.op).hom t (O.map γ.op s))) ≫ eqToHom (congrArg (fun a => (D.scal c₃ (r * ((O.map η.op t) * a))).obj ((scalarActionRestr P (η ≫ γ)).obj ((scalarActionRestr P φ).obj x))) (O.map_comp_apply γ.op η.op s).symm)) (eqToHom (congrArg (fun a => (D.scal c₃ a).obj ((scalarActionRestr P (η ≫ γ)).obj ((scalarActionRestr P φ).obj x))) (mul_assoc r (O.map η.op t) (O.map (η ≫ γ).op s))).symm) ((D.scal c₃ (r * O.map η.op t * O.map (η ≫ γ).op s)).map ((P.mapComp φ.op.toLoc (η ≫ γ).op.toLoc).inv.toNatTrans.app x))]
    erw [hT2 (D.scal c₃) (mul_assoc r (O.map η.op t) (O.map (η ≫ γ).op s)).symm ((P.mapComp φ.op.toLoc (η ≫ γ).op.toLoc).inv.toNatTrans.app x)]
    erw [← Category.assoc (eqToHom (congrArg (fun a => (D.scal c₃ (r * a)).obj ((scalarActionRestr P (η ≫ γ)).obj ((scalarActionRestr P φ).obj x))) (map_mul (O.map η.op).hom t (O.map γ.op s))) ≫ eqToHom (congrArg (fun a => (D.scal c₃ (r * ((O.map η.op t) * a))).obj ((scalarActionRestr P (η ≫ γ)).obj ((scalarActionRestr P φ).obj x))) (O.map_comp_apply γ.op η.op s).symm)) ((D.scal c₃ (r * ((O.map η.op t) * (O.map (η ≫ γ).op s)))).map ((P.mapComp φ.op.toLoc (η ≫ γ).op.toLoc).inv.toNatTrans.app x)) (eqToHom (congrArg (fun a => (D.scal c₃ a).obj ((scalarActionRestr P ((η ≫ γ) ≫ φ)).obj x)) (mul_assoc r (O.map η.op t) (O.map (η ≫ γ).op s))).symm),
      Category.assoc (eqToHom (congrArg (fun a => (D.scal c₃ (r * a)).obj ((scalarActionRestr P (η ≫ γ)).obj ((scalarActionRestr P φ).obj x))) (map_mul (O.map η.op).hom t (O.map γ.op s)))) (eqToHom (congrArg (fun a => (D.scal c₃ (r * ((O.map η.op t) * a))).obj ((scalarActionRestr P (η ≫ γ)).obj ((scalarActionRestr P φ).obj x))) (O.map_comp_apply γ.op η.op s).symm)) ((D.scal c₃ (r * ((O.map η.op t) * (O.map (η ≫ γ).op s)))).map ((P.mapComp φ.op.toLoc (η ≫ γ).op.toLoc).inv.toNatTrans.app x))]
    erw [hT2 (fun a => D.scal c₃ (r * ((O.map η.op t) * a))) (O.map_comp_apply γ.op η.op s).symm ((P.mapComp φ.op.toLoc (η ≫ γ).op.toLoc).inv.toNatTrans.app x)]
    erw [← Category.assoc (eqToHom (congrArg (fun a => (D.scal c₃ (r * a)).obj ((scalarActionRestr P (η ≫ γ)).obj ((scalarActionRestr P φ).obj x))) (map_mul (O.map η.op).hom t (O.map γ.op s)))) ((D.scal c₃ (r * ((O.map η.op t) * (O.map η.op (O.map γ.op s))))).map ((P.mapComp φ.op.toLoc (η ≫ γ).op.toLoc).inv.toNatTrans.app x)) (eqToHom (congrArg (fun a => (D.scal c₃ (r * ((O.map η.op t) * a))).obj ((scalarActionRestr P ((η ≫ γ) ≫ φ)).obj x)) (O.map_comp_apply γ.op η.op s).symm))]
    erw [hT2 (fun a : O.obj (op c₃) => D.scal c₃ (r * a)) (map_mul (O.map η.op).hom t (O.map γ.op s)) ((P.mapComp φ.op.toLoc (η ≫ γ).op.toLoc).inv.toNatTrans.app x)]
    erw [Category.assoc ((D.scal c₃ (r * O.map η.op (t * O.map γ.op s))).map ((P.mapComp φ.op.toLoc (η ≫ γ).op.toLoc).inv.toNatTrans.app x)) (eqToHom (congrArg (fun a => (D.scal c₃ (r * a)).obj ((scalarActionRestr P ((η ≫ γ) ≫ φ)).obj x)) (map_mul (O.map η.op).hom t (O.map γ.op s)))) (eqToHom (congrArg (fun a => (D.scal c₃ (r * ((O.map η.op t) * a))).obj ((scalarActionRestr P ((η ≫ γ) ≫ φ)).obj x)) (O.map_comp_apply γ.op η.op s).symm))]
    erw [eqToHom_trans]
    erw [Category.assoc ((D.scal c₃ (r * O.map η.op (t * O.map γ.op s))).map ((P.mapComp φ.op.toLoc (η ≫ γ).op.toLoc).inv.toNatTrans.app x)) (eqToHom ((congrArg (fun a => (D.scal c₃ (r * a)).obj ((scalarActionRestr P ((η ≫ γ) ≫ φ)).obj x)) (map_mul (O.map η.op).hom t (O.map γ.op s))).trans (congrArg (fun a => (D.scal c₃ (r * ((O.map η.op t) * a))).obj ((scalarActionRestr P ((η ≫ γ) ≫ φ)).obj x)) (O.map_comp_apply γ.op η.op s).symm))) (eqToHom (congrArg (fun a => (D.scal c₃ a).obj ((scalarActionRestr P ((η ≫ γ) ≫ φ)).obj x)) (mul_assoc r (O.map η.op t) (O.map (η ≫ γ).op s))).symm)]
    erw [eqToHom_trans]
    erw [Category.assoc (((D.scal c₃ (r * O.map η.op (t * O.map γ.op s))).map ((P.mapComp (γ ≫ φ).op.toLoc η.op.toLoc).hom.toNatTrans.app x) ≫ (D.scal c₃ (r * O.map η.op (t * O.map γ.op s))).map ((scalarActionRestr P η).map ((P.mapComp φ.op.toLoc γ.op.toLoc).hom.toNatTrans.app x)))) ((D.scal c₃ (r * O.map η.op (t * O.map γ.op s))).map ((P.mapComp γ.op.toLoc η.op.toLoc).inv.toNatTrans.app ((scalarActionRestr P φ).obj x))) (((D.scal c₃ (r * O.map η.op (t * O.map γ.op s))).map ((P.mapComp φ.op.toLoc (η ≫ γ).op.toLoc).inv.toNatTrans.app x)) ≫ eqToHom (((congrArg (fun a => (D.scal c₃ (r * a)).obj ((scalarActionRestr P ((η ≫ γ) ≫ φ)).obj x)) (map_mul (O.map η.op).hom t (O.map γ.op s))).trans (congrArg (fun a => (D.scal c₃ (r * ((O.map η.op t) * a))).obj ((scalarActionRestr P ((η ≫ γ) ≫ φ)).obj x)) (O.map_comp_apply γ.op η.op s).symm)).trans (congrArg (fun a => (D.scal c₃ a).obj ((scalarActionRestr P ((η ≫ γ) ≫ φ)).obj x)) (mul_assoc r (O.map η.op t) (O.map (η ≫ γ).op s))).symm)),
      ← Category.assoc ((D.scal c₃ (r * O.map η.op (t * O.map γ.op s))).map ((P.mapComp γ.op.toLoc η.op.toLoc).inv.toNatTrans.app ((scalarActionRestr P φ).obj x))) ((D.scal c₃ (r * O.map η.op (t * O.map γ.op s))).map ((P.mapComp φ.op.toLoc (η ≫ γ).op.toLoc).inv.toNatTrans.app x)) (eqToHom (((congrArg (fun a => (D.scal c₃ (r * a)).obj ((scalarActionRestr P ((η ≫ γ) ≫ φ)).obj x)) (map_mul (O.map η.op).hom t (O.map γ.op s))).trans (congrArg (fun a => (D.scal c₃ (r * ((O.map η.op t) * a))).obj ((scalarActionRestr P ((η ≫ γ) ≫ φ)).obj x)) (O.map_comp_apply γ.op η.op s).symm)).trans (congrArg (fun a => (D.scal c₃ a).obj ((scalarActionRestr P ((η ≫ γ) ≫ φ)).obj x)) (mul_assoc r (O.map η.op t) (O.map (η ≫ γ).op s))).symm))]
    rw [← Functor.map_comp]
    erw [← Functor.map_comp (D.scal c₃ (r * O.map η.op (t * O.map γ.op s))) ((P.mapComp γ.op.toLoc η.op.toLoc).inv.toNatTrans.app ((scalarActionRestr P φ).obj x)) ((P.mapComp φ.op.toLoc (η ≫ γ).op.toLoc).inv.toNatTrans.app x)]
    erw [← Category.assoc ((D.scal c₃ (r * O.map η.op (t * O.map γ.op s))).map (((P.mapComp (γ ≫ φ).op.toLoc η.op.toLoc).hom.toNatTrans.app x) ≫ ((scalarActionRestr P η).map ((P.mapComp φ.op.toLoc γ.op.toLoc).hom.toNatTrans.app x)))) ((D.scal c₃ (r * O.map η.op (t * O.map γ.op s))).map (((P.mapComp γ.op.toLoc η.op.toLoc).inv.toNatTrans.app ((scalarActionRestr P φ).obj x)) ≫ ((P.mapComp φ.op.toLoc (η ≫ γ).op.toLoc).inv.toNatTrans.app x))) (eqToHom (((congrArg (fun a => (D.scal c₃ (r * a)).obj ((scalarActionRestr P ((η ≫ γ) ≫ φ)).obj x)) (map_mul (O.map η.op).hom t (O.map γ.op s))).trans (congrArg (fun a => (D.scal c₃ (r * ((O.map η.op t) * a))).obj ((scalarActionRestr P ((η ≫ γ) ≫ φ)).obj x)) (O.map_comp_apply γ.op η.op s).symm)).trans (congrArg (fun a => (D.scal c₃ a).obj ((scalarActionRestr P ((η ≫ γ) ≫ φ)).obj x)) (mul_assoc r (O.map η.op t) (O.map (η ≫ γ).op s))).symm))]
    erw [← Functor.map_comp (D.scal c₃ (r * O.map η.op (t * O.map γ.op s))) (((P.mapComp (γ ≫ φ).op.toLoc η.op.toLoc).hom.toNatTrans.app x) ≫ ((scalarActionRestr P η).map ((P.mapComp φ.op.toLoc γ.op.toLoc).hom.toNatTrans.app x))) (((P.mapComp γ.op.toLoc η.op.toLoc).inv.toNatTrans.app ((scalarActionRestr P φ).obj x)) ≫ ((P.mapComp φ.op.toLoc (η ≫ γ).op.toLoc).inv.toNatTrans.app x))]
    exact ((congrArg ((· ≫ eqToHom (((congrArg (fun a => (D.scal c₃ (r * a)).obj ((scalarActionRestr P ((η ≫ γ) ≫ φ)).obj x)) (map_mul (O.map η.op).hom t (O.map γ.op s))).trans (congrArg (fun a => (D.scal c₃ (r * ((O.map η.op t) * a))).obj ((scalarActionRestr P ((η ≫ γ) ≫ φ)).obj x)) (O.map_comp_apply γ.op η.op s).symm)).trans (congrArg (fun a => (D.scal c₃ a).obj ((scalarActionRestr P ((η ≫ γ) ≫ φ)).obj x)) (mul_assoc r (O.map η.op t) (O.map (η ≫ γ).op s))).symm))) ((congrArg ((D.scal c₃ (r * O.map η.op (t * O.map γ.op s))).map) ((Category.assoc (((P.mapComp (γ ≫ φ).op.toLoc η.op.toLoc).hom.toNatTrans.app x)) (((scalarActionRestr P η).map ((P.mapComp φ.op.toLoc γ.op.toLoc).hom.toNatTrans.app x))) (((P.mapComp γ.op.toLoc η.op.toLoc).inv.toNatTrans.app ((scalarActionRestr P φ).obj x)) ≫ ((P.mapComp φ.op.toLoc (η ≫ γ).op.toLoc).inv.toNatTrans.app x)))))))).trans (((congrArg ((· ≫ eqToHom (((congrArg (fun a => (D.scal c₃ (r * a)).obj ((scalarActionRestr P ((η ≫ γ) ≫ φ)).obj x)) (map_mul (O.map η.op).hom t (O.map γ.op s))).trans (congrArg (fun a => (D.scal c₃ (r * ((O.map η.op t) * a))).obj ((scalarActionRestr P ((η ≫ γ) ≫ φ)).obj x)) (O.map_comp_apply γ.op η.op s).symm)).trans (congrArg (fun a => (D.scal c₃ a).obj ((scalarActionRestr P ((η ≫ γ) ≫ φ)).obj x)) (mul_assoc r (O.map η.op t) (O.map (η ≫ γ).op s))).symm))) ((congrArg ((D.scal c₃ (r * O.map η.op (t * O.map γ.op s))).map) ((scalarActionRestr_assoc η γ φ x)))))).trans (((congrArg ((· ≫ eqToHom (((congrArg (fun a => (D.scal c₃ (r * a)).obj ((scalarActionRestr P ((η ≫ γ) ≫ φ)).obj x)) (map_mul (O.map η.op).hom t (O.map γ.op s))).trans (congrArg (fun a => (D.scal c₃ (r * ((O.map η.op t) * a))).obj ((scalarActionRestr P ((η ≫ γ) ≫ φ)).obj x)) (O.map_comp_apply γ.op η.op s).symm)).trans (congrArg (fun a => (D.scal c₃ a).obj ((scalarActionRestr P ((η ≫ γ) ≫ φ)).obj x)) (mul_assoc r (O.map η.op t) (O.map (η ≫ γ).op s))).symm))) ((CategoryTheory.eqToHom_map _ _)))).trans ((eqToHom_trans _ _))))
  have hmulassoc : (D.mul c₃ r (O.map η.op t)).inv.app ((D.scal c₃ (O.map (η ≫ γ).op s)).obj ((scalarActionRestr P (η ≫ γ)).obj ((scalarActionRestr P φ).obj x))) ≫ ((D.mul c₃ (r * O.map η.op t) (O.map (η ≫ γ).op s)).inv.app ((scalarActionRestr P (η ≫ γ)).obj ((scalarActionRestr P φ).obj x)) ≫ (D.scal c₃ (r * O.map η.op t * O.map (η ≫ γ).op s)).map ((P.mapComp φ.op.toLoc (η ≫ γ).op.toLoc).inv.toNatTrans.app x)) =
      (D.scal c₃ r).map ((D.mul c₃ (O.map η.op t) (O.map (η ≫ γ).op s)).inv.app ((scalarActionRestr P (η ≫ γ)).obj ((scalarActionRestr P φ).obj x))) ≫ (D.mul c₃ r ((O.map η.op t) * (O.map (η ≫ γ).op s))).inv.app ((scalarActionRestr P (η ≫ γ)).obj ((scalarActionRestr P φ).obj x)) ≫ eqToHom (congrArg (fun a => (D.scal c₃ a).obj ((scalarActionRestr P (η ≫ γ)).obj ((scalarActionRestr P φ).obj x))) (mul_assoc r (O.map η.op t) (O.map (η ≫ γ).op s))).symm ≫ (D.scal c₃ (r * O.map η.op t * O.map (η ≫ γ).op s)).map ((P.mapComp φ.op.toLoc (η ≫ γ).op.toLoc).inv.toNatTrans.app x) :=
    ((Category.assoc _ _ _).symm).trans (((congrArg ((· ≫ (D.scal c₃ (r * O.map η.op t * O.map (η ≫ γ).op s)).map ((P.mapComp φ.op.toLoc (η ≫ γ).op.toLoc).inv.toNatTrans.app x))) ((D.mul_assoc_inv c₃ r (O.map η.op t) (O.map (η ≫ γ).op s) ((scalarActionRestr P (η ≫ γ)).obj ((scalarActionRestr P φ).obj x))).symm))).trans (((Category.assoc _ _ _)).trans ((congrArg (((D.scal c₃ r).map ((D.mul c₃ (O.map η.op t) (O.map (η ≫ γ).op s)).inv.app ((scalarActionRestr P (η ≫ γ)).obj ((scalarActionRestr P φ).obj x))) ≫ ·)) ((Category.assoc _ _ _))))))
  have hSassocA : (D.scal c₃ r).map ((D.mul c₃ (O.map η.op t) (O.map η.op (O.map γ.op s))).hom.app ((scalarActionRestr P η).obj ((scalarActionRestr P γ).obj ((scalarActionRestr P φ).obj x)))) ≫ (D.scal c₃ r).map ((D.scal c₃ (O.map η.op t)).map ((D.scal c₃ (O.map η.op (O.map γ.op s))).map ((P.mapComp γ.op.toLoc η.op.toLoc).inv.toNatTrans.app ((scalarActionRestr P φ).obj x)))) ≫ (D.scal c₃ r).map ((D.scal c₃ (O.map η.op t)).map (eqToHom (congrArg (fun a => (D.scal c₃ a).obj ((scalarActionRestr P (η ≫ γ)).obj ((scalarActionRestr P φ).obj x))) (O.map_comp_apply γ.op η.op s)).symm)) ≫ (D.scal c₃ r).map ((D.mul c₃ (O.map η.op t) (O.map (η ≫ γ).op s)).inv.app ((scalarActionRestr P (η ≫ γ)).obj ((scalarActionRestr P φ).obj x))) ≫ (D.mul c₃ r ((O.map η.op t) * (O.map (η ≫ γ).op s))).inv.app ((scalarActionRestr P (η ≫ γ)).obj ((scalarActionRestr P φ).obj x)) ≫ eqToHom (congrArg (fun a => (D.scal c₃ a).obj ((scalarActionRestr P (η ≫ γ)).obj ((scalarActionRestr P φ).obj x))) (mul_assoc r (O.map η.op t) (O.map (η ≫ γ).op s))).symm ≫ (D.scal c₃ (r * O.map η.op t * O.map (η ≫ γ).op s)).map ((P.mapComp φ.op.toLoc (η ≫ γ).op.toLoc).inv.toNatTrans.app x) =
      ((D.scal c₃ r).map ((D.mul c₃ (O.map η.op t) (O.map η.op (O.map γ.op s))).hom.app ((scalarActionRestr P η).obj ((scalarActionRestr P γ).obj ((scalarActionRestr P φ).obj x)))) ≫ (D.scal c₃ r).map ((D.scal c₃ (O.map η.op t)).map ((D.scal c₃ (O.map η.op (O.map γ.op s))).map ((P.mapComp γ.op.toLoc η.op.toLoc).inv.toNatTrans.app ((scalarActionRestr P φ).obj x)))) ≫ (D.scal c₃ r).map ((D.scal c₃ (O.map η.op t)).map (eqToHom (congrArg (fun a => (D.scal c₃ a).obj ((scalarActionRestr P (η ≫ γ)).obj ((scalarActionRestr P φ).obj x))) (O.map_comp_apply γ.op η.op s)).symm)) ≫ (D.scal c₃ r).map ((D.mul c₃ (O.map η.op t) (O.map (η ≫ γ).op s)).inv.app ((scalarActionRestr P (η ≫ γ)).obj ((scalarActionRestr P φ).obj x)))) ≫ (D.mul c₃ r ((O.map η.op t) * (O.map (η ≫ γ).op s))).inv.app ((scalarActionRestr P (η ≫ γ)).obj ((scalarActionRestr P φ).obj x)) ≫ eqToHom (congrArg (fun a => (D.scal c₃ a).obj ((scalarActionRestr P (η ≫ γ)).obj ((scalarActionRestr P φ).obj x))) (mul_assoc r (O.map η.op t) (O.map (η ≫ γ).op s))).symm ≫ (D.scal c₃ (r * O.map η.op t * O.map (η ≫ γ).op s)).map ((P.mapComp φ.op.toLoc (η ≫ γ).op.toLoc).inv.toNatTrans.app x) :=
    ((congrArg (((D.scal c₃ r).map ((D.mul c₃ (O.map η.op t) (O.map η.op (O.map γ.op s))).hom.app ((scalarActionRestr P η).obj ((scalarActionRestr P γ).obj ((scalarActionRestr P φ).obj x)))) ≫ ·)) ((congrArg (((D.scal c₃ r).map ((D.scal c₃ (O.map η.op t)).map ((D.scal c₃ (O.map η.op (O.map γ.op s))).map ((P.mapComp γ.op.toLoc η.op.toLoc).inv.toNatTrans.app ((scalarActionRestr P φ).obj x)))) ≫ ·)) ((Category.assoc _ _ _).symm))))).trans (((congrArg (((D.scal c₃ r).map ((D.mul c₃ (O.map η.op t) (O.map η.op (O.map γ.op s))).hom.app ((scalarActionRestr P η).obj ((scalarActionRestr P γ).obj ((scalarActionRestr P φ).obj x)))) ≫ ·)) ((Category.assoc _ _ _).symm))).trans ((Category.assoc _ _ _).symm))
  have hSegA'' : (D.scal c₃ r).map (eqToHom (congrArg (fun a => (D.scal c₃ a).obj ((scalarActionRestr P η).obj ((scalarActionRestr P γ).obj ((scalarActionRestr P φ).obj x)))) (map_mul (O.map η.op).hom t (O.map γ.op s)))) ≫ (D.scal c₃ r).map ((D.mul c₃ (O.map η.op t) (O.map η.op (O.map γ.op s))).hom.app ((scalarActionRestr P η).obj ((scalarActionRestr P γ).obj ((scalarActionRestr P φ).obj x)))) ≫ (D.scal c₃ r).map ((D.scal c₃ (O.map η.op t)).map ((D.scal c₃ (O.map η.op (O.map γ.op s))).map ((P.mapComp γ.op.toLoc η.op.toLoc).inv.toNatTrans.app ((scalarActionRestr P φ).obj x)))) ≫ (D.scal c₃ r).map ((D.scal c₃ (O.map η.op t)).map (eqToHom (congrArg (fun a => (D.scal c₃ a).obj ((scalarActionRestr P (η ≫ γ)).obj ((scalarActionRestr P φ).obj x))) (O.map_comp_apply γ.op η.op s)).symm)) ≫ (D.scal c₃ r).map ((D.mul c₃ (O.map η.op t) (O.map (η ≫ γ).op s)).inv.app ((scalarActionRestr P (η ≫ γ)).obj ((scalarActionRestr P φ).obj x))) ≫ (D.mul c₃ r ((O.map η.op t) * (O.map (η ≫ γ).op s))).inv.app ((scalarActionRestr P (η ≫ γ)).obj ((scalarActionRestr P φ).obj x)) ≫ eqToHom (congrArg (fun a => (D.scal c₃ a).obj ((scalarActionRestr P (η ≫ γ)).obj ((scalarActionRestr P φ).obj x))) (mul_assoc r (O.map η.op t) (O.map (η ≫ γ).op s))).symm ≫ (D.scal c₃ (r * O.map η.op t * O.map (η ≫ γ).op s)).map ((P.mapComp φ.op.toLoc (η ≫ γ).op.toLoc).inv.toNatTrans.app x) =
      (D.scal c₃ r).map (eqToHom (congrArg (fun a => (D.scal c₃ a).obj ((scalarActionRestr P η).obj ((scalarActionRestr P γ).obj ((scalarActionRestr P φ).obj x)))) (map_mul (O.map η.op).hom t (O.map γ.op s)))) ≫ (D.scal c₃ r).map ((D.scal c₃ ((O.map η.op t) * (O.map η.op (O.map γ.op s)))).map ((P.mapComp γ.op.toLoc η.op.toLoc).inv.toNatTrans.app ((scalarActionRestr P φ).obj x))) ≫ (D.scal c₃ r).map (eqToHom (congrArg (fun a => (D.scal c₃ ((O.map η.op t) * a)).obj ((scalarActionRestr P (η ≫ γ)).obj ((scalarActionRestr P φ).obj x))) (O.map_comp_apply γ.op η.op s).symm)) ≫ (D.mul c₃ r ((O.map η.op t) * (O.map (η ≫ γ).op s))).inv.app ((scalarActionRestr P (η ≫ γ)).obj ((scalarActionRestr P φ).obj x)) ≫ eqToHom (congrArg (fun a => (D.scal c₃ a).obj ((scalarActionRestr P (η ≫ γ)).obj ((scalarActionRestr P φ).obj x))) (mul_assoc r (O.map η.op t) (O.map (η ≫ γ).op s))).symm ≫ (D.scal c₃ (r * O.map η.op t * O.map (η ≫ γ).op s)).map ((P.mapComp φ.op.toLoc (η ≫ γ).op.toLoc).inv.toNatTrans.app x) :=
    ((congrArg (((D.scal c₃ r).map (eqToHom (congrArg (fun a => (D.scal c₃ a).obj ((scalarActionRestr P η).obj ((scalarActionRestr P γ).obj ((scalarActionRestr P φ).obj x)))) (map_mul (O.map η.op).hom t (O.map γ.op s)))) ≫ ·)) (hSassocA))).trans (((congrArg (((D.scal c₃ r).map (eqToHom (congrArg (fun a => (D.scal c₃ a).obj ((scalarActionRestr P η).obj ((scalarActionRestr P γ).obj ((scalarActionRestr P φ).obj x)))) (map_mul (O.map η.op).hom t (O.map γ.op s)))) ≫ ·)) ((congrArg ((· ≫ (D.mul c₃ r ((O.map η.op t) * (O.map (η ≫ γ).op s))).inv.app ((scalarActionRestr P (η ≫ γ)).obj ((scalarActionRestr P φ).obj x)) ≫ eqToHom (congrArg (fun a => (D.scal c₃ a).obj ((scalarActionRestr P (η ≫ γ)).obj ((scalarActionRestr P φ).obj x))) (mul_assoc r (O.map η.op t) (O.map (η ≫ γ).op s))).symm ≫ (D.scal c₃ (r * O.map η.op t * O.map (η ≫ γ).op s)).map ((P.mapComp φ.op.toLoc (η ≫ γ).op.toLoc).inv.toNatTrans.app x))) (hSegA))))).trans ((congrArg (((D.scal c₃ r).map (eqToHom (congrArg (fun a => (D.scal c₃ a).obj ((scalarActionRestr P η).obj ((scalarActionRestr P γ).obj ((scalarActionRestr P φ).obj x)))) (map_mul (O.map η.op).hom t (O.map γ.op s)))) ≫ ·)) ((Category.assoc _ _ _)))))
  have hSassocB : (D.mul c₃ r (O.map η.op (t * O.map γ.op s))).hom.app ((scalarActionRestr P η).obj ((scalarActionRestr P γ).obj ((scalarActionRestr P φ).obj x))) ≫ (D.scal c₃ r).map (eqToHom (congrArg (fun a => (D.scal c₃ a).obj ((scalarActionRestr P η).obj ((scalarActionRestr P γ).obj ((scalarActionRestr P φ).obj x)))) (map_mul (O.map η.op).hom t (O.map γ.op s)))) ≫ (D.scal c₃ r).map ((D.scal c₃ ((O.map η.op t) * (O.map η.op (O.map γ.op s)))).map ((P.mapComp γ.op.toLoc η.op.toLoc).inv.toNatTrans.app ((scalarActionRestr P φ).obj x))) ≫ (D.scal c₃ r).map (eqToHom (congrArg (fun a => (D.scal c₃ ((O.map η.op t) * a)).obj ((scalarActionRestr P (η ≫ γ)).obj ((scalarActionRestr P φ).obj x))) (O.map_comp_apply γ.op η.op s).symm)) ≫ (D.mul c₃ r ((O.map η.op t) * (O.map (η ≫ γ).op s))).inv.app ((scalarActionRestr P (η ≫ γ)).obj ((scalarActionRestr P φ).obj x)) ≫ eqToHom (congrArg (fun a => (D.scal c₃ a).obj ((scalarActionRestr P (η ≫ γ)).obj ((scalarActionRestr P φ).obj x))) (mul_assoc r (O.map η.op t) (O.map (η ≫ γ).op s))).symm ≫ (D.scal c₃ (r * O.map η.op t * O.map (η ≫ γ).op s)).map ((P.mapComp φ.op.toLoc (η ≫ γ).op.toLoc).inv.toNatTrans.app x) =
      ((D.mul c₃ r (O.map η.op (t * O.map γ.op s))).hom.app ((scalarActionRestr P η).obj ((scalarActionRestr P γ).obj ((scalarActionRestr P φ).obj x))) ≫ (D.scal c₃ r).map (eqToHom (congrArg (fun a => (D.scal c₃ a).obj ((scalarActionRestr P η).obj ((scalarActionRestr P γ).obj ((scalarActionRestr P φ).obj x)))) (map_mul (O.map η.op).hom t (O.map γ.op s)))) ≫ (D.scal c₃ r).map ((D.scal c₃ ((O.map η.op t) * (O.map η.op (O.map γ.op s)))).map ((P.mapComp γ.op.toLoc η.op.toLoc).inv.toNatTrans.app ((scalarActionRestr P φ).obj x))) ≫ (D.scal c₃ r).map (eqToHom (congrArg (fun a => (D.scal c₃ ((O.map η.op t) * a)).obj ((scalarActionRestr P (η ≫ γ)).obj ((scalarActionRestr P φ).obj x))) (O.map_comp_apply γ.op η.op s).symm))) ≫ (D.mul c₃ r ((O.map η.op t) * (O.map (η ≫ γ).op s))).inv.app ((scalarActionRestr P (η ≫ γ)).obj ((scalarActionRestr P φ).obj x)) ≫ eqToHom (congrArg (fun a => (D.scal c₃ a).obj ((scalarActionRestr P (η ≫ γ)).obj ((scalarActionRestr P φ).obj x))) (mul_assoc r (O.map η.op t) (O.map (η ≫ γ).op s))).symm ≫ (D.scal c₃ (r * O.map η.op t * O.map (η ≫ γ).op s)).map ((P.mapComp φ.op.toLoc (η ≫ γ).op.toLoc).inv.toNatTrans.app x) :=
    ((congrArg (((D.mul c₃ r (O.map η.op (t * O.map γ.op s))).hom.app ((scalarActionRestr P η).obj ((scalarActionRestr P γ).obj ((scalarActionRestr P φ).obj x))) ≫ ·)) ((congrArg (((D.scal c₃ r).map (eqToHom (congrArg (fun a => (D.scal c₃ a).obj ((scalarActionRestr P η).obj ((scalarActionRestr P γ).obj ((scalarActionRestr P φ).obj x)))) (map_mul (O.map η.op).hom t (O.map γ.op s)))) ≫ ·)) ((Category.assoc _ _ _).symm))))).trans (((congrArg (((D.mul c₃ r (O.map η.op (t * O.map γ.op s))).hom.app ((scalarActionRestr P η).obj ((scalarActionRestr P γ).obj ((scalarActionRestr P φ).obj x))) ≫ ·)) ((Category.assoc _ _ _).symm))).trans ((Category.assoc _ _ _).symm))
  have hSegB'' : (D.mul c₃ r (O.map η.op (t * O.map γ.op s))).hom.app ((scalarActionRestr P η).obj ((scalarActionRestr P γ).obj ((scalarActionRestr P φ).obj x))) ≫ (D.scal c₃ r).map (eqToHom (congrArg (fun a => (D.scal c₃ a).obj ((scalarActionRestr P η).obj ((scalarActionRestr P γ).obj ((scalarActionRestr P φ).obj x)))) (map_mul (O.map η.op).hom t (O.map γ.op s)))) ≫ (D.scal c₃ r).map ((D.scal c₃ ((O.map η.op t) * (O.map η.op (O.map γ.op s)))).map ((P.mapComp γ.op.toLoc η.op.toLoc).inv.toNatTrans.app ((scalarActionRestr P φ).obj x))) ≫ (D.scal c₃ r).map (eqToHom (congrArg (fun a => (D.scal c₃ ((O.map η.op t) * a)).obj ((scalarActionRestr P (η ≫ γ)).obj ((scalarActionRestr P φ).obj x))) (O.map_comp_apply γ.op η.op s).symm)) ≫ (D.mul c₃ r ((O.map η.op t) * (O.map (η ≫ γ).op s))).inv.app ((scalarActionRestr P (η ≫ γ)).obj ((scalarActionRestr P φ).obj x)) ≫ eqToHom (congrArg (fun a => (D.scal c₃ a).obj ((scalarActionRestr P (η ≫ γ)).obj ((scalarActionRestr P φ).obj x))) (mul_assoc r (O.map η.op t) (O.map (η ≫ γ).op s))).symm ≫ (D.scal c₃ (r * O.map η.op t * O.map (η ≫ γ).op s)).map ((P.mapComp φ.op.toLoc (η ≫ γ).op.toLoc).inv.toNatTrans.app x) =
      ((D.scal c₃ (r * O.map η.op (t * O.map γ.op s))).map ((P.mapComp γ.op.toLoc η.op.toLoc).inv.toNatTrans.app ((scalarActionRestr P φ).obj x)) ≫ (D.mul c₃ r (O.map η.op (t * O.map γ.op s))).hom.app ((scalarActionRestr P (η ≫ γ)).obj ((scalarActionRestr P φ).obj x)) ≫ (D.scal c₃ r).map (eqToHom (((congrArg (fun a => (D.scal c₃ a).obj ((scalarActionRestr P (η ≫ γ)).obj ((scalarActionRestr P φ).obj x))) (map_mul (O.map η.op).hom t (O.map γ.op s))).trans (congrArg (fun a => (D.scal c₃ ((O.map η.op t) * a)).obj ((scalarActionRestr P (η ≫ γ)).obj ((scalarActionRestr P φ).obj x))) (O.map_comp_apply γ.op η.op s).symm))))) ≫ (D.mul c₃ r ((O.map η.op t) * (O.map (η ≫ γ).op s))).inv.app ((scalarActionRestr P (η ≫ γ)).obj ((scalarActionRestr P φ).obj x)) ≫ eqToHom (congrArg (fun a => (D.scal c₃ a).obj ((scalarActionRestr P (η ≫ γ)).obj ((scalarActionRestr P φ).obj x))) (mul_assoc r (O.map η.op t) (O.map (η ≫ γ).op s))).symm ≫ (D.scal c₃ (r * O.map η.op t * O.map (η ≫ γ).op s)).map ((P.mapComp φ.op.toLoc (η ≫ γ).op.toLoc).inv.toNatTrans.app x) :=
    (hSassocB).trans ((congrArg ((· ≫ (D.mul c₃ r ((O.map η.op t) * (O.map (η ≫ γ).op s))).inv.app ((scalarActionRestr P (η ≫ γ)).obj ((scalarActionRestr P φ).obj x)) ≫ eqToHom (congrArg (fun a => (D.scal c₃ a).obj ((scalarActionRestr P (η ≫ γ)).obj ((scalarActionRestr P φ).obj x))) (mul_assoc r (O.map η.op t) (O.map (η ≫ γ).op s))).symm ≫ (D.scal c₃ (r * O.map η.op t * O.map (η ≫ γ).op s)).map ((P.mapComp φ.op.toLoc (η ≫ γ).op.toLoc).inv.toNatTrans.app x))) (hSegB)))
  have hSassocC : ((D.scal c₃ (r * O.map η.op (t * O.map γ.op s))).map ((P.mapComp γ.op.toLoc η.op.toLoc).inv.toNatTrans.app ((scalarActionRestr P φ).obj x)) ≫ (D.mul c₃ r (O.map η.op (t * O.map γ.op s))).hom.app ((scalarActionRestr P (η ≫ γ)).obj ((scalarActionRestr P φ).obj x)) ≫ (D.scal c₃ r).map (eqToHom (((congrArg (fun a => (D.scal c₃ a).obj ((scalarActionRestr P (η ≫ γ)).obj ((scalarActionRestr P φ).obj x))) (map_mul (O.map η.op).hom t (O.map γ.op s))).trans (congrArg (fun a => (D.scal c₃ ((O.map η.op t) * a)).obj ((scalarActionRestr P (η ≫ γ)).obj ((scalarActionRestr P φ).obj x))) (O.map_comp_apply γ.op η.op s).symm))))) ≫ (D.mul c₃ r ((O.map η.op t) * (O.map (η ≫ γ).op s))).inv.app ((scalarActionRestr P (η ≫ γ)).obj ((scalarActionRestr P φ).obj x)) ≫ eqToHom (congrArg (fun a => (D.scal c₃ a).obj ((scalarActionRestr P (η ≫ γ)).obj ((scalarActionRestr P φ).obj x))) (mul_assoc r (O.map η.op t) (O.map (η ≫ γ).op s))).symm ≫ (D.scal c₃ (r * O.map η.op t * O.map (η ≫ γ).op s)).map ((P.mapComp φ.op.toLoc (η ≫ γ).op.toLoc).inv.toNatTrans.app x) =
      (D.scal c₃ (r * O.map η.op (t * O.map γ.op s))).map ((P.mapComp γ.op.toLoc η.op.toLoc).inv.toNatTrans.app ((scalarActionRestr P φ).obj x)) ≫ (((D.mul c₃ r (O.map η.op (t * O.map γ.op s))).hom.app ((scalarActionRestr P (η ≫ γ)).obj ((scalarActionRestr P φ).obj x)) ≫ (D.scal c₃ r).map (eqToHom (((congrArg (fun a => (D.scal c₃ a).obj ((scalarActionRestr P (η ≫ γ)).obj ((scalarActionRestr P φ).obj x))) (map_mul (O.map η.op).hom t (O.map γ.op s))).trans (congrArg (fun a => (D.scal c₃ ((O.map η.op t) * a)).obj ((scalarActionRestr P (η ≫ γ)).obj ((scalarActionRestr P φ).obj x))) (O.map_comp_apply γ.op η.op s).symm)))) ≫ (D.mul c₃ r ((O.map η.op t) * (O.map (η ≫ γ).op s))).inv.app ((scalarActionRestr P (η ≫ γ)).obj ((scalarActionRestr P φ).obj x)) ≫ eqToHom (congrArg (fun a => (D.scal c₃ a).obj ((scalarActionRestr P (η ≫ γ)).obj ((scalarActionRestr P φ).obj x))) (mul_assoc r (O.map η.op t) (O.map (η ≫ γ).op s))).symm) ≫ (D.scal c₃ (r * O.map η.op t * O.map (η ≫ γ).op s)).map ((P.mapComp φ.op.toLoc (η ≫ γ).op.toLoc).inv.toNatTrans.app x)) :=
    ((Category.assoc _ _ _)).trans (((congrArg (((D.scal c₃ (r * O.map η.op (t * O.map γ.op s))).map ((P.mapComp γ.op.toLoc η.op.toLoc).inv.toNatTrans.app ((scalarActionRestr P φ).obj x)) ≫ ·)) ((Category.assoc _ _ _).symm))).trans (((congrArg (((D.scal c₃ (r * O.map η.op (t * O.map γ.op s))).map ((P.mapComp γ.op.toLoc η.op.toLoc).inv.toNatTrans.app ((scalarActionRestr P φ).obj x)) ≫ ·)) ((congrArg ((· ≫ (eqToHom (congrArg (fun a => (D.scal c₃ a).obj ((scalarActionRestr P (η ≫ γ)).obj ((scalarActionRestr P φ).obj x))) (mul_assoc r (O.map η.op t) (O.map (η ≫ γ).op s))).symm ≫ (D.scal c₃ (r * O.map η.op t * O.map (η ≫ γ).op s)).map ((P.mapComp φ.op.toLoc (η ≫ γ).op.toLoc).inv.toNatTrans.app x)))) ((Category.assoc _ _ _)))))).trans (((congrArg (((D.scal c₃ (r * O.map η.op (t * O.map γ.op s))).map ((P.mapComp γ.op.toLoc η.op.toLoc).inv.toNatTrans.app ((scalarActionRestr P φ).obj x)) ≫ ·)) ((Category.assoc _ _ _)))).trans (((congrArg (((D.scal c₃ (r * O.map η.op (t * O.map γ.op s))).map ((P.mapComp γ.op.toLoc η.op.toLoc).inv.toNatTrans.app ((scalarActionRestr P φ).obj x)) ≫ ·)) ((congrArg (((D.mul c₃ r (O.map η.op (t * O.map γ.op s))).hom.app ((scalarActionRestr P (η ≫ γ)).obj ((scalarActionRestr P φ).obj x)) ≫ ·)) ((Category.assoc _ _ _)))))).trans (((congrArg (((D.scal c₃ (r * O.map η.op (t * O.map γ.op s))).map ((P.mapComp γ.op.toLoc η.op.toLoc).inv.toNatTrans.app ((scalarActionRestr P φ).obj x)) ≫ ·)) ((congrArg (((D.mul c₃ r (O.map η.op (t * O.map γ.op s))).hom.app ((scalarActionRestr P (η ≫ γ)).obj ((scalarActionRestr P φ).obj x)) ≫ ·)) ((congrArg (((D.scal c₃ r).map (eqToHom (((congrArg (fun a => (D.scal c₃ a).obj ((scalarActionRestr P (η ≫ γ)).obj ((scalarActionRestr P φ).obj x))) (map_mul (O.map η.op).hom t (O.map γ.op s))).trans (congrArg (fun a => (D.scal c₃ ((O.map η.op t) * a)).obj ((scalarActionRestr P (η ≫ γ)).obj ((scalarActionRestr P φ).obj x))) (O.map_comp_apply γ.op η.op s).symm)))) ≫ ·)) ((Category.assoc _ _ _).symm))))))).trans (((congrArg (((D.scal c₃ (r * O.map η.op (t * O.map γ.op s))).map ((P.mapComp γ.op.toLoc η.op.toLoc).inv.toNatTrans.app ((scalarActionRestr P φ).obj x)) ≫ ·)) ((congrArg (((D.mul c₃ r (O.map η.op (t * O.map γ.op s))).hom.app ((scalarActionRestr P (η ≫ γ)).obj ((scalarActionRestr P φ).obj x)) ≫ ·)) ((Category.assoc _ _ _).symm))))).trans ((congrArg (((D.scal c₃ (r * O.map η.op (t * O.map γ.op s))).map ((P.mapComp γ.op.toLoc η.op.toLoc).inv.toNatTrans.app ((scalarActionRestr P φ).obj x)) ≫ ·)) ((Category.assoc _ _ _).symm)))))))))
  have hSegC'' : ((D.scal c₃ (r * O.map η.op (t * O.map γ.op s))).map ((P.mapComp γ.op.toLoc η.op.toLoc).inv.toNatTrans.app ((scalarActionRestr P φ).obj x)) ≫ (D.mul c₃ r (O.map η.op (t * O.map γ.op s))).hom.app ((scalarActionRestr P (η ≫ γ)).obj ((scalarActionRestr P φ).obj x)) ≫ (D.scal c₃ r).map (eqToHom (((congrArg (fun a => (D.scal c₃ a).obj ((scalarActionRestr P (η ≫ γ)).obj ((scalarActionRestr P φ).obj x))) (map_mul (O.map η.op).hom t (O.map γ.op s))).trans (congrArg (fun a => (D.scal c₃ ((O.map η.op t) * a)).obj ((scalarActionRestr P (η ≫ γ)).obj ((scalarActionRestr P φ).obj x))) (O.map_comp_apply γ.op η.op s).symm))))) ≫ (D.mul c₃ r ((O.map η.op t) * (O.map (η ≫ γ).op s))).inv.app ((scalarActionRestr P (η ≫ γ)).obj ((scalarActionRestr P φ).obj x)) ≫ eqToHom (congrArg (fun a => (D.scal c₃ a).obj ((scalarActionRestr P (η ≫ γ)).obj ((scalarActionRestr P φ).obj x))) (mul_assoc r (O.map η.op t) (O.map (η ≫ γ).op s))).symm ≫ (D.scal c₃ (r * O.map η.op t * O.map (η ≫ γ).op s)).map ((P.mapComp φ.op.toLoc (η ≫ γ).op.toLoc).inv.toNatTrans.app x) =
      (D.scal c₃ (r * O.map η.op (t * O.map γ.op s))).map ((P.mapComp γ.op.toLoc η.op.toLoc).inv.toNatTrans.app ((scalarActionRestr P φ).obj x)) ≫ (eqToHom (((congrArg (fun a => (D.scal c₃ (r * a)).obj ((scalarActionRestr P (η ≫ γ)).obj ((scalarActionRestr P φ).obj x))) (map_mul (O.map η.op).hom t (O.map γ.op s))).trans (congrArg (fun a => (D.scal c₃ (r * ((O.map η.op t) * a))).obj ((scalarActionRestr P (η ≫ γ)).obj ((scalarActionRestr P φ).obj x))) (O.map_comp_apply γ.op η.op s).symm)).trans (congrArg (fun a => (D.scal c₃ a).obj ((scalarActionRestr P (η ≫ γ)).obj ((scalarActionRestr P φ).obj x))) (mul_assoc r (O.map η.op t) (O.map (η ≫ γ).op s))).symm) ≫ (D.scal c₃ (r * O.map η.op t * O.map (η ≫ γ).op s)).map ((P.mapComp φ.op.toLoc (η ≫ γ).op.toLoc).inv.toNatTrans.app x)) :=
    (hSassocC).trans ((congrArg (((D.scal c₃ (r * O.map η.op (t * O.map γ.op s))).map ((P.mapComp γ.op.toLoc η.op.toLoc).inv.toNatTrans.app ((scalarActionRestr P φ).obj x)) ≫ ·)) ((congrArg ((· ≫ (D.scal c₃ (r * O.map η.op t * O.map (η ≫ γ).op s)).map ((P.mapComp φ.op.toLoc (η ≫ γ).op.toLoc).inv.toNatTrans.app x))) (hSegC)))))
  refine Eq.trans (congrArg (fun w => (D.scal c₃ (r * O.map η.op (t * O.map γ.op s))).map ((P.mapComp (γ ≫ φ).op.toLoc η.op.toLoc).hom.toNatTrans.app x) ≫ (((D.scal c₃ (r * O.map η.op (t * O.map γ.op s))).map ((scalarActionRestr P η).map ((P.mapComp φ.op.toLoc γ.op.toLoc).hom.toNatTrans.app x)) ≫ (D.mul c₃ r (O.map η.op (t * O.map γ.op s))).hom.app ((scalarActionRestr P η).obj ((scalarActionRestr P γ).obj ((scalarActionRestr P φ).obj x)))) ≫ ((D.scal c₃ r).map (eqToHom (congrArg (fun a => (D.scal c₃ a).obj ((scalarActionRestr P η).obj ((scalarActionRestr P γ).obj ((scalarActionRestr P φ).obj x)))) (map_mul (O.map η.op).hom t (O.map γ.op s)))) ≫ (D.scal c₃ r).map ((D.mul c₃ (O.map η.op t) (O.map η.op (O.map γ.op s))).hom.app ((scalarActionRestr P η).obj ((scalarActionRestr P γ).obj ((scalarActionRestr P φ).obj x)))) ≫ (D.scal c₃ r).map ((D.scal c₃ (O.map η.op t)).map ((D.scal c₃ (O.map η.op (O.map γ.op s))).map ((P.mapComp γ.op.toLoc η.op.toLoc).inv.toNatTrans.app ((scalarActionRestr P φ).obj x)))) ≫ (D.scal c₃ r).map ((D.scal c₃ (O.map η.op t)).map (eqToHom (congrArg (fun a => (D.scal c₃ a).obj ((scalarActionRestr P (η ≫ γ)).obj ((scalarActionRestr P φ).obj x))) (O.map_comp_apply γ.op η.op s)).symm)) ≫ w))) hmulassoc) ?_
  refine Eq.trans (congrArg (fun w => (D.scal c₃ (r * O.map η.op (t * O.map γ.op s))).map ((P.mapComp (γ ≫ φ).op.toLoc η.op.toLoc).hom.toNatTrans.app x) ≫ (((D.scal c₃ (r * O.map η.op (t * O.map γ.op s))).map ((scalarActionRestr P η).map ((P.mapComp φ.op.toLoc γ.op.toLoc).hom.toNatTrans.app x)) ≫ (D.mul c₃ r (O.map η.op (t * O.map γ.op s))).hom.app ((scalarActionRestr P η).obj ((scalarActionRestr P γ).obj ((scalarActionRestr P φ).obj x)))) ≫ w)) hSegA'') ?_
  refine Eq.trans (congrArg ((D.scal c₃ (r * O.map η.op (t * O.map γ.op s))).map ((P.mapComp (γ ≫ φ).op.toLoc η.op.toLoc).hom.toNatTrans.app x) ≫ ·) (Category.assoc _ _ _)) ?_
  refine Eq.trans (congrArg (fun w => (D.scal c₃ (r * O.map η.op (t * O.map γ.op s))).map ((P.mapComp (γ ≫ φ).op.toLoc η.op.toLoc).hom.toNatTrans.app x) ≫ ((D.scal c₃ (r * O.map η.op (t * O.map γ.op s))).map ((scalarActionRestr P η).map ((P.mapComp φ.op.toLoc γ.op.toLoc).hom.toNatTrans.app x)) ≫ w)) hSegB'') ?_
  refine Eq.trans (congrArg (fun w => (D.scal c₃ (r * O.map η.op (t * O.map γ.op s))).map ((P.mapComp (γ ≫ φ).op.toLoc η.op.toLoc).hom.toNatTrans.app x) ≫ ((D.scal c₃ (r * O.map η.op (t * O.map γ.op s))).map ((scalarActionRestr P η).map ((P.mapComp φ.op.toLoc γ.op.toLoc).hom.toNatTrans.app x)) ≫ w)) hSegC'') ?_
  exact hSegD

end ScalarActionDiagramData

end HodgeAtoms.Stack
