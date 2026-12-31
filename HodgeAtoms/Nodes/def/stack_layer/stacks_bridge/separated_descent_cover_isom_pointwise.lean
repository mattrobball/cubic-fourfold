module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.isom_space
public import HodgeAtoms.Nodes.«def».stack_layer.proper_space_hom
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points_public.objOf
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points_public.pointOf
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.api
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points_public.pointOf_restrict
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points_public.pointOf_eq_iff
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points
import HodgeAtoms.Nodes.«def».stack_layer.representation_projection.toBase_app
import HodgeAtoms.Nodes.«def».stack_layer.representation_source_projection.toSource_app
import TauCeti.CategoryTheory.Bicategory.Functor.TwoFiberProduct

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry Limits
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack.StacksBridge

universe u

attribute [local instance] CategoryTheory.uliftCategory

/-- The object of the fibre of `h_S` over `X` corresponding to a morphism `p : X ⟶ S`. -/
@[blueprint "def.stack_layer.stacks_bridge.separated_descent_cover.isom_pointwise_mapObj"]
def mapObj {S X : Scheme.{u}} (p : X ⟶ S) :
    ((schemeStack S).toSchPseudofunctor.obj (.mk (op X))) :=
  ⟨⟨p⟩⟩

/-- The value of `t : h_S ⟶ F` at a composite `g ≫ h` is isomorphic to the pullback along `g`
of its value at `h` (the naturality isomorphism of `t`). -/
@[blueprint "def.stack_layer.stacks_bridge.separated_descent_cover.isom_pointwise_appCompIso"]
noncomputable def appCompIso {F : SchPseudofunctor.{u}} {S : Scheme.{u}}
    (t : (schemeStack S).toSchPseudofunctor.StrongTrans F) {V W : Scheme.{u}} (g : W ⟶ V)
    (h : V ⟶ S) :
    (t.app (.mk (op W))).toFunctor.obj (mapObj (g ≫ h)) ≅
      (F.map g.op.toLoc).toFunctor.obj ((t.app (.mk (op V))).toFunctor.obj (mapObj h)) :=
  (Cat.Hom.toNatIso (t.naturality g.op.toLoc)).app (mapObj h)

/-- Restriction of an isomorphism `α_X(p) ≅ β_X(q)` in a fibre of `G` along `f : Z ⟶ X`:
transport along `f` composed with the naturality isomorphisms of `α` and `β`. -/
@[blueprint "def.stack_layer.stacks_bridge.separated_descent_cover.isom_pointwise_transpIso"]
noncomputable def transpIso {G : SchPseudofunctor.{u}} {S₁ S₂ X Z : Scheme.{u}}
    {α : (schemeStack S₁).toSchPseudofunctor.StrongTrans G}
    {β : (schemeStack S₂).toSchPseudofunctor.StrongTrans G} (f : Z ⟶ X)
    {p : X ⟶ S₁} {q : X ⟶ S₂}
    (i : (α.app (.mk (op X))).toFunctor.obj (mapObj p) ≅
      (β.app (.mk (op X))).toFunctor.obj (mapObj q)) :
    (α.app (.mk (op Z))).toFunctor.obj (mapObj (f ≫ p)) ≅
      (β.app (.mk (op Z))).toFunctor.obj (mapObj (f ≫ q)) :=
  appCompIso α f p ≪≫ (G.map f.op.toLoc).toFunctor.mapIso i ≪≫ (appCompIso β f q).symm

/-- Hom-level form of `transpIso_comp` for isomorphisms between values of two strong
transformations over possibly different base schemes: restricting twice is restricting along
the composite, up to the associativity casts. -/
@[blueprint "def.stack_layer.stacks_bridge.separated_descent_cover.isom_pointwise_transpIso_comp_hom"]
theorem transpIso_comp_hom {G : SchPseudofunctor.{u}} {S₁ S₂ : Scheme.{u}}
    {α : (schemeStack S₁).toSchPseudofunctor.StrongTrans G}
    {β : (schemeStack S₂).toSchPseudofunctor.StrongTrans G} {X Y Z : Scheme.{u}ᵒᵖ}
    (u : X ⟶ Y) (v : Y ⟶ Z) {p₁ : X.unop ⟶ S₁} {p₂ : X.unop ⟶ S₂}
    (i : (α.app ⟨X⟩).toFunctor.obj (mapObj p₁) ≅ (β.app ⟨X⟩).toFunctor.obj (mapObj p₂)) :
    (transpIso (α := α) (β := β) v.unop (transpIso (α := α) (β := β) u.unop i)).hom =
      eqToHom (congrArg (fun q => (α.app ⟨Z⟩).toFunctor.obj (mapObj q))
        (Category.assoc v.unop u.unop p₁)).symm ≫
      (transpIso (α := α) (β := β) (u ≫ v).unop i).hom ≫
        eqToHom (congrArg (fun q => (β.app ⟨Z⟩).toFunctor.obj (mapObj q))
          (Category.assoc v.unop u.unop p₂)) := by
  have hloc : u.toLoc ≫ v.toLoc = (u ≫ v).toLoc := rfl
  have hw := TauCeti.Stack.twoFiberProduct.mapComp_w.{u + 1, u} α β u v (u ≫ v) hloc
    (⟨mapObj p₁, mapObj p₂, i⟩ :
      CategoricalPullback (α.app ⟨X⟩).toFunctor (β.app ⟨X⟩).toFunctor)
  simp only [TauCeti.Stack.twoFiberProduct.mapIso_hom] at hw
  have objEq₁ : ((schemeStack S₁).toSchPseudofunctor.map (u ≫ v).toLoc).toFunctor.obj
        (mapObj p₁) =
      (((schemeStack S₁).toSchPseudofunctor.map u.toLoc ≫
        (schemeStack S₁).toSchPseudofunctor.map v.toLoc)).toFunctor.obj (mapObj p₁) :=
    ULift.ext (Discrete.ext (Category.assoc v.unop u.unop p₁))
  have objEq₂ : ((schemeStack S₂).toSchPseudofunctor.map (u ≫ v).toLoc).toFunctor.obj
        (mapObj p₂) =
      (((schemeStack S₂).toSchPseudofunctor.map u.toLoc ≫
        (schemeStack S₂).toSchPseudofunctor.map v.toLoc)).toFunctor.obj (mapObj p₂) :=
    ULift.ext (Discrete.ext (Category.assoc v.unop u.unop p₂))
  have hφ₁ : (((schemeStack S₁).toSchPseudofunctor.mapComp' u.toLoc v.toLoc (u ≫ v).toLoc
        hloc).hom.toNatTrans.app (mapObj p₁)) = eqToHom objEq₁ := rfl
  have hφ₂ : (((schemeStack S₂).toSchPseudofunctor.mapComp' u.toLoc v.toLoc (u ≫ v).toLoc
        hloc).hom.toNatTrans.app (mapObj p₂)) = eqToHom objEq₂ := rfl
  simp only [hφ₁, hφ₂] at hw
  have hEA : (α.app ⟨Z⟩).toFunctor.map (eqToHom objEq₁) =
      eqToHom (congrArg (fun q => (α.app ⟨Z⟩).toFunctor.obj (mapObj q))
        (Category.assoc v.unop u.unop p₁)) :=
    eqToHom_map _ _
  have hEB : (β.app ⟨Z⟩).toFunctor.map (eqToHom objEq₂) =
      eqToHom (congrArg (fun q => (β.app ⟨Z⟩).toFunctor.obj (mapObj q))
        (Category.assoc v.unop u.unop p₂)) :=
    eqToHom_map _ _
  simp only [hEA, hEB] at hw
  have hcomphom : (transpIso (α := α) (β := β) (u ≫ v).unop i).hom =
      (α.naturality (u ≫ v).toLoc).hom.toNatTrans.app (mapObj p₁) ≫
        (G.map (u ≫ v).toLoc).toFunctor.map i.hom ≫
          (β.naturality (u ≫ v).toLoc).inv.toNatTrans.app (mapObj p₂) := rfl
  have hnesthom : (transpIso (α := α) (β := β) v.unop
        (transpIso (α := α) (β := β) u.unop i)).hom =
      (α.naturality v.toLoc).hom.toNatTrans.app (mapObj (u.unop ≫ p₁)) ≫
        (G.map v.toLoc).toFunctor.map (transpIso (α := α) (β := β) u.unop i).hom ≫
          (β.naturality v.toLoc).inv.toNatTrans.app (mapObj (u.unop ≫ p₂)) := rfl
  have htransphom_u : (transpIso (α := α) (β := β) u.unop i).hom =
      (α.naturality u.toLoc).hom.toNatTrans.app (mapObj p₁) ≫
        (G.map u.toLoc).toFunctor.map i.hom ≫
          (β.naturality u.toLoc).inv.toNatTrans.app (mapObj p₂) := rfl
  rw [hnesthom, hcomphom, htransphom_u]
  have h1 : eqToHom (congrArg (fun q => (α.app ⟨Z⟩).toFunctor.obj (mapObj q))
        (Category.assoc v.unop u.unop p₁)).symm ≫
      eqToHom (congrArg (fun q => (α.app ⟨Z⟩).toFunctor.obj (mapObj q))
        (Category.assoc v.unop u.unop p₁)) = 𝟙 _ := by
    rw [CategoryTheory.eqToHom_trans]
    exact eqToHom_refl _ _
  exact ((congrArg (fun f => eqToHom (congrArg
        (fun q => (α.app ⟨Z⟩).toFunctor.obj (mapObj q))
        (Category.assoc v.unop u.unop p₁)).symm ≫ f) hw.symm).trans
      ((Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ _) h1).trans (Category.id_comp _)))).symm

@[blueprint "def.stack_layer.stacks_bridge.separated_descent_cover.isom_pointwise_cast_iso_congr"]
theorem cast_iso_congr {C : Type*} [Category C] {S : Type*} {A B : S → C}
    {α β : S} (h : α = β) (i : A α ≅ B α) :
    cast (congrArg (fun q => A q ≅ B q) h) i =
      (eqToIso (congrArg A h)).symm ≪≫ i ≪≫ eqToIso (congrArg B h) := by
  cases h
  simp

variable {G : SchPseudofunctor.{u}} {T : Scheme.{u}}
  {a b : (schemeStack T).toSchPseudofunctor.StrongTrans G}

private theorem transpIso_id (X : Scheme.{u}ᵒᵖ) (p : X.unop ⟶ T)
    (i : (a.app ⟨X⟩).toFunctor.obj (mapObj p) ≅
      (b.app ⟨X⟩).toFunctor.obj (mapObj p)) :
    (⟨(𝟙 X).unop ≫ p, transpIso (𝟙 X).unop i⟩ :
      Σ q : X.unop ⟶ T, (a.app ⟨X⟩).toFunctor.obj (mapObj q) ≅
        (b.app ⟨X⟩).toFunctor.obj (mapObj q)) = ⟨p, i⟩ := by
  have hw := TauCeti.Stack.twoFiberProduct.mapId_w.{u + 1, u} a b X
    (⟨mapObj p, mapObj p, i⟩ :
      CategoricalPullback (a.app ⟨X⟩).toFunctor (b.app ⟨X⟩).toFunctor)
  simp only [TauCeti.Stack.twoFiberProduct.mapIso_hom] at hw
  have objEq : ((schemeStack T).toSchPseudofunctor.map (𝟙 X).toLoc).toFunctor.obj
        (mapObj p) = mapObj p :=
    ULift.ext (Discrete.ext (Category.id_comp p))
  have hφ : (((schemeStack T).toSchPseudofunctor.mapId' (𝟙 X).toLoc).hom.toNatTrans.app
        (mapObj p)) = eqToHom objEq := rfl
  simp only [hφ] at hw
  have hEA : (a.app ⟨X⟩).toFunctor.map (eqToHom objEq) =
      eqToHom (congrArg (fun q => (a.app ⟨X⟩).toFunctor.obj (mapObj q))
        (Category.id_comp p)) :=
    eqToHom_map _ _
  have hEB : (b.app ⟨X⟩).toFunctor.map (eqToHom objEq) =
      eqToHom (congrArg (fun q => (b.app ⟨X⟩).toFunctor.obj (mapObj q))
        (Category.id_comp p)) :=
    eqToHom_map _ _
  simp only [hEA, hEB] at hw
  have hcast := cast_iso_congr (A := fun q => (a.app ⟨X⟩).toFunctor.obj (mapObj q))
    (B := fun q => (b.app ⟨X⟩).toFunctor.obj (mapObj q))
    (Category.id_comp p) (transpIso (𝟙 X).unop i)
  have htransphom : (transpIso (α := a) (β := b) (𝟙 X).unop i).hom =
      (a.naturality (𝟙 X).toLoc).hom.toNatTrans.app (mapObj p) ≫
        (G.map (𝟙 X).toLoc).toFunctor.map i.hom ≫
          (b.naturality (𝟙 X).toLoc).inv.toNatTrans.app (mapObj p) := rfl
  refine Sigma.ext (Category.id_comp p) ?_
  show transpIso (α := a) (β := b) (𝟙 X).unop i ≍ i
  refine heq_of_eqRec_eq (congrArg (fun q => (a.app ⟨X⟩).toFunctor.obj (mapObj q) ≅
    (b.app ⟨X⟩).toFunctor.obj (mapObj q)) (Category.id_comp p)) ?_
  show cast (congrArg (fun q => (a.app ⟨X⟩).toFunctor.obj (mapObj q) ≅
      (b.app ⟨X⟩).toFunctor.obj (mapObj q)) (Category.id_comp p))
    (transpIso (α := a) (β := b) (𝟙 X).unop i) = i
  rw [hcast]
  apply Iso.ext
  rw [Iso.trans_hom, Iso.trans_hom, Iso.symm_hom, CategoryTheory.eqToIso.inv,
    CategoryTheory.eqToIso.hom, htransphom]
  have key : eqToHom (congrArg (fun q => (a.app ⟨X⟩).toFunctor.obj (mapObj q))
        (Category.id_comp p)).symm ≫ (transpIso (α := a) (β := b) (𝟙 X).unop i).hom ≫
      eqToHom (congrArg (fun q => (b.app ⟨X⟩).toFunctor.obj (mapObj q))
        (Category.id_comp p)) = i.hom := by
    calc eqToHom (congrArg (fun q => (a.app ⟨X⟩).toFunctor.obj (mapObj q))
          (Category.id_comp p)).symm ≫ (transpIso (α := a) (β := b) (𝟙 X).unop i).hom ≫
        eqToHom (congrArg (fun q => (b.app ⟨X⟩).toFunctor.obj (mapObj q))
          (Category.id_comp p))
      = eqToHom (congrArg (fun q => (a.app ⟨X⟩).toFunctor.obj (mapObj q))
          (Category.id_comp p)).symm ≫
        (((a.naturality (𝟙 X).toLoc).hom.toNatTrans.app (mapObj p) ≫
          (G.map (𝟙 X).toLoc).toFunctor.map i.hom ≫
            (b.naturality (𝟙 X).toLoc).inv.toNatTrans.app (mapObj p)) ≫
        eqToHom (congrArg (fun q => (b.app ⟨X⟩).toFunctor.obj (mapObj q))
          (Category.id_comp p))) := by
          rw [htransphom]
          exact Eq.refl _
      _ = eqToHom (congrArg (fun q => (a.app ⟨X⟩).toFunctor.obj (mapObj q))
          (Category.id_comp p)).symm ≫
        (eqToHom (congrArg (fun q => (a.app ⟨X⟩).toFunctor.obj (mapObj q))
          (Category.id_comp p)) ≫ i.hom) :=
          congrArg (fun f => eqToHom (congrArg
            (fun q => (a.app ⟨X⟩).toFunctor.obj (mapObj q)) (Category.id_comp p)).symm ≫ f)
            hw.symm
      _ = (eqToHom (congrArg (fun q => (a.app ⟨X⟩).toFunctor.obj (mapObj q))
          (Category.id_comp p)).symm ≫
        eqToHom (congrArg (fun q => (a.app ⟨X⟩).toFunctor.obj (mapObj q))
          (Category.id_comp p))) ≫ i.hom := by rw [Category.assoc]
      _ = i.hom := by
          have h1 : eqToHom (congrArg (fun q => (a.app ⟨X⟩).toFunctor.obj (mapObj q))
                (Category.id_comp p)).symm ≫
              eqToHom (congrArg (fun q => (a.app ⟨X⟩).toFunctor.obj (mapObj q))
                (Category.id_comp p)) = 𝟙 _ := by
            rw [CategoryTheory.eqToHom_trans]
            exact eqToHom_refl _ _
          rw [h1, Category.id_comp]
  exact key

private theorem transpIso_comp {X Y Z : Scheme.{u}ᵒᵖ} (u : X ⟶ Y) (v : Y ⟶ Z)
    (p : X.unop ⟶ T)
    (i : (a.app ⟨X⟩).toFunctor.obj (mapObj p) ≅
      (b.app ⟨X⟩).toFunctor.obj (mapObj p)) :
    (⟨(u ≫ v).unop ≫ p, transpIso (α := a) (β := b) (u ≫ v).unop i⟩ :
      Σ q : Z.unop ⟶ T, (a.app ⟨Z⟩).toFunctor.obj (mapObj q) ≅
        (b.app ⟨Z⟩).toFunctor.obj (mapObj q)) =
    ⟨v.unop ≫ (u.unop ≫ p), transpIso (α := a) (β := b) v.unop (transpIso (α := a) (β := b) u.unop i)⟩ := by
  have hloc : u.toLoc ≫ v.toLoc = (u ≫ v).toLoc := rfl
  have hw := TauCeti.Stack.twoFiberProduct.mapComp_w.{u + 1, u} a b u v (u ≫ v) hloc
    (⟨mapObj p, mapObj p, i⟩ :
      CategoricalPullback (a.app ⟨X⟩).toFunctor (b.app ⟨X⟩).toFunctor)
  simp only [TauCeti.Stack.twoFiberProduct.mapIso_hom] at hw
  have objEq : ((schemeStack T).toSchPseudofunctor.map (u ≫ v).toLoc).toFunctor.obj
        (mapObj p) =
      (((schemeStack T).toSchPseudofunctor.map u.toLoc ≫
        (schemeStack T).toSchPseudofunctor.map v.toLoc)).toFunctor.obj (mapObj p) :=
    ULift.ext (Discrete.ext (Category.assoc v.unop u.unop p))
  have hφ : (((schemeStack T).toSchPseudofunctor.mapComp' u.toLoc v.toLoc (u ≫ v).toLoc
        hloc).hom.toNatTrans.app (mapObj p)) = eqToHom objEq := rfl
  simp only [hφ] at hw
  have hEA : (a.app ⟨Z⟩).toFunctor.map (eqToHom objEq) =
      eqToHom (congrArg (fun q => (a.app ⟨Z⟩).toFunctor.obj (mapObj q))
        (Category.assoc v.unop u.unop p)) :=
    eqToHom_map _ _
  have hEB : (b.app ⟨Z⟩).toFunctor.map (eqToHom objEq) =
      eqToHom (congrArg (fun q => (b.app ⟨Z⟩).toFunctor.obj (mapObj q))
        (Category.assoc v.unop u.unop p)) :=
    eqToHom_map _ _
  simp only [hEA, hEB] at hw
  have hcast := cast_iso_congr (A := fun q => (a.app ⟨Z⟩).toFunctor.obj (mapObj q))
    (B := fun q => (b.app ⟨Z⟩).toFunctor.obj (mapObj q))
    (Category.assoc v.unop u.unop p) (transpIso (α := a) (β := b) (u ≫ v).unop i)
  have hcomphom : (transpIso (α := a) (β := b) (u ≫ v).unop i).hom =
      (a.naturality (u ≫ v).toLoc).hom.toNatTrans.app (mapObj p) ≫
        (G.map (u ≫ v).toLoc).toFunctor.map i.hom ≫
          (b.naturality (u ≫ v).toLoc).inv.toNatTrans.app (mapObj p) := rfl
  have hnesthom : (transpIso (α := a) (β := b) v.unop (transpIso (α := a) (β := b) u.unop i)).hom =
      (a.naturality v.toLoc).hom.toNatTrans.app (mapObj (u.unop ≫ p)) ≫
        (G.map v.toLoc).toFunctor.map (transpIso (α := a) (β := b) u.unop i).hom ≫
          (b.naturality v.toLoc).inv.toNatTrans.app (mapObj (u.unop ≫ p)) := rfl
  refine Sigma.ext (Category.assoc v.unop u.unop p) ?_
  show transpIso (α := a) (β := b) (u ≫ v).unop i ≍ transpIso (α := a) (β := b) v.unop (transpIso (α := a) (β := b) u.unop i)
  refine heq_of_eqRec_eq (congrArg (fun q => (a.app ⟨Z⟩).toFunctor.obj (mapObj q) ≅
    (b.app ⟨Z⟩).toFunctor.obj (mapObj q)) (Category.assoc v.unop u.unop p)) ?_
  show cast (congrArg (fun q => (a.app ⟨Z⟩).toFunctor.obj (mapObj q) ≅
      (b.app ⟨Z⟩).toFunctor.obj (mapObj q)) (Category.assoc v.unop u.unop p))
    (transpIso (α := a) (β := b) (u ≫ v).unop i) = transpIso (α := a) (β := b) v.unop (transpIso (α := a) (β := b) u.unop i)
  rw [hcast]
  apply Iso.ext
  rw [Iso.trans_hom, Iso.trans_hom, Iso.symm_hom, CategoryTheory.eqToIso.inv,
    CategoryTheory.eqToIso.hom, hcomphom, hnesthom]
  have htransphom_u : (transpIso (α := a) (β := b) u.unop i).hom =
      (a.naturality u.toLoc).hom.toNatTrans.app (mapObj p) ≫
        (G.map u.toLoc).toFunctor.map i.hom ≫
          (b.naturality u.toLoc).inv.toNatTrans.app (mapObj p) := rfl
  have key : eqToHom (congrArg (fun q => (a.app ⟨Z⟩).toFunctor.obj (mapObj q))
        (Category.assoc v.unop u.unop p)).symm ≫
      ((a.naturality (u ≫ v).toLoc).hom.toNatTrans.app (mapObj p) ≫
        (G.map (u ≫ v).toLoc).toFunctor.map i.hom ≫
          (b.naturality (u ≫ v).toLoc).inv.toNatTrans.app (mapObj p)) ≫
      eqToHom (congrArg (fun q => (b.app ⟨Z⟩).toFunctor.obj (mapObj q))
        (Category.assoc v.unop u.unop p)) =
      (a.naturality v.toLoc).hom.toNatTrans.app (mapObj (u.unop ≫ p)) ≫
        (G.map v.toLoc).toFunctor.map (transpIso (α := a) (β := b) u.unop i).hom ≫
          (b.naturality v.toLoc).inv.toNatTrans.app (mapObj (u.unop ≫ p)) := by
    have h1 : eqToHom (congrArg (fun q => (a.app ⟨Z⟩).toFunctor.obj (mapObj q))
          (Category.assoc v.unop u.unop p)).symm ≫
        eqToHom (congrArg (fun q => (a.app ⟨Z⟩).toFunctor.obj (mapObj q))
          (Category.assoc v.unop u.unop p)) = 𝟙 _ := by
      rw [CategoryTheory.eqToHom_trans]
      exact eqToHom_refl _ _
    exact (congrArg (fun f => eqToHom (congrArg
        (fun q => (a.app ⟨Z⟩).toFunctor.obj (mapObj q))
        (Category.assoc v.unop u.unop p)).symm ≫ f) hw.symm).trans
      ((Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ _) h1).trans (Category.id_comp _)))
  exact key

/-- The value over `X` of the pointwise isomorphism presheaf of `a` and `b`: pairs of a
morphism `X ⟶ T` and an isomorphism in the fibre of `G` over `X` between its values. -/
@[blueprint "def.stack_layer.stacks_bridge.separated_descent_cover.isom_pointwise_obj"]
abbrev isomPointwiseObj (a b : (schemeStack T).toSchPseudofunctor.StrongTrans G)
    (X : Scheme.{u}ᵒᵖ) : Type u :=
  Σ p : X.unop ⟶ T, (a.app ⟨X⟩).toFunctor.obj (mapObj p) ≅
    (b.app ⟨X⟩).toFunctor.obj (mapObj p)

/-- The pointwise isomorphism presheaf of two objects `a`, `b` of `G` over `T`: its value over
`X` is the set of pairs consisting of a morphism `X ⟶ T` and an isomorphism in the fibre of `G`
over `X` between its values under `a` and `b`. -/
@[blueprint "def.stack_layer.stacks_bridge.separated_descent_cover.isom_pointwise"]
noncomputable abbrev isomPointwise (a b : (schemeStack T).toSchPseudofunctor.StrongTrans G) :
    SchemePresheaf.{u} where
  obj := isomPointwiseObj a b
  map f := TypeCat.ofHom fun t =>
    (⟨f.unop ≫ t.1, transpIso f.unop t.2⟩ : isomPointwiseObj a b _)
  map_id X := by
    refine ConcreteCategory.ext_apply fun ⟨p, i⟩ => ?_
    exact transpIso_id X p i
  map_comp u v := by
    refine ConcreteCategory.ext_apply fun ⟨p, i⟩ => ?_
    exact transpIso_comp u v p i

private theorem objOf_fst_eq (R : SpaceRep a b) (X : Scheme.{u}ᵒᵖ) (x : R.space.obj X) :
    (R.objOf x).fst = mapObj (R.toSource.app X x) :=
  ULift.ext (Discrete.ext (R.toSource_app X x).symm)

private theorem objOf_snd_eq (R : SpaceRep a b) (X : Scheme.{u}ᵒᵖ) (x : R.space.obj X) :
    (R.objOf x).snd = mapObj (R.toBase.app X x) :=
  ULift.ext (Discrete.ext (R.toBase_app X x).symm)

@[blueprint "def.stack_layer.stacks_bridge.separated_descent_cover.isom_pointwise_castIso_eq_of_iso"]
private theorem castIso_eq_of_iso {X : Scheme.{u}ᵒᵖ} {p : X.unop ⟶ T}
    {c d : CategoricalPullback (a.app ⟨X⟩).toFunctor (b.app ⟨X⟩).toFunctor}
    (hc1 : c.fst = mapObj p) (hc2 : c.snd = mapObj p)
    (hd1 : d.fst = mapObj p) (hd2 : d.snd = mapObj p) (e : c ≅ d) :
    (eqToIso (congrArg (a.app ⟨X⟩).toFunctor.obj hc1)).symm ≪≫ c.iso ≪≫
        eqToIso (congrArg (b.app ⟨X⟩).toFunctor.obj hc2) =
      (eqToIso (congrArg (a.app ⟨X⟩).toFunctor.obj hd1)).symm ≪≫ d.iso ≪≫
        eqToIso (congrArg (b.app ⟨X⟩).toFunctor.obj hd2) := by
  obtain ⟨x1, y1, e1⟩ := c
  obtain ⟨x2, y2, e2⟩ := d
  cases hc1
  cases hc2
  cases hd1
  cases hd2
  have hfst : e.hom.fst = 𝟙 _ := Discrete.hom_eq
  have hsnd : e.hom.snd = 𝟙 _ := Discrete.hom_eq
  have hw := e.hom.w
  rw [hfst, hsnd] at hw
  apply Iso.ext
  simp only [Iso.trans_hom, Iso.symm_hom, CategoryTheory.eqToIso.inv, CategoryTheory.eqToIso.hom]
  erw [show eqToHom (congrArg (a.app ⟨X⟩).toFunctor.obj (Eq.refl (mapObj p))).symm = 𝟙 _ from
        eqToHom_refl _ _,
    show eqToHom (congrArg (b.app ⟨X⟩).toFunctor.obj (Eq.refl (mapObj p))) = 𝟙 _ from
        eqToHom_refl _ _]
  erw [Category.id_comp, Category.comp_id, Category.id_comp, Category.comp_id]
  erw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id, Category.id_comp, Category.comp_id] at hw
  exact hw.symm

private theorem objOf_pointOf_iso (R : SpaceRep a b) {X : Scheme.{u}ᵒᵖ}
    (c : CategoricalPullback (a.app ⟨X⟩).toFunctor (b.app ⟨X⟩).toFunctor) :
    Nonempty (R.objOf (R.pointOf c) ≅ c) := by
  haveI := R.isEquivalence X
  exact ⟨(R.equiv X).asEquivalence.counitIso.app c⟩

private theorem toSource_eq_toBase_of_iso {R : SpaceRep a b} {X : Scheme.{u}ᵒᵖ}
    {x : R.space.obj X}
    {c : CategoricalPullback (a.app ⟨X⟩).toFunctor (b.app ⟨X⟩).toFunctor} (e : R.objOf x ≅ c)
    (hc : Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj T) X c.fst =
      Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj T) X c.snd) :
    R.toSource.app X x = R.toBase.app X x := by
  calc R.toSource.app X x =
        Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj T) X (R.objOf x).fst :=
      R.toSource_app X x
    _ = Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj T) X c.fst :=
      Pseudofunctor.ofPresheaf.eq_of_hom e.hom.fst
    _ = Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj T) X c.snd := hc
    _ = Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj T) X (R.objOf x).snd :=
      (Pseudofunctor.ofPresheaf.eq_of_hom e.hom.snd).symm
    _ = R.toBase.app X x := (R.toBase_app X x).symm

/-- The forward map from `Isom_T(a, b)` to the pointwise presheaf: a section goes to its
structure morphism and the fibre isomorphism attached by the representing equivalence,
cast along the equality of its two components. -/
@[blueprint "def.stack_layer.stacks_bridge.separated_descent_cover.isom_pointwise_isomPointwiseHom"]
noncomputable def isomPointwiseHom (R : SpaceRep a b) :
    R.isomSpace ⟶ isomPointwise a b where
  app X := by
    refine TypeCat.ofHom fun s => ?_
    refine ⟨R.isomToBase.app X s, ?_⟩
    have hEq : R.toSource.app X ((Limits.equalizer.ι R.toSource R.toBase).app X s) =
        R.toBase.app X ((Limits.equalizer.ι R.toSource R.toBase).app X s) :=
      ConcreteCategory.congr_hom (congrArg (fun η :
          R.isomSpace ⟶ yoneda.obj T => η.app X)
        (Limits.equalizer.condition R.toSource R.toBase)) s
    have hf : (R.objOf ((Limits.equalizer.ι R.toSource R.toBase).app X s)).fst =
        mapObj (R.isomToBase.app X s) := by
      rw [objOf_fst_eq]
      exact congrArg mapObj hEq
    have hs : (R.objOf ((Limits.equalizer.ι R.toSource R.toBase).app X s)).snd =
        mapObj (R.isomToBase.app X s) := by
      rw [objOf_snd_eq]
      exact Eq.refl _
    exact (eqToIso (congrArg (a.app ⟨X⟩).toFunctor.obj hf)).symm ≪≫
      (R.objOf ((Limits.equalizer.ι R.toSource R.toBase).app X s)).iso ≪≫
      eqToIso (congrArg (b.app ⟨X⟩).toFunctor.obj hs)
  naturality X Y u := by
    refine ConcreteCategory.ext_apply fun s => ?_
    set x := (Limits.equalizer.ι R.toSource R.toBase).app X s with hx_def
    have hx' : (Limits.equalizer.ι R.toSource R.toBase).app Y (R.isomSpace.map u s) =
        R.space.map u x :=
      ConcreteCategory.congr_hom ((Limits.equalizer.ι R.toSource R.toBase).naturality u) s
    have ht2 : R.toBase.app Y (R.space.map u x) = u.unop ≫ R.toBase.app X x :=
      ConcreteCategory.congr_hom (R.toBase.naturality u) x
    have hEq_s : R.toSource.app X x = R.toBase.app X x :=
      ConcreteCategory.congr_hom (congrArg (fun η : R.isomSpace ⟶ yoneda.obj T => η.app X)
        (Limits.equalizer.condition R.toSource R.toBase)) s
    have hf_s : (R.objOf x).fst = mapObj (R.isomToBase.app X s) :=
      (objOf_fst_eq R X x).trans (congrArg mapObj hEq_s)
    have hs_s : (R.objOf x).snd = mapObj (R.isomToBase.app X s) :=
      (objOf_snd_eq R X x).trans (congrArg mapObj (Eq.refl _))
    have hfst : R.isomToBase.app Y (R.isomSpace.map u s) = u.unop ≫ R.isomToBase.app X s :=
      calc R.isomToBase.app Y (R.isomSpace.map u s) = R.toBase.app Y (R.space.map u x) :=
            congrArg (R.toBase.app Y) hx'
        _ = u.unop ≫ R.isomToBase.app X s := ht2
    show (⟨R.isomToBase.app Y (R.isomSpace.map u s),
        (eqToIso (congrArg (a.app ⟨Y⟩).toFunctor.obj
          ((objOf_fst_eq R Y ((Limits.equalizer.ι R.toSource R.toBase).app Y
            (R.isomSpace.map u s))).trans
            (congrArg mapObj (ConcreteCategory.congr_hom (congrArg (fun η :
                R.isomSpace ⟶ yoneda.obj T => η.app Y)
              (Limits.equalizer.condition R.toSource R.toBase)) (R.isomSpace.map u s))))).symm ≪≫
          (R.objOf ((Limits.equalizer.ι R.toSource R.toBase).app Y
            (R.isomSpace.map u s))).iso ≪≫
          eqToIso (congrArg (b.app ⟨Y⟩).toFunctor.obj
            ((objOf_snd_eq R Y ((Limits.equalizer.ι R.toSource R.toBase).app Y
              (R.isomSpace.map u s))).trans (congrArg mapObj (Eq.refl _)))))⟩ :
        isomPointwiseObj a b Y) =
      (⟨u.unop ≫ R.isomToBase.app X s,
        transpIso u.unop ((eqToIso (congrArg (a.app ⟨X⟩).toFunctor.obj hf_s)).symm ≪≫
          (R.objOf x).iso ≪≫
          eqToIso (congrArg (b.app ⟨X⟩).toFunctor.obj hs_s))⟩ : isomPointwiseObj a b Y)
    refine Sigma.ext hfst ?_
    refine HEq.trans (cast_heq (congrArg (fun q => (a.app ⟨Y⟩).toFunctor.obj (mapObj q) ≅
      (b.app ⟨Y⟩).toFunctor.obj (mapObj q)) hfst) _).symm (heq_of_eq ?_)
    have hd1 : ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} a b u).obj (R.objOf x)).fst =
        mapObj (R.isomToBase.app Y (R.isomSpace.map u s)) :=
      (TauCeti.Stack.twoFiberProduct.map_obj_fst.{u + 1, u} a b u (R.objOf x)).trans
        ((congrArg (((schemeStack T).toSchPseudofunctor.map u.toLoc).toFunctor.obj) hf_s).trans
          (congrArg mapObj hfst.symm))
    have hd2 : ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} a b u).obj (R.objOf x)).snd =
        mapObj (R.isomToBase.app Y (R.isomSpace.map u s)) :=
      (TauCeti.Stack.twoFiberProduct.map_obj_snd.{u + 1, u} a b u (R.objOf x)).trans
        ((congrArg (((schemeStack T).toSchPseudofunctor.map u.toLoc).toFunctor.obj) hs_s).trans
          (congrArg mapObj hfst.symm))
    have e' : R.objOf ((Limits.equalizer.ι R.toSource R.toBase).app Y (R.isomSpace.map u s)) ≅
        (TauCeti.Stack.twoFiberProduct.map.{u + 1, u} a b u).obj (R.objOf x) :=
      hx' ▸ (R.naturality u).app ⟨⟨x⟩⟩
    have hf_map : (R.objOf ((Limits.equalizer.ι R.toSource R.toBase).app Y
          (R.isomSpace.map u s))).fst =
        mapObj (R.isomToBase.app Y (R.isomSpace.map u s)) :=
      (objOf_fst_eq R Y ((Limits.equalizer.ι R.toSource R.toBase).app Y
          (R.isomSpace.map u s))).trans
        (congrArg mapObj (ConcreteCategory.congr_hom (congrArg (fun η :
            R.isomSpace ⟶ yoneda.obj T => η.app Y)
          (Limits.equalizer.condition R.toSource R.toBase)) (R.isomSpace.map u s)))
    have hs_map : (R.objOf ((Limits.equalizer.ι R.toSource R.toBase).app Y
          (R.isomSpace.map u s))).snd =
        mapObj (R.isomToBase.app Y (R.isomSpace.map u s)) :=
      (objOf_snd_eq R Y ((Limits.equalizer.ι R.toSource R.toBase).app Y
          (R.isomSpace.map u s))).trans (congrArg mapObj (Eq.refl _))
    have hcast := castIso_eq_of_iso hf_map hs_map hd1 hd2 e'
    have hnatA : eqToHom (congrArg
          (((schemeStack T).toSchPseudofunctor.map u.toLoc ≫ a.app ⟨Y⟩).toFunctor.obj) hf_s) ≫
        ((Cat.Hom.toNatIso (a.naturality u.toLoc)).app
          (mapObj (R.isomToBase.app X s))).hom =
      ((Cat.Hom.toNatIso (a.naturality u.toLoc)).app (R.objOf x).fst).hom ≫
        eqToHom (congrArg ((a.app ⟨X⟩ ≫ G.map u.toLoc).toFunctor.obj) hf_s) :=
      Eq.rec (motive := fun o (h : mapObj (R.isomToBase.app X s) = o) =>
        eqToHom (congrArg
          (((schemeStack T).toSchPseudofunctor.map u.toLoc ≫ a.app ⟨Y⟩).toFunctor.obj) h.symm) ≫
          ((Cat.Hom.toNatIso (a.naturality u.toLoc)).app
            (mapObj (R.isomToBase.app X s))).hom =
        ((Cat.Hom.toNatIso (a.naturality u.toLoc)).app o).hom ≫
          eqToHom (congrArg ((a.app ⟨X⟩ ≫ G.map u.toLoc).toFunctor.obj) h.symm)) (by
          show eqToHom (congrArg
            (((schemeStack T).toSchPseudofunctor.map u.toLoc ≫ a.app ⟨Y⟩).toFunctor.obj)
            (Eq.refl (mapObj (R.isomToBase.app X s)))) ≫
          ((Cat.Hom.toNatIso (a.naturality u.toLoc)).app
            (mapObj (R.isomToBase.app X s))).hom =
        ((Cat.Hom.toNatIso (a.naturality u.toLoc)).app
          (mapObj (R.isomToBase.app X s))).hom ≫
          eqToHom (congrArg ((a.app ⟨X⟩ ≫ G.map u.toLoc).toFunctor.obj)
            (Eq.refl (mapObj (R.isomToBase.app X s))))
          erw [show eqToHom (congrArg
            (((schemeStack T).toSchPseudofunctor.map u.toLoc ≫ a.app ⟨Y⟩).toFunctor.obj)
            (Eq.refl (mapObj (R.isomToBase.app X s)))) = 𝟙 _ from eqToHom_refl _ _,
          show eqToHom (congrArg ((a.app ⟨X⟩ ≫ G.map u.toLoc).toFunctor.obj)
            (Eq.refl (mapObj (R.isomToBase.app X s)))) = 𝟙 _ from eqToHom_refl _ _,
          Category.id_comp, Category.comp_id]) hf_s.symm
    have hnatB : eqToHom (congrArg ((b.app ⟨X⟩ ≫ G.map u.toLoc).toFunctor.obj) hs_s) ≫
        ((Cat.Hom.toNatIso (b.naturality u.toLoc)).app
          (mapObj (R.isomToBase.app X s))).inv =
      ((Cat.Hom.toNatIso (b.naturality u.toLoc)).app (R.objOf x).snd).inv ≫
        eqToHom (congrArg
          (((schemeStack T).toSchPseudofunctor.map u.toLoc ≫ b.app ⟨Y⟩).toFunctor.obj) hs_s) :=
      Eq.rec (motive := fun o (h : mapObj (R.isomToBase.app X s) = o) =>
        eqToHom (congrArg ((b.app ⟨X⟩ ≫ G.map u.toLoc).toFunctor.obj) h.symm) ≫
          ((Cat.Hom.toNatIso (b.naturality u.toLoc)).app
            (mapObj (R.isomToBase.app X s))).inv =
        ((Cat.Hom.toNatIso (b.naturality u.toLoc)).app o).inv ≫
          eqToHom (congrArg
            (((schemeStack T).toSchPseudofunctor.map u.toLoc ≫ b.app ⟨Y⟩).toFunctor.obj) h.symm)) (by
          show eqToHom (congrArg ((b.app ⟨X⟩ ≫ G.map u.toLoc).toFunctor.obj)
            (Eq.refl (mapObj (R.isomToBase.app X s)))) ≫
          ((Cat.Hom.toNatIso (b.naturality u.toLoc)).app
            (mapObj (R.isomToBase.app X s))).inv =
        ((Cat.Hom.toNatIso (b.naturality u.toLoc)).app
          (mapObj (R.isomToBase.app X s))).inv ≫
          eqToHom (congrArg
            (((schemeStack T).toSchPseudofunctor.map u.toLoc ≫ b.app ⟨Y⟩).toFunctor.obj)
            (Eq.refl (mapObj (R.isomToBase.app X s))))
          erw [show eqToHom (congrArg ((b.app ⟨X⟩ ≫ G.map u.toLoc).toFunctor.obj)
            (Eq.refl (mapObj (R.isomToBase.app X s)))) = 𝟙 _ from eqToHom_refl _ _,
          show eqToHom (congrArg
            (((schemeStack T).toSchPseudofunctor.map u.toLoc ≫ b.app ⟨Y⟩).toFunctor.obj)
            (Eq.refl (mapObj (R.isomToBase.app X s)))) = 𝟙 _ from eqToHom_refl _ _,
          Category.id_comp, Category.comp_id]) hs_s.symm
    have hnatA2 : ∀ {Z : G.obj ⟨Y⟩}
        (f : ((a.app ⟨X⟩ ≫ G.map u.toLoc).toFunctor.obj
          (mapObj (R.isomToBase.app X s))) ⟶ Z),
        eqToHom (congrArg
          (((schemeStack T).toSchPseudofunctor.map u.toLoc ≫ a.app ⟨Y⟩).toFunctor.obj) hf_s) ≫
        ((Cat.Hom.toNatIso (a.naturality u.toLoc)).app
          (mapObj (R.isomToBase.app X s))).hom ≫ f =
        ((Cat.Hom.toNatIso (a.naturality u.toLoc)).app (R.objOf x).fst).hom ≫
        eqToHom (congrArg ((a.app ⟨X⟩ ≫ G.map u.toLoc).toFunctor.obj) hf_s) ≫ f := by
      intro Z f
      rw [← Category.assoc, hnatA, Category.assoc]
    have hnatB2 : ∀ {Z : G.obj ⟨Y⟩}
        (f : (((schemeStack T).toSchPseudofunctor.map u.toLoc ≫ b.app ⟨Y⟩).toFunctor.obj
          (mapObj (R.isomToBase.app X s))) ⟶ Z),
        eqToHom (congrArg ((b.app ⟨X⟩ ≫ G.map u.toLoc).toFunctor.obj) hs_s) ≫
        ((Cat.Hom.toNatIso (b.naturality u.toLoc)).app
          (mapObj (R.isomToBase.app X s))).inv ≫ f =
        ((Cat.Hom.toNatIso (b.naturality u.toLoc)).app (R.objOf x).snd).inv ≫
        eqToHom (congrArg
          (((schemeStack T).toSchPseudofunctor.map u.toLoc ≫ b.app ⟨Y⟩).toFunctor.obj) hs_s) ≫ f := by
      intro Z f
      rw [← Category.assoc, hnatB, Category.assoc]
    have hEqSelf2 : ∀ {C : Type (u + 1)} [Category.{u} C] {Y : C} (p : Y = Y), eqToHom p = 𝟙 Y :=
      fun p => eqToHom_refl _ _
    have hcancel2 : ∀ {Z : G.obj ⟨Y⟩}
        (f : (G.map u.toLoc).toFunctor.obj ((a.app ⟨X⟩).toFunctor.obj (R.objOf x).fst) ⟶ Z),
        eqToHom (congrArg ((a.app ⟨X⟩ ≫ G.map u.toLoc).toFunctor.obj) hf_s) ≫
        eqToHom (congrArg (G.map u.toLoc).toFunctor.obj
          (congrArg (a.app ⟨X⟩).toFunctor.obj hf_s).symm) ≫ f = f := by
      intro Z f
      erw [← Category.assoc (eqToHom (congrArg ((a.app ⟨X⟩ ≫ G.map u.toLoc).toFunctor.obj) hf_s))
        (eqToHom (congrArg (G.map u.toLoc).toFunctor.obj
          (congrArg (a.app ⟨X⟩).toFunctor.obj hf_s).symm)) f, eqToHom_trans]
      exact (congrArg (· ≫ f) (hEqSelf2 (Y :=
        ((a.app ⟨X⟩ ≫ G.map u.toLoc).toFunctor.obj (R.objOf x).fst))
        ((congrArg ((a.app ⟨X⟩ ≫ G.map u.toLoc).toFunctor.obj) hf_s).trans
          (congrArg (G.map u.toLoc).toFunctor.obj
            (congrArg (a.app ⟨X⟩).toFunctor.obj hf_s).symm)))).trans (Category.id_comp f)
    have hmerge1 : eqToHom (congrArg (fun q => (a.app ⟨Y⟩).toFunctor.obj (mapObj q)) hfst.symm).symm ≫
          eqToHom (congrArg
            (((schemeStack T).toSchPseudofunctor.map u.toLoc ≫ a.app ⟨Y⟩).toFunctor.obj) hf_s).symm =
        eqToHom (congrArg (a.app ⟨Y⟩).toFunctor.obj hd1).symm :=
      (eqToHom_trans _ _).trans (by exact Eq.refl _)
    have hmerge2 : eqToHom (congrArg
          (((schemeStack T).toSchPseudofunctor.map u.toLoc ≫ b.app ⟨Y⟩).toFunctor.obj) hs_s) ≫
          eqToHom (congrArg (fun q => (b.app ⟨Y⟩).toFunctor.obj (mapObj q)) hfst.symm) =
        eqToHom (congrArg (b.app ⟨Y⟩).toFunctor.obj hd2) :=
      (eqToHom_trans _ _).trans (by exact Eq.refl _)
    have htranscast : cast (congrArg (fun q => (a.app ⟨Y⟩).toFunctor.obj (mapObj q) ≅
          (b.app ⟨Y⟩).toFunctor.obj (mapObj q)) hfst.symm)
        (transpIso u.unop ((eqToIso (congrArg (a.app ⟨X⟩).toFunctor.obj hf_s)).symm ≪≫
          (R.objOf x).iso ≪≫ eqToIso (congrArg (b.app ⟨X⟩).toFunctor.obj hs_s))) =
        (eqToIso (congrArg (a.app ⟨Y⟩).toFunctor.obj hd1)).symm ≪≫
          ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} a b u).obj (R.objOf x)).iso ≪≫
          eqToIso (congrArg (b.app ⟨Y⟩).toFunctor.obj hd2) := by
      rw [cast_iso_congr]
      apply Iso.ext
      have hEqSelf : ∀ {C : Type (u + 1)} [Category.{u} C] {Y : C} (p : Y = Y), eqToHom p = 𝟙 Y :=
        fun p => eqToHom_refl _ _
      simp only [Iso.trans_hom, Iso.symm_hom, CategoryTheory.eqToIso.inv, CategoryTheory.eqToIso.hom,
        TauCeti.Stack.twoFiberProduct.mapIso_hom]
      have hnatA' : ((Cat.Hom.toNatIso (a.naturality u.toLoc)).app
            (mapObj (R.isomToBase.app X s))).hom =
          eqToHom (congrArg
            (((schemeStack T).toSchPseudofunctor.map u.toLoc ≫ a.app ⟨Y⟩).toFunctor.obj)
            hf_s).symm ≫
          ((Cat.Hom.toNatIso (a.naturality u.toLoc)).app (R.objOf x).fst).hom ≫
          eqToHom (congrArg ((a.app ⟨X⟩ ≫ G.map u.toLoc).toFunctor.obj) hf_s) := by
        have h2 : ((Cat.Hom.toNatIso (a.naturality u.toLoc)).app
              (mapObj (R.isomToBase.app X s))).hom =
            eqToHom (congrArg
              (((schemeStack T).toSchPseudofunctor.map u.toLoc ≫ a.app ⟨Y⟩).toFunctor.obj)
              hf_s).symm ≫
            (eqToHom (congrArg
              (((schemeStack T).toSchPseudofunctor.map u.toLoc ≫ a.app ⟨Y⟩).toFunctor.obj)
              hf_s) ≫
              ((Cat.Hom.toNatIso (a.naturality u.toLoc)).app
                (mapObj (R.isomToBase.app X s))).hom) := by
          rw [← Category.assoc, eqToHom_trans]
          exact ((congrArg (· ≫ _) (hEqSelf _)).trans (Category.id_comp _)).symm
        rw [h2, hnatA]
      calc eqToHom (congrArg (fun q => (a.app ⟨Y⟩).toFunctor.obj (mapObj q)) hfst.symm).symm ≫
            (transpIso u.unop ((eqToIso (congrArg (a.app ⟨X⟩).toFunctor.obj hf_s)).symm ≪≫
              (R.objOf x).iso ≪≫ eqToIso (congrArg (b.app ⟨X⟩).toFunctor.obj hs_s))).hom ≫
            eqToHom (congrArg (fun q => (b.app ⟨Y⟩).toFunctor.obj (mapObj q)) hfst.symm)
          = eqToHom (congrArg (fun q => (a.app ⟨Y⟩).toFunctor.obj (mapObj q)) hfst.symm).symm ≫
            eqToHom (congrArg
              (((schemeStack T).toSchPseudofunctor.map u.toLoc ≫ a.app ⟨Y⟩).toFunctor.obj) hf_s).symm ≫
            ((Cat.Hom.toNatIso (a.naturality u.toLoc)).app (R.objOf x).fst).hom ≫
            eqToHom (congrArg ((a.app ⟨X⟩ ≫ G.map u.toLoc).toFunctor.obj) hf_s) ≫
            eqToHom (congrArg (G.map u.toLoc).toFunctor.obj
              (congrArg (a.app ⟨X⟩).toFunctor.obj hf_s).symm) ≫
            (G.map u.toLoc).toFunctor.map (R.objOf x).iso.hom ≫
            eqToHom (congrArg (G.map u.toLoc).toFunctor.obj
              (congrArg (b.app ⟨X⟩).toFunctor.obj hs_s)) ≫
            ((Cat.Hom.toNatIso (b.naturality u.toLoc)).app
              (mapObj (R.isomToBase.app X s))).inv ≫
            eqToHom (congrArg (fun q => (b.app ⟨Y⟩).toFunctor.obj (mapObj q)) hfst.symm) := by
            simp only [transpIso, appCompIso]
            erw [Iso.trans_hom, Iso.trans_hom]
            simp only [Iso.trans_hom, Iso.symm_hom, CategoryTheory.eqToIso.inv, CategoryTheory.eqToIso.hom,
              CategoryTheory.Functor.map_comp, CategoryTheory.Functor.mapIso_hom, eqToHom_map,
              Category.assoc]
            erw [hnatA']
            erw [Category.assoc, Category.assoc]
            exact Eq.refl _
        _ = eqToHom (congrArg (fun q => (a.app ⟨Y⟩).toFunctor.obj (mapObj q)) hfst.symm).symm ≫
            eqToHom (congrArg
              (((schemeStack T).toSchPseudofunctor.map u.toLoc ≫ a.app ⟨Y⟩).toFunctor.obj) hf_s).symm ≫
            ((Cat.Hom.toNatIso (a.naturality u.toLoc)).app (R.objOf x).fst).hom ≫
            (G.map u.toLoc).toFunctor.map (R.objOf x).iso.hom ≫
            eqToHom (congrArg (G.map u.toLoc).toFunctor.obj
              (congrArg (b.app ⟨X⟩).toFunctor.obj hs_s)) ≫
            ((Cat.Hom.toNatIso (b.naturality u.toLoc)).app
              (mapObj (R.isomToBase.app X s))).inv ≫
            eqToHom (congrArg (fun q => (b.app ⟨Y⟩).toFunctor.obj (mapObj q)) hfst.symm) :=
          congrArg (fun f => eqToHom (congrArg
              (fun q => (a.app ⟨Y⟩).toFunctor.obj (mapObj q)) hfst.symm).symm ≫
            eqToHom (congrArg
              (((schemeStack T).toSchPseudofunctor.map u.toLoc ≫ a.app ⟨Y⟩).toFunctor.obj) hf_s).symm ≫
            ((Cat.Hom.toNatIso (a.naturality u.toLoc)).app (R.objOf x).fst).hom ≫ f)
            (hcancel2 ((G.map u.toLoc).toFunctor.map (R.objOf x).iso.hom ≫
              eqToHom (congrArg (G.map u.toLoc).toFunctor.obj
                (congrArg (b.app ⟨X⟩).toFunctor.obj hs_s)) ≫
              ((Cat.Hom.toNatIso (b.naturality u.toLoc)).app
                (mapObj (R.isomToBase.app X s))).inv ≫
              eqToHom (congrArg (fun q => (b.app ⟨Y⟩).toFunctor.obj (mapObj q)) hfst.symm)))
        _ = eqToHom (congrArg (fun q => (a.app ⟨Y⟩).toFunctor.obj (mapObj q)) hfst.symm).symm ≫
            eqToHom (congrArg
              (((schemeStack T).toSchPseudofunctor.map u.toLoc ≫ a.app ⟨Y⟩).toFunctor.obj) hf_s).symm ≫
            ((Cat.Hom.toNatIso (a.naturality u.toLoc)).app (R.objOf x).fst).hom ≫
            (G.map u.toLoc).toFunctor.map (R.objOf x).iso.hom ≫
            ((Cat.Hom.toNatIso (b.naturality u.toLoc)).app (R.objOf x).snd).inv ≫
            eqToHom (congrArg
              (((schemeStack T).toSchPseudofunctor.map u.toLoc ≫ b.app ⟨Y⟩).toFunctor.obj) hs_s) ≫
            eqToHom (congrArg (fun q => (b.app ⟨Y⟩).toFunctor.obj (mapObj q)) hfst.symm) := by
          rw [← Category.assoc (eqToHom (congrArg (G.map u.toLoc).toFunctor.obj
                (congrArg (b.app ⟨X⟩).toFunctor.obj hs_s)))
              ((Cat.Hom.toNatIso (b.naturality u.toLoc)).app (mapObj (R.isomToBase.app X s))).inv
              (eqToHom (congrArg (fun q => (b.app ⟨Y⟩).toFunctor.obj (mapObj q)) hfst.symm)),
            ← Category.assoc ((Cat.Hom.toNatIso (b.naturality u.toLoc)).app (R.objOf x).snd).inv
              (eqToHom (congrArg
                (((schemeStack T).toSchPseudofunctor.map u.toLoc ≫ b.app ⟨Y⟩).toFunctor.obj) hs_s))
              (eqToHom (congrArg (fun q => (b.app ⟨Y⟩).toFunctor.obj (mapObj q)) hfst.symm))]
          exact congrArg (fun f => eqToHom (congrArg
              (fun q => (a.app ⟨Y⟩).toFunctor.obj (mapObj q)) hfst.symm).symm ≫
            eqToHom (congrArg
              (((schemeStack T).toSchPseudofunctor.map u.toLoc ≫ a.app ⟨Y⟩).toFunctor.obj) hf_s).symm ≫
            ((Cat.Hom.toNatIso (a.naturality u.toLoc)).app (R.objOf x).fst).hom ≫
            (G.map u.toLoc).toFunctor.map (R.objOf x).iso.hom ≫ f ≫
            eqToHom (congrArg (fun q => (b.app ⟨Y⟩).toFunctor.obj (mapObj q)) hfst.symm)) hnatB
        _ = ((eqToIso (congrArg (a.app ⟨Y⟩).toFunctor.obj hd1)).symm ≪≫
            ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} a b u).obj (R.objOf x)).iso ≪≫
            eqToIso (congrArg (b.app ⟨Y⟩).toFunctor.obj hd2)).hom := by
          rw [← Category.assoc, hmerge1, hmerge2]
          erw [show ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} a b u).obj (R.objOf x)).iso =
              TauCeti.Stack.twoFiberProduct.mapIso.{u + 1, u} a b u (R.objOf x) from rfl,
            Iso.trans_hom, Iso.trans_hom, Iso.trans_hom, Iso.trans_hom]
          erw [CategoryTheory.Functor.mapIso_hom]
          simp only [Iso.trans_hom, Iso.symm_hom, CategoryTheory.eqToIso.inv, CategoryTheory.eqToIso.hom,
            TauCeti.Stack.twoFiberProduct.mapIso_hom]
          erw [Category.assoc (((Cat.Hom.toNatIso (a.naturality u.toLoc)).app (R.objOf x).fst).hom)
            ((G.map u.toLoc).toFunctor.map (R.objOf x).iso.hom ≫
              (((Cat.Hom.toNatIso (b.naturality u.toLoc)).app (R.objOf x).snd).inv))
            (eqToHom (congrArg (b.app ⟨Y⟩).toFunctor.obj hd2)),
            Category.assoc ((G.map u.toLoc).toFunctor.map (R.objOf x).iso.hom)
            (((Cat.Hom.toNatIso (b.naturality u.toLoc)).app (R.objOf x).snd).inv)
            (eqToHom (congrArg (b.app ⟨Y⟩).toFunctor.obj hd2))]
          exact Eq.refl _
      exact congrArg mapObj hfst.symm
    apply Iso.ext
    rw [cast_iso_congr]
    have hEqSelf : ∀ {C : Type (u + 1)} [Category.{u} C] {Y : C} (p : Y = Y), eqToHom p = 𝟙 Y :=
      fun p => eqToHom_refl _ _
    have h1 := congrArg Iso.hom htranscast
    rw [cast_iso_congr] at h1
    erw [hcast]
    simp only [Iso.trans_hom, Iso.symm_hom, CategoryTheory.eqToIso.inv, CategoryTheory.eqToIso.hom] at h1 ⊢
    rw [← h1]
    simp only [← Category.assoc, eqToHom_trans, hEqSelf, Category.id_comp, Category.comp_id]
    all_goals
      first
        | rw [Category.assoc, eqToHom_trans, hEqSelf, Category.comp_id]
        | exact congrArg mapObj hfst.symm
        | exact congrArg mapObj hfst

/-- The forward pointwise map evaluates the representing isomorphism at the common
base point, after transport along the two component equalities. -/
theorem isomPointwiseHom_app (R : SpaceRep a b) (X : Scheme.{u}ᵒᵖ)
    (s : R.isomSpace.obj X) {p : X.unop ⟶ T} (hp : R.isomToBase.app X s = p)
    (hf : (R.objOf ((Limits.equalizer.ι R.toSource R.toBase).app X s)).fst = mapObj p)
    (hs : (R.objOf ((Limits.equalizer.ι R.toSource R.toBase).app X s)).snd = mapObj p) :
    (isomPointwiseHom R).app X s =
      (⟨p, (eqToIso (congrArg (a.app ⟨X⟩).toFunctor.obj hf)).symm ≪≫
        (R.objOf ((Limits.equalizer.ι R.toSource R.toBase).app X s)).iso ≪≫
        eqToIso (congrArg (b.app ⟨X⟩).toFunctor.obj hs)⟩ : (isomPointwise a b).obj X) := by
  subst p
  unfold isomPointwiseHom
  rfl

/-- The map from the pointwise presheaf to the representing space: a pair `(p, i)` goes to
the point attached to the pullback object `(p, p, i)`. -/
@[blueprint "_private.HodgeAtoms.Nodes.def.stack_layer.stacks_bridge.separated_descent_cover_isom_pointwise.0.HodgeAtoms.Stack.StacksBridge.ptToSpace"]
private noncomputable def ptToSpace (R : SpaceRep a b) :
    isomPointwise a b ⟶ R.space where
  app X := TypeCat.ofHom fun t => R.pointOf ⟨mapObj t.1, mapObj t.1, t.2⟩
  naturality X Y u := by
    refine ConcreteCategory.ext_apply fun ⟨p, i⟩ => ?_
    exact R.pointOf_restrict u ⟨mapObj p, mapObj p, i⟩

/-- The inverse map from the pointwise presheaf to `Isom_T(a, b)`, by the equalizer universal
property. -/
@[blueprint "def.stack_layer.stacks_bridge.separated_descent_cover.isom_pointwise_isomPointwiseInv"]
noncomputable def isomPointwiseInv (R : SpaceRep a b) :
    isomPointwise a b ⟶ R.isomSpace :=
  Limits.equalizer.lift (ptToSpace R) (by
    apply CategoryTheory.NatTrans.ext
    funext X
    refine ConcreteCategory.ext_apply fun ⟨p, i⟩ => ?_
    obtain ⟨e⟩ := objOf_pointOf_iso R ⟨mapObj p, mapObj p, i⟩
    exact toSource_eq_toBase_of_iso e rfl)

/-- The equalizer inclusion sends the inverse image of a pointwise pair to its
point in the representing space. -/
theorem isomPointwiseInv_ι_app (R : SpaceRep a b) (X : Scheme.{u}ᵒᵖ)
    (t : (isomPointwise a b).obj X) :
    (Limits.equalizer.ι R.toSource R.toBase).app X ((isomPointwiseInv R).app X t) =
      R.pointOf ⟨mapObj t.1, mapObj t.1, t.2⟩ := by
  have h := Limits.equalizer.lift_ι (f := R.toSource) (g := R.toBase) (ptToSpace R) (by
    apply CategoryTheory.NatTrans.ext
    funext X
    refine ConcreteCategory.ext_apply fun ⟨p, i⟩ => ?_
    obtain ⟨e⟩ := objOf_pointOf_iso R ⟨mapObj p, mapObj p, i⟩
    exact toSource_eq_toBase_of_iso e rfl)
  exact ConcreteCategory.congr_hom (congrArg
    (fun η : isomPointwise a b ⟶ R.space => η.app X) h) t

/-- The inverse pointwise map preserves the morphism to the base scheme. -/
theorem isomPointwiseInv_toBase_app (R : SpaceRep a b) (X : Scheme.{u}ᵒᵖ)
    (p : X.unop ⟶ T)
    (i : (a.app ⟨X⟩).toFunctor.obj (mapObj p) ≅ (b.app ⟨X⟩).toFunctor.obj (mapObj p)) :
    R.isomToBase.app X ((isomPointwiseInv R).app X (⟨p, i⟩ : (isomPointwise a b).obj X)) =
      p := by
  show R.toBase.app X ((Limits.equalizer.ι R.toSource R.toBase).app X
    ((isomPointwiseInv R).app X (⟨p, i⟩ : (isomPointwise a b).obj X))) = p
  rw [isomPointwiseInv_ι_app]
  obtain ⟨e⟩ := objOf_pointOf_iso R ⟨mapObj p, mapObj p, i⟩
  exact (R.toBase_app X _).trans (Pseudofunctor.ofPresheaf.eq_of_hom e.hom.snd)

/-- The isomorphism presheaf `Isom_T(a, b)` of a representation is isomorphic over `h_T` to the
pointwise presheaf of fibre isomorphisms: a section over `X` is a morphism `X ⟶ T` together
with the isomorphism in the fibre over `X` attached by the representing equivalence. -/
@[blueprint "def.stack_layer.stacks_bridge.separated_descent_cover.isom_pointwise_iso"]
theorem isomSpace_iso_isomPointwise (R : SpaceRep a b) :
    ∃ iso : R.isomSpace ≅ isomPointwise a b,
      (∀ (X : Scheme.{u}ᵒᵖ) (s : R.isomSpace.obj X),
        ∃ i, iso.hom.app X s = (⟨R.isomToBase.app X s, i⟩ : (isomPointwise a b).obj X)) ∧
      (∀ (X : Scheme.{u}ᵒᵖ) (p : X.unop ⟶ T)
        (i : (a.app ⟨X⟩).toFunctor.obj (mapObj p) ≅
          (b.app ⟨X⟩).toFunctor.obj (mapObj p)),
        R.isomToBase.app X (iso.inv.app X (⟨p, i⟩ : (isomPointwise a b).obj X)) = p) := by
  have hEqSelf : ∀ {C : Type (u + 1)} [Category.{u} C] {Y : C} (p : Y = Y), eqToHom p = 𝟙 Y :=
    fun p => eqToHom_refl _ _
  have hbase : ∀ (X : Scheme.{u}ᵒᵖ) (p : X.unop ⟶ T)
      (i : (a.app ⟨X⟩).toFunctor.obj (mapObj p) ≅ (b.app ⟨X⟩).toFunctor.obj (mapObj p)),
      R.toBase.app X (R.pointOf ⟨mapObj p, mapObj p, i⟩) = p ∧
        (R.objOf (R.pointOf ⟨mapObj p, mapObj p, i⟩)).fst = mapObj p ∧
        (R.objOf (R.pointOf ⟨mapObj p, mapObj p, i⟩)).snd = mapObj p := by
    intro X p i
    obtain ⟨e⟩ := objOf_pointOf_iso R ⟨mapObj p, mapObj p, i⟩
    have hb : R.toBase.app X (R.pointOf ⟨mapObj p, mapObj p, i⟩) = p :=
      calc R.toBase.app X (R.pointOf ⟨mapObj p, mapObj p, i⟩) =
            Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj T) X
              (R.objOf (R.pointOf ⟨mapObj p, mapObj p, i⟩)).snd := R.toBase_app X _
        _ = Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj T) X (mapObj p) :=
            Pseudofunctor.ofPresheaf.eq_of_hom e.hom.snd
        _ = p := rfl
    exact ⟨hb, (objOf_fst_eq R X _).trans
      ((congrArg mapObj (toSource_eq_toBase_of_iso e rfl)).trans (congrArg mapObj hb)),
      (objOf_snd_eq R X _).trans (congrArg mapObj hb)⟩
  refine ⟨⟨isomPointwiseHom R, isomPointwiseInv R, ?_, ?_⟩, ?_, ?_⟩
  · apply (CategoryTheory.cancel_mono (Limits.equalizer.ι R.toSource R.toBase)).mp
    apply CategoryTheory.NatTrans.ext
    funext X
    refine ConcreteCategory.ext_apply fun s => ?_
    set x := (Limits.equalizer.ι R.toSource R.toBase).app X s with hx_def
    have hEq : R.toSource.app X x = R.toBase.app X x :=
      ConcreteCategory.congr_hom (congrArg (fun η : R.isomSpace ⟶ yoneda.obj T => η.app X)
        (Limits.equalizer.condition R.toSource R.toBase)) s
    have hf : (R.objOf x).fst = mapObj (R.isomToBase.app X s) := by
      rw [objOf_fst_eq]
      exact congrArg mapObj hEq
    have hs : (R.objOf x).snd = mapObj (R.isomToBase.app X s) := by
      rw [objOf_snd_eq]
      exact Eq.refl _
    have hiso : Nonempty (⟨mapObj (R.isomToBase.app X s), mapObj (R.isomToBase.app X s),
        (eqToIso (congrArg (a.app ⟨X⟩).toFunctor.obj hf)).symm ≪≫ (R.objOf x).iso ≪≫
          eqToIso (congrArg (b.app ⟨X⟩).toFunctor.obj hs)⟩ ≅ R.objOf x) :=
      ⟨CategoricalPullback.mkIso (eqToIso hf.symm) (eqToIso hs.symm) (by
        simp only [eqToHom_map, CategoryTheory.eqToIso.hom, Iso.trans_hom, Iso.symm_hom,
          CategoryTheory.eqToIso.inv, Category.assoc, eqToHom_trans, hEqSelf, Category.id_comp,
          Category.comp_id])⟩
    show (Limits.equalizer.ι R.toSource R.toBase).app X
        ((isomPointwiseInv R).app X ((isomPointwiseHom R).app X s)) =
      (Limits.equalizer.ι R.toSource R.toBase).app X s
    rw [isomPointwiseInv_ι_app R X ((isomPointwiseHom R).app X s)]
    show R.pointOf ⟨mapObj (R.isomToBase.app X s), mapObj (R.isomToBase.app X s),
        (eqToIso (congrArg (a.app ⟨X⟩).toFunctor.obj hf)).symm ≪≫ (R.objOf x).iso ≪≫
          eqToIso (congrArg (b.app ⟨X⟩).toFunctor.obj hs)⟩ = x
    exact ((R.pointOf_eq_iff).mpr hiso).trans (R.pointOf_objOf x)
  · apply CategoryTheory.NatTrans.ext
    funext X
    refine ConcreteCategory.ext_apply fun ⟨p, i⟩ => ?_
    obtain ⟨e⟩ := objOf_pointOf_iso R ⟨mapObj p, mapObj p, i⟩
    have hf' : (R.objOf (R.pointOf ⟨mapObj p, mapObj p, i⟩)).fst = mapObj p := (hbase X p i).2.1
    have hs' : (R.objOf (R.pointOf ⟨mapObj p, mapObj p, i⟩)).snd = mapObj p := (hbase X p i).2.2
    have hcast2 := congrArg Iso.hom (castIso_eq_of_iso hf' hs' rfl rfl e)
    have hEqy : R.toSource.app X ((Limits.equalizer.ι R.toSource R.toBase).app X
          ((isomPointwiseInv R).app X (⟨p, i⟩ : (isomPointwise a b).obj X))) =
        R.toBase.app X ((Limits.equalizer.ι R.toSource R.toBase).app X
          ((isomPointwiseInv R).app X (⟨p, i⟩ : (isomPointwise a b).obj X))) :=
      ConcreteCategory.congr_hom (congrArg (fun η : R.isomSpace ⟶ yoneda.obj T => η.app X)
        (Limits.equalizer.condition R.toSource R.toBase))
        ((isomPointwiseInv R).app X (⟨p, i⟩ : (isomPointwise a b).obj X))
    have hfΦ : (R.objOf ((Limits.equalizer.ι R.toSource R.toBase).app X
          ((isomPointwiseInv R).app X (⟨p, i⟩ : (isomPointwise a b).obj X)))).fst =
        mapObj (R.isomToBase.app X
          ((isomPointwiseInv R).app X (⟨p, i⟩ : (isomPointwise a b).obj X))) := by
      rw [objOf_fst_eq]
      exact congrArg mapObj hEqy
    have hsΦ : (R.objOf ((Limits.equalizer.ι R.toSource R.toBase).app X
          ((isomPointwiseInv R).app X (⟨p, i⟩ : (isomPointwise a b).obj X)))).snd =
        mapObj (R.isomToBase.app X
          ((isomPointwiseInv R).app X (⟨p, i⟩ : (isomPointwise a b).obj X))) := by
      rw [objOf_snd_eq]
      exact Eq.refl _
    have hobj : R.objOf ((Limits.equalizer.ι R.toSource R.toBase).app X
          ((isomPointwiseInv R).app X (⟨p, i⟩ : (isomPointwise a b).obj X))) =
        R.objOf (R.pointOf ⟨mapObj p, mapObj p, i⟩) :=
      congrArg R.objOf (isomPointwiseInv_ι_app R X (⟨p, i⟩ : (isomPointwise a b).obj X))
    have hd1 : (R.objOf (R.pointOf ⟨mapObj p, mapObj p, i⟩)).fst =
        mapObj (R.isomToBase.app X
          ((isomPointwiseInv R).app X (⟨p, i⟩ : (isomPointwise a b).obj X))) :=
      hf'.trans (congrArg mapObj (isomPointwiseInv_toBase_app R X p i).symm)
    have hd2 : (R.objOf (R.pointOf ⟨mapObj p, mapObj p, i⟩)).snd =
        mapObj (R.isomToBase.app X
          ((isomPointwiseInv R).app X (⟨p, i⟩ : (isomPointwise a b).obj X))) :=
      hs'.trans (congrArg mapObj (isomPointwiseInv_toBase_app R X p i).symm)
    have hΦcast := congrArg Iso.hom (castIso_eq_of_iso hfΦ hsΦ hd1 hd2 (eqToIso hobj))
    simp only [Iso.trans_hom, Iso.symm_hom, CategoryTheory.eqToIso.inv, CategoryTheory.eqToIso.hom] at hΦcast
    show (⟨R.isomToBase.app X ((isomPointwiseInv R).app X (⟨p, i⟩ : (isomPointwise a b).obj X)),
        (eqToIso (congrArg (a.app ⟨X⟩).toFunctor.obj hfΦ)).symm ≪≫
          (R.objOf ((Limits.equalizer.ι R.toSource R.toBase).app X
            ((isomPointwiseInv R).app X (⟨p, i⟩ : (isomPointwise a b).obj X)))).iso ≪≫
            eqToIso (congrArg (b.app ⟨X⟩).toFunctor.obj hsΦ)⟩ :
        (isomPointwise a b).obj X) = (⟨p, i⟩ : (isomPointwise a b).obj X)
    refine Sigma.ext (isomPointwiseInv_toBase_app R X p i) ?_
    refine HEq.trans (cast_heq (congrArg (fun q => (a.app ⟨X⟩).toFunctor.obj (mapObj q) ≅
      (b.app ⟨X⟩).toFunctor.obj (mapObj q)) (isomPointwiseInv_toBase_app R X p i)) _).symm (heq_of_eq ?_)
    apply Iso.ext
    rw [cast_iso_congr]
    dsimp only
    simp only [Iso.trans_hom, Iso.symm_hom, CategoryTheory.eqToIso.inv, CategoryTheory.eqToIso.hom] at ⊢
    rw [hΦcast]
    simp only [Iso.trans_hom, Iso.symm_hom, CategoryTheory.eqToIso.inv, CategoryTheory.eqToIso.hom,
      Category.assoc, eqToHom_trans, hEqSelf, Category.id_comp, Category.comp_id]
      at hcast2 ⊢
    rw [← Category.assoc, eqToHom_trans]
    exact hcast2
    exact congrArg mapObj (isomPointwiseInv_toBase_app R X p i)
  · intro X s
    exact ⟨_, rfl⟩
  · intro X p i
    exact isomPointwiseInv_toBase_app R X p i

/-- `mapObj p` is the object `⟨⟨p⟩⟩` of the fibre of the stack of `S` over `X`. -/
@[blueprint "def.stack_layer.stacks_bridge.separated_descent_cover.isom_pointwise_mapObj_eq"]
theorem mapObj_eq {S X : Scheme.{u}} (p : X ⟶ S) :
    mapObj p = ⟨⟨p⟩⟩ := by
  unfold mapObj
  rfl

/-- The scheme stack sends the object `mapObj p` along a composite in the opposite category to
the object obtained by successive restriction, identified by associativity in `Scheme`. -/
@[blueprint "def.stack_layer.stacks_bridge.separated_descent_cover.isom_pointwise_schemeStack_map_comp_mapObj"]
theorem schemeStack_map_comp_mapObj {S : Scheme.{u}} {X Y Z : Scheme.{u}ᵒᵖ}
    (u : X ⟶ Y) (v : Y ⟶ Z) (p : X.unop ⟶ S) :
    ((schemeStack S).toSchPseudofunctor.map (u ≫ v).toLoc).toFunctor.obj (mapObj p) =
      (((schemeStack S).toSchPseudofunctor.map u.toLoc ≫
        (schemeStack S).toSchPseudofunctor.map v.toLoc)).toFunctor.obj (mapObj p) :=
  ULift.ext (Discrete.ext (Category.assoc v.unop u.unop p))

/-- Restricting `mapObj p` along `f` in the scheme stack gives `mapObj (f ≫ p)`. -/
@[blueprint "def.stack_layer.stacks_bridge.separated_descent_cover.isom_pointwise_schemeStack_map_toLoc_mapObj"]
theorem schemeStack_map_toLoc_mapObj {S : Scheme.{u}} {X Y : Scheme.{u}ᵒᵖ}
    (f : X ⟶ Y) (p : X.unop ⟶ S) :
    ((schemeStack S).toSchPseudofunctor.map f.toLoc).toFunctor.obj (mapObj p) =
      mapObj (f.unop ≫ p) := by
  unfold mapObj
  rfl

/-- Restricting `mapObj p` along two scheme-stack maps in succession gives
`mapObj (v ≫ u ≫ p)`. -/
@[blueprint "def.stack_layer.stacks_bridge.separated_descent_cover.isom_pointwise_schemeStack_map_map_comp_toLoc_mapObj"]
theorem schemeStack_map_map_comp_toLoc_mapObj {S : Scheme.{u}} {X Y Z : Scheme.{u}ᵒᵖ}
    (u : X ⟶ Y) (v : Y ⟶ Z) (p : X.unop ⟶ S) :
    (((schemeStack S).toSchPseudofunctor.map u.toLoc ≫
      (schemeStack S).toSchPseudofunctor.map v.toLoc)).toFunctor.obj (mapObj p) =
      mapObj (v.unop ≫ u.unop ≫ p) := by
  unfold mapObj
  rfl

/-- Identify the fibre isomorphism type written with `mapObj` with the type written
with the discrete objects corresponding to the same scheme morphisms. -/
theorem mapObjIso_eq {G : SchPseudofunctor.{u}} {S₁ S₂ X : Scheme.{u}}
    (α : (schemeStack S₁).toSchPseudofunctor.StrongTrans G)
    (β : (schemeStack S₂).toSchPseudofunctor.StrongTrans G)
    (p : X ⟶ S₁) (q : X ⟶ S₂) :
    ((α.app (.mk (op X))).toFunctor.obj (mapObj p) ≅
      (β.app (.mk (op X))).toFunctor.obj (mapObj q)) =
    ((α.app (.mk (op X))).toFunctor.obj ⟨⟨p⟩⟩ ≅
      (β.app (.mk (op X))).toFunctor.obj ⟨⟨q⟩⟩) := by
  rw [mapObj_eq, mapObj_eq]

/-- After identifying the discrete points by `mapObjIso_eq`, the restriction of a
fibre isomorphism is the pullback conjugated by the two pseudonaturality components. -/
theorem transpIso_cast_eq {G : SchPseudofunctor.{u}} {S₁ S₂ X Z : Scheme.{u}}
    (α : (schemeStack S₁).toSchPseudofunctor.StrongTrans G)
    (β : (schemeStack S₂).toSchPseudofunctor.StrongTrans G)
    (f : Z ⟶ X) {p : X ⟶ S₁} {q : X ⟶ S₂}
    (i : (α.app (.mk (op X))).toFunctor.obj ⟨⟨p⟩⟩ ≅
      (β.app (.mk (op X))).toFunctor.obj ⟨⟨q⟩⟩) :
    cast (mapObjIso_eq α β (f ≫ p) (f ≫ q))
      (transpIso (α := α) (β := β) f (cast (mapObjIso_eq α β p q).symm i)) =
    (Cat.Hom.toNatIso (α.naturality f.op.toLoc)).app ⟨⟨p⟩⟩ ≪≫
      (G.map f.op.toLoc).toFunctor.mapIso i ≪≫
      ((Cat.Hom.toNatIso (β.naturality f.op.toLoc)).app ⟨⟨q⟩⟩).symm := by
  unfold transpIso appCompIso mapObj
  rfl

/-- `transpIso f i` is `appCompIso` of the first transformation, then the restriction of `i`
along `f`, then the inverse of `appCompIso` of the second transformation. -/
@[blueprint "def.stack_layer.stacks_bridge.separated_descent_cover.isom_pointwise_transpIso_eq"]
theorem transpIso_eq {G : SchPseudofunctor.{u}} {S₁ S₂ X Z : Scheme.{u}}
    {α : (schemeStack S₁).toSchPseudofunctor.StrongTrans G}
    {β : (schemeStack S₂).toSchPseudofunctor.StrongTrans G} (f : Z ⟶ X)
    {p : X ⟶ S₁} {q : X ⟶ S₂}
    (i : (α.app (.mk (op X))).toFunctor.obj (mapObj p) ≅
      (β.app (.mk (op X))).toFunctor.obj (mapObj q)) :
    transpIso (α := α) (β := β) f i =
      appCompIso α f p ≪≫ (G.map f.op.toLoc).toFunctor.mapIso i ≪≫ (appCompIso β f q).symm := by
  unfold transpIso
  rfl

/-- Hom-component equation for `transpIso`. -/
@[blueprint "def.stack_layer.stacks_bridge.separated_descent_cover.isom_pointwise_transpIso_hom"]
theorem transpIso_hom {G : SchPseudofunctor.{u}} {S₁ S₂ X Z : Scheme.{u}}
    {α : (schemeStack S₁).toSchPseudofunctor.StrongTrans G}
    {β : (schemeStack S₂).toSchPseudofunctor.StrongTrans G} (f : Z ⟶ X)
    {p : X ⟶ S₁} {q : X ⟶ S₂}
    (i : (α.app (.mk (op X))).toFunctor.obj (mapObj p) ≅
      (β.app (.mk (op X))).toFunctor.obj (mapObj q)) :
    (transpIso (α := α) (β := β) f i).hom =
      (appCompIso α f p).hom ≫ (G.map f.op.toLoc).toFunctor.map i.hom ≫
        (appCompIso β f q).inv := by
  unfold transpIso
  simp only [Iso.trans_hom, Iso.symm_hom, CategoryTheory.Functor.mapIso_hom]

/-- Inverse-component equation for `transpIso`. -/
@[blueprint "def.stack_layer.stacks_bridge.separated_descent_cover.isom_pointwise_transpIso_inv"]
theorem transpIso_inv {G : SchPseudofunctor.{u}} {S₁ S₂ X Z : Scheme.{u}}
    {α : (schemeStack S₁).toSchPseudofunctor.StrongTrans G}
    {β : (schemeStack S₂).toSchPseudofunctor.StrongTrans G} (f : Z ⟶ X)
    {p : X ⟶ S₁} {q : X ⟶ S₂}
    (i : (α.app (.mk (op X))).toFunctor.obj (mapObj p) ≅
      (β.app (.mk (op X))).toFunctor.obj (mapObj q)) :
    (transpIso (α := α) (β := β) f i).inv =
      (appCompIso β f q).hom ≫ (G.map f.op.toLoc).toFunctor.map i.inv ≫
        (appCompIso α f p).inv := by
  unfold transpIso
  simp only [Iso.trans_inv, Iso.symm_inv, CategoryTheory.Functor.mapIso_inv, Category.assoc]

/-- The hom component of `appCompIso t g h` is the hom component of the
naturality isomorphism of `t` at `mapObj h`. -/
theorem appCompIso_hom {F : SchPseudofunctor.{u}} {S : Scheme.{u}}
    (t : (schemeStack S).toSchPseudofunctor.StrongTrans F) {V W : Scheme.{u}} (g : W ⟶ V)
    (h : V ⟶ S) :
    (appCompIso t g h).hom =
      eqToHom (congrArg (t.app (.mk (op W))).toFunctor.obj
        (schemeStack_map_toLoc_mapObj g.op h)).symm ≫
        ((t.naturality g.op.toLoc).hom.toNatTrans).app (mapObj h) := by
  unfold appCompIso
  rw [show eqToHom (congrArg (t.app (.mk (op W))).toFunctor.obj
      (schemeStack_map_toLoc_mapObj g.op h)).symm = 𝟙 _ from eqToHom_refl _ _]
  exact (Category.id_comp _).symm

/-- The inv component of `appCompIso t g h` is the inv component of the
naturality isomorphism of `t` at `mapObj h`. -/
theorem appCompIso_inv {F : SchPseudofunctor.{u}} {S : Scheme.{u}}
    (t : (schemeStack S).toSchPseudofunctor.StrongTrans F) {V W : Scheme.{u}} (g : W ⟶ V)
    (h : V ⟶ S) :
    (appCompIso t g h).inv =
      ((t.naturality g.op.toLoc).inv.toNatTrans).app (mapObj h) ≫
        eqToHom (show ((schemeStack S).toSchPseudofunctor.map g.op.toLoc ≫
            t.app (.mk (op W))).toFunctor.obj (mapObj h) =
          (t.app (.mk (op W))).toFunctor.obj (mapObj (g ≫ h)) from
          (congrArg (fun F : (schemeStack S).toSchPseudofunctor.obj (.mk (op V)) ⥤ F.obj (.mk (op W)) => F.obj (mapObj h))
            (CategoryTheory.Cat.Hom.comp_toFunctor _ _)).trans
            ((CategoryTheory.Functor.comp_obj _ _ _).trans
              (congrArg (t.app (.mk (op W))).toFunctor.obj
                (schemeStack_map_toLoc_mapObj g.op h)))) := by
  unfold appCompIso
  rw [show eqToHom (show ((schemeStack S).toSchPseudofunctor.map g.op.toLoc ≫
            t.app (.mk (op W))).toFunctor.obj (mapObj h) =
          (t.app (.mk (op W))).toFunctor.obj (mapObj (g ≫ h)) from
          (congrArg (fun F : (schemeStack S).toSchPseudofunctor.obj (.mk (op V)) ⥤ F.obj (.mk (op W)) => F.obj (mapObj h))
            (CategoryTheory.Cat.Hom.comp_toFunctor _ _)).trans
            ((CategoryTheory.Functor.comp_obj _ _ _).trans
              (congrArg (t.app (.mk (op W))).toFunctor.obj
                (schemeStack_map_toLoc_mapObj g.op h)))) = 𝟙 _ from eqToHom_refl _ _]
  exact (Category.comp_id _).symm

/-- The structure morphism of the pointwise presheaf to `h_T`: forget the fibre isomorphism. -/
@[blueprint "def.stack_layer.stacks_bridge.separated_descent_cover.isom_pointwise_toBase"]
noncomputable def isomPointwiseToBase (a b : (schemeStack T).toSchPseudofunctor.StrongTrans G) :
    isomPointwise a b ⟶ yoneda.obj T where
  app X := TypeCat.ofHom fun t => t.1
  naturality X Y u := by
    refine ConcreteCategory.ext_apply fun ⟨p, i⟩ => ?_
    rfl

/-- The structure morphism of the pointwise presheaf sends a pair to its first component. -/
@[blueprint "def.stack_layer.stacks_bridge.separated_descent_cover.isom_pointwise_toBase_app"]
theorem isomPointwiseToBase_app (a b : (schemeStack T).toSchPseudofunctor.StrongTrans G)
    (X : Scheme.{u}ᵒᵖ) (t : (isomPointwise a b).obj X) :
    (isomPointwiseToBase a b).app X t = t.1 := by
  unfold isomPointwiseToBase
  rfl

/-- Restriction in the pointwise presheaf sends a pair `(p, i)` to
`(f ≫ p, transpIso f i)`. -/
@[blueprint "def.stack_layer.stacks_bridge.separated_descent_cover.isom_pointwise_map_apply"]
theorem isomPointwise_map_apply {X Y : Scheme.{u}ᵒᵖ} (f : X ⟶ Y)
    (t : (isomPointwise a b).obj X) :
    (isomPointwise a b).map f t =
      (⟨f.unop ≫ t.1, transpIso f.unop t.2⟩ : isomPointwiseObj a b Y) := by
  unfold isomPointwise
  rfl

/-- Naturality square for the hom component of `appCompIso t g` at an equality of
morphisms `h = h'`: transporting along `g` commutes with casting along `h`. -/
@[blueprint "def.stack_layer.stacks_bridge.separated_descent_cover.isom_pointwise_appCompIso_hom_naturality_eqToHom"]
theorem appCompIso_hom_naturality_eqToHom {F : SchPseudofunctor.{u}} {S : Scheme.{u}}
    (t : (schemeStack S).toSchPseudofunctor.StrongTrans F) {V W : Scheme.{u}} (g : W ⟶ V)
    {h h' : V ⟶ S} (hh : h = h') :
    eqToHom (congrArg (fun q => (t.app (.mk (op W))).toFunctor.obj (mapObj q))
        (congrArg (g ≫ ·) hh)) ≫
      (appCompIso t g h').hom =
    (appCompIso t g h).hom ≫
      eqToHom (congrArg
        (fun q => (F.map g.op.toLoc).toFunctor.obj
          ((t.app (.mk (op V))).toFunctor.obj (mapObj q))) hh) := by
  unfold appCompIso
  have hnat := (Cat.Hom.toNatIso (t.naturality g.op.toLoc)).hom.naturality
    (eqToHom (congrArg mapObj hh))
  simp only [CategoryTheory.Functor.comp_map, eqToHom_map,
    schemeStack_map_toLoc_mapObj] at hnat
  exact hnat

/-- Naturality square for the inv component of `appCompIso t g` at an equality of
morphisms `h = h'`: transporting along `g` commutes with casting along `h`. -/
@[blueprint "def.stack_layer.stacks_bridge.separated_descent_cover.isom_pointwise_appCompIso_inv_naturality_eqToHom"]
theorem appCompIso_inv_naturality_eqToHom {F : SchPseudofunctor.{u}} {S : Scheme.{u}}
    (t : (schemeStack S).toSchPseudofunctor.StrongTrans F) {V W : Scheme.{u}} (g : W ⟶ V)
    {h h' : V ⟶ S} (hh : h = h') :
    eqToHom (congrArg
        (fun q => (F.map g.op.toLoc).toFunctor.obj
          ((t.app (.mk (op V))).toFunctor.obj (mapObj q))) hh) ≫
      (appCompIso t g h').inv =
    (appCompIso t g h).inv ≫
      eqToHom (congrArg (fun q => (t.app (.mk (op W))).toFunctor.obj (mapObj q))
        (congrArg (g ≫ ·) hh)) := by
  unfold appCompIso
  have hnat := (Cat.Hom.toNatIso (t.naturality g.op.toLoc)).inv.naturality
    (eqToHom (congrArg mapObj hh))
  simp only [CategoryTheory.Functor.comp_map, eqToHom_map,
    schemeStack_map_toLoc_mapObj] at hnat
  exact hnat

/-- Transporting an equality cast along `f` is the equality cast of the composite
equality: `transpIso` commutes with `eqToIso` casts. -/
@[blueprint "def.stack_layer.stacks_bridge.separated_descent_cover.isom_pointwise_transpIso_eqToIso"]
theorem transpIso_eqToIso {G : SchPseudofunctor.{u}} {S X Z : Scheme.{u}}
    {α : (schemeStack S).toSchPseudofunctor.StrongTrans G} (f : Z ⟶ X)
    {p p' : X ⟶ S} (h : p = p') :
    transpIso (α := α) (β := α) f
        (eqToIso (congrArg (fun q => (α.app (.mk (op X))).toFunctor.obj (mapObj q)) h)) =
      eqToIso (congrArg (fun q => (α.app (.mk (op Z))).toFunctor.obj (mapObj q))
        (congrArg (f ≫ ·) h)) := by
  apply Iso.ext
  rw [transpIso_hom]
  simp only [CategoryTheory.eqToIso.hom, eqToHom_map]
  have hs := appCompIso_hom_naturality_eqToHom α f h
  have hE : eqToHom (congrArg (G.map f.op.toLoc).toFunctor.obj
        (congrArg (fun q => (α.app (.mk (op X))).toFunctor.obj (mapObj q)) h)) =
      eqToHom (congrArg
        (fun q => (G.map f.op.toLoc).toFunctor.obj
          ((α.app (.mk (op X))).toFunctor.obj (mapObj q))) h) := by
    congr 1
  rw [hE, ← Category.assoc ((appCompIso α f p).hom) _
    ((appCompIso α f p').inv), ← hs]
  simp [Iso.hom_inv_id_assoc]

/-- Isomorphism-level form of `transpIso_comp_hom`: transporting twice is transporting
along the composite, up to the associativity `eqToIso` casts. -/
@[blueprint "def.stack_layer.stacks_bridge.separated_descent_cover.isom_pointwise_transpIso_comp_iso"]
theorem transpIso_comp_iso {G : SchPseudofunctor.{u}} {S₁ S₂ : Scheme.{u}}
    {α : (schemeStack S₁).toSchPseudofunctor.StrongTrans G}
    {β : (schemeStack S₂).toSchPseudofunctor.StrongTrans G} {X Y Z : Scheme.{u}ᵒᵖ}
    (u : X ⟶ Y) (v : Y ⟶ Z) {p₁ : X.unop ⟶ S₁} {p₂ : X.unop ⟶ S₂}
    (i : (α.app ⟨X⟩).toFunctor.obj (mapObj p₁) ≅ (β.app ⟨X⟩).toFunctor.obj (mapObj p₂)) :
    transpIso (α := α) (β := β) v.unop (transpIso (α := α) (β := β) u.unop i) =
      (eqToIso (congrArg (fun q => (α.app ⟨Z⟩).toFunctor.obj (mapObj q))
        (Category.assoc v.unop u.unop p₁))).symm ≪≫
        transpIso (α := α) (β := β) (u ≫ v).unop i ≪≫
          eqToIso (congrArg (fun q => (β.app ⟨Z⟩).toFunctor.obj (mapObj q))
            (Category.assoc v.unop u.unop p₂)) := by
  apply Iso.ext
  rw [transpIso_comp_hom, Iso.trans_hom, Iso.trans_hom, Iso.symm_hom, CategoryTheory.eqToIso.inv]
  simp only [CategoryTheory.eqToIso.hom]

end HodgeAtoms.Stack.StacksBridge
