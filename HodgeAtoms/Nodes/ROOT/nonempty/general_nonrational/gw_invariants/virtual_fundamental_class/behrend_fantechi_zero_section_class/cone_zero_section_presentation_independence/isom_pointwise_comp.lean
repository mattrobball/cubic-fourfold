module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.separated_descent_cover_isom_pointwise
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_mixed_dm.isom_transfer
public import Mathlib.CategoryTheory.Bicategory.Functor.Pseudofunctor

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry Limits
open scoped Bicategory Pseudofunctor.StrongTrans

universe u

namespace HodgeAtoms.Stack

set_option backward.isDefEq.respectTransparency false

open StacksBridge

attribute [local instance] CategoryTheory.uliftCategory

/-- The map of pointwise isomorphism presheaves induced by a strong transformation:
a section `(p, i)` is sent to `(p, r(i))`. -/
noncomputable def isomPointwiseComp {G H : SchPseudofunctor.{u}} {T : Scheme.{u}}
    (r : G.StrongTrans H) (a b : (schemeStack T).toSchPseudofunctor.StrongTrans G) :
    isomPointwise a b ⟶ isomPointwise (a.vcomp r) (b.vcomp r) where
  app X := TypeCat.ofHom fun x => ⟨x.1, (r.app ⟨X⟩).toFunctor.mapIso x.2⟩
  naturality := by
    intro X Y f
    refine ConcreteCategory.ext_apply fun ⟨p, i⟩ => ?_
    change (⟨f.unop ≫ p, (r.app ⟨Y⟩).toFunctor.mapIso (transpIso f.unop i)⟩ :
        isomPointwiseObj (a.vcomp r) (b.vcomp r) Y) =
      ⟨f.unop ≫ p, transpIso (α := a.vcomp r) (β := b.vcomp r) f.unop
        ((r.app ⟨X⟩).toFunctor.mapIso i)⟩
    exact congrArg (Sigma.mk _) (transpIso_vcomp_mapIso r f.unop p i).symm

/-- The section formula for `isomPointwiseComp`. -/
theorem isomPointwiseComp_apply {G H : SchPseudofunctor.{u}} {T : Scheme.{u}}
    (r : G.StrongTrans H) (a b : (schemeStack T).toSchPseudofunctor.StrongTrans G)
    {X : Scheme.{u}ᵒᵖ} (x : (isomPointwise a b).obj X) :
    (isomPointwiseComp r a b).app X x =
      ⟨x.1, (r.app ⟨X⟩).toFunctor.mapIso x.2⟩ := by
  unfold isomPointwiseComp
  rfl

/-- The map induced by a strong transformation lies over the base: composing with the
structure morphism of the target pointwise presheaf gives the source structure morphism. -/
theorem isomPointwiseComp_toBase {G H : SchPseudofunctor.{u}} {T : Scheme.{u}}
    (r : G.StrongTrans H) (a b : (schemeStack T).toSchPseudofunctor.StrongTrans G) :
    isomPointwiseComp r a b ≫ isomPointwiseToBase (a.vcomp r) (b.vcomp r) =
      isomPointwiseToBase a b := by
  ext V x
  show (isomPointwiseToBase (a.vcomp r) (b.vcomp r)).app V
      ((isomPointwiseComp r a b).app V x) = (isomPointwiseToBase a b).app V x
  rw [isomPointwiseComp_apply, isomPointwiseToBase_app, isomPointwiseToBase_app]

/-- The component of an isomorphism of strong transformations at an object of a fibre:
the isomorphism `(a.app X).obj x ≅ (a'.app X).obj x` induced by `e : a ≅ a'`. -/
noncomputable def strongTransIsoCompAt {P G : SchPseudofunctor.{u}}
    {a a' : P ⟶ G} (e : a ≅ a') {X : Scheme.{u}} (x : P.obj ⟨op X⟩) :
    (a.app ⟨op X⟩).toFunctor.obj x ≅ (a'.app ⟨op X⟩).toFunctor.obj x :=
  (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp e ⟨op X⟩)).app x

/-- The hom component of `strongTransIsoCompAt` is the component of the modification. -/
theorem strongTransIsoCompAt_hom {P G : SchPseudofunctor.{u}} {a a' : P ⟶ G}
    (e : a ≅ a') {X : Scheme.{u}} (x : P.obj ⟨op X⟩) :
    (strongTransIsoCompAt e x).hom = (e.hom.as.app ⟨op X⟩).toNatTrans.app x := by
  simp [strongTransIsoCompAt, Pseudofunctor.StrongTrans.isoApp_hom]

/-- The inv component of `strongTransIsoCompAt` is the component of the inverse modification. -/
theorem strongTransIsoCompAt_inv {P G : SchPseudofunctor.{u}} {a a' : P ⟶ G}
    (e : a ≅ a') {X : Scheme.{u}} (x : P.obj ⟨op X⟩) :
    (strongTransIsoCompAt e x).inv = (e.inv.as.app ⟨op X⟩).toNatTrans.app x := by
  simp [strongTransIsoCompAt, Pseudofunctor.StrongTrans.isoApp_inv]

/-- The component of the inverse isomorphism is the inverse component. -/
theorem strongTransIsoCompAt_symm {P G : SchPseudofunctor.{u}} {a a' : P ⟶ G}
    (e : a ≅ a') {X : Scheme.{u}} (x : P.obj ⟨op X⟩) :
    strongTransIsoCompAt e.symm x = (strongTransIsoCompAt e x).symm := by
  apply Iso.ext
  simp [strongTransIsoCompAt, Pseudofunctor.StrongTrans.isoApp_inv]

/-- Casting by the object equality `mapObj (f ≫ p) = ((schemeStack T).map f.op.toLoc).obj (mapObj p)`
before `appCompIso` gives the plain naturality component. -/
theorem eqToHom_congrArg_mapObj_comp_appCompIso_hom {G : SchPseudofunctor.{u}}
    {T X Z : Scheme.{u}} (t : (schemeStack T).toSchPseudofunctor ⟶ G) (f : Z ⟶ X)
    (p : X ⟶ T) :
    eqToHom (congrArg (t.app (.mk (op Z))).toFunctor.obj
        (schemeStack_map_toLoc_mapObj f.op p)) ≫ (appCompIso t f p).hom =
      ((t.naturality f.op.toLoc).hom.toNatTrans).app (mapObj p) := by
  rw [appCompIso_hom, ← Category.assoc, eqToHom_trans, eqToHom_refl, Category.id_comp]

/-- Transport of a composite isomorphism is the composite of the transports. -/
theorem transpIso_transIso {G : SchPseudofunctor.{u}} {S₁ S₂ S₃ X Z : Scheme.{u}}
    {α : (schemeStack S₁).toSchPseudofunctor ⟶ G}
    {β : (schemeStack S₂).toSchPseudofunctor ⟶ G}
    {γ : (schemeStack S₃).toSchPseudofunctor ⟶ G} (f : Z ⟶ X)
    {p₁ : X ⟶ S₁} {p₂ : X ⟶ S₂} {p₃ : X ⟶ S₃}
    (i : (α.app (.mk (op X))).toFunctor.obj (mapObj p₁) ≅
      (β.app (.mk (op X))).toFunctor.obj (mapObj p₂))
    (j : (β.app (.mk (op X))).toFunctor.obj (mapObj p₂) ≅
      (γ.app (.mk (op X))).toFunctor.obj (mapObj p₃)) :
    transpIso (α := α) (β := γ) f (i ≪≫ j) =
      transpIso (α := α) (β := β) f i ≪≫ transpIso (α := β) (β := γ) f j := by
  simp [transpIso_eq, Iso.trans_assoc]

/-- Transport of the inverse isomorphism is the inverse of the transport. -/
theorem transpIso_symmIso {G : SchPseudofunctor.{u}} {S₁ S₂ X Z : Scheme.{u}}
    {α : (schemeStack S₁).toSchPseudofunctor ⟶ G}
    {β : (schemeStack S₂).toSchPseudofunctor ⟶ G} (f : Z ⟶ X)
    {p₁ : X ⟶ S₁} {p₂ : X ⟶ S₂}
    (i : (α.app (.mk (op X))).toFunctor.obj (mapObj p₁) ≅
      (β.app (.mk (op X))).toFunctor.obj (mapObj p₂)) :
    transpIso (α := β) (β := α) f i.symm =
      (transpIso (α := α) (β := β) f i).symm := by
  simp [transpIso_eq]

/-- Restricting the component of an isomorphism of strong transformations at `p` along `f`
gives its component at `f ≫ p`. -/
theorem transpIso_strongTransIsoCompAt_self {G : SchPseudofunctor.{u}} {T X Z : Scheme.{u}}
    {a b : (schemeStack T).toSchPseudofunctor ⟶ G} (e : a ≅ b) (f : Z ⟶ X)
    (p : X ⟶ T) :
    transpIso (α := a) (β := b) f (strongTransIsoCompAt e (mapObj p)) =
      strongTransIsoCompAt e (mapObj (f ≫ p)) := by
  have hnat := congrArg (fun m => m.toNatTrans.app (mapObj p))
    (e.hom.as.naturality f.op.toLoc)
  simp only [Cat.Hom₂.comp_app, Cat.whiskerLeft_app, Cat.whiskerRight_app] at hnat
  have hnat2 : (a.app ⟨op Z⟩).toFunctor.map
        (eqToHom (schemeStack_map_toLoc_mapObj f.op p)) ≫
      (e.hom.as.app ⟨op Z⟩).toNatTrans.app (mapObj (f ≫ p)) =
    (e.hom.as.app ⟨op Z⟩).toNatTrans.app
        (((schemeStack T).toSchPseudofunctor.map f.op.toLoc).toFunctor.obj (mapObj p)) ≫
      (b.app ⟨op Z⟩).toFunctor.map (eqToHom (schemeStack_map_toLoc_mapObj f.op p)) :=
    (e.hom.as.app ⟨op Z⟩).toNatTrans.naturality
      (eqToHom (schemeStack_map_toLoc_mapObj f.op p))
  have hIsoEq : appCompIso a f p ≪≫
        (G.map f.op.toLoc).toFunctor.mapIso (strongTransIsoCompAt e (mapObj p)) =
      strongTransIsoCompAt e (mapObj (f ≫ p)) ≪≫ appCompIso b f p := by
    have hrhs : eqToHom (congrArg (a.app (.mk (op Z))).toFunctor.obj
          (schemeStack_map_toLoc_mapObj f.op p)) ≫
          ((strongTransIsoCompAt e (mapObj (f ≫ p))) ≪≫ appCompIso b f p).hom =
        (e.hom.as.app ⟨op Z⟩).toNatTrans.app
            (((schemeStack T).toSchPseudofunctor.map f.op.toLoc).toFunctor.obj (mapObj p)) ≫
          ((b.naturality f.op.toLoc).hom.toNatTrans).app (mapObj p) := by
      calc eqToHom (congrArg (a.app (.mk (op Z))).toFunctor.obj
              (schemeStack_map_toLoc_mapObj f.op p)) ≫
            ((strongTransIsoCompAt e (mapObj (f ≫ p))) ≪≫ appCompIso b f p).hom
          = (eqToHom (congrArg (a.app (.mk (op Z))).toFunctor.obj
                (schemeStack_map_toLoc_mapObj f.op p)) ≫
              (strongTransIsoCompAt e (mapObj (f ≫ p))).hom) ≫
              eqToHom (congrArg (b.app (.mk (op Z))).toFunctor.obj
                (schemeStack_map_toLoc_mapObj f.op p)).symm ≫
              ((b.naturality f.op.toLoc).hom.toNatTrans).app (mapObj p) := by
            simp only [Iso.trans_hom, appCompIso_hom, Category.assoc]
        _ = ((e.hom.as.app ⟨op Z⟩).toNatTrans.app
              (((schemeStack T).toSchPseudofunctor.map f.op.toLoc).toFunctor.obj (mapObj p)) ≫
              eqToHom (congrArg (b.app (.mk (op Z))).toFunctor.obj
                (schemeStack_map_toLoc_mapObj f.op p))) ≫
              eqToHom (congrArg (b.app (.mk (op Z))).toFunctor.obj
                (schemeStack_map_toLoc_mapObj f.op p)).symm ≫
              ((b.naturality f.op.toLoc).hom.toNatTrans).app (mapObj p) := by
            rw [strongTransIsoCompAt_hom, ← eqToHom_map, hnat2, eqToHom_map]
            try exact schemeStack_map_toLoc_mapObj f.op p
        _ = (e.hom.as.app ⟨op Z⟩).toNatTrans.app
              (((schemeStack T).toSchPseudofunctor.map f.op.toLoc).toFunctor.obj (mapObj p)) ≫
              ((b.naturality f.op.toLoc).hom.toNatTrans).app (mapObj p) := by
            simp only [Category.assoc]
            rw [← Category.assoc
                (eqToHom (congrArg (b.app (.mk (op Z))).toFunctor.obj
                  (schemeStack_map_toLoc_mapObj f.op p)))
                (eqToHom (congrArg (b.app (.mk (op Z))).toFunctor.obj
                  (schemeStack_map_toLoc_mapObj f.op p)).symm)
                (((b.naturality f.op.toLoc).hom.toNatTrans).app (mapObj p)),
              eqToHom_trans, eqToHom_refl, Category.id_comp]
    apply Iso.ext
    refine (cancel_epi (eqToHom (congrArg (a.app (.mk (op Z))).toFunctor.obj
      (schemeStack_map_toLoc_mapObj f.op p)))).mp ?_
    rw [hrhs]
    simp only [Iso.trans_hom, Functor.mapIso_hom, strongTransIsoCompAt_hom, ← Category.assoc,
      eqToHom_congrArg_mapObj_comp_appCompIso_hom]
    exact hnat.symm
  rw [transpIso_eq, ← Iso.trans_assoc, hIsoEq, Iso.trans_assoc, Iso.self_symm_id,
    Iso.trans_refl]

/-- Transport of isomorphisms commutes with the components of an isomorphism of strong
transformations: restricting the conjugate of `i` by the components of `e` at `p` along `f`
is the conjugate of the restriction of `i` by the components at `f ≫ p`. -/
theorem transpIso_strongTransIsoCompAt {G : SchPseudofunctor.{u}} {T X Z : Scheme.{u}}
    {a a' b b' : (schemeStack T).toSchPseudofunctor ⟶ G}
    (ea : a ≅ a') (eb : b ≅ b') (f : Z ⟶ X) (p : X ⟶ T)
    (i : (a.app (.mk (op X))).toFunctor.obj (mapObj p) ≅
      (b.app (.mk (op X))).toFunctor.obj (mapObj p)) :
    transpIso (α := a') (β := b') f
        ((strongTransIsoCompAt ea (mapObj p)).symm ≪≫ i ≪≫ strongTransIsoCompAt eb (mapObj p)) =
      (strongTransIsoCompAt ea (mapObj (f ≫ p))).symm ≪≫ transpIso (α := a) (β := b) f i ≪≫
        strongTransIsoCompAt eb (mapObj (f ≫ p)) := by
  rw [transpIso_transIso, transpIso_transIso, transpIso_symmIso,
    transpIso_strongTransIsoCompAt_self ea f p,
    transpIso_strongTransIsoCompAt_self eb f p]

/-- The map of pointwise isomorphism presheaves induced by isomorphisms of the two strong
transformations: a section `(p, i)` is sent to `(p, eₐ ≪≫ i ≪≫ e_b⁻¹)` with components at
`p`. -/
noncomputable def isomPointwiseMapOfIso {G : SchPseudofunctor.{u}} {T : Scheme.{u}}
    {a a' b b' : (schemeStack T).toSchPseudofunctor ⟶ G} (ea : a ≅ a') (eb : b ≅ b') :
    isomPointwise a b ⟶ isomPointwise a' b' where
  app X := TypeCat.ofHom fun x =>
    ⟨x.1, (strongTransIsoCompAt ea (mapObj x.1)).symm ≪≫ x.2 ≪≫
        strongTransIsoCompAt eb (mapObj x.1)⟩
  naturality := by
    intro X Y f
    refine ConcreteCategory.ext_apply fun ⟨p, i⟩ => ?_
    change (⟨f.unop ≫ p, (strongTransIsoCompAt ea (mapObj (f.unop ≫ p))).symm ≪≫
        transpIso f.unop i ≪≫
        strongTransIsoCompAt eb (mapObj (f.unop ≫ p))⟩ :
        isomPointwiseObj a' b' Y) =
      ⟨f.unop ≫ p, transpIso (α := a') (β := b') f.unop
        ((strongTransIsoCompAt ea (mapObj p)).symm ≪≫ i ≪≫
          strongTransIsoCompAt eb (mapObj p))⟩
    exact congrArg (Sigma.mk _) (transpIso_strongTransIsoCompAt ea eb f.unop p i).symm

/-- The section formula for `isomPointwiseMapOfIso`. -/
theorem isomPointwiseMapOfIso_apply {G : SchPseudofunctor.{u}} {T : Scheme.{u}}
    {a a' b b' : (schemeStack T).toSchPseudofunctor ⟶ G} (ea : a ≅ a') (eb : b ≅ b')
    {X : Scheme.{u}ᵒᵖ} (x : (isomPointwise a b).obj X) :
    (isomPointwiseMapOfIso ea eb).app X x =
      ⟨x.1, (strongTransIsoCompAt ea (mapObj x.1)).symm ≪≫ x.2 ≪≫
        strongTransIsoCompAt eb (mapObj x.1)⟩ := by
  unfold isomPointwiseMapOfIso
  rfl

/-- The isomorphism of pointwise isomorphism presheaves induced by isomorphisms of the two
strong transformations. -/
noncomputable def isomPointwiseIsoOfIso {G : SchPseudofunctor.{u}} {T : Scheme.{u}}
    {a a' b b' : (schemeStack T).toSchPseudofunctor ⟶ G} (ea : a ≅ a') (eb : b ≅ b') :
    isomPointwise a b ≅ isomPointwise a' b' where
  hom := isomPointwiseMapOfIso ea eb
  inv := isomPointwiseMapOfIso ea.symm eb.symm
  hom_inv_id := by
    apply CategoryTheory.NatTrans.ext
    funext X
    refine ConcreteCategory.ext_apply fun ⟨p, i⟩ => ?_
    simp only [NatTrans.comp_app, NatTrans.id_app, ConcreteCategory.comp_apply,
      ConcreteCategory.id_apply]
    rw [isomPointwiseMapOfIso_apply, isomPointwiseMapOfIso_apply]
    refine congrArg (Sigma.mk p) (Iso.ext ?_)
    simp only [strongTransIsoCompAt_symm, Iso.trans_hom, Iso.symm_hom, Iso.symm_inv,
      Category.assoc, Iso.inv_hom_id, Iso.hom_inv_id, Iso.inv_hom_id_assoc,
      Iso.hom_inv_id_assoc, Category.comp_id, Category.id_comp]
  inv_hom_id := by
    apply CategoryTheory.NatTrans.ext
    funext X
    refine ConcreteCategory.ext_apply fun ⟨p, i⟩ => ?_
    simp only [NatTrans.comp_app, NatTrans.id_app, ConcreteCategory.comp_apply,
      ConcreteCategory.id_apply]
    rw [isomPointwiseMapOfIso_apply, isomPointwiseMapOfIso_apply]
    refine congrArg (Sigma.mk p) (Iso.ext ?_)
    simp only [strongTransIsoCompAt_symm, Iso.trans_hom, Iso.symm_hom, Iso.symm_inv,
      Category.assoc, Iso.inv_hom_id, Iso.hom_inv_id, Iso.inv_hom_id_assoc,
      Iso.hom_inv_id_assoc, Category.comp_id, Category.id_comp]

/-- The section formula for `isomPointwiseIsoOfIso`. -/
theorem isomPointwiseIsoOfIso_apply {G : SchPseudofunctor.{u}} {T : Scheme.{u}}
    {a a' b b' : (schemeStack T).toSchPseudofunctor ⟶ G} (ea : a ≅ a') (eb : b ≅ b')
    {X : Scheme.{u}ᵒᵖ} (x : (isomPointwise a b).obj X) :
    (isomPointwiseIsoOfIso ea eb).hom.app X x =
      ⟨x.1, (strongTransIsoCompAt ea (mapObj x.1)).symm ≪≫ x.2 ≪≫
        strongTransIsoCompAt eb (mapObj x.1)⟩ := by
  unfold isomPointwiseIsoOfIso isomPointwiseMapOfIso
  rfl



end HodgeAtoms.Stack


