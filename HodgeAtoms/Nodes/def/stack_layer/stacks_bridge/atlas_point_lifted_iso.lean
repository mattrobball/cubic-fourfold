module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.space_representation
public import HodgeAtoms.Nodes.«def».stack_layer.representation_projection
public import HodgeAtoms.Nodes.«def».stack_layer.representation_source_projection
import HodgeAtoms.Nodes.«def».stack_layer.stack_two_fibre_products.is_stack_public.twoFibreProduct_map_obj_iso_hom
import HodgeAtoms.Nodes.«def».stack_layer.space_representation_lift
import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.separated_descent_cover_isom_pointwise
import HodgeAtoms.Nodes.«def».stack_layer.representation_source_projection.toSource_app
import HodgeAtoms.Nodes.«def».stack_layer.representation_projection.toBase_app
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points.api
import HodgeAtoms.Nodes.«def».stack_layer.stack_two_fibre_products

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry CategoryTheory.Limits

namespace HodgeAtoms.Stack.StacksBridge

universe u

attribute [local instance] CategoryTheory.uliftCategory


section helpers

variable {F : SchPseudofunctor.{u}}

/-- The object of the discrete fibre of a presheaf `G` over `b` given by `x`. -/
private abbrev rpt {G : SchemePresheaf.{u}} {b : Scheme.{u}ᵒᵖ} (x : G.obj b) :
    (Pseudofunctor.ofPresheaf.{u + 1} G).obj ⟨b⟩ :=
  ULift.up (Discrete.mk x)

/-- The first component of the object attached to a point of a representing space is the
`mapObj` point of its source projection. -/
private lemma equiv_obj_rpt_fst {W V : Scheme.{u}}
    {a : (schemeStack W).toSchPseudofunctor.StrongTrans F}
    {t : (schemeStack V).toSchPseudofunctor.StrongTrans F} (R : SpaceRep a t)
    {b : Scheme.{u}ᵒᵖ} (p : R.space.obj b) :
    ((R.equiv b).obj (rpt p)).fst = mapObj (R.toSource.app b p) := by
  rw [mapObj_eq]
  exact ULift.ext (Discrete.ext (R.toSource_app b p).symm)

/-- The second component of the object attached to a point of a representing space is the
`mapObj` point of its base projection. -/
private lemma equiv_obj_rpt_snd {W V : Scheme.{u}}
    {a : (schemeStack W).toSchPseudofunctor.StrongTrans F}
    {t : (schemeStack V).toSchPseudofunctor.StrongTrans F} (R : SpaceRep a t)
    {b : Scheme.{u}ᵒᵖ} (p : R.space.obj b) :
    ((R.equiv b).obj (rpt p)).snd = mapObj (R.toBase.app b p) := by
  rw [mapObj_eq, ← R.objOf_eq p]
  exact ULift.ext (Discrete.ext (R.toBase_app b p).symm)

/-- The isomorphism of a point of a representing space, read at prescribed projections. -/
private def triAt {W V : Scheme.{u}} {a : (schemeStack W).toSchPseudofunctor.StrongTrans F}
    {t : (schemeStack V).toSchPseudofunctor.StrongTrans F} (R : SpaceRep a t)
    {b : Scheme.{u}ᵒᵖ} (p : R.space.obj b) {X : b.unop ⟶ W} {Y : b.unop ⟶ V}
    (h₁ : R.toSource.app b p = X) (h₂ : R.toBase.app b p = Y) :
    (a.app ⟨b⟩).toFunctor.obj (mapObj X) ≅ (t.app ⟨b⟩).toFunctor.obj (mapObj Y) :=
  (a.app ⟨b⟩).toFunctor.mapIso (eqToIso (show mapObj X = ((R.equiv b).obj (rpt p)).fst by
      subst h₁; exact (equiv_obj_rpt_fst R p).symm)) ≪≫
    ((R.equiv b).obj (rpt p)).iso ≪≫
    (t.app ⟨b⟩).toFunctor.mapIso (eqToIso (show ((R.equiv b).obj (rpt p)).snd = mapObj Y by
      subst h₂; exact equiv_obj_rpt_snd R p))

/-- A family of isomorphisms `θ_b(z) : a(k z) ≅ t(s z)` compatible with restriction. -/
private def IsNatFam {W V : Scheme.{u}} (a : (schemeStack W).toSchPseudofunctor.StrongTrans F)
    (t : (schemeStack V).toSchPseudofunctor.StrongTrans F) {Z : SchemePresheaf.{u}}
    (k : Z ⟶ yoneda.obj W) (s : Z ⟶ yoneda.obj V)
    (θ : ∀ (b : Scheme.{u}ᵒᵖ) (z : Z.obj b),
      (a.app ⟨b⟩).toFunctor.obj (mapObj (k.app b z)) ≅ (t.app ⟨b⟩).toFunctor.obj (mapObj (s.app b z))) :
    Prop :=
  ∀ (b b' : Scheme.{u}ᵒᵖ) (g : b ⟶ b') (z : Z.obj b) (z' : Z.obj b') (_ : Z.map g z = z')
    (p : ((schemeStack W).toSchPseudofunctor.map g.toLoc).toFunctor.obj (mapObj (k.app b z)) ⟶
      mapObj (k.app b' z'))
    (q : ((schemeStack V).toSchPseudofunctor.map g.toLoc).toFunctor.obj (mapObj (s.app b z)) ⟶
      mapObj (s.app b' z')),
    (F.map g.toLoc).toFunctor.map (θ b z).hom ≫
        (t.naturality g.toLoc).inv.toNatTrans.app (mapObj (s.app b z)) ≫
          (t.app ⟨b'⟩).toFunctor.map q =
      (a.naturality g.toLoc).inv.toNatTrans.app (mapObj (k.app b z)) ≫
        (a.app ⟨b'⟩).toFunctor.map p ≫ (θ b' z').hom

private lemma IsNatFam.trans {W V U : Scheme.{u}}
    {a : (schemeStack W).toSchPseudofunctor.StrongTrans F}
    {t : (schemeStack V).toSchPseudofunctor.StrongTrans F}
    {c : (schemeStack U).toSchPseudofunctor.StrongTrans F} {Z : SchemePresheaf.{u}}
    {k : Z ⟶ yoneda.obj W} {s : Z ⟶ yoneda.obj V} {r : Z ⟶ yoneda.obj U}
    {θ : ∀ (b : Scheme.{u}ᵒᵖ) (z : Z.obj b),
      (a.app ⟨b⟩).toFunctor.obj (mapObj (k.app b z)) ≅ (t.app ⟨b⟩).toFunctor.obj (mapObj (s.app b z))}
    {θ' : ∀ (b : Scheme.{u}ᵒᵖ) (z : Z.obj b),
      (t.app ⟨b⟩).toFunctor.obj (mapObj (s.app b z)) ≅ (c.app ⟨b⟩).toFunctor.obj (mapObj (r.app b z))}
    (h₁ : IsNatFam a t k s θ) (h₂ : IsNatFam t c s r θ') :
    IsNatFam a c k r (fun b z => θ b z ≪≫ θ' b z) := by
  intro b b' g z z' h p q
  have m : ((schemeStack V).toSchPseudofunctor.map g.toLoc).toFunctor.obj (mapObj (s.app b z)) ⟶
      mapObj (s.app b' z') :=
    Pseudofunctor.ofPresheaf.homMk (P := yoneda.obj V) (X := b')
      (by
        subst h
        rw [schemeStack_map_toLoc_mapObj, mapObj_eq, mapObj_eq]
        exact (NatTrans.naturality_apply s g z).symm)
  have e₁ := h₁ _ _ g z z' h p m
  have e₂ := h₂ _ _ g z z' h m q
  simp only [Iso.trans_hom, Functor.map_comp, Category.assoc]
  rw [e₂, reassoc_of% e₁]

private lemma IsNatFam.symm {W V : Scheme.{u}}
    {a : (schemeStack W).toSchPseudofunctor.StrongTrans F}
    {t : (schemeStack V).toSchPseudofunctor.StrongTrans F} {Z : SchemePresheaf.{u}}
    {k : Z ⟶ yoneda.obj W} {s : Z ⟶ yoneda.obj V}
    {θ : ∀ (b : Scheme.{u}ᵒᵖ) (z : Z.obj b),
      (a.app ⟨b⟩).toFunctor.obj (mapObj (k.app b z)) ≅ (t.app ⟨b⟩).toFunctor.obj (mapObj (s.app b z))}
    (h₁ : IsNatFam a t k s θ) :
    IsNatFam t a s k (fun b z => (θ b z).symm) := by
  intro b b' g z z' h p q
  have e₁ := h₁ _ _ g z z' h q p
  rw [← cancel_epi ((F.map g.toLoc).toFunctor.map (θ b z).hom)]
  simp only [Iso.symm_hom, ← Functor.map_comp_assoc, Iso.hom_inv_id]
  rw [reassoc_of% e₁]
  simp

/-- `yonFam` along a 1-cell `f : W' ⟶ b` of the locally discrete base. -/
private def yonFamL {W₁ W₂ W' : Scheme.{u}}
    (a₁ : (schemeStack W₁).toSchPseudofunctor.StrongTrans F)
    (a₂ : (schemeStack W₂).toSchPseudofunctor.StrongTrans F) {x₁ : W' ⟶ W₁} {x₂ : W' ⟶ W₂}
    (φ : (a₁.app (.mk (op W'))).toFunctor.obj (mapObj x₁) ≅
      (a₂.app (.mk (op W'))).toFunctor.obj (mapObj x₂))
    {b : LocallyDiscrete Scheme.{u}ᵒᵖ} (f : (LocallyDiscrete.mk (op W')) ⟶ b) :
    (a₁.app b).toFunctor.obj (((schemeStack W₁).toSchPseudofunctor.map f).toFunctor.obj (mapObj x₁)) ≅
      (a₂.app b).toFunctor.obj (((schemeStack W₂).toSchPseudofunctor.map f).toFunctor.obj (mapObj x₂)) :=
  ((Cat.Hom.toNatIso (a₁.naturality f)).app (mapObj x₁)) ≪≫
    (F.map f).toFunctor.mapIso φ ≪≫
    ((Cat.Hom.toNatIso (a₂.naturality f)).app (mapObj x₂)).symm

private lemma yonFamL_nat {W₁ W₂ W' : Scheme.{u}}
    (a₁ : (schemeStack W₁).toSchPseudofunctor.StrongTrans F)
    (a₂ : (schemeStack W₂).toSchPseudofunctor.StrongTrans F) {x₁ : W' ⟶ W₁} {x₂ : W' ⟶ W₂}
    (φ : (a₁.app (.mk (op W'))).toFunctor.obj (mapObj x₁) ≅
      (a₂.app (.mk (op W'))).toFunctor.obj (mapObj x₂))
    {b b' : LocallyDiscrete Scheme.{u}ᵒᵖ} (f : (LocallyDiscrete.mk (op W')) ⟶ b) (g : b ⟶ b')
    (f' : (LocallyDiscrete.mk (op W')) ⟶ b') (hf : f ≫ g = f')
    (p : ((schemeStack W₁).toSchPseudofunctor.map g).toFunctor.obj
        (((schemeStack W₁).toSchPseudofunctor.map f).toFunctor.obj (mapObj x₁)) ⟶
      ((schemeStack W₁).toSchPseudofunctor.map f').toFunctor.obj (mapObj x₁))
    (q : ((schemeStack W₂).toSchPseudofunctor.map g).toFunctor.obj
        (((schemeStack W₂).toSchPseudofunctor.map f).toFunctor.obj (mapObj x₂)) ⟶
      ((schemeStack W₂).toSchPseudofunctor.map f').toFunctor.obj (mapObj x₂)) :
    (F.map g).toFunctor.map (yonFamL a₁ a₂ φ f).hom ≫
        (a₂.naturality g).inv.toNatTrans.app
          (((schemeStack W₂).toSchPseudofunctor.map f).toFunctor.obj (mapObj x₂)) ≫
          (a₂.app b').toFunctor.map q =
      (a₁.naturality g).inv.toNatTrans.app
          (((schemeStack W₁).toSchPseudofunctor.map f).toFunctor.obj (mapObj x₁)) ≫
        (a₁.app b').toFunctor.map p ≫ (yonFamL a₁ a₂ φ f').hom := by
  subst hf
  have hY : ∀ {b₀ : LocallyDiscrete Scheme.{u}ᵒᵖ} (f₀ : (LocallyDiscrete.mk (op W')) ⟶ b₀),
      (yonFamL a₁ a₂ φ f₀).hom = (a₁.naturality f₀).hom.toNatTrans.app (mapObj x₁) ≫
        (F.map f₀).toFunctor.map φ.hom ≫ (a₂.naturality f₀).inv.toNatTrans.app (mapObj x₂) :=
    fun _ => rfl
  have key : (F.map g).toFunctor.map (yonFamL a₁ a₂ φ f).hom ≫
        (a₂.naturality g).inv.toNatTrans.app
          (((schemeStack W₂).toSchPseudofunctor.map f).toFunctor.obj (mapObj x₂)) =
      (a₁.naturality g).inv.toNatTrans.app
          (((schemeStack W₁).toSchPseudofunctor.map f).toFunctor.obj (mapObj x₁)) ≫
        (a₁.app b').toFunctor.map
          (((schemeStack W₁).toSchPseudofunctor.mapComp f g).inv.toNatTrans.app (mapObj x₁)) ≫
          (yonFamL a₁ a₂ φ (f ≫ g)).hom ≫
            (a₂.app b').toFunctor.map
              (((schemeStack W₂).toSchPseudofunctor.mapComp f g).hom.toNatTrans.app (mapObj x₂)) := by
    rw [hY, hY, Pseudofunctor.StrongTrans.naturality_comp_hom_app,
      Pseudofunctor.StrongTrans.naturality_comp_inv_app]
    have nat := (F.mapComp f g).hom.toNatTrans.naturality φ.hom
    simp only [Category.assoc, Functor.map_comp]
    rw [reassoc_of% nat]
    simp only [Cat.Hom.comp_toFunctor, Functor.comp_map]
    rw [← Functor.map_comp_assoc (a₁.app b').toFunctor, Cat.Hom.inv_hom_id_toNatTrans_app]
    erw [CategoryTheory.Functor.map_id]
    rw [Category.id_comp, Cat.Hom.inv_hom_id_toNatTrans_app_assoc,
      ← Functor.map_comp (a₂.app b').toFunctor, Cat.Hom.inv_hom_id_toNatTrans_app]
    erw [CategoryTheory.Functor.map_id]
    rw [Category.comp_id]
    simp
  rw [← Category.assoc, key]
  dsimp only [Cat.Hom.comp_toFunctor, Functor.comp_obj]
  simp only [Category.assoc]
  have thin (U : Scheme.{u}) : Quiver.IsThin ((schemeStack U).toSchPseudofunctor.obj b') :=
    inferInstanceAs (Quiver.IsThin (ULift.{u + 1} (Discrete (b'.as.unop ⟶ U))))
  rw [← Functor.map_comp, Subsingleton.elim (_ ≫ q) (𝟙 _), CategoryTheory.Functor.map_id,
    Category.comp_id, Subsingleton.elim p]

/-- `yonFamL` at a point `w : b ⟶ W'`, with endpoints written as `mapObj` points. -/
private def yonFam {W₁ W₂ W' : Scheme.{u}}
    (a₁ : (schemeStack W₁).toSchPseudofunctor.StrongTrans F)
    (a₂ : (schemeStack W₂).toSchPseudofunctor.StrongTrans F) {x₁ : W' ⟶ W₁} {x₂ : W' ⟶ W₂}
    (φ : (a₁.app (.mk (op W'))).toFunctor.obj (mapObj x₁) ≅
      (a₂.app (.mk (op W'))).toFunctor.obj (mapObj x₂))
    {b : Scheme.{u}ᵒᵖ} (w : b.unop ⟶ W') :
    (a₁.app ⟨b⟩).toFunctor.obj (mapObj (w ≫ x₁)) ≅
      (a₂.app ⟨b⟩).toFunctor.obj (mapObj (w ≫ x₂)) :=
  (a₁.app ⟨b⟩).toFunctor.mapIso
      (eqToIso (schemeStack_map_toLoc_mapObj w.op x₁).symm) ≪≫
    yonFamL a₁ a₂ φ w.op.toLoc ≪≫
    (a₂.app ⟨b⟩).toFunctor.mapIso (eqToIso (schemeStack_map_toLoc_mapObj w.op x₂))

/-- The family `z ↦ yonFam φ (w z)` is natural. -/
private lemma isNatFam_yonFam {W₁ W₂ W' : Scheme.{u}}
    (a₁ : (schemeStack W₁).toSchPseudofunctor.StrongTrans F)
    (a₂ : (schemeStack W₂).toSchPseudofunctor.StrongTrans F) {x₁ : W' ⟶ W₁} {x₂ : W' ⟶ W₂}
    (φ : (a₁.app (.mk (op W'))).toFunctor.obj (mapObj x₁) ≅
      (a₂.app (.mk (op W'))).toFunctor.obj (mapObj x₂))
    {Z : SchemePresheaf.{u}} (w : Z ⟶ yoneda.obj W') :
    IsNatFam a₁ a₂ (w ≫ yoneda.map x₁) (w ≫ yoneda.map x₂)
      (fun b z => yonFam a₁ a₂ φ (w.app b z)) := by
  intro b b' g z z' h p q
  subst h
  have hf : (w.app b z).op.toLoc ≫ g.toLoc = (w.app b' (Z.map g z)).op.toLoc := by
    rw [NatTrans.naturality_apply w g z]
    rfl
  have E := yonFamL_nat a₁ a₂ φ (w.app b z).op.toLoc g.toLoc
    (w.app b' (Z.map g z)).op.toLoc hf
    (eqToHom (congrArg ((schemeStack W₁).toSchPseudofunctor.map g.toLoc).toFunctor.obj
        (schemeStack_map_toLoc_mapObj (w.app b z).op x₁)) ≫ p ≫
      eqToHom (schemeStack_map_toLoc_mapObj (w.app b' (Z.map g z)).op x₁).symm)
    (eqToHom (congrArg ((schemeStack W₂).toSchPseudofunctor.map g.toLoc).toFunctor.obj
        (schemeStack_map_toLoc_mapObj (w.app b z).op x₂)) ≫ q ≫
      eqToHom (schemeStack_map_toLoc_mapObj (w.app b' (Z.map g z)).op x₂).symm)
  simp only [yonFam, Iso.trans_hom, Functor.mapIso_hom, eqToIso.hom, eqToHom_map,
    Functor.map_comp, Category.assoc] at E ⊢
  have hn₁ := (a₁.naturality g.toLoc).inv.toNatTrans.naturality
    (eqToHom (schemeStack_map_toLoc_mapObj (w.app b z).op x₁))
  have hn₂ := (a₂.naturality g.toLoc).inv.toNatTrans.naturality
    (eqToHom (schemeStack_map_toLoc_mapObj (w.app b z).op x₂))
  simp only [eqToHom_map] at hn₁ hn₂
  have hn₁' : (a₁.naturality g.toLoc).inv.toNatTrans.app
        (mapObj ((w ≫ yoneda.map x₁).app b z)) =
      eqToHom (congrArg ((F.map g.toLoc).toFunctor.obj)
        (congrArg (a₁.app ⟨b⟩).toFunctor.obj
          (schemeStack_map_toLoc_mapObj (w.app b z).op x₁).symm)) ≫
      (a₁.naturality g.toLoc).inv.toNatTrans.app
        (((schemeStack W₁).toSchPseudofunctor.map (w.app b z).op.toLoc).toFunctor.obj
          (mapObj x₁)) ≫
      eqToHom (congrArg (a₁.app ⟨b'⟩).toFunctor.obj
        (congrArg ((schemeStack W₁).toSchPseudofunctor.map g.toLoc).toFunctor.obj
          (schemeStack_map_toLoc_mapObj (w.app b z).op x₁))) := by
    rw [← hn₁]
    simp
  have hinsert : (a₂.app ⟨b'⟩).toFunctor.map q =
      (a₂.app ⟨b'⟩).toFunctor.map q ≫
        eqToHom (congrArg (a₂.app ⟨b'⟩).toFunctor.obj
          (schemeStack_map_toLoc_mapObj (w.app b' (Z.map g z)).op x₂).symm) ≫
        eqToHom (congrArg (a₂.app ⟨b'⟩).toFunctor.obj
          (schemeStack_map_toLoc_mapObj (w.app b' (Z.map g z)).op x₂)) := by
    simp
  have hn₂' : eqToHom (congrArg ((F.map g.toLoc).toFunctor.obj)
        (congrArg (a₂.app ⟨b⟩).toFunctor.obj
          (schemeStack_map_toLoc_mapObj (w.app b z).op x₂))) ≫
      (a₂.naturality g.toLoc).inv.toNatTrans.app (mapObj ((w ≫ yoneda.map x₂).app b z)) =
    (a₂.naturality g.toLoc).inv.toNatTrans.app
        (((schemeStack W₂).toSchPseudofunctor.map (w.app b z).op.toLoc).toFunctor.obj
          (mapObj x₂)) ≫
      eqToHom (congrArg (a₂.app ⟨b'⟩).toFunctor.obj
        (congrArg ((schemeStack W₂).toSchPseudofunctor.map g.toLoc).toFunctor.obj
          (schemeStack_map_toLoc_mapObj (w.app b z).op x₂))) := hn₂
  rw [hn₁', reassoc_of% hn₂']
  simp only [Category.assoc]
  apply (cancel_epi _).mpr
  rw [hinsert, reassoc_of% E]

/-- The object of the categorical pullback over `b` given by a pair of points and an isomorphism. -/
private abbrev tri {W V : Scheme.{u}} (a : (schemeStack W).toSchPseudofunctor.StrongTrans F)
    (t : (schemeStack V).toSchPseudofunctor.StrongTrans F) {b : Scheme.{u}ᵒᵖ}
    {X : b.unop ⟶ W} {Y : b.unop ⟶ V}
    (θ : (a.app ⟨b⟩).toFunctor.obj (mapObj X) ≅ (t.app ⟨b⟩).toFunctor.obj (mapObj Y)) :
    CategoricalPullback (a.app ⟨b⟩).toFunctor (t.app ⟨b⟩).toFunctor :=
  ⟨mapObj X, mapObj Y, θ⟩

/-- A family is natural as soon as restriction maps each object of the categorical pullback to the
next one. -/
private lemma isNatFam_of_hom {W V : Scheme.{u}}
    {a : (schemeStack W).toSchPseudofunctor.StrongTrans F}
    {t : (schemeStack V).toSchPseudofunctor.StrongTrans F} {Z : SchemePresheaf.{u}}
    {k : Z ⟶ yoneda.obj W} {s : Z ⟶ yoneda.obj V}
    {θ : ∀ (b : Scheme.{u}ᵒᵖ) (z : Z.obj b),
      (a.app ⟨b⟩).toFunctor.obj (mapObj (k.app b z)) ≅ (t.app ⟨b⟩).toFunctor.obj (mapObj (s.app b z))}
    (H : ∀ {b b' : Scheme.{u}ᵒᵖ} (g : b ⟶ b') (z : Z.obj b) (z' : Z.obj b'),
      Z.map g z = z' →
        Nonempty ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} a t g).obj (tri a t (θ b z)) ⟶
          tri a t (θ b' z'))) :
    IsNatFam a t k s θ := by
  intro b b' g z z' h p q
  obtain ⟨φ⟩ := H g z z' h
  have hw := φ.w
  have hm := twoFibreProduct_map_obj_iso_hom.{u, u + 1, u, u + 1} a t g (tri a t (θ b z))
  have thin (U : Scheme.{u}) : Quiver.IsThin ((schemeStack U).toSchPseudofunctor.obj ⟨b'⟩) :=
    inferInstanceAs (Quiver.IsThin (ULift.{u + 1} (Discrete (b'.unop ⟶ U))))
  obtain rfl : p = φ.fst := Subsingleton.elim _ _
  obtain rfl : q = φ.snd := Subsingleton.elim _ _
  have hw' : (a.app ⟨b'⟩).toFunctor.map φ.fst ≫ (θ b' z').hom =
      ((a.naturality g.toLoc).hom.toNatTrans.app (mapObj (k.app b z)) ≫
        (F.map g.toLoc).toFunctor.map (θ b z).hom ≫
          (t.naturality g.toLoc).inv.toNatTrans.app (mapObj (s.app b z))) ≫
        (t.app ⟨b'⟩).toFunctor.map φ.snd :=
    hw.trans (congrArg (· ≫ (t.app ⟨b'⟩).toFunctor.map φ.snd) hm)
  calc (F.map g.toLoc).toFunctor.map (θ b z).hom ≫
        (t.naturality g.toLoc).inv.toNatTrans.app (mapObj (s.app b z)) ≫
          (t.app ⟨b'⟩).toFunctor.map φ.snd =
      (a.naturality g.toLoc).inv.toNatTrans.app (mapObj (k.app b z)) ≫
        ((a.naturality g.toLoc).hom.toNatTrans.app (mapObj (k.app b z)) ≫
          (F.map g.toLoc).toFunctor.map (θ b z).hom ≫
            (t.naturality g.toLoc).inv.toNatTrans.app (mapObj (s.app b z))) ≫
          (t.app ⟨b'⟩).toFunctor.map φ.snd := by
        simp only [Category.assoc, Cat.Hom.inv_hom_id_toNatTrans_app_assoc]
    _ = _ := by rw [← hw']; rfl

/-- The object built from `triAt` is isomorphic to the image of the point. -/
private def triIso {W V : Scheme.{u}} {a : (schemeStack W).toSchPseudofunctor.StrongTrans F}
    {t : (schemeStack V).toSchPseudofunctor.StrongTrans F} (R : SpaceRep a t)
    {b : Scheme.{u}ᵒᵖ} (x : R.space.obj b) {X : b.unop ⟶ W} {Y : b.unop ⟶ V}
    (h₁ : R.toSource.app b x = X) (h₂ : R.toBase.app b x = Y) :
    tri a t (triAt R x h₁ h₂) ≅ (R.equiv b).obj (rpt x) :=
  CategoricalPullback.mkIso (eqToIso (show mapObj X = ((R.equiv b).obj (rpt x)).fst by
      subst h₁; exact (equiv_obj_rpt_fst R x).symm))
    (eqToIso (show mapObj Y = ((R.equiv b).obj (rpt x)).snd by
      subst h₂; exact (equiv_obj_rpt_snd R x).symm)) (by
      simp [triAt])

private lemma app_eq {P Q S : SchemePresheaf.{u}} {r : P ⟶ Q} {f : Q ⟶ S} {k : P ⟶ S}
    (h : r ≫ f = k) (b : Scheme.{u}ᵒᵖ) (z : P.obj b) : f.app b (r.app b z) = k.app b z := by
  rw [← h]
  rfl

/-- The family of isomorphisms of the points of a map into a representing space is natural. -/
private lemma isNatFam_tri {W V : Scheme.{u}}
    {a : (schemeStack W).toSchPseudofunctor.StrongTrans F}
    {t : (schemeStack V).toSchPseudofunctor.StrongTrans F} (R : SpaceRep a t)
    {Z : SchemePresheaf.{u}} (r : Z ⟶ R.space) {k : Z ⟶ yoneda.obj W} {s : Z ⟶ yoneda.obj V}
    (hk : r ≫ R.toSource = k) (hs : r ≫ R.toBase = s) :
    IsNatFam a t k s (fun b z => triAt R (r.app b z) (app_eq hk b z) (app_eq hs b z)) := by
  apply isNatFam_of_hom
  intro b b' g z z' h
  subst h
  exact ⟨(TauCeti.Stack.twoFiberProduct.map.{u + 1, u} a t g).map (triIso R _ _ _).hom ≫
    (R.naturality g).inv.app (rpt (r.app b z)) ≫
      eqToHom (congrArg (R.equiv b').obj
        (congrArg (rpt (G := R.space) (b := b')) (NatTrans.naturality_apply r g z).symm)) ≫
      (triIso R _ _ _).inv⟩

/-- An isomorphism of the image of a point with a given object `(X, Y, θ)` of the categorical
pullback reads off the point's data: the comparison equivalence respects the two projections
`q₁, q₂`, the source fibres of `h_W, h_V` are discrete on maps to `W, V`, so the projection
coordinates of `x` equal `X, Y`, and the isomorphism carried by `x`, transported along those
two equalities `h₁, h₂`, is `θ`. -/
private lemma triAt_eq_of_iso {W V : Scheme.{u}}
    {a : (schemeStack W).toSchPseudofunctor.StrongTrans F}
    {t : (schemeStack V).toSchPseudofunctor.StrongTrans F} (R : SpaceRep a t)
    {b : Scheme.{u}ᵒᵖ} (x : R.space.obj b) {X : b.unop ⟶ W} {Y : b.unop ⟶ V}
    (θ : (a.app ⟨b⟩).toFunctor.obj (mapObj X) ≅ (t.app ⟨b⟩).toFunctor.obj (mapObj Y))
    (e : (R.equiv b).obj (rpt x) ≅ tri a t θ) :
    ∃ (h₁ : R.toSource.app b x = X) (h₂ : R.toBase.app b x = Y), triAt R x h₁ h₂ = θ := by
  refine ⟨(R.toSource_app b x).trans
      ((Pseudofunctor.ofPresheaf.eq_of_hom (P := yoneda.obj W) e.hom.fst).trans (by
        show Pseudofunctor.ofPresheaf.objEquiv b (mapObj X) = X
        rw [mapObj_eq]; rfl)),
    (R.toBase_app b x).trans
      ((Pseudofunctor.ofPresheaf.eq_of_hom (P := yoneda.obj V) e.hom.snd).trans (by
        show Pseudofunctor.ofPresheaf.objEquiv b (mapObj Y) = Y
        rw [mapObj_eq]; rfl)), ?_⟩
  have hw := e.hom.w
  ext
  simp only [triAt, Iso.trans_hom, Functor.mapIso_hom, eqToIso.hom]
  have thin (U : Scheme.{u}) : Quiver.IsThin ((schemeStack U).toSchPseudofunctor.obj ⟨b⟩) :=
    inferInstanceAs (Quiver.IsThin (ULift.{u + 1} (Discrete (b.unop ⟶ U))))
  rw [show ∀ (q : ((R.equiv b).obj (rpt x)).snd ⟶ mapObj Y),
      (t.app ⟨b⟩).toFunctor.map q = (t.app ⟨b⟩).toFunctor.map e.hom.snd from
    fun q => congrArg _ (Subsingleton.elim _ _), ← hw, ← Functor.map_comp_assoc]
  rw [show ∀ (q : mapObj X ⟶ mapObj X), (a.app ⟨b⟩).toFunctor.map q = 𝟙 _ from
    fun q => by rw [Subsingleton.elim q (𝟙 _), CategoryTheory.Functor.map_id]]
  exact Category.id_comp _

/-- The universal property of a representing space, for a natural family. -/
private lemma exists_lift_of_isNatFam {W V : Scheme.{u}}
    {a : (schemeStack W).toSchPseudofunctor.StrongTrans F}
    {t : (schemeStack V).toSchPseudofunctor.StrongTrans F} (R : SpaceRep a t)
    {Z : SchemePresheaf.{u}} (k : Z ⟶ yoneda.obj W) (s : Z ⟶ yoneda.obj V)
    (θ : ∀ (b : Scheme.{u}ᵒᵖ) (z : Z.obj b),
      (a.app ⟨b⟩).toFunctor.obj (mapObj (k.app b z)) ≅ (t.app ⟨b⟩).toFunctor.obj (mapObj (s.app b z)))
    (hθ : IsNatFam a t k s θ) :
    ∃ l : Z ⟶ R.space, ∀ (b : Scheme.{u}ᵒᵖ) (z : Z.obj b),
      Nonempty ((R.equiv b).obj (rpt (l.app b z)) ≅ tri a t (θ b z)) := by
  have hcompat : ∀ {b b' : Scheme.{u}ᵒᵖ} (w : b ⟶ b') (z : Z.obj b),
      ((a.naturality w.toLoc).hom.toNatTrans.app (mapObj (k.app b z)) ≫
          (F.map w.toLoc).toFunctor.map (θ b z).hom ≫
            (t.naturality w.toLoc).inv.toNatTrans.app (mapObj (s.app b z))) ≫
          (t.app ⟨b'⟩).toFunctor.map
            (Pseudofunctor.ofPresheaf.homMk (P := yoneda.obj V) (X := b')
              (M := ((schemeStack V).toSchPseudofunctor.map w.toLoc).toFunctor.obj
                (mapObj (s.app b z)))
              (N := mapObj (s.app b' (Z.map w z)))
              (by
                rw [schemeStack_map_toLoc_mapObj, mapObj_eq, mapObj_eq]
                exact (NatTrans.naturality_apply s w z).symm)) =
        (a.app ⟨b'⟩).toFunctor.map
            (Pseudofunctor.ofPresheaf.homMk (P := yoneda.obj W) (X := b')
              (M := ((schemeStack W).toSchPseudofunctor.map w.toLoc).toFunctor.obj
                (mapObj (k.app b z)))
              (N := mapObj (k.app b' (Z.map w z)))
              (by
                rw [schemeStack_map_toLoc_mapObj, mapObj_eq, mapObj_eq]
                exact (NatTrans.naturality_apply k w z).symm)) ≫
          (θ b' (Z.map w z)).hom := by
    intro b b' w z
    have e := hθ _ _ w z (Z.map w z) rfl
      (Pseudofunctor.ofPresheaf.homMk (P := yoneda.obj W) (by
        rw [schemeStack_map_toLoc_mapObj, mapObj_eq, mapObj_eq]
        exact (NatTrans.naturality_apply k w z).symm))
      (Pseudofunctor.ofPresheaf.homMk (P := yoneda.obj V) (by
        rw [schemeStack_map_toLoc_mapObj, mapObj_eq, mapObj_eq]
        exact (NatTrans.naturality_apply s w z).symm))
    have e' := congrArg ((a.naturality w.toLoc).hom.toNatTrans.app (mapObj (k.app b z)) ≫ ·) e
    simp only [Cat.Hom.hom_inv_id_toNatTrans_app_assoc] at e'
    exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (Category.assoc _ _ _)).trans e')
  let isoOfEq : ∀ {F' : SchemePresheaf.{u}} {b : Scheme.{u}ᵒᵖ}
      {M N : (Pseudofunctor.ofPresheaf.{u + 1} F').obj (.mk b)},
      Pseudofunctor.ofPresheaf.objEquiv b M = Pseudofunctor.ofPresheaf.objEquiv b N → (M ≅ N) :=
    fun h => Pseudofunctor.ofPresheaf.isoMk h
  let c : ∀ (b : Scheme.{u}ᵒᵖ) (z : Z.obj b),
      CategoricalPullback (a.app ⟨b⟩).toFunctor (t.app ⟨b⟩).toFunctor :=
    fun b z => tri a t (θ b z)
  let lapp : ∀ b : Scheme.{u}ᵒᵖ, Z.obj b → R.space.obj b := fun b z =>
    have := R.isEquivalence b
    Pseudofunctor.ofPresheaf.objEquiv b ((R.equiv b).asEquivalence.inverse.obj (c b z))
  have spec : ∀ (b : Scheme.{u}ᵒᵖ) (z : Z.obj b),
      Nonempty ((R.equiv b).obj (rpt (lapp b z)) ≅ c b z) := fun b z => by
    have := R.isEquivalence b
    exact ⟨(R.equiv b).asEquivalence.counitIso.app (c b z)⟩
  have req : ∀ {b : Scheme.{u}ᵒᵖ} {x y : R.space.obj b},
      Nonempty ((R.equiv b).obj (rpt x) ≅ (R.equiv b).obj (rpt y)) → x = y := by
    rintro b x y ⟨e⟩
    have := R.isEquivalence b
    exact Pseudofunctor.ofPresheaf.eq_of_hom ((R.equiv b).preimageIso e).hom
  have htwo : ∀ {b b' : Scheme.{u}ᵒᵖ} (w : b ⟶ b')
      (x : CategoricalPullback (a.app ⟨b⟩).toFunctor (t.app ⟨b⟩).toFunctor),
      ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} a t w).obj x).iso.hom =
        (a.naturality w.toLoc).hom.toNatTrans.app x.fst ≫
          (F.map w.toLoc).toFunctor.map x.iso.hom ≫
            (t.naturality w.toLoc).inv.toNatTrans.app x.snd := by
    intro b b' w x
    dsimp [TauCeti.Stack.twoFiberProduct.map, twoFibreProductCospan]
    simp
  let l : Z ⟶ R.space :=
    { app := fun b => TypeCat.ofHom (lapp b)
      naturality := fun {b b'} w => by
        ext z
        obtain ⟨e₁⟩ := spec b z
        obtain ⟨e₂⟩ := spec b' (Z.map w z)
        refine Eq.symm (req ⟨?_⟩)
        refine (R.naturality w).app _ ≪≫
          (TauCeti.Stack.twoFiberProduct.map.{u + 1, u} a t w).mapIso e₁ ≪≫ ?_ ≪≫ e₂.symm
        refine CategoricalPullback.mkIso
          (isoOfEq (F' := yoneda.obj W) (b := b') (by
            show Pseudofunctor.ofPresheaf.objEquiv b'
                (((schemeStack W).toSchPseudofunctor.map w.toLoc).toFunctor.obj
                  (mapObj (k.app b z))) =
              Pseudofunctor.ofPresheaf.objEquiv b' (mapObj (k.app b' (Z.map w z)))
            rw [schemeStack_map_toLoc_mapObj, mapObj_eq, mapObj_eq]
            exact (NatTrans.naturality_apply k w z).symm))
          (isoOfEq (F' := yoneda.obj V) (b := b') (by
            show Pseudofunctor.ofPresheaf.objEquiv b'
                (((schemeStack V).toSchPseudofunctor.map w.toLoc).toFunctor.obj
                  (mapObj (s.app b z))) =
              Pseudofunctor.ofPresheaf.objEquiv b' (mapObj (s.app b' (Z.map w z)))
            rw [schemeStack_map_toLoc_mapObj, mapObj_eq, mapObj_eq]
            exact (NatTrans.naturality_apply s w z).symm)) ?_
        exact Eq.symm (Eq.trans (congrArg (· ≫ _) (htwo w (c b z))) (hcompat w z)) }
  exact ⟨l, spec⟩

/-- Two points with the same read-off isomorphism are equal. -/
private lemma eq_of_triAt_eq {W V : Scheme.{u}}
    {a : (schemeStack W).toSchPseudofunctor.StrongTrans F}
    {t : (schemeStack V).toSchPseudofunctor.StrongTrans F} (R : SpaceRep a t)
    {b : Scheme.{u}ᵒᵖ} {x y : R.space.obj b} {X : b.unop ⟶ W} {Y : b.unop ⟶ V}
    (h₁ : R.toSource.app b x = X) (h₂ : R.toBase.app b x = Y)
    (h₁' : R.toSource.app b y = X) (h₂' : R.toBase.app b y = Y)
    (h : triAt R x h₁ h₂ = triAt R y h₁' h₂') : x = y := by
  have := R.isEquivalence b
  exact Pseudofunctor.ofPresheaf.eq_of_hom ((R.equiv b).preimageIso
    ((triIso R x h₁ h₂).symm ≪≫ eqToIso (by rw [h]) ≪≫ triIso R y h₁' h₂')).hom

/-- Transport of a map into one representing space to another, along `φ` and `ψ`. -/
private lemma transfer {W₁ V₁ W₂ V₂ W' V' : Scheme.{u}}
    {a₁ : (schemeStack W₁).toSchPseudofunctor.StrongTrans F}
    {t₁ : (schemeStack V₁).toSchPseudofunctor.StrongTrans F}
    {a₂ : (schemeStack W₂).toSchPseudofunctor.StrongTrans F}
    {t₂ : (schemeStack V₂).toSchPseudofunctor.StrongTrans F}
    (R₁ : SpaceRep a₁ t₁) (R₂ : SpaceRep a₂ t₂) {x₁ : W' ⟶ W₁} {x₂ : W' ⟶ W₂}
    {y₁ : V' ⟶ V₁} {y₂ : V' ⟶ V₂}
    (φ : (a₁.app (.mk (op W'))).toFunctor.obj (mapObj x₁) ≅
      (a₂.app (.mk (op W'))).toFunctor.obj (mapObj x₂))
    (ψ : (t₁.app (.mk (op V'))).toFunctor.obj (mapObj y₁) ≅
      (t₂.app (.mk (op V'))).toFunctor.obj (mapObj y₂))
    {Z : SchemePresheaf.{u}} (w : Z ⟶ yoneda.obj W') (v : Z ⟶ yoneda.obj V') (r : Z ⟶ R₁.space)
    (h₁ : r ≫ R₁.toSource = w ≫ yoneda.map x₁) (h₂ : r ≫ R₁.toBase = v ≫ yoneda.map y₁) :
    ∃ (r' : Z ⟶ R₂.space) (h₁' : r' ≫ R₂.toSource = w ≫ yoneda.map x₂)
      (h₂' : r' ≫ R₂.toBase = v ≫ yoneda.map y₂), ∀ (b : Scheme.{u}ᵒᵖ) (z : Z.obj b),
        triAt R₂ (r'.app b z) (app_eq h₁' b z) (app_eq h₂' b z) =
          (yonFam a₁ a₂ φ (w.app b z)).symm ≪≫
            triAt R₁ (r.app b z) (app_eq h₁ b z) (app_eq h₂ b z) ≪≫
              yonFam t₁ t₂ ψ (v.app b z) := by
  have hθ := IsNatFam.trans (IsNatFam.trans (IsNatFam.symm (isNatFam_yonFam a₁ a₂ φ w))
    (isNatFam_tri R₁ r h₁ h₂)) (isNatFam_yonFam t₁ t₂ ψ v)
  obtain ⟨l, hl⟩ := exists_lift_of_isNatFam R₂ _ _ _ hθ
  have h₁' : l ≫ R₂.toSource = w ≫ yoneda.map x₂ := by
    ext b z
    obtain ⟨e⟩ := hl b z
    exact (triAt_eq_of_iso R₂ _ _ e).1
  have h₂' : l ≫ R₂.toBase = v ≫ yoneda.map y₂ := by
    ext b z
    obtain ⟨e⟩ := hl b z
    exact (triAt_eq_of_iso R₂ _ _ e).2.1
  refine ⟨l, h₁', h₂', fun b z => ?_⟩
  obtain ⟨e⟩ := hl b z
  obtain ⟨_, _, h⟩ := triAt_eq_of_iso R₂ _ _ e
  exact h.trans (Iso.trans_assoc _ _ _)

private lemma yonFam_symm {W₁ W₂ W' : Scheme.{u}}
    (a₁ : (schemeStack W₁).toSchPseudofunctor.StrongTrans F)
    (a₂ : (schemeStack W₂).toSchPseudofunctor.StrongTrans F) {x₁ : W' ⟶ W₁} {x₂ : W' ⟶ W₂}
    (φ : (a₁.app (.mk (op W'))).toFunctor.obj (mapObj x₁) ≅
      (a₂.app (.mk (op W'))).toFunctor.obj (mapObj x₂))
    {b : Scheme.{u}ᵒᵖ} (w : b.unop ⟶ W') :
    yonFam a₂ a₁ φ.symm w = (yonFam a₁ a₂ φ w).symm := by
  ext
  simp [yonFam, yonFamL]

/-- Transporting along `φ, ψ` and back along `φ⁻¹, ψ⁻¹` returns the starting point. -/
private lemma roundtrip {W₁ V₁ W₂ V₂ W' V' : Scheme.{u}}
    {a₁ : (schemeStack W₁).toSchPseudofunctor.StrongTrans F}
    {t₁ : (schemeStack V₁).toSchPseudofunctor.StrongTrans F}
    {a₂ : (schemeStack W₂).toSchPseudofunctor.StrongTrans F}
    {t₂ : (schemeStack V₂).toSchPseudofunctor.StrongTrans F}
    (R₁ : SpaceRep a₁ t₁) (R₂ : SpaceRep a₂ t₂) {x₁ : W' ⟶ W₁} {x₂ : W' ⟶ W₂}
    {y₁ : V' ⟶ V₁} {y₂ : V' ⟶ V₂}
    (φ : (a₁.app (.mk (op W'))).toFunctor.obj (mapObj x₁) ≅
      (a₂.app (.mk (op W'))).toFunctor.obj (mapObj x₂))
    (ψ : (t₁.app (.mk (op V'))).toFunctor.obj (mapObj y₁) ≅
      (t₂.app (.mk (op V'))).toFunctor.obj (mapObj y₂))
    {b : Scheme.{u}ᵒᵖ} {w' w'' : b.unop ⟶ W'} {v' v'' : b.unop ⟶ V'} (hw : w'' = w')
    (hv : v'' = v') {p₁ p₃ : R₁.space.obj b} {p₂ p₂' : R₂.space.obj b} (hp : p₂' = p₂)
    (h₁ : R₁.toSource.app b p₁ = w' ≫ x₁) (h₂ : R₁.toBase.app b p₁ = v' ≫ y₁)
    (h₃ : R₂.toSource.app b p₂ = w' ≫ x₂) (h₄ : R₂.toBase.app b p₂ = v' ≫ y₂)
    (h₃' : R₂.toSource.app b p₂' = w'' ≫ x₂) (h₄' : R₂.toBase.app b p₂' = v'' ≫ y₂)
    (h₅ : R₁.toSource.app b p₃ = w'' ≫ x₁) (h₆ : R₁.toBase.app b p₃ = v'' ≫ y₁)
    (E₁ : triAt R₂ p₂ h₃ h₄ = (yonFam a₁ a₂ φ w').symm ≪≫ triAt R₁ p₁ h₁ h₂ ≪≫
      yonFam t₁ t₂ ψ v')
    (E₂ : triAt R₁ p₃ h₅ h₆ = (yonFam a₂ a₁ φ.symm w'').symm ≪≫
      triAt R₂ p₂' h₃' h₄' ≪≫ yonFam t₂ t₁ ψ.symm v'') :
    p₃ = p₁ := by
  subst hw hv hp
  refine eq_of_triAt_eq R₁ h₅ h₆ h₁ h₂ ?_
  rw [E₂, E₁, yonFam_symm, yonFam_symm, Iso.symm_symm_eq]
  simp only [Iso.trans_assoc, Iso.self_symm_id_assoc, Iso.self_symm_id, Iso.trans_refl]

end helpers

/-- Let `m : h_{U₀} ⟶ F` be a morphism to a pseudofunctor `F` on all schemes and `R'` an algebraic
space representing `U₀ ×_F U₀` (projections `R'.toSource`, `R'.toBase`). Let `a : h_W ⟶ F`,
`t : h_V ⟶ F` and `R` an algebraic space representing `W ×_F V`. Given `e₁ : W' ⟶ W`,
`e₂ : V' ⟶ V`, `s₁ : W' ⟶ U₀`, `s₂ : V' ⟶ U₀` with `a(e₁) ≅ m(s₁)` and `t(e₂) ≅ m(s₂)` in the fibres
of `F`, the presheaves `h_{W'} ×_{U₀} R' ×_{U₀} h_{V'}` and `R ×_{h_W} h_{W'} ×_{h_V} h_{V'}` are
isomorphic. -/
@[blueprint "def.stack_layer.stacks_bridge.atlas_point_lifted_iso"]
theorem nonempty_iso_lifted_overlap {F : SchPseudofunctor.{u}} {U₀ : Scheme.{u}}
    (m : (schemeStack U₀).toSchPseudofunctor.StrongTrans F) (R' : SpaceRep m m)
    {W V : Scheme.{u}} (a : (schemeStack W).toSchPseudofunctor.StrongTrans F)
    (t : (schemeStack V).toSchPseudofunctor.StrongTrans F) (R : SpaceRep a t)
    {W' V' : Scheme.{u}} (e₁ : W' ⟶ W) (s₁ : W' ⟶ U₀)
    (φ₁ : Nonempty ((a.app (.mk (op W'))).toFunctor.obj
          (show ULift.{u + 1} (Discrete (W' ⟶ W)) from ⟨⟨e₁⟩⟩) ≅
        (m.app (.mk (op W'))).toFunctor.obj
          (show ULift.{u + 1} (Discrete (W' ⟶ U₀)) from ⟨⟨s₁⟩⟩)))
    (e₂ : V' ⟶ V) (s₂ : V' ⟶ U₀)
    (φ₂ : Nonempty ((t.app (.mk (op V'))).toFunctor.obj
          (show ULift.{u + 1} (Discrete (V' ⟶ V)) from ⟨⟨e₂⟩⟩) ≅
        (m.app (.mk (op V'))).toFunctor.obj
          (show ULift.{u + 1} (Discrete (V' ⟶ U₀)) from ⟨⟨s₂⟩⟩))) :
    Nonempty (pullback (pullback.snd (yoneda.map s₁) R'.toSource ≫ R'.toBase) (yoneda.map s₂) ≅
      pullback (pullback.fst R.toSource (yoneda.map e₁) ≫ R.toBase) (yoneda.map e₂)) := by
  obtain ⟨φ₁⟩ := φ₁
  obtain ⟨φ₂⟩ := φ₂
  set φ₁' : (a.app (.mk (op W'))).toFunctor.obj (mapObj e₁) ≅
      (m.app (.mk (op W'))).toFunctor.obj (mapObj s₁) :=
    (a.app (.mk (op W'))).toFunctor.mapIso (eqToIso (mapObj_eq e₁)) ≪≫ φ₁ ≪≫
      ((m.app (.mk (op W'))).toFunctor.mapIso (eqToIso (mapObj_eq s₁))).symm with hφ₁'
  set φ₂' : (t.app (.mk (op V'))).toFunctor.obj (mapObj e₂) ≅
      (m.app (.mk (op V'))).toFunctor.obj (mapObj s₂) :=
    (t.app (.mk (op V'))).toFunctor.mapIso (eqToIso (mapObj_eq e₂)) ≪≫ φ₂ ≪≫
      ((m.app (.mk (op V'))).toFunctor.mapIso (eqToIso (mapObj_eq s₂))).symm with hφ₂'
  -- the left side: points `(w, r, v)` with `w : T ⟶ W'`, `r ∈ R'(T)`, `v : T ⟶ V'`
  let wL : pullback (pullback.snd (yoneda.map s₁) R'.toSource ≫ R'.toBase) (yoneda.map s₂) ⟶
      yoneda.obj W' := pullback.fst _ _ ≫ pullback.fst _ _
  let rL : pullback (pullback.snd (yoneda.map s₁) R'.toSource ≫ R'.toBase) (yoneda.map s₂) ⟶
      R'.space := pullback.fst _ _ ≫ pullback.snd _ _
  let vL : pullback (pullback.snd (yoneda.map s₁) R'.toSource ≫ R'.toBase) (yoneda.map s₂) ⟶
      yoneda.obj V' := pullback.snd _ _
  have hL₁ : rL ≫ R'.toSource = wL ≫ yoneda.map s₁ := by
    simp only [rL, wL, Category.assoc, pullback.condition]
  have hL₂ : rL ≫ R'.toBase = vL ≫ yoneda.map s₂ := by
    simp only [rL, vL, Category.assoc, pullback.condition]
  -- the right side: points `(r, w, v)` with `r ∈ R(T)`
  let rR : pullback (pullback.fst R.toSource (yoneda.map e₁) ≫ R.toBase) (yoneda.map e₂) ⟶
      R.space := pullback.fst _ _ ≫ pullback.fst _ _
  let wR : pullback (pullback.fst R.toSource (yoneda.map e₁) ≫ R.toBase) (yoneda.map e₂) ⟶
      yoneda.obj W' := pullback.fst _ _ ≫ pullback.snd _ _
  let vR : pullback (pullback.fst R.toSource (yoneda.map e₁) ≫ R.toBase) (yoneda.map e₂) ⟶
      yoneda.obj V' := pullback.snd _ _
  have hR₁ : rR ≫ R.toSource = wR ≫ yoneda.map e₁ := by
    simp only [rR, wR, Category.assoc, pullback.condition]
  have hR₂ : rR ≫ R.toBase = vR ≫ yoneda.map e₂ := by
    simp only [rR, vR, Category.assoc, pullback.condition]
  obtain ⟨lL, hl₁, hl₂, hlE⟩ := transfer R' R φ₁'.symm φ₂'.symm wL vL rL hL₁ hL₂
  obtain ⟨lR, hr₁, hr₂, hrE⟩ := transfer R R' φ₁' φ₂' wR vR rR hR₁ hR₂
  let fwd := pullback.lift (pullback.lift lL wL hl₁) vL (by rw [pullback.lift_fst_assoc]; exact hl₂)
  let bwd := pullback.lift (pullback.lift wR lR hr₁.symm) vR
    (by rw [pullback.lift_snd_assoc]; exact hr₂)
  have hfw : fwd ≫ wR = wL := by simp [fwd, wR, wL]
  have hfv : fwd ≫ vR = vL := by simp [fwd, vR, vL]
  have hfr : fwd ≫ rR = lL := by simp [fwd, rR]
  have hbw : bwd ≫ wL = wR := by simp [bwd, wR, wL]
  have hbv : bwd ≫ vL = vR := by simp [bwd, vR, vL]
  have hbr : bwd ≫ rL = lR := by simp [bwd, rL]
  have key₁ : fwd ≫ lR = rL := by
    ext b z
    exact roundtrip R' R φ₁'.symm φ₂'.symm (app_eq hfw b z) (app_eq hfv b z) (app_eq hfr b z)
      _ _ _ _ _ _ _ _ (hlE b z) (hrE b (fwd.app b z))
  have key₂ : bwd ≫ lL = rR := by
    ext b z
    exact roundtrip R R' φ₁' φ₂' (app_eq hbw b z) (app_eq hbv b z) (app_eq hbr b z)
      _ _ _ _ _ _ _ _ (hrE b z) (hlE b (bwd.app b z))
  refine ⟨⟨fwd, bwd, ?_, ?_⟩⟩
  · apply pullback.hom_ext
    · apply pullback.hom_ext
      · simpa [bwd, wL] using hfw
      · simpa [bwd, rL] using key₁
    · simpa [bwd, vL] using hfv
  · apply pullback.hom_ext
    · apply pullback.hom_ext
      · simpa [fwd, rR] using key₂
      · simpa [fwd, wR] using hbw
    · simpa [fwd, vR] using hbv

/-- Generalised one-sided lifted overlap: given representations `R1` of `a1 ×_F t1` and `R2` of
`a2 ×_F t2`, a scheme `W'` with maps `x1 : W' ⟶ W1`, `x2 : W' ⟶ W2` and an isomorphism
`a1(x1) ≅ a2(x2)` in the fibre over `W'`, and a scheme `V'` with maps `y1 : V' ⟶ V1`,
`y2 : V' ⟶ V2` and an isomorphism `t1(y1) ≅ t2(y2)` in the fibre over `V'`, the presheaves
`h_{W'} ×_{x1} R1 ×_{y1} h_{V'}` and `R2 ×_{x2} h_{W'} ×_{y2} h_{V'}` (nested pullbacks
`(w, r, v)`) are isomorphic, compatibly with the `h_{W'}`- and `h_{V'}`-coordinates. -/
@[blueprint "HodgeAtoms.Stack.StacksBridge.nonempty_iso_lifted_overlap_general"]
theorem nonempty_iso_lifted_overlap_general {F : SchPseudofunctor.{u}}
    {W1 V1 W2 V2 W' V' : Scheme.{u}}
    {a1 : (schemeStack W1).toSchPseudofunctor.StrongTrans F}
    {t1 : (schemeStack V1).toSchPseudofunctor.StrongTrans F}
    {a2 : (schemeStack W2).toSchPseudofunctor.StrongTrans F}
    {t2 : (schemeStack V2).toSchPseudofunctor.StrongTrans F}
    (R1 : SpaceRep a1 t1) (R2 : SpaceRep a2 t2)
    {x1 : W' ⟶ W1} {x2 : W' ⟶ W2} {y1 : V' ⟶ V1} {y2 : V' ⟶ V2}
    (φ : (a1.app (.mk (op W'))).toFunctor.obj
          (show ULift.{u + 1} (Discrete (W' ⟶ W1)) from ⟨⟨x1⟩⟩) ≅
        (a2.app (.mk (op W'))).toFunctor.obj
          (show ULift.{u + 1} (Discrete (W' ⟶ W2)) from ⟨⟨x2⟩⟩))
    (ψ : (t1.app (.mk (op V'))).toFunctor.obj
          (show ULift.{u + 1} (Discrete (V' ⟶ V1)) from ⟨⟨y1⟩⟩) ≅
        (t2.app (.mk (op V'))).toFunctor.obj
          (show ULift.{u + 1} (Discrete (V' ⟶ V2)) from ⟨⟨y2⟩⟩)) :
    ∃ (ι : pullback (pullback.snd (yoneda.map x1) R1.toSource ≫ R1.toBase) (yoneda.map y1) ≅
        pullback (pullback.fst R2.toSource (yoneda.map x2) ≫ R2.toBase) (yoneda.map y2)),
      (ι.hom ≫ (pullback.fst _ _ ≫ pullback.snd _ _)) =
        (pullback.fst _ _ ≫ pullback.fst _ _) ∧
      (ι.hom ≫ pullback.snd _ _) = pullback.snd _ _ := by
  set φ' : (a1.app (.mk (op W'))).toFunctor.obj (mapObj x1) ≅
      (a2.app (.mk (op W'))).toFunctor.obj (mapObj x2) :=
    (a1.app (.mk (op W'))).toFunctor.mapIso (eqToIso (mapObj_eq x1)) ≪≫ φ ≪≫
      ((a2.app (.mk (op W'))).toFunctor.mapIso (eqToIso (mapObj_eq x2))).symm with hφ'
  set ψ' : (t1.app (.mk (op V'))).toFunctor.obj (mapObj y1) ≅
      (t2.app (.mk (op V'))).toFunctor.obj (mapObj y2) :=
    (t1.app (.mk (op V'))).toFunctor.mapIso (eqToIso (mapObj_eq y1)) ≪≫ ψ ≪≫
      ((t2.app (.mk (op V'))).toFunctor.mapIso (eqToIso (mapObj_eq y2))).symm with hψ'
  let wL : pullback (pullback.snd (yoneda.map x1) R1.toSource ≫ R1.toBase) (yoneda.map y1) ⟶
      yoneda.obj W' := pullback.fst _ _ ≫ pullback.fst _ _
  let rL : pullback (pullback.snd (yoneda.map x1) R1.toSource ≫ R1.toBase) (yoneda.map y1) ⟶
      R1.space := pullback.fst _ _ ≫ pullback.snd _ _
  let vL : pullback (pullback.snd (yoneda.map x1) R1.toSource ≫ R1.toBase) (yoneda.map y1) ⟶
      yoneda.obj V' := pullback.snd _ _
  have hL₁ : rL ≫ R1.toSource = wL ≫ yoneda.map x1 := by
    simp only [rL, wL, Category.assoc, pullback.condition]
  have hL₂ : rL ≫ R1.toBase = vL ≫ yoneda.map y1 := by
    simp only [rL, vL, Category.assoc, pullback.condition]
  let rR : pullback (pullback.fst R2.toSource (yoneda.map x2) ≫ R2.toBase) (yoneda.map y2) ⟶
      R2.space := pullback.fst _ _ ≫ pullback.fst _ _
  let wR : pullback (pullback.fst R2.toSource (yoneda.map x2) ≫ R2.toBase) (yoneda.map y2) ⟶
      yoneda.obj W' := pullback.fst _ _ ≫ pullback.snd _ _
  let vR : pullback (pullback.fst R2.toSource (yoneda.map x2) ≫ R2.toBase) (yoneda.map y2) ⟶
      yoneda.obj V' := pullback.snd _ _
  have hR₁ : rR ≫ R2.toSource = wR ≫ yoneda.map x2 := by
    simp only [rR, wR, Category.assoc, pullback.condition]
  have hR₂ : rR ≫ R2.toBase = vR ≫ yoneda.map y2 := by
    simp only [rR, vR, Category.assoc, pullback.condition]
  obtain ⟨lL, hl₁, hl₂, hlE⟩ := transfer R1 R2 φ' ψ' wL vL rL hL₁ hL₂
  obtain ⟨lR, hr₁, hr₂, hrE⟩ := transfer R2 R1 φ'.symm ψ'.symm wR vR rR hR₁ hR₂
  let fwd := pullback.lift (pullback.lift lL wL hl₁) vL (by rw [pullback.lift_fst_assoc]; exact hl₂)
  let bwd := pullback.lift (pullback.lift wR lR hr₁.symm) vR
    (by rw [pullback.lift_snd_assoc]; exact hr₂)
  have hfw : fwd ≫ wR = wL := by simp [fwd, wR, wL]
  have hfv : fwd ≫ vR = vL := by simp [fwd, vR, vL]
  have hfr : fwd ≫ rR = lL := by simp [fwd, rR]
  have hbw : bwd ≫ wL = wR := by simp [bwd, wR, wL]
  have hbv : bwd ≫ vL = vR := by simp [bwd, vR, vL]
  have hbr : bwd ≫ rL = lR := by simp [bwd, rL]
  have key₁ : fwd ≫ lR = rL := by
    ext b z
    exact roundtrip R1 R2 φ' ψ' (app_eq hfw b z) (app_eq hfv b z) (app_eq hfr b z)
      _ _ _ _ _ _ _ _ (hlE b z) (hrE b (fwd.app b z))
  have key₂ : bwd ≫ lL = rR := by
    ext b z
    exact roundtrip R2 R1 φ'.symm ψ'.symm (app_eq hbw b z) (app_eq hbv b z) (app_eq hbr b z)
      _ _ _ _ _ _ _ _ (hrE b z) (hlE b (bwd.app b z))
  refine ⟨⟨fwd, bwd, ?_, ?_⟩, hfw, hfv⟩
  · apply pullback.hom_ext
    · apply pullback.hom_ext
      · simpa [bwd, wL] using hfw
      · simpa [bwd, rL] using key₁
    · simpa [bwd, vL] using hfv
  · apply pullback.hom_ext
    · apply pullback.hom_ext
      · simpa [fwd, rR] using key₂
      · simpa [fwd, wR] using hbw
    · simpa [fwd, vR] using hbv

end HodgeAtoms.Stack.StacksBridge

