module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.representation_projection
import HodgeAtoms.Nodes.«def».stack_layer.representation_projection.toBase_app
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points_public.pointOf_eq_iff
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points_public.pointOf_restrict
import HodgeAtoms.Nodes.«def».stack_layer.stack_two_fibre_products.is_stack_public.twoFibreProduct_map_obj_iso_hom
import HodgeAtoms.Nodes.«def».stack_layer.stack_two_fibre_products_public.twoFibreProductMapComp_app

public section

open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Pseudofunctor.StrongTrans

universe u

namespace HodgeAtoms.Stack

/-- A lift of a scheme leg identifies the represented fibre with the base change of the
represented overlap, with the inverse comparison obtained by composing the fibre isomorphisms. -/
@[blueprint "space_rep_point_fibre_pullback"]
theorem spaceRep_pointFibrePullback
    {F G : SchPseudofunctor.{u}} (f : F.StrongTrans G) {S T : Scheme.{u}}
    (g : (schemeStack S).toSchPseudofunctor.StrongTrans G)
    (t : (schemeStack T).toSchPseudofunctor.StrongTrans G)
    (l : T ⟶ S)
    (b₀ : CategoricalPullback (g.app ⟨op T⟩).toFunctor (t.app ⟨op T⟩).toFunctor)
    (hl : b₀.fst = ULift.up (Discrete.mk l))
    (ht : b₀.snd = ULift.up (Discrete.mk (𝟙 T)))
    (R : SpaceRep f t) (O : SpaceRep f g) :
    ∃ τ : R.space ⟶ O.space,
      IsPullback τ R.toBase O.toBase (yoneda.map l) ∧
      ∀ (B : Scheme.{u}) (r : R.space.obj (op B)) (k : B ⟶ T),
        R.toBase.app (op B) r = k →
        ∀ b : CategoricalPullback (g.app ⟨op B⟩).toFunctor (t.app ⟨op B⟩).toFunctor,
          Nonempty (((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} g t k.op).obj b₀) ≅ b) →
          let d := (O.equiv (op B)).obj (ULift.up (Discrete.mk (τ.app (op B) r)))
          let c := (R.equiv (op B)).obj (ULift.up (Discrete.mk r))
          ∃ hm : d.snd = b.fst, Nonempty
            (c ≅ ⟨d.fst, b.snd, d.iso ≪≫ (g.app ⟨op B⟩).toFunctor.mapIso (eqToIso hm) ≪≫ b.iso⟩) := by
  classical
  -- The underlying scheme morphisms of the object obtained by restricting `b₀`.
  have hbb_fst : ∀ {B : Scheme.{u}} (k : B ⟶ T),
      Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj S) (op B)
        (((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} g t k.op).obj b₀).fst) = k ≫ l := by
    intro B k
    rw [TauCeti.Stack.twoFiberProduct.map_obj_fst]
    exact (Pseudofunctor.ofPresheaf.objEquiv_map_toFunctor_obj (P := yoneda.obj S)
      k.op.toLoc b₀.fst).trans (by rw [hl]; rfl)
  have hbb_snd : ∀ {B : Scheme.{u}} (k : B ⟶ T),
      Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj T) (op B)
        (((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} g t k.op).obj b₀).snd) = k := by
    intro B k
    rw [TauCeti.Stack.twoFiberProduct.map_obj_snd]
    exact (Pseudofunctor.ofPresheaf.objEquiv_map_toFunctor_obj (P := yoneda.obj T)
      k.op.toLoc b₀.snd).trans (by rw [ht]; show k ≫ 𝟙 T = k; simp)
  -- The second component of `R.objOf r` is the restriction of `b₀.snd`.
  have hcs : ∀ {B : Scheme.{u}} (r : R.space.obj (op B)),
      (R.objOf r).snd =
        (((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} g t (R.toBase.app (op B) r).op).obj b₀).snd) := by
    intro B r
    apply (Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj T) (op B)).injective
    rw [hbb_snd]
    exact (R.toBase_app (op B) r).symm
  -- Objects of a scheme fibre are determined by their underlying morphism, and
  -- morphisms there are equality morphisms.
  have hdisc_eq : ∀ {B U : Scheme.{u}}
      {x y : (schemeStack U).toSchPseudofunctor.obj ⟨op B⟩},
      Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj U) (op B) x =
        Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj U) (op B) y → x = y := by
    intro B U x y h
    exact (Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj U) (op B)).injective h
  have hdisc_hom : ∀ {B U : Scheme.{u}}
      {x y : (schemeStack U).toSchPseudofunctor.obj ⟨op B⟩} (φ : x ⟶ y),
      φ = eqToHom (hdisc_eq (Pseudofunctor.ofPresheaf.eq_of_hom (P := yoneda.obj U) φ)) :=
    fun _ => Discrete.hom_eq
  -- Transport of the comparison isomorphism of a restricted `b₀` along an equality.
  have hbb_trans : ∀ {B : Scheme.{u}}
      {b₁ b₂ : CategoricalPullback (g.app ⟨op B⟩).toFunctor (t.app ⟨op B⟩).toFunctor}
      (h : b₁ = b₂) (φf : b₁.fst ⟶ b₂.fst),
      b₁.iso.inv ≫ (g.app ⟨op B⟩).toFunctor.map φf ≫ b₂.iso.hom =
        (t.app ⟨op B⟩).toFunctor.map (eqToHom (congrArg CategoricalPullback.snd h)) := by
    intro B b₁ b₂ h φf
    subst h
    rw [show φf = 𝟙 _ from Discrete.hom_eq]
    simp
  have hbb_trans_snd : ∀ {B : Scheme.{u}}
      {b₁ b₂ : CategoricalPullback (g.app ⟨op B⟩).toFunctor (t.app ⟨op B⟩).toFunctor}
      (h : b₁ = b₂),
      b₁.iso.inv ≫ (g.app ⟨op B⟩).toFunctor.map (eqToHom (congrArg CategoricalPullback.fst h)) =
        (t.app ⟨op B⟩).toFunctor.map (eqToHom (congrArg CategoricalPullback.snd h)) ≫
          b₂.iso.inv := by
    intro B b₁ b₂ h
    subst h
    simp
  -- The object of the `f`-`g` fibre attached to a point of `R`.
  let eOf : ∀ {B : Scheme.{u}}, R.space.obj (op B) →
      CategoricalPullback (f.app ⟨op B⟩).toFunctor (g.app ⟨op B⟩).toFunctor :=
    fun {B} r => ⟨(R.objOf r).fst,
      (((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} g t (R.toBase.app (op B) r).op).obj b₀).fst),
      (R.objOf r).iso ≪≫ (t.app ⟨op B⟩).toFunctor.mapIso (eqToIso (hcs r)) ≪≫
        (((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} g t (R.toBase.app (op B) r).op).obj b₀).iso).symm⟩
  have heOf_fst : ∀ {B : Scheme.{u}} (r : R.space.obj (op B)), (eOf r).fst = (R.objOf r).fst :=
    fun r => rfl
  have heOf_snd : ∀ {B : Scheme.{u}} (r : R.space.obj (op B)),
      (eOf r).snd =
        (((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} g t (R.toBase.app (op B) r).op).obj b₀).fst) :=
    fun r => rfl
  have heOf_iso : ∀ {B : Scheme.{u}} (r : R.space.obj (op B)),
      (eOf r).iso.hom = (R.objOf r).iso.hom ≫
        (t.app ⟨op B⟩).toFunctor.map (eqToHom (hcs r)) ≫
        (((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} g t (R.toBase.app (op B) r).op).obj b₀).iso).inv :=
    fun r => rfl
  -- Restriction compatibility of `eOf`.
  have hnat_e : ∀ {B B' : Scheme.{u}} (v : op B ⟶ op B') (r : R.space.obj (op B)),
      Nonempty (((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} f g v).obj (eOf r)) ≅
        eOf (R.space.map v r)) := by
    intro B B' v r
    have hk' : R.toBase.app (op B') (R.space.map v r) =
        v.unop ≫ R.toBase.app (op B) r :=
      NatTrans.naturality_apply R.toBase v r
    have hkop : (R.toBase.app (op B') (R.space.map v r)).op =
        (R.toBase.app (op B) r).op ≫ v := by
      simp [hk']
    obtain ⟨α⟩ : Nonempty ((R.objOf (R.space.map v r)) ≅
        ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} f t v).obj (R.objOf r))) :=
      ⟨(R.naturality v).app ⟨⟨r⟩⟩⟩
    obtain ⟨μ⟩ : Nonempty ((((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} g t (R.toBase.app (op B') (R.space.map v r)).op).obj b₀)) ≅ ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} g t v).obj (((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} g t (R.toBase.app (op B) r).op).obj b₀)))) := by
      rw [hkop]
      exact ⟨(TauCeti.Stack.twoFiberProduct.mapCompIso g t (R.toBase.app (op B) r).op v
        ((R.toBase.app (op B) r).op ≫ v) rfl).app b₀⟩
    have heq2 : ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} f g v).obj (eOf r)).snd =
        (eOf (R.space.map v r)).snd :=
      hdisc_eq (by
        calc Pseudofunctor.ofPresheaf.objEquiv (op B')
              (((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} f g v).obj (eOf r)).snd)
            = v.unop ≫ (R.toBase.app (op B) r ≫ l) := by
              rw [TauCeti.Stack.twoFiberProduct.map_obj_snd]
              exact (Pseudofunctor.ofPresheaf.objEquiv_map_toFunctor_obj
                (P := yoneda.obj S) v.toLoc (eOf r).snd).trans
                (congrArg (fun z => (yoneda.obj S).map v z) (by
                  rw [heOf_snd]; exact hbb_fst _))
          _ = (v.unop ≫ R.toBase.app (op B) r) ≫ l := (Category.assoc _ _ _).symm
          _ = Pseudofunctor.ofPresheaf.objEquiv (op B') (eOf (R.space.map v r)).snd := by
              rw [heOf_snd, hbb_fst, hk'])
    have hα_eq : ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} f t v).obj (R.objOf r)).snd =
        (R.objOf (R.space.map v r)).snd :=
      hdisc_eq (Pseudofunctor.ofPresheaf.eq_of_hom (P := yoneda.obj T) α.inv.snd)
    have hα_snd : α.inv.snd = eqToHom hα_eq := hdisc_hom α.inv.snd
    have hμfst_eq : (((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} g t (R.toBase.app (op B') (R.space.map v r)).op).obj b₀)).fst = ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} g t v).obj (((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} g t (R.toBase.app (op B) r).op).obj b₀))).fst :=
      hdisc_eq (Pseudofunctor.ofPresheaf.eq_of_hom (P := yoneda.obj S) μ.hom.fst)
    have hμfst : μ.hom.fst = eqToHom hμfst_eq := hdisc_hom μ.hom.fst
    have hμsnd_eq : (((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} g t (R.toBase.app (op B') (R.space.map v r)).op).obj b₀)).snd = ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} g t v).obj (((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} g t (R.toBase.app (op B) r).op).obj b₀))).snd :=
      hdisc_eq (Pseudofunctor.ofPresheaf.eq_of_hom (P := yoneda.obj T) μ.hom.snd)
    have hμsnd : μ.hom.snd = eqToHom hμsnd_eq := hdisc_hom μ.hom.snd
    have hμhom : ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} g t v).obj (((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} g t (R.toBase.app (op B) r).op).obj b₀))).iso.hom =
        (g.app ⟨op B'⟩).toFunctor.map (eqToHom heq2) ≫ (((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} g t (R.toBase.app (op B') (R.space.map v r)).op).obj b₀)).iso.hom ≫
          (t.app ⟨op B'⟩).toFunctor.map (eqToHom hμsnd_eq) := by
      have hw := μ.hom.w
      rw [hμfst, hμsnd] at hw
      have hgg : (g.app ⟨op B'⟩).toFunctor.map (eqToHom heq2) ≫
          (g.app ⟨op B'⟩).toFunctor.map (eqToHom hμfst_eq) = 𝟙 _ := by
        rw [← CategoryTheory.Functor.map_comp, eqToHom_trans]
        exact CategoryTheory.Functor.map_id _ _
      have step_a : ((g.app ⟨op B'⟩).toFunctor.map (eqToHom heq2) ≫
          (g.app ⟨op B'⟩).toFunctor.map (eqToHom hμfst_eq)) ≫ ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} g t v).obj (((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} g t (R.toBase.app (op B) r).op).obj b₀))).iso.hom =
          ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} g t v).obj (((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} g t (R.toBase.app (op B) r).op).obj b₀))).iso.hom := by
        rw [hgg]
        exact Category.id_comp _
      have step_b : ((g.app ⟨op B'⟩).toFunctor.map (eqToHom heq2) ≫
          (g.app ⟨op B'⟩).toFunctor.map (eqToHom hμfst_eq)) ≫ ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} g t v).obj (((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} g t (R.toBase.app (op B) r).op).obj b₀))).iso.hom =
          (g.app ⟨op B'⟩).toFunctor.map (eqToHom heq2) ≫ (((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} g t (R.toBase.app (op B') (R.space.map v r)).op).obj b₀)).iso.hom ≫
            (t.app ⟨op B'⟩).toFunctor.map (eqToHom hμsnd_eq) := by
        rw [Category.assoc, hw]
      exact step_a.symm.trans step_b
    have hμinv_eq : (t.app ⟨op B'⟩).toFunctor.map (eqToHom hμsnd_eq) ≫
        ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} g t v).obj (((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} g t (R.toBase.app (op B) r).op).obj b₀))).iso.inv ≫ (g.app ⟨op B'⟩).toFunctor.map (eqToHom heq2) =
        (((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} g t (R.toBase.app (op B') (R.space.map v r)).op).obj b₀)).iso.inv := by
      rw [← cancel_mono ((g.app ⟨op B'⟩).toFunctor.map (eqToHom heq2.symm))]
      have hgg : (g.app ⟨op B'⟩).toFunctor.map (eqToHom heq2) ≫
          (g.app ⟨op B'⟩).toFunctor.map (eqToHom heq2.symm) = 𝟙 _ := by
        rw [← CategoryTheory.Functor.map_comp, eqToHom_trans]
        exact CategoryTheory.Functor.map_id _ _
      have hgmap : (g.app ⟨op B'⟩).toFunctor.map (eqToHom (heq2.symm.trans heq2)) = 𝟙 _ :=
        CategoryTheory.Functor.map_id _ _
      simp only [Category.assoc]
      erw [hgg, Category.comp_id, Iso.comp_inv_eq, hμhom]
      simp only [Category.assoc, ← CategoryTheory.Functor.map_comp_assoc, eqToHom_trans, hgmap,
        Category.id_comp, Category.comp_id, Iso.inv_hom_id_assoc]
    have ht_nat : (G.map v.toLoc).toFunctor.map
          ((t.app ⟨op B⟩).toFunctor.map (eqToHom (hcs r))) ≫
          (t.naturality v.toLoc).inv.toNatTrans.app (((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} g t (R.toBase.app (op B) r).op).obj b₀)).snd =
        (t.naturality v.toLoc).inv.toNatTrans.app (R.objOf r).snd ≫
          (t.app ⟨op B'⟩).toFunctor.map
            ((((schemeStack T).toSchPseudofunctor.map v.toLoc).toFunctor.map
              (eqToHom (hcs r)))) :=
      (t.naturality v.toLoc).inv.toNatTrans.naturality (eqToHom (hcs r))
    have hinv_mapbb : ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} g t v).obj (((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} g t (R.toBase.app (op B) r).op).obj b₀))).iso.inv =
        (t.naturality v.toLoc).hom.toNatTrans.app (((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} g t (R.toBase.app (op B) r).op).obj b₀)).snd ≫
          (G.map v.toLoc).toFunctor.map (((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} g t (R.toBase.app (op B) r).op).obj b₀)).iso.inv ≫
          (g.naturality v.toLoc).inv.toNatTrans.app (((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} g t (R.toBase.app (op B) r).op).obj b₀)).fst := by
      rw [TauCeti.Stack.twoFiberProduct.map_obj_iso]
      simp only [TauCeti.Stack.twoFiberProduct.mapIso, Iso.trans_inv, Iso.symm_inv,
        CategoryTheory.Functor.mapIso_inv]
      simp [Cat.Hom.toNatIso]
      rfl
    refine ⟨CategoricalPullback.mkIso
      { hom := α.inv.fst, inv := α.hom.fst,
        hom_inv_id := congrArg CategoricalPullback.Hom.fst α.inv_hom_id,
        inv_hom_id := congrArg CategoricalPullback.Hom.fst α.hom_inv_id }
      (eqToIso heq2) ?_⟩
    have hwα := α.inv.w
    have hmapc_iso : ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} f t v).obj
        (R.objOf r)).iso.hom =
        (f.naturality v.toLoc).hom.toNatTrans.app (R.objOf r).fst ≫
          (G.map v.toLoc).toFunctor.map (R.objOf r).iso.hom ≫
          (t.naturality v.toLoc).inv.toNatTrans.app (R.objOf r).snd :=
      twoFibreProduct_map_obj_iso_hom f t v (R.objOf r)
    have hmap_e_iso : ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} f g v).obj
        (eOf r)).iso.hom =
        (f.naturality v.toLoc).hom.toNatTrans.app (eOf r).fst ≫
          (G.map v.toLoc).toFunctor.map (eOf r).iso.hom ≫
          (g.naturality v.toLoc).inv.toNatTrans.app (eOf r).snd :=
      twoFibreProduct_map_obj_iso_hom f g v (eOf r)
    have hcomb : (t.app ⟨op B'⟩).toFunctor.map
        (eqToHom ((hα_eq.trans (hcs (R.space.map v r))).trans hμsnd_eq)) =
        (t.app ⟨op B'⟩).toFunctor.map
          (((schemeStack T).toSchPseudofunctor.map v.toLoc).toFunctor.map
            (eqToHom (hcs r))) := by
      rw [eqToHom_map, eqToHom_map, eqToHom_map]
      rfl
    have step1 : (f.app ⟨op B'⟩).toFunctor.map α.inv.fst ≫ (eOf (R.space.map v r)).iso.hom =
        ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} f t v).obj (R.objOf r)).iso.hom ≫
            (t.app ⟨op B'⟩).toFunctor.map α.inv.snd ≫
            (t.app ⟨op B'⟩).toFunctor.map (eqToHom (hcs (R.space.map v r))) ≫
            (((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} g t (R.toBase.app (op B') (R.space.map v r)).op).obj b₀)).iso.inv := by
          rw [heOf_iso (R.space.map v r)]
          simp only [← Category.assoc]
          rw [hwα]
    have step2 : ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} f t v).obj (R.objOf r)).iso.hom ≫
            (t.app ⟨op B'⟩).toFunctor.map α.inv.snd ≫
            (t.app ⟨op B'⟩).toFunctor.map (eqToHom (hcs (R.space.map v r))) ≫
            (((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} g t (R.toBase.app (op B') (R.space.map v r)).op).obj b₀)).iso.inv =
        (f.naturality v.toLoc).hom.toNatTrans.app (R.objOf r).fst ≫
            (G.map v.toLoc).toFunctor.map (R.objOf r).iso.hom ≫
            (t.naturality v.toLoc).inv.toNatTrans.app (R.objOf r).snd ≫
            (t.app ⟨op B'⟩).toFunctor.map
              (eqToHom ((hα_eq.trans (hcs (R.space.map v r))).trans hμsnd_eq)) ≫
            ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} g t v).obj (((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} g t (R.toBase.app (op B) r).op).obj b₀))).iso.inv ≫ (g.app ⟨op B'⟩).toFunctor.map (eqToHom heq2) := by
          rw [hmapc_iso, hα_snd, ← hμinv_eq]
          simp only [Category.assoc, ← CategoryTheory.Functor.map_comp_assoc, eqToHom_trans]
          erw [Category.assoc, Category.assoc, Category.assoc]
          rfl
    have step3 : (f.naturality v.toLoc).hom.toNatTrans.app (R.objOf r).fst ≫
            (G.map v.toLoc).toFunctor.map (R.objOf r).iso.hom ≫
            (t.naturality v.toLoc).inv.toNatTrans.app (R.objOf r).snd ≫
            (t.app ⟨op B'⟩).toFunctor.map
              (eqToHom ((hα_eq.trans (hcs (R.space.map v r))).trans hμsnd_eq)) ≫
            ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} g t v).obj (((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} g t (R.toBase.app (op B) r).op).obj b₀))).iso.inv ≫ (g.app ⟨op B'⟩).toFunctor.map (eqToHom heq2) =
        (f.naturality v.toLoc).hom.toNatTrans.app (R.objOf r).fst ≫
            (G.map v.toLoc).toFunctor.map (R.objOf r).iso.hom ≫
            (G.map v.toLoc).toFunctor.map
              ((t.app ⟨op B⟩).toFunctor.map (eqToHom (hcs r))) ≫
            (t.naturality v.toLoc).inv.toNatTrans.app (((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} g t (R.toBase.app (op B) r).op).obj b₀)).snd ≫
            ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} g t v).obj (((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} g t (R.toBase.app (op B) r).op).obj b₀))).iso.inv ≫ (g.app ⟨op B'⟩).toFunctor.map (eqToHom heq2) := by
          erw [hcomb]
          have ht2 := congrArg
            (fun z => z ≫ ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} g t v).obj (((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} g t (R.toBase.app (op B) r).op).obj b₀))).iso.inv ≫
              (g.app ⟨op B'⟩).toFunctor.map (eqToHom heq2)) ht_nat
          have ht3 : (G.map v.toLoc).toFunctor.map
                ((t.app ⟨op B⟩).toFunctor.map (eqToHom (hcs r))) ≫
                (t.naturality v.toLoc).inv.toNatTrans.app (((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} g t (R.toBase.app (op B) r).op).obj b₀)).snd ≫
                ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} g t v).obj (((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} g t (R.toBase.app (op B) r).op).obj b₀))).iso.inv ≫ (g.app ⟨op B'⟩).toFunctor.map (eqToHom heq2) =
              (t.naturality v.toLoc).inv.toNatTrans.app (R.objOf r).snd ≫
                (t.app ⟨op B'⟩).toFunctor.map
                  ((((schemeStack T).toSchPseudofunctor.map v.toLoc).toFunctor.map
                    (eqToHom (hcs r)))) ≫
                ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} g t v).obj (((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} g t (R.toBase.app (op B) r).op).obj b₀))).iso.inv ≫ (g.app ⟨op B'⟩).toFunctor.map (eqToHom heq2) :=
            (Category.assoc ((G.map v.toLoc).toFunctor.map ((t.app ⟨op B⟩).toFunctor.map (eqToHom (hcs r)))) ((t.naturality v.toLoc).inv.toNatTrans.app (((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} g t (R.toBase.app (op B) r).op).obj b₀)).snd) (((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} g t v).obj (((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} g t (R.toBase.app (op B) r).op).obj b₀))).iso.inv ≫ (g.app ⟨op B'⟩).toFunctor.map (eqToHom heq2))).symm.trans
              (ht2.trans (Category.assoc ((t.naturality v.toLoc).inv.toNatTrans.app (R.objOf r).snd) ((t.app ⟨op B'⟩).toFunctor.map ((((schemeStack T).toSchPseudofunctor.map v.toLoc).toFunctor.map (eqToHom (hcs r))))) (((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} g t v).obj (((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} g t (R.toBase.app (op B) r).op).obj b₀))).iso.inv ≫ (g.app ⟨op B'⟩).toFunctor.map (eqToHom heq2))))
          exact congrArg (fun z => (f.naturality v.toLoc).hom.toNatTrans.app (R.objOf r).fst ≫
            (G.map v.toLoc).toFunctor.map (R.objOf r).iso.hom ≫ z) ht3.symm
    have step4 : (f.naturality v.toLoc).hom.toNatTrans.app (R.objOf r).fst ≫
            (G.map v.toLoc).toFunctor.map (R.objOf r).iso.hom ≫
            (G.map v.toLoc).toFunctor.map
              ((t.app ⟨op B⟩).toFunctor.map (eqToHom (hcs r))) ≫
            (t.naturality v.toLoc).inv.toNatTrans.app (((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} g t (R.toBase.app (op B) r).op).obj b₀)).snd ≫
            ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} g t v).obj (((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} g t (R.toBase.app (op B) r).op).obj b₀))).iso.inv ≫ (g.app ⟨op B'⟩).toFunctor.map (eqToHom heq2) =
        ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} f g v).obj (eOf r)).iso.hom ≫
            (g.app ⟨op B'⟩).toFunctor.map (eqToHom heq2) := by
          rw [hmap_e_iso, hinv_mapbb, heOf_iso r]
          repeat erw [Category.assoc]
          erw [Cat.Hom.inv_hom_id_toNatTrans_app_assoc]
          simp only [heOf_fst, heOf_snd, ← CategoryTheory.Functor.map_comp_assoc]
          repeat erw [Category.assoc]
          rfl
    exact step1.trans (step2.trans (step3.trans step4))
  -- The map `τ`.
  let τ : R.space ⟶ O.space :=
    { app := fun Bop => TypeCat.ofHom (fun r => O.pointOf (eOf (B := Bop.unop) r))
      naturality := by
        intro Bop Bop' v
        apply ConcreteCategory.hom_ext
        intro r
        change O.pointOf (eOf (B := Bop'.unop) (R.space.map v r)) =
          O.space.map v (O.pointOf (eOf (B := Bop.unop) r))
        rw [← O.pointOf_restrict v (eOf (B := Bop.unop) r)]
        obtain ⟨e⟩ := hnat_e (B := Bop.unop) (B' := Bop'.unop) v r
        exact (O.pointOf_eq_iff).2 ⟨e.symm⟩ }
  have hτ_app : ∀ {B : Scheme.{u}} (r : R.space.obj (op B)),
      τ.app (op B) r = O.pointOf (eOf r) := fun r => rfl
  have hcomm : τ ≫ O.toBase = R.toBase ≫ yoneda.map l := by
    ext Bop x
    change O.toBase.app Bop (O.pointOf (eOf (B := Bop.unop) x)) = R.toBase.app Bop x ≫ l
    rw [O.toBase_app]
    obtain ⟨ψ⟩ := (O.pointOf_eq_iff (c := O.objOf (O.pointOf (eOf (B := Bop.unop) x)))
      (d := eOf (B := Bop.unop) x)).1 (by rw [O.pointOf_objOf])
    have hψ := Pseudofunctor.ofPresheaf.eq_of_hom (P := yoneda.obj S) ψ.hom.snd
    rw [heOf_snd, hbb_fst] at hψ
    exact hψ
  let fwd : R.space ⟶ pullback O.toBase (yoneda.map l) := pullback.lift τ R.toBase hcomm
  have hfwd_fst : fwd ≫ pullback.fst O.toBase (yoneda.map l) = τ :=
    pullback.lift_fst τ R.toBase hcomm
  have hfwd_snd : fwd ≫ pullback.snd O.toBase (yoneda.map l) = R.toBase :=
    pullback.lift_snd τ R.toBase hcomm
  have hfwd_iso : IsIso fwd := by
    rw [NatTrans.isIso_iff_isIso_app]
    intro Bop
    rw [isIso_iff_bijective]
    constructor
    · intro x₁ x₂ hx
      have h1 : τ.app Bop x₁ = τ.app Bop x₂ := by
        have h_eq := congrArg ((pullback.fst O.toBase (yoneda.map l)).app Bop) hx
        have hf1 := congrArg (fun k : R.space ⟶ O.space => k.app Bop x₁) hfwd_fst
        have hf2 := congrArg (fun k : R.space ⟶ O.space => k.app Bop x₂) hfwd_fst
        exact hf1.symm.trans (h_eq.trans hf2)
      have h2 : R.toBase.app Bop x₁ = R.toBase.app Bop x₂ := by
        have h_eq := congrArg ((pullback.snd O.toBase (yoneda.map l)).app Bop) hx
        have hs1 := congrArg (fun k : R.space ⟶ yoneda.obj T => k.app Bop x₁) hfwd_snd
        have hs2 := congrArg (fun k : R.space ⟶ yoneda.obj T => k.app Bop x₂) hfwd_snd
        exact hs1.symm.trans (h_eq.trans hs2)
      obtain ⟨e'⟩ := (O.pointOf_eq_iff (c := eOf (B := Bop.unop) x₁)
        (d := eOf (B := Bop.unop) x₂)).1 (by
        rw [← hτ_app (B := Bop.unop) x₁, ← hτ_app (B := Bop.unop) x₂]; exact h1)
      have hsnd12 : (R.objOf x₁).snd = (R.objOf x₂).snd :=
        hdisc_eq ((R.toBase_app Bop x₁).symm.trans (h2.trans (R.toBase_app Bop x₂)))
      have hbb_eq : ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} g t (R.toBase.app Bop x₁).op).obj b₀) =
          ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} g t (R.toBase.app Bop x₂).op).obj b₀) := by
        rw [h2]
      have hc : (R.objOf x₁) ≅ (R.objOf x₂) :=
        CategoricalPullback.mkIso
          { hom := e'.hom.fst, inv := e'.inv.fst
            hom_inv_id := congrArg CategoricalPullback.Hom.fst e'.hom_inv_id
            inv_hom_id := congrArg CategoricalPullback.Hom.fst e'.inv_hom_id }
          (eqToIso hsnd12) (by
            have hw := e'.hom.w
            rw [heOf_iso x₁, heOf_iso x₂] at hw
            have hw2 := congrArg (fun z => z ≫ (((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} g t (R.toBase.app Bop x₂).op).obj b₀).iso).hom ≫
              (t.app ⟨Bop⟩).toFunctor.map (eqToHom (hcs x₂).symm)) hw
            simp only [Category.assoc] at hw2
            calc (f.app ⟨Bop⟩).toFunctor.map e'.hom.fst ≫ (R.objOf x₂).iso.hom
                = (f.app ⟨Bop⟩).toFunctor.map e'.hom.fst ≫ (R.objOf x₂).iso.hom ≫
                    (t.app ⟨Bop⟩).toFunctor.map (eqToHom (hcs x₂)) ≫
                    (((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} g t (R.toBase.app Bop x₂).op).obj b₀).iso).inv ≫ (((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} g t (R.toBase.app Bop x₂).op).obj b₀).iso).hom ≫
                    (t.app ⟨Bop⟩).toFunctor.map (eqToHom (hcs x₂).symm) := by
                  have hmid : (t.app ⟨Bop⟩).toFunctor.map (eqToHom (hcs x₂)) ≫
                      (((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} g t (R.toBase.app Bop x₂).op).obj b₀).iso).inv ≫ (((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} g t (R.toBase.app Bop x₂).op).obj b₀).iso).hom ≫
                      (t.app ⟨Bop⟩).toFunctor.map (eqToHom (hcs x₂).symm) = 𝟙 _ := by
                    simp only [Category.assoc, Iso.inv_hom_id_assoc,
                      ← CategoryTheory.Functor.map_comp, eqToHom_trans]
                    exact CategoryTheory.Functor.map_id _ _
                  simp only [Category.assoc]
                  rw [hmid, Category.comp_id]
              _ = (R.objOf x₁).iso.hom ≫
                    (t.app ⟨Bop⟩).toFunctor.map (eqToHom (hcs x₁)) ≫
                    (((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} g t (R.toBase.app Bop x₁).op).obj b₀).iso).inv ≫ (g.app ⟨Bop⟩).toFunctor.map e'.hom.snd ≫ (((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} g t (R.toBase.app Bop x₂).op).obj b₀).iso).hom ≫
                    (t.app ⟨Bop⟩).toFunctor.map (eqToHom (hcs x₂).symm) := by
                  simp only [Category.assoc]
                  rw [hw2]
              _ = (R.objOf x₁).iso.hom ≫
                    (t.app ⟨Bop⟩).toFunctor.map (eqToHom (hcs x₁)) ≫
                    (t.app ⟨Bop⟩).toFunctor.map
                      (eqToHom (congrArg CategoricalPullback.snd hbb_eq)) ≫
                    (t.app ⟨Bop⟩).toFunctor.map (eqToHom (hcs x₂).symm) := by
                  have hmid := congrArg
                    (fun z => z ≫ (t.app ⟨Bop⟩).toFunctor.map (eqToHom (hcs x₂).symm))
                    (hbb_trans hbb_eq e'.hom.snd)
                  simp only [Category.assoc] at hmid
                  simp only [Category.assoc]
                  rw [hmid]
              _ = (R.objOf x₁).iso.hom ≫ (t.app ⟨Bop⟩).toFunctor.map (eqToHom hsnd12) := by
                  simp only [← CategoryTheory.Functor.map_comp, eqToHom_trans, Category.assoc])
      have hx_eq : R.pointOf (R.objOf x₁) = R.pointOf (R.objOf x₂) :=
        (R.pointOf_eq_iff).2 ⟨hc⟩
      simpa [R.pointOf_objOf] using hx_eq
    · intro z
      let x' : O.space.obj Bop := (pullback.fst O.toBase (yoneda.map l)).app Bop z
      let u : Bop.unop ⟶ T := (pullback.snd O.toBase (yoneda.map l)).app Bop z
      have hxu : O.toBase.app Bop x' = u ≫ l :=
        congrArg (fun k : pullback O.toBase (yoneda.map l) ⟶ yoneda.obj S => k.app Bop z)
          pullback.condition
      have hsnd_d : (O.objOf x').snd =
          (((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} g t u.op).obj b₀).fst) :=
        hdisc_eq (by
          rw [hbb_fst]
          exact (O.toBase_app Bop x').symm.trans hxu)
      let c : CategoricalPullback (f.app ⟨Bop⟩).toFunctor (t.app ⟨Bop⟩).toFunctor :=
        ⟨(O.objOf x').fst,
          (((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} g t u.op).obj b₀).snd),
          (O.objOf x').iso ≪≫ (g.app ⟨Bop⟩).toFunctor.mapIso (eqToIso hsnd_d) ≪≫
            (((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} g t u.op).obj b₀).iso)⟩
      have hc_snd : c.snd = (((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} g t u.op).obj b₀).snd) := rfl
      have hc_iso : c.iso.hom = (O.objOf x').iso.hom ≫
          (g.app ⟨Bop⟩).toFunctor.map (eqToHom hsnd_d) ≫
          (((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} g t u.op).obj b₀).iso).hom := rfl
      let x : R.space.obj Bop := R.pointOf c
      refine ⟨x, ?_⟩
      have ec : R.objOf x ≅ c := by
        have := R.isEquivalence Bop
        exact (R.equiv Bop).asEquivalence.counitIso.app c
      have hk_x : R.toBase.app Bop x = u := by
        rw [R.toBase_app]
        have h := Pseudofunctor.ofPresheaf.eq_of_hom (P := yoneda.obj T) ec.hom.snd
        exact h.trans (hbb_snd u)
      have h1 : (pullback.fst O.toBase (yoneda.map l)).app Bop (fwd.app Bop x) = x' := by
        have hf := congrArg (fun k : R.space ⟶ O.space => k.app Bop x) hfwd_fst
        refine hf.trans ?_
        change τ.app Bop x = x'
        rw [hτ_app, ← O.pointOf_objOf x', O.pointOf_eq_iff]
        let eMid : CategoricalPullback (f.app ⟨Bop⟩).toFunctor (g.app ⟨Bop⟩).toFunctor :=
          ⟨c.fst, (((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} g t u.op).obj b₀).fst),
            c.iso ≪≫ (t.app ⟨Bop⟩).toFunctor.mapIso (eqToIso hc_snd) ≪≫
              (((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} g t u.op).obj b₀).iso).symm⟩
        have heMid_iso : eMid.iso.hom = c.iso.hom ≫
            (t.app ⟨Bop⟩).toFunctor.map (eqToHom hc_snd) ≫ (((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} g t u.op).obj b₀).iso).inv := rfl
        have hbb_eq_xu : ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} g t (R.toBase.app Bop x).op).obj b₀) =
            ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} g t u.op).obj b₀) := by
          rw [hk_x]
        have hsnd_ec : (R.objOf x).snd = c.snd :=
          hdisc_eq (Pseudofunctor.ofPresheaf.eq_of_hom (P := yoneda.obj T) ec.hom.snd)
        have hec_snd : ec.hom.snd = eqToHom hsnd_ec := hdisc_hom ec.hom.snd
        have step1 : Nonempty (eOf (B := Bop.unop) x ≅ eMid) :=
          ⟨CategoricalPullback.mkIso
            { hom := ec.hom.fst, inv := ec.inv.fst,
              hom_inv_id := congrArg CategoricalPullback.Hom.fst ec.hom_inv_id,
              inv_hom_id := congrArg CategoricalPullback.Hom.fst ec.inv_hom_id }
            (eqToIso (congrArg CategoricalPullback.fst hbb_eq_xu)) (by
              have hw := ec.hom.w
              calc (f.app ⟨Bop⟩).toFunctor.map ec.hom.fst ≫ eMid.iso.hom
                  = (R.objOf x).iso.hom ≫ (t.app ⟨Bop⟩).toFunctor.map (eqToHom hsnd_ec) ≫
                      (t.app ⟨Bop⟩).toFunctor.map (eqToHom hc_snd) ≫ (((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} g t u.op).obj b₀).iso).inv := by
                    rw [heMid_iso]
                    simp only [← Category.assoc]
                    rw [hw, hec_snd]
                _ = (R.objOf x).iso.hom ≫
                      (t.app ⟨Bop⟩).toFunctor.map (eqToHom (hcs (B := Bop.unop) x)) ≫
                      (((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} g t (R.toBase.app Bop x).op).obj b₀).iso).inv ≫
                      (g.app ⟨Bop⟩).toFunctor.map
                        (eqToHom (congrArg CategoricalPullback.fst hbb_eq_xu)) := by
                    have htr : (((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} g t (R.toBase.app Bop x).op).obj b₀).iso).inv ≫
                        (g.app ⟨Bop⟩).toFunctor.map
                          (eqToHom (congrArg CategoricalPullback.fst hbb_eq_xu)) =
                        (t.app ⟨Bop⟩).toFunctor.map
                          (eqToHom (congrArg CategoricalPullback.snd hbb_eq_xu)) ≫
                          (((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} g t u.op).obj b₀).iso).inv :=
                      hbb_trans_snd hbb_eq_xu
                    simp only [Category.assoc]
                    rw [htr]
                    simp only [← CategoryTheory.Functor.map_comp_assoc, eqToHom_trans]
                _ = (eOf (B := Bop.unop) x).iso.hom ≫
                      (g.app ⟨Bop⟩).toFunctor.map
                        (eqToHom (congrArg CategoricalPullback.fst hbb_eq_xu)) := by
                    rw [heOf_iso (B := Bop.unop) x]
                    simp only [Category.assoc])⟩
        have step2 : Nonempty (eMid ≅ O.objOf x') :=
          ⟨CategoricalPullback.mkIso (Iso.refl _) (eqToIso hsnd_d.symm) (by
            have htmap : (t.app ⟨Bop⟩).toFunctor.map (eqToHom hc_snd) = 𝟙 _ :=
              CategoryTheory.Functor.map_id _ _
            calc (f.app ⟨Bop⟩).toFunctor.map (𝟙 _) ≫ (O.objOf x').iso.hom
                = (O.objOf x').iso.hom := by simp
              _ = eMid.iso.hom ≫ (g.app ⟨Bop⟩).toFunctor.map (eqToHom hsnd_d.symm) := by
                  rw [heMid_iso, hc_iso]
                  have hgmap : (g.app ⟨Bop⟩).toFunctor.map
                      (eqToHom (hsnd_d.trans hsnd_d.symm)) = 𝟙 _ :=
                    CategoryTheory.Functor.map_id _ _
                  simp only [Category.assoc, htmap, hgmap, Category.id_comp, Category.comp_id,
                    Iso.hom_inv_id_assoc, ← CategoryTheory.Functor.map_comp, eqToHom_trans])⟩
        obtain ⟨s1⟩ := step1
        obtain ⟨s2⟩ := step2
        exact ⟨s1 ≪≫ s2⟩
      have h2 : (pullback.snd O.toBase (yoneda.map l)).app Bop (fwd.app Bop x) = u := by
        have hs := congrArg (fun k : R.space ⟶ yoneda.obj T => k.app Bop x) hfwd_snd
        refine hs.trans ?_
        exact hk_x
      apply yonedaEquiv.symm.injective
      apply pullback.hom_ext
      · exact yonedaEquiv.injective (by
          change (pullback.fst O.toBase (yoneda.map l)).app Bop
              (yonedaEquiv (yonedaEquiv.symm (fwd.app Bop x))) =
            (pullback.fst O.toBase (yoneda.map l)).app Bop (yonedaEquiv (yonedaEquiv.symm z))
          simpa only [Equiv.apply_symm_apply] using h1)
      · exact yonedaEquiv.injective (by
          change (pullback.snd O.toBase (yoneda.map l)).app Bop
              (yonedaEquiv (yonedaEquiv.symm (fwd.app Bop x))) =
            (pullback.snd O.toBase (yoneda.map l)).app Bop (yonedaEquiv (yonedaEquiv.symm z))
          simpa only [Equiv.apply_symm_apply] using h2)
  have hpb : IsPullback τ R.toBase O.toBase (yoneda.map l) := by
    have h1 := IsPullback.of_hasPullback O.toBase (yoneda.map l)
    refine IsPullback.of_iso h1 (asIso fwd).symm (Iso.refl _) (Iso.refl _) (Iso.refl _) ?_ ?_ ?_ ?_
    · rw [← hfwd_fst]; simp
    · rw [← hfwd_snd]; simp
    · simp
    · simp
  refine ⟨τ, hpb, ?_⟩
  intro B r k hk b hb
  obtain ⟨φ⟩ := hb
  have hcs_k : (R.objOf r).snd =
      (((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} g t k.op).obj b₀).snd) :=
    hdisc_eq (by
      rw [hbb_snd, ← R.toBase_app, hk])
  have hbb_eq : ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} g t (R.toBase.app (op B) r).op).obj b₀) =
      ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} g t k.op).obj b₀) := by
    rw [hk]
  obtain ⟨iso_e_d⟩ := (O.pointOf_eq_iff (c := eOf r)
    (d := O.objOf (τ.app (op B) r))).1 (by
      rw [O.pointOf_objOf, hτ_app])
  have hd_snd : (O.objOf (τ.app (op B) r)).snd =
      (((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} g t k.op).obj b₀).fst) :=
    hdisc_eq (by
      have h := Pseudofunctor.ofPresheaf.eq_of_hom (P := yoneda.obj S) iso_e_d.hom.snd
      rw [heOf_snd, hbb_fst, hk] at h
      exact h.symm.trans (hbb_fst k).symm)
  have hb_fst : (((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} g t k.op).obj b₀).fst) = b.fst :=
    hdisc_eq (Pseudofunctor.ofPresheaf.eq_of_hom (P := yoneda.obj S) φ.hom.fst)
  have hm : (O.objOf (τ.app (op B) r)).snd = b.fst := hd_snd.trans hb_fst
  refine ⟨hm, ?_⟩
  let T1 : CategoricalPullback (f.app ⟨op B⟩).toFunctor (t.app ⟨op B⟩).toFunctor :=
    ⟨(O.objOf (τ.app (op B) r)).fst, (((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} g t k.op).obj b₀).snd), (O.objOf (τ.app (op B) r)).iso ≪≫ (g.app ⟨op B⟩).toFunctor.mapIso (eqToIso hd_snd) ≪≫ (((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} g t k.op).obj b₀).iso)⟩
  have hT1_iso : T1.iso.hom =
      (O.objOf (τ.app (op B) r)).iso.hom ≫ (g.app ⟨op B⟩).toFunctor.map (eqToHom hd_snd) ≫ (((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} g t k.op).obj b₀).iso).hom := rfl
  have step1 : Nonempty ((R.objOf r) ≅ T1) :=
    ⟨CategoricalPullback.mkIso
      { hom := iso_e_d.hom.fst, inv := iso_e_d.inv.fst,
        hom_inv_id := congrArg CategoricalPullback.Hom.fst iso_e_d.hom_inv_id,
        inv_hom_id := congrArg CategoricalPullback.Hom.fst iso_e_d.inv_hom_id }
      (eqToIso hcs_k) (by
        have hw := iso_e_d.hom.w
        calc (f.app ⟨op B⟩).toFunctor.map iso_e_d.hom.fst ≫ (T1).iso.hom
            = (eOf r).iso.hom ≫ (g.app ⟨op B⟩).toFunctor.map iso_e_d.hom.snd ≫
                (g.app ⟨op B⟩).toFunctor.map (eqToHom hd_snd) ≫ (((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} g t k.op).obj b₀).iso).hom := by
              rw [hT1_iso]
              simp only [← Category.assoc]
              rw [hw]
          _ = (R.objOf r).iso.hom ≫ (t.app ⟨op B⟩).toFunctor.map (eqToHom (hcs r)) ≫
                (((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} g t (R.toBase.app (op B) r).op).obj b₀).iso).inv ≫
                (g.app ⟨op B⟩).toFunctor.map
                  (eqToHom ((hdisc_eq (Pseudofunctor.ofPresheaf.eq_of_hom
                    (P := yoneda.obj S) iso_e_d.hom.snd)).trans hd_snd)) ≫ (((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} g t k.op).obj b₀).iso).hom := by
              rw [heOf_iso r]
              have hdis : iso_e_d.hom.snd =
                  eqToHom (hdisc_eq (Pseudofunctor.ofPresheaf.eq_of_hom
                    (P := yoneda.obj S) iso_e_d.hom.snd)) := hdisc_hom iso_e_d.hom.snd
              simp only [Category.assoc]
              rw [hdis]
              simp only [← CategoryTheory.Functor.map_comp_assoc, eqToHom_trans]
          _ = (R.objOf r).iso.hom ≫ (t.app ⟨op B⟩).toFunctor.map (eqToHom hcs_k) := by
              have hmid_eq : (((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} g t (R.toBase.app (op B) r).op).obj b₀).iso).inv ≫
                  (g.app ⟨op B⟩).toFunctor.map
                    (eqToHom ((hdisc_eq (Pseudofunctor.ofPresheaf.eq_of_hom
                      (P := yoneda.obj S) iso_e_d.hom.snd)).trans hd_snd)) ≫ (((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} g t k.op).obj b₀).iso).hom =
                  (t.app ⟨op B⟩).toFunctor.map (eqToHom (congrArg CategoricalPullback.snd hbb_eq)) :=
                hbb_trans hbb_eq _
              simp only [Category.assoc]
              rw [hmid_eq]
              simp only [← CategoryTheory.Functor.map_comp, eqToHom_trans])⟩
  have step2 : Nonempty (T1 ≅ ⟨(O.objOf (τ.app (op B) r)).fst, b.snd,
      (O.objOf (τ.app (op B) r)).iso ≪≫ (g.app ⟨op B⟩).toFunctor.mapIso (eqToIso hm) ≪≫ b.iso⟩) :=
    ⟨CategoricalPullback.mkIso (Iso.refl _)
      { hom := φ.hom.snd, inv := φ.inv.snd,
        hom_inv_id := congrArg CategoricalPullback.Hom.snd φ.hom_inv_id,
        inv_hom_id := congrArg CategoricalPullback.Hom.snd φ.inv_hom_id } (by
        have hdis2 : φ.hom.fst = eqToHom hb_fst := hdisc_hom φ.hom.fst
        calc (f.app ⟨op B⟩).toFunctor.map (𝟙 _) ≫
              ((O.objOf (τ.app (op B) r)).iso ≪≫ (g.app ⟨op B⟩).toFunctor.mapIso (eqToIso hm) ≪≫ b.iso).hom
            = (O.objOf (τ.app (op B) r)).iso.hom ≫ (g.app ⟨op B⟩).toFunctor.map (eqToHom hm) ≫ b.iso.hom := by
              simp
          _ = (O.objOf (τ.app (op B) r)).iso.hom ≫ (g.app ⟨op B⟩).toFunctor.map (eqToHom hd_snd) ≫
                ((g.app ⟨op B⟩).toFunctor.map φ.hom.fst ≫ b.iso.hom) := by
              rw [hdis2]
              simp only [← CategoryTheory.Functor.map_comp_assoc, eqToHom_trans]
          _ = (T1).iso.hom ≫ (t.app ⟨op B⟩).toFunctor.map φ.hom.snd := by
              rw [hT1_iso, φ.hom.w]
              simp only [Category.assoc])⟩
  obtain ⟨s1⟩ := step1
  obtain ⟨s2⟩ := step2
  exact ⟨s1 ≪≫ s2⟩

end HodgeAtoms.Stack
