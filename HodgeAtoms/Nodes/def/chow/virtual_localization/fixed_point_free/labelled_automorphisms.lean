module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.separated_descent_cover_isom_pointwise
import StacksFrontier.CategoryTheory.Bicategory.CoGrothendieckInverseImageDescent
import StacksFrontier.AlgebraicGeometry.Spaces.Groupoids.QuotientStackSquares.FunctorialityComparisonFullness

public section
open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack
open StacksBridge
universe u

/-- Equal functors send the same endomorphisms to identities. -/
theorem map_eq_id_iff_of_eq {C D : Type*} [Category* C] [Category* D] {F G : C ⥤ D} (h : F = G)
    {x : C} (f : x ⟶ x) : F.map f = 𝟙 _ ↔ G.map f = 𝟙 _ := by
  subst h
  rfl

/-- An endomorphism of an object of the total category lying over the identity comes from an
automorphism in the fibre, if the fibre is a groupoid. -/
theorem exists_fibre_iso_of_base_eq_id {C : Type*} [Category* C]
    {F : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat} {T : C} (hF : IsGroupoid (F.obj ⟨op T⟩))
    (a : F.obj ⟨op T⟩)
    (m : (Pseudofunctor.CoGrothendieck.ι F T).obj a ⟶ (Pseudofunctor.CoGrothendieck.ι F T).obj a)
    (hm : m.base = 𝟙 T) : ∃ i : a ≅ a, (Pseudofunctor.CoGrothendieck.ι F T).map i.hom = m := by
  obtain ⟨b, x⟩ := m
  change b = 𝟙 T at hm
  subst hm
  refine ⟨asIso (x ≫ (F.mapId ⟨op T⟩).hom.toNatTrans.app a), ?_⟩
  have h : (x ≫ (F.mapId ⟨op T⟩).hom.toNatTrans.app a) ≫
      (F.mapId ⟨op T⟩).inv.toNatTrans.app a = x := by
    have h' : (F.mapId ⟨op T⟩).hom.toNatTrans.app a ≫ (F.mapId ⟨op T⟩).inv.toNatTrans.app a =
        𝟙 _ := (Cat.Hom.toNatIso (F.mapId ⟨op T⟩)).hom_inv_id_app a
    exact (Category.assoc _ _ _).trans ((congrArg (x ≫ ·) h').trans (Category.comp_id x))
  exact congrArg (fun y => (⟨𝟙 T, y⟩ :
    (Pseudofunctor.CoGrothendieck.ι F T).obj a ⟶ (Pseudofunctor.CoGrothendieck.ι F T).obj a)) h

/-- Restriction of automorphisms of the value of a point of a scheme commutes with the arrow of
the total category over the restriction. -/
theorem ι_map_transpIso_comp {U : Scheme.{u}} {F : SchPseudofunctor.{u}}
    (c : (schemeStack U).toSchPseudofunctor.StrongTrans F) {V W : Scheme.{u}} (g : V ⟶ W)
    (p : W ⟶ U)
    (i : (c.app ⟨op W⟩).toFunctor.obj (mapObj p) ≅ (c.app ⟨op W⟩).toFunctor.obj (mapObj p)) :
    (Pseudofunctor.CoGrothendieck.ι F V).map (transpIso (α := c) (β := c) (p := p) (q := p) g i).hom ≫
        (⟨g, (appCompIso c g p).hom⟩ :
          (Pseudofunctor.CoGrothendieck.ι F V).obj ((c.app ⟨op V⟩).toFunctor.obj (mapObj (g ≫ p))) ⟶
            (Pseudofunctor.CoGrothendieck.ι F W).obj ((c.app ⟨op W⟩).toFunctor.obj (mapObj p))) =
      (⟨g, (appCompIso c g p).hom⟩ :
          (Pseudofunctor.CoGrothendieck.ι F V).obj ((c.app ⟨op V⟩).toFunctor.obj (mapObj (g ≫ p))) ⟶
            (Pseudofunctor.CoGrothendieck.ι F W).obj ((c.app ⟨op W⟩).toFunctor.obj (mapObj p))) ≫
        (Pseudofunctor.CoGrothendieck.ι F W).map i.hom := by
  rw [Stacks.CategoryTheory.Pseudofunctor.CoGrothendieck.ι_map_comp_eq,
    Stacks.CategoryTheory.Pseudofunctor.CoGrothendieck.comp_ι_map_eq]
  have h : (transpIso (α := c) (β := c) (p := p) (q := p) g i).hom ≫ (appCompIso c g p).hom =
      (appCompIso c g p).hom ≫ (F.map g.op.toLoc).toFunctor.map i.hom := by
    rw [transpIso_hom, Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  exact congrArg (fun y => (⟨g, y⟩ :
    (Pseudofunctor.CoGrothendieck.ι F V).obj ((c.app ⟨op V⟩).toFunctor.obj (mapObj (g ≫ p))) ⟶
      (Pseudofunctor.CoGrothendieck.ι F W).obj ((c.app ⟨op W⟩).toFunctor.obj (mapObj p)))) h

/-- If the values of a point of a stack in groupoids over the schemes over `U` are charted by a
family `Z` of labels, then the automorphisms of the values are the automorphisms of the family
lying over identities, compatibly with restriction. -/
theorem exists_labelled_automorphisms {U : Scheme.{u}} {F : SchPseudofunctor.{u}}
    (hF : ∀ T : Scheme.{u}, IsGroupoid (F.obj ⟨op T⟩))
    (c : (schemeStack U).toSchPseudofunctor.StrongTrans F)
    {M L B : Type*} [Category* M] [Category* L] [Category* B]
    (K : F.CoGrothendieck ⥤ M) [K.Full] [K.Faithful] (Q : M ⥤ B) (q : B ⥤ Scheme.{u})
    [q.Faithful] (hK : K ⋙ Q ⋙ q = Pseudofunctor.CoGrothendieck.forget F)
    (J : Lᵒᵖ ⥤ M) [J.Full] [J.Faithful] (Z : (Over U)ᵒᵖ ⥤ L)
    (e : ∀ W : Over U, J.obj (op (Z.obj (op W))) ≅ K.obj ((Pseudofunctor.CoGrothendieck.ι F W.left).obj
      ((c.app ⟨op W.left⟩).toFunctor.obj (mapObj W.hom))))
    (he : ∀ (W : Over U) {V : Scheme.{u}} (g : V ⟶ W.left),
      J.map (Z.map (Over.homMk g : Over.mk (g ≫ W.hom) ⟶ W).op).op ≫ (e W).hom =
        (e (Over.mk (g ≫ W.hom))).hom ≫ K.map (⟨g, (appCompIso c g W.hom).hom⟩ :
          (Pseudofunctor.CoGrothendieck.ι F V).obj
              ((c.app ⟨op V⟩).toFunctor.obj (mapObj (g ≫ W.hom))) ⟶
            (Pseudofunctor.CoGrothendieck.ι F W.left).obj
              ((c.app ⟨op W.left⟩).toFunctor.obj (mapObj W.hom)))) :
    let C := fun W : Over U => (c.app ⟨op W.left⟩).toFunctor.obj (mapObj W.hom)
    ∃ α : ∀ W : Over U, (C W ≅ C W) → Aut (Z.obj (op W)),
      (∀ W, Function.Injective (α W)) ∧
      (∀ W r, (∃ i, α W i = r) ↔ (J ⋙ Q).map r.asIso.hom.op = 𝟙 _) ∧
      ∀ (W : Over U) {V : Scheme.{u}} (g : V ⟶ W.left) (i : C W ≅ C W),
        (α W i).asIso.hom ≫ Z.map (Over.homMk g : Over.mk (g ≫ W.hom) ⟶ W).op =
          Z.map (Over.homMk g : Over.mk (g ≫ W.hom) ⟶ W).op ≫
            (α (Over.mk (g ≫ W.hom)) (transpIso (α := c) (β := c) (p := W.hom) (q := W.hom) g i)).asIso.hom := by
  intro C
  let α : ∀ W : Over U, (C W ≅ C W) → Aut (Z.obj (op W)) := fun W i =>
    ⟨(J.preimageIso (e W ≪≫ K.mapIso ((Pseudofunctor.CoGrothendieck.ι F W.left).mapIso i) ≪≫
      (e W).symm)).unop⟩
  have hα : ∀ W i, J.map (α W i).asIso.hom.op =
      (e W).hom ≫ K.map ((Pseudofunctor.CoGrothendieck.ι F W.left).map i.hom) ≫ (e W).inv :=
    fun W i => J.map_preimage _
  have hαe : ∀ W i, J.map (α W i).asIso.hom.op ≫ (e W).hom =
      (e W).hom ≫ K.map ((Pseudofunctor.CoGrothendieck.ι F W.left).map i.hom) := by
    intro W i
    rw [hα, Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  refine ⟨α, ?_, ?_, ?_⟩
  · intro W i i' h
    have h1 : J.map (α W i).asIso.hom.op ≫ (e W).hom = J.map (α W i').asIso.hom.op ≫ (e W).hom :=
      congrArg (fun r : Aut (Z.obj (op W)) => J.map r.asIso.hom.op ≫ (e W).hom) h
    rw [hαe, hαe] at h1
    have := Stacks.CategoryTheory.Pseudofunctor.CoGrothendieck.ι_faithful (F := F) W.left
    exact Iso.ext ((Pseudofunctor.CoGrothendieck.ι F W.left).map_injective
      (K.map_injective ((cancel_epi (e W).hom).1 h1)))
  · intro W r
    have hbase : ∀ m : (Pseudofunctor.CoGrothendieck.ι F W.left).obj (C W) ⟶
        (Pseudofunctor.CoGrothendieck.ι F W.left).obj (C W),
        J.map r.asIso.hom.op ≫ (e W).hom = (e W).hom ≫ K.map m →
          ((J ⋙ Q).map r.asIso.hom.op = 𝟙 _ ↔ m.base = 𝟙 W.left) := by
      intro m hm
      have h1 : Q.map (J.map r.asIso.hom.op) ≫ Q.map (e W).hom =
          Q.map (e W).hom ≫ Q.map (K.map m) :=
        (Q.map_comp _ _).symm.trans ((congrArg Q.map hm).trans (Q.map_comp _ _))
      have h2 : (K ⋙ Q ⋙ q).map m = 𝟙 _ ↔ m.base = 𝟙 W.left := map_eq_id_iff_of_eq hK m
      have h3 : (K ⋙ Q ⋙ q).map m = 𝟙 _ ↔ Q.map (K.map m) = 𝟙 _ :=
        ⟨fun h => q.map_injective (h.trans (q.map_id _).symm),
          fun h => (congrArg q.map h).trans (q.map_id _)⟩
      rw [← h2, h3]
      constructor
      · intro h
        have h' : Q.map (J.map r.asIso.hom.op) = 𝟙 _ := h
        rw [h', Category.id_comp] at h1
        exact (cancel_epi (Q.map (e W).hom)).1 (h1.symm.trans (Category.comp_id _).symm)
      · intro h
        rw [h, Category.comp_id] at h1
        exact (cancel_mono (Q.map (e W).hom)).1 (h1.trans (Category.id_comp _).symm)
    constructor
    · rintro ⟨i, rfl⟩
      exact (hbase _ (hαe W i)).2 (Pseudofunctor.CoGrothendieck.ι_map_base _ _ _)
    · intro h
      obtain ⟨m, hm⟩ := K.map_surjective ((e W).inv ≫ J.map r.asIso.hom.op ≫ (e W).hom)
      have hm' : J.map r.asIso.hom.op ≫ (e W).hom = (e W).hom ≫ K.map m := by
        rw [hm, Iso.hom_inv_id_assoc]
      obtain ⟨i, hi⟩ := exists_fibre_iso_of_base_eq_id (hF W.left) (C W) m ((hbase m hm').1 h)
      refine ⟨i, ?_⟩
      have h4 : J.map (α W i).asIso.hom.op ≫ (e W).hom = J.map r.asIso.hom.op ≫ (e W).hom := by
        rw [hαe, hi, hm']
      have h5 : (α W i).asIso.hom = r.asIso.hom :=
        Quiver.Hom.op_inj (J.map_injective ((cancel_mono (e W).hom).1 h4))
      obtain ⟨r⟩ := r
      exact congrArg Aut.of (Iso.ext h5)
  · intro W V g i
    apply Quiver.Hom.op_inj
    apply J.map_injective
    rw [op_comp, op_comp, J.map_comp, J.map_comp, ← cancel_mono (e W).hom, Category.assoc,
      Category.assoc, hαe, ← Category.assoc, he, Category.assoc, ← K.map_comp,
      ← ι_map_transpIso_comp, K.map_comp, ← Category.assoc]
    exact (congrArg (· ≫ K.map (⟨g, (appCompIso c g W.hom).hom⟩ :
          (Pseudofunctor.CoGrothendieck.ι F V).obj
              ((c.app ⟨op V⟩).toFunctor.obj (mapObj (g ≫ W.hom))) ⟶
            (Pseudofunctor.CoGrothendieck.ι F W.left).obj
              ((c.app ⟨op W.left⟩).toFunctor.obj (mapObj W.hom))))
      (hαe (Over.mk (g ≫ W.hom)) (transpIso (α := c) (β := c) (p := W.hom) (q := W.hom) g i)).symm).trans
      (Category.assoc _ _ _)

end HodgeAtoms.Stack
