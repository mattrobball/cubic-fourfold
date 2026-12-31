module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».vector_bundle_projective_completion_chart_package.total_stack_presheaf_map
import HodgeAtoms.Nodes.«def».vector_bundle_projective_completion_chart_package.total_stack_presheaf_map_public.totalStackPresheafLift

public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.two_cartesian_square
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.two_cartesian_square_at
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.two_cartesian_square_at.api
import HodgeAtoms.Nodes.«def».scalar_induced_total_stack_affine_line_action.data_leaf1.total_stack_fibres_groupoid
import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.Cat
import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.Pseudo

public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- A map of section presheaves along a map of bases induces a map of their
total stacks, sending each section by the corresponding presheaf component. -/
@[blueprint "total_stack_presheaf_base_change_map"]
def totalStackPresheafBaseChangeMap
    {Y X : SchPseudofunctor.{u}} (p : Y ⟶ X)
    (G : Y.CoGrothendieckᵒᵖ ⥤ Type u) (F : X.CoGrothendieckᵒᵖ ⥤ Type u)
    (α : G ⟶ (Pseudofunctor.CoGrothendieck.map p).op ⋙ F) :
    totalStack (Pseudofunctor.ofPresheaf.{u + 1} G) ⟶
      totalStack (Pseudofunctor.ofPresheaf.{u + 1} F) := by
  let TG := totalStack (Pseudofunctor.ofPresheaf.{u + 1} G)
  let projG := totalStackProj (Pseudofunctor.ofPresheaf.{u + 1} G)
  let base := projG ≫ p
  let s (y : TG.CoGrothendieck) : F.obj (op ((Pseudofunctor.CoGrothendieck.map base).obj y)) :=
    α.app (op ⟨y.base, y.fiber.base⟩) y.fiber.fiber.down.as
  have natural {y' y : TG.CoGrothendieck} (f : y' ⟶ y) :
      s y' = F.map ((Pseudofunctor.CoGrothendieck.map base).map f).op (s y) := by
    let k := (Pseudofunctor.CoGrothendieck.map projG).map f
    have hs : y'.fiber.fiber.down.as = G.map k.op y.fiber.fiber.down.as := by
      have h := totalStackPresheafMap_natural (𝟙 G) f
      simp only [NatTrans.id_app] at h
      change y'.fiber.fiber.down.as = G.map k.op y.fiber.fiber.down.as at h
      exact h
    change α.app (op ⟨y'.base, y'.fiber.base⟩) y'.fiber.fiber.down.as = _
    rw [hs]
    have h := congrArg (fun v => v y.fiber.fiber.down.as) (α.naturality k.op)
    change α.app (op ⟨y'.base, y'.fiber.base⟩) (G.map k.op y.fiber.fiber.down.as) =
      F.map ((Pseudofunctor.CoGrothendieck.map p).map k).op (s y) at h
    have hk : (Pseudofunctor.CoGrothendieck.map base).map f =
        (Pseudofunctor.CoGrothendieck.map p).map k := by
      have hc := Functor.congr_hom (Pseudofunctor.CoGrothendieck.map_comp_eq projG p) f
      change (Pseudofunctor.CoGrothendieck.map base).map f =
        eqToHom rfl ≫ (Pseudofunctor.CoGrothendieck.map p).map k ≫ eqToHom rfl at hc
      simpa only [eqToHom_refl, Category.id_comp, Category.comp_id] using hc
    rw [hk]
    exact h
  exact totalStackPresheafLift base F s natural

/-- The section component of the image of a test point under the total-stack
base-change map is the image of its section under the presheaf map. -/
theorem totalStackPresheafBaseChangeMap_obj_section
    {Y X : SchPseudofunctor.{u}} (p : Y ⟶ X)
    (G : Y.CoGrothendieckᵒᵖ ⥤ Type u) (F : X.CoGrothendieckᵒᵖ ⥤ Type u)
    (α : G ⟶ (Pseudofunctor.CoGrothendieck.map p).op ⋙ F)
    (y : (totalStack (Pseudofunctor.ofPresheaf.{u + 1} G)).CoGrothendieck) :
    HEq (((Pseudofunctor.CoGrothendieck.map
        (totalStackPresheafBaseChangeMap p G F α)).obj
      y).fiber.fiber.down.as)
    (α.app (op ⟨y.base, y.fiber.base⟩) y.fiber.fiber.down.as) := by
  rfl

/-- Projection of the map of total stacks recovers the map of bases. -/
@[blueprint "total_stack_presheaf_base_change_map_proj"]
theorem totalStackPresheafBaseChangeMap_proj
    {Y X : SchPseudofunctor.{u}} (p : Y ⟶ X)
    (G : Y.CoGrothendieckᵒᵖ ⥤ Type u) (F : X.CoGrothendieckᵒᵖ ⥤ Type u)
    (α : G ⟶ (Pseudofunctor.CoGrothendieck.map p).op ⋙ F) :
    totalStackPresheafBaseChangeMap p G F α ≫
        totalStackProj (Pseudofunctor.ofPresheaf.{u + 1} F) =
      totalStackProj (Pseudofunctor.ofPresheaf.{u + 1} G) ≫ p := by
  unfold totalStackPresheafBaseChangeMap
  apply totalStackPresheafLift_proj

set_option backward.isDefEq.respectTransparency false in
/-- A section-presheaf isomorphism along a morphism of groupoid-valued
pseudofunctors gives a 2-Cartesian square of total stacks, witnessed by
the total-stack map induced by the isomorphism itself. -/
@[blueprint "total_stack_presheaf_base_change_square_eq_map"]
theorem totalStackPresheafBaseChangeSquare_eqMap
    {Y X : SchPseudofunctor.{u}} (p : Y ⟶ X)
    (hY : IsGroupoidValued Y) (hX : IsGroupoidValued X)
    (G : Y.CoGrothendieckᵒᵖ ⥤ Type u) (F : X.CoGrothendieckᵒᵖ ⥤ Type u)
    (α : G ≅ (Pseudofunctor.CoGrothendieck.map p).op ⋙ F) :
    let TG := totalStack (Pseudofunctor.ofPresheaf.{u + 1} G)
    let TF := totalStack (Pseudofunctor.ofPresheaf.{u + 1} F)
    let projG := totalStackProj (Pseudofunctor.ofPresheaf.{u + 1} G)
    let projF := totalStackProj (Pseudofunctor.ofPresheaf.{u + 1} F)
    ∃ (L : TG ⟶ TF), L ≫ projF = projG ≫ p ∧
      L = totalStackPresheafBaseChangeMap p G F α.hom ∧
      ∃ (sq : TwoCartesianSquare projF p),
        sq.apex = TG ∧ HEq sq.fst L ∧ HEq sq.snd projG := by
  intro TG TF projG projF
  let L := totalStackPresheafBaseChangeMap p G F α.hom
  have hproj : L ≫ projF = projG ≫ p := totalStackPresheafBaseChangeMap_proj p G F α.hom
  let e : L ≫ projF ≅ projG ≫ p :=
    Pseudofunctor.StrongTrans.isoMk
      (fun _ => Cat.Hom.isoMk (NatIso.ofComponents (fun _ => Iso.refl _) (fun _ => by simp; rfl)))
      (fun {T U} f => by
        apply Cat.Hom₂.ext
        apply NatTrans.ext
        funext x
        have hcomp := Pseudofunctor.StrongTrans.comp_naturality_hom_app L projF f x
        change 𝟙 _ ≫ ((projG ≫ p).naturality f).hom.toNatTrans.app x =
          ((L ≫ projF).naturality f).hom.toNatTrans.app x ≫ (X.map f).toFunctor.map (𝟙 _)
        rw [hcomp, (X.map f).toFunctor.map_id, Category.id_comp]
        erw [Category.comp_id, Category.comp_id]
        rfl)
  let J (b : Scheme.{u}ᵒᵖ) :=
    (CategoricalPullback.CatCommSqOver.toFunctorToCategoricalPullback
      (projF.app ⟨b⟩).toFunctor (p.app ⟨b⟩).toFunctor (TG.obj ⟨b⟩)).obj
      ({ fst := (L.app ⟨b⟩).toFunctor
         snd := (projG.app ⟨b⟩).toFunctor
         iso := Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp e ⟨b⟩) } :
        CategoricalPullback.CatCommSqOver (projF.app ⟨b⟩).toFunctor
          (p.app ⟨b⟩).toFunctor (TG.obj ⟨b⟩))
  have hEquiv : ∀ b, (J b).IsEquivalence := by
    intro b
    let ιX := Pseudofunctor.CoGrothendieck.ι X b.unop
    let ιY := Pseudofunctor.CoGrothendieck.ι Y b.unop
    let q := (p.app ⟨b⟩).toFunctor
    have hcomm (x : TG.obj ⟨b⟩) : ((J b).obj x).iso.hom = 𝟙 (q.obj x.base) := by
      change (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp e ⟨b⟩)).hom.app x = _
      rw [Cat.Hom.toNatIso_hom, Pseudofunctor.StrongTrans.isoApp_hom]
      rfl
    have hα (x : Y.obj ⟨b⟩) :
        Function.Bijective (α.hom.app (op (ιY.obj x))) :=
      ConcreteCategory.bijective_of_isIso _
    have hnat {x y : Y.obj ⟨b⟩} (f : x ⟶ y) (s : G.obj (op (ιY.obj y))) :
        α.hom.app (op (ιY.obj x)) (G.map (ιY.map f).op s) =
          F.map (ιX.map (q.map f)).op (α.hom.app (op (ιY.obj y)) s) := by
      have h := congrArg (fun k => k s) (α.hom.naturality (ιY.map f).op)
      change α.hom.app _ (G.map (ιY.map f).op s) =
        F.map ((Pseudofunctor.CoGrothendieck.map p).map (ιY.map f)).op
          (α.hom.app _ s) at h
      have hm : (Pseudofunctor.CoGrothendieck.map p).map (ιY.map f) =
          ιX.map (q.map f) := by
        refine Pseudofunctor.CoGrothendieck.Hom.ext _ _ rfl ?_
        change q.map (f ≫ (Y.mapId ⟨b⟩).inv.toNatTrans.app y) ≫
            (p.naturality (𝟙 ⟨b⟩)).hom.toNatTrans.app y =
          (q.map f ≫ (X.mapId ⟨b⟩).inv.toNatTrans.app (q.obj y)) ≫ 𝟙 _
        have hid : (Y.mapId ⟨b⟩).inv.toNatTrans.app y ≫
            (Y.mapId ⟨b⟩).hom.toNatTrans.app y = 𝟙 _ :=
          Cat.Hom.inv_hom_id_toNatTrans_app (Y.mapId ⟨b⟩) y
        dsimp only [q]
        rw [Pseudofunctor.StrongTrans.naturality_id_hom_app, Functor.map_comp, Category.assoc,
          ← (p.app ⟨b⟩).toFunctor.map_comp_assoc ((Y.mapId ⟨b⟩).inv.toNatTrans.app y)
            ((Y.mapId ⟨b⟩).hom.toNatTrans.app y), hid]
        erw [(p.app ⟨b⟩).toFunctor.map_id, Category.id_comp, Category.comp_id]
      rwa [hm] at h
    change (J b).IsEquivalence
    refine { faithful := ⟨?_⟩, full := ⟨?_⟩, essSurj := ⟨?_⟩ }
    · intro x y f g h
      refine Pseudofunctor.CoGrothendieck.Hom.ext _ _ ?_ Discrete.hom_eq
      exact congrArg CategoricalPullback.Hom.snd h
    · intro x y k
      have hk : k.fst.base = q.map k.snd := by
        have h := k.w
        change k.fst.base ≫ ((J b).obj y).iso.hom =
          ((J b).obj x).iso.hom ≫ q.map k.snd at h
        simp only [hcomm] at h
        exact ((Category.comp_id _).symm.trans h).trans (Category.id_comp _)
      have hs : x.fiber.down.as = G.map (ιY.map k.snd).op y.fiber.down.as := by
        apply (hα x.base).1
        have hn := hnat (x := x.base) (y := y.base) k.snd y.fiber.down.as
        have h : α.hom.app (op (ιY.obj x.base)) x.fiber.down.as =
            F.map (ιX.map k.fst.base).op (α.hom.app (op (ιY.obj y.base)) y.fiber.down.as) :=
          Discrete.eq_of_hom k.fst.fiber
        erw [hk] at h
        exact h.trans hn.symm
      let f : x ⟶ y := ⟨k.snd, Discrete.eqToHom hs⟩
      refine ⟨f, CategoricalPullback.hom_ext ?_ rfl⟩
      exact Pseudofunctor.CoGrothendieck.Hom.ext _ _ hk.symm Discrete.hom_eq
    · intro z
      let s : F.obj (op (ιX.obj z.fst.base)) := z.fst.fiber.down.as
      obtain ⟨t, ht⟩ := (hα z.snd).2 (F.map (ιX.map z.iso.inv).op s)
      let x : TG.obj ⟨b⟩ := ⟨z.snd, ULift.up (Discrete.mk t)⟩
      have hti : s = F.map (ιX.map z.iso.hom).op (α.hom.app (op (ιY.obj z.snd)) t) := by
        rw [ht]
        change s = (F.map _ ≫ F.map _) s
        rw [← F.map_comp, ← op_comp, ← ιX.map_comp, Iso.hom_inv_id, ιX.map_id, op_id]
        erw [F.map_id]
        rfl
      let ef : (L.app ⟨b⟩).toFunctor.obj x ≅ z.fst :=
        { hom := ⟨z.iso.inv, Discrete.eqToHom ht⟩
          inv := ⟨z.iso.hom, Discrete.eqToHom hti⟩
          hom_inv_id := Pseudofunctor.CoGrothendieck.Hom.ext _ _
            z.iso.inv_hom_id Discrete.hom_eq
          inv_hom_id := Pseudofunctor.CoGrothendieck.Hom.ext _ _
            z.iso.hom_inv_id Discrete.hom_eq }
      refine ⟨x, ⟨CategoricalPullback.mkIso ef (Iso.refl _) ?_⟩⟩
      change z.iso.inv ≫ z.iso.hom = ((J b).obj x).iso.hom ≫ q.map (𝟙 z.snd)
      rw [hcomm]
      exact z.iso.inv_hom_id.trans ((q.map_id _).symm.trans (Category.id_comp _).symm)
  let sq : TwoCartesianSquare projF p :=
    ⟨totalStack_fibres_groupoid X _ hX (fun _ => inferInstance), hX, hY, TG, L, projG, e, hEquiv⟩
  exact ⟨L, hproj, rfl, sq, rfl, HEq.rfl, HEq.rfl⟩

set_option backward.isDefEq.respectTransparency false in
/-- A section-presheaf isomorphism along a morphism of groupoid-valued
pseudofunctors gives a 2-Cartesian square at the total stack, whose
commutativity 2-cell is the transport along the strict projection equality. -/
@[blueprint "HodgeAtoms.Stack.totalStackPresheafBaseChangeSquareAt_eqMap_comm_eqToIso"]
theorem totalStackPresheafBaseChangeSquareAt_eqMap_comm_eqToIso
    {Y X : SchPseudofunctor.{u}} (p : Y ⟶ X)
    (hY : IsGroupoidValued Y) (hX : IsGroupoidValued X)
    (G : Y.CoGrothendieckᵒᵖ ⥤ Type u) (F : X.CoGrothendieckᵒᵖ ⥤ Type u)
    (α : G ≅ (Pseudofunctor.CoGrothendieck.map p).op ⋙ F) :
    let TG := totalStack (Pseudofunctor.ofPresheaf.{u + 1} G)
    let TF := totalStack (Pseudofunctor.ofPresheaf.{u + 1} F)
    let projG := totalStackProj (Pseudofunctor.ofPresheaf.{u + 1} G)
    let projF := totalStackProj (Pseudofunctor.ofPresheaf.{u + 1} F)
    ∃ (L : TG ⟶ TF) (h : L ≫ projF = projG ≫ p)
      (sq : TwoCartesianSquareAt projF p L projG),
      L = totalStackPresheafBaseChangeMap p G F α.hom ∧ sq.comm = eqToIso h := by
  intro TG TF projG projF
  let L := totalStackPresheafBaseChangeMap p G F α.hom
  have hproj : L ≫ projF = projG ≫ p := totalStackPresheafBaseChangeMap_proj p G F α.hom
  let e : L ≫ projF ≅ projG ≫ p := eqToIso hproj
  let J (b : Scheme.{u}ᵒᵖ) :=
    (CategoricalPullback.CatCommSqOver.toFunctorToCategoricalPullback
      (projF.app ⟨b⟩).toFunctor (p.app ⟨b⟩).toFunctor (TG.obj ⟨b⟩)).obj
      ({ fst := (L.app ⟨b⟩).toFunctor
         snd := (projG.app ⟨b⟩).toFunctor
         iso := Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp e ⟨b⟩) } :
        CategoricalPullback.CatCommSqOver (projF.app ⟨b⟩).toFunctor
          (p.app ⟨b⟩).toFunctor (TG.obj ⟨b⟩))
  have hEquiv : ∀ b, (J b).IsEquivalence := by
    intro b
    let ιX := Pseudofunctor.CoGrothendieck.ι X b.unop
    let ιY := Pseudofunctor.CoGrothendieck.ι Y b.unop
    let q := (p.app ⟨b⟩).toFunctor
    have hcomm (x : TG.obj ⟨b⟩) : ((J b).obj x).iso.hom = 𝟙 (q.obj x.base) := by
      change (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp e ⟨b⟩)).hom.app x = _
      rw [Cat.Hom.toNatIso_hom, Pseudofunctor.StrongTrans.isoApp_hom]
      have key : ∀ (η ξ : TG ⟶ X) (h : η = ξ), (eqToHom h).as.app ⟨b⟩ =
          eqToHom (congrArg (fun η => η.app ⟨b⟩) h) := by
        intro η ξ h
        cases h
        rfl
      rw [show e.hom = eqToHom hproj from rfl, key, Cat.eqToHom_app]
      have key2 : ∀ {C : Type (u + 1)} [Category.{u} C] {a : C} (h : a = a), eqToHom h = 𝟙 a := by
        intro C _ a h
        cases h
        rfl
      exact key2 (a := q.obj x.base)
        (congrArg (fun F => F.toFunctor.obj x) (congrArg (fun η => η.app ⟨b⟩) hproj))
    have hα (x : Y.obj ⟨b⟩) :
        Function.Bijective (α.hom.app (op (ιY.obj x))) :=
      ConcreteCategory.bijective_of_isIso _
    have hnat {x y : Y.obj ⟨b⟩} (f : x ⟶ y) (s : G.obj (op (ιY.obj y))) :
        α.hom.app (op (ιY.obj x)) (G.map (ιY.map f).op s) =
          F.map (ιX.map (q.map f)).op (α.hom.app (op (ιY.obj y)) s) := by
      have h := congrArg (fun k => k s) (α.hom.naturality (ιY.map f).op)
      change α.hom.app _ (G.map (ιY.map f).op s) =
        F.map ((Pseudofunctor.CoGrothendieck.map p).map (ιY.map f)).op
          (α.hom.app _ s) at h
      have hm : (Pseudofunctor.CoGrothendieck.map p).map (ιY.map f) =
          ιX.map (q.map f) := by
        refine Pseudofunctor.CoGrothendieck.Hom.ext _ _ rfl ?_
        change q.map (f ≫ (Y.mapId ⟨b⟩).inv.toNatTrans.app y) ≫
            (p.naturality (𝟙 ⟨b⟩)).hom.toNatTrans.app y =
          (q.map f ≫ (X.mapId ⟨b⟩).inv.toNatTrans.app (q.obj y)) ≫ 𝟙 _
        have hid : (Y.mapId ⟨b⟩).inv.toNatTrans.app y ≫
            (Y.mapId ⟨b⟩).hom.toNatTrans.app y = 𝟙 _ :=
          Cat.Hom.inv_hom_id_toNatTrans_app (Y.mapId ⟨b⟩) y
        dsimp only [q]
        rw [Pseudofunctor.StrongTrans.naturality_id_hom_app, Functor.map_comp, Category.assoc,
          ← (p.app ⟨b⟩).toFunctor.map_comp_assoc
            ((Y.mapId ⟨b⟩).inv.toNatTrans.app y)
            ((Y.mapId ⟨b⟩).hom.toNatTrans.app y), hid]
        erw [(p.app ⟨b⟩).toFunctor.map_id, Category.id_comp, Category.comp_id]
      rwa [hm] at h
    change (J b).IsEquivalence
    refine { faithful := ⟨?_⟩, full := ⟨?_⟩, essSurj := ⟨?_⟩ }
    · intro x y f g h
      refine Pseudofunctor.CoGrothendieck.Hom.ext _ _ ?_ Discrete.hom_eq
      exact congrArg CategoricalPullback.Hom.snd h
    · intro x y k
      have hk : k.fst.base = q.map k.snd := by
        have h := k.w
        change k.fst.base ≫ ((J b).obj y).iso.hom =
          ((J b).obj x).iso.hom ≫ q.map k.snd at h
        simp only [hcomm] at h
        exact ((Category.comp_id _).symm.trans h).trans (Category.id_comp _)
      have hs : x.fiber.down.as = G.map (ιY.map k.snd).op y.fiber.down.as := by
        apply (hα x.base).1
        have hn := hnat (x := x.base) (y := y.base) k.snd y.fiber.down.as
        have h : α.hom.app (op (ιY.obj x.base)) x.fiber.down.as =
            F.map (ιX.map k.fst.base).op (α.hom.app (op (ιY.obj y.base)) y.fiber.down.as) :=
          Discrete.eq_of_hom k.fst.fiber
        erw [hk] at h
        exact h.trans hn.symm
      let f : x ⟶ y := ⟨k.snd, Discrete.eqToHom hs⟩
      refine ⟨f, CategoricalPullback.hom_ext ?_ rfl⟩
      exact Pseudofunctor.CoGrothendieck.Hom.ext _ _ hk.symm Discrete.hom_eq
    · intro z
      let s : F.obj (op (ιX.obj z.fst.base)) := z.fst.fiber.down.as
      obtain ⟨t, ht⟩ := (hα z.snd).2 (F.map (ιX.map z.iso.inv).op s)
      let x : TG.obj ⟨b⟩ := ⟨z.snd, ULift.up (Discrete.mk t)⟩
      have hti : s = F.map (ιX.map z.iso.hom).op (α.hom.app (op (ιY.obj z.snd)) t) := by
        rw [ht]
        change s = (F.map _ ≫ F.map _) s
        rw [← F.map_comp, ← op_comp, ← ιX.map_comp, Iso.hom_inv_id, ιX.map_id, op_id]
        erw [F.map_id]
        rfl
      let ef : (L.app ⟨b⟩).toFunctor.obj x ≅ z.fst :=
        { hom := ⟨z.iso.inv, Discrete.eqToHom ht⟩
          inv := ⟨z.iso.hom, Discrete.eqToHom hti⟩
          hom_inv_id := Pseudofunctor.CoGrothendieck.Hom.ext _ _
            z.iso.inv_hom_id Discrete.hom_eq
          inv_hom_id := Pseudofunctor.CoGrothendieck.Hom.ext _ _
            z.iso.hom_inv_id Discrete.hom_eq }
      refine ⟨x, ⟨CategoricalPullback.mkIso ef (Iso.refl _) ?_⟩⟩
      change z.iso.inv ≫ z.iso.hom = ((J b).obj x).iso.hom ≫ q.map (𝟙 z.snd)
      rw [hcomm]
      exact z.iso.inv_hom_id.trans ((q.map_id _).symm.trans (Category.id_comp _).symm)
  let sq : TwoCartesianSquare projF p :=
    ⟨totalStack_fibres_groupoid X _ hX (fun _ => inferInstance), hX, hY, TG, L, projG, e, hEquiv⟩
  exact ⟨L, hproj, TwoCartesianSquareAt.mk sq rfl HEq.rfl HEq.rfl, rfl,
    TwoCartesianSquareAt.comm_mk_self sq rfl HEq.rfl HEq.rfl⟩

/-- A section-presheaf isomorphism along a morphism of groupoid-valued
pseudofunctors gives a 2-Cartesian square of total stacks. -/
@[blueprint "total_stack_presheaf_base_change_square"]
theorem totalStackPresheafBaseChangeSquare
    {Y X : SchPseudofunctor.{u}} (p : Y ⟶ X)
    (hY : IsGroupoidValued Y) (hX : IsGroupoidValued X)
    (G : Y.CoGrothendieckᵒᵖ ⥤ Type u) (F : X.CoGrothendieckᵒᵖ ⥤ Type u)
    (α : G ≅ (Pseudofunctor.CoGrothendieck.map p).op ⋙ F) :
    let TG := totalStack (Pseudofunctor.ofPresheaf.{u + 1} G)
    let TF := totalStack (Pseudofunctor.ofPresheaf.{u + 1} F)
    let projG := totalStackProj (Pseudofunctor.ofPresheaf.{u + 1} G)
    let projF := totalStackProj (Pseudofunctor.ofPresheaf.{u + 1} F)
    let L : TG ⟶ TF := totalStackPresheafBaseChangeMap p G F α.hom
    L ≫ projF = projG ≫ p ∧
      ∃ (sq : TwoCartesianSquare projF p),
        sq.apex = TG ∧ HEq sq.fst L ∧ HEq sq.snd projG := by
  intro TG TF projG projF L
  obtain ⟨L', hL, rfl, sq, hA, hfst, hsnd⟩ :=
    totalStackPresheafBaseChangeSquare_eqMap p hY hX G F α
  exact ⟨hL, sq, hA, hfst, hsnd⟩

end HodgeAtoms.Stack
