module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.PullbackContinuous
public import Mathlib.CategoryTheory.Sites.Point.Basic
public import Mathlib.RingTheory.Flat.Basic
public import Mathlib.Algebra.Category.Ring.Colimits
public import Mathlib.Algebra.Category.Grp.Colimits

import Mathlib.Algebra.Category.ModuleCat.Stalk
import Mathlib.CategoryTheory.Sites.Point.Skyscraper
import Mathlib.Algebra.Module.Shrink
import Mathlib.LinearAlgebra.TensorProduct.Lift
import StacksFrontier.Algebra.Category.Grp.Products

public section

open CategoryTheory Opposite Limits
open scoped TensorProduct

namespace HodgeAtoms

universe w u v

namespace SiteStalk

-- Use the joint image of the transition maps. Only the objects of a final model
-- are needed, and no smallness of the original hom types is required.
private lemma filteredAction {I : Type*} [Category I] [IsFiltered I] [FinallySmall.{w} I]
    (A : I ⥤ RingCat.{w}) (M : I ⥤ AddCommGrpCat.{w})
    [mod : ∀ a, Module (A.obj a) (M.obj a)]
    (sm : ∀ {a b : I} (f : a ⟶ b) (r : A.obj a) (m : M.obj a),
      M.map f (r • m) = A.map f r • M.map f m)
    {c : Cocone A} {d : Cocone M} (hc : IsColimit c) (hd : IsColimit d) :
    ∃ _act : Module c.pt d.pt,
      (∀ a (r : A.obj a) (m : M.obj a), d.ι.app a (r • m) =
        HSMul.hSMul (α := c.pt) (β := d.pt) (c.ι.app a r) (d.ι.app a m)) ∧
      ∀ (r : c.pt) (m : d.pt), ∃ (a : I) (s : A.obj a) (x : M.obj a),
        c.ι.app a s = r ∧ d.ι.app a x = m := by
  let T := fromFinalModel.{w} I
  let L := ULift.{w} (FinalModel.{w} I)
  let V : L → I := fun a => T.obj a.down
  let Arr (a b : L) := {p : (A.obj (V a) ⟶ A.obj (V b)) × (M.obj (V a) ⟶ M.obj (V b)) //
    ∃ f : V a ⟶ V b, A.map f = p.1 ∧ M.map f = p.2}
  let pair {a b : L} (f : V a ⟶ V b) : Arr a b := ⟨(A.map f, M.map f), f, rfl, rfl⟩
  let : SmallCategory L := {
    Hom := Arr
    id := fun a => ⟨(𝟙 _, 𝟙 _), 𝟙 (V a), A.map_id _, M.map_id _⟩
    comp := fun f g => ⟨(f.val.1 ≫ g.val.1, f.val.2 ≫ g.val.2), by
      obtain ⟨u, hu, hu'⟩ := f.property
      obtain ⟨v, hv, hv'⟩ := g.property
      exact ⟨u ≫ v, by rw [Functor.map_comp, hu, hv], by rw [Functor.map_comp, hu', hv']⟩⟩
    id_comp := fun f => Subtype.ext (Prod.ext (Category.id_comp _) (Category.id_comp _))
    comp_id := fun f => Subtype.ext (Prod.ext (Category.comp_id _) (Category.comp_id _))
    assoc := fun f g h => Subtype.ext (Prod.ext (Category.assoc _ _ _) (Category.assoc _ _ _)) }
  let lift (a : I) : L := ⟨Functor.Final.lift T a⟩
  let toLift (a : I) : a ⟶ V (lift a) := Functor.Final.homToLift T a
  let : IsFiltered L := {
    nonempty := ⟨lift (Classical.choice (IsFiltered.nonempty (C := I)))⟩
    cocone_objs := by
      intro a b
      let k := IsFiltered.max (V a) (V b)
      exact ⟨lift k, pair (IsFiltered.leftToMax _ _ ≫ toLift k),
        pair (IsFiltered.rightToMax _ _ ≫ toLift k), trivial⟩
    cocone_maps := by
      intro a b f g
      obtain ⟨u, hu, hu'⟩ := (show Arr a b from f).property
      obtain ⟨v, hv, hv'⟩ := (show Arr a b from g).property
      let k := IsFiltered.coeq u v
      let z : V b ⟶ V (lift k) := IsFiltered.coeqHom u v ≫ toLift k
      have hz : u ≫ z = v ≫ z := by
        dsimp only [z]
        rw [← Category.assoc, ← Category.assoc, IsFiltered.coeq_condition]
      refine ⟨lift k, pair z, Subtype.ext (Prod.ext ?_ ?_)⟩
      · exact (hu ▸ hv ▸ (show A.map u ≫ A.map z = A.map v ≫ A.map z by
          rw [← A.map_comp, ← A.map_comp, hz]) : f.val.1 ≫ A.map z = g.val.1 ≫ A.map z)
      · exact (hu' ▸ hv' ▸ (show M.map u ≫ M.map z = M.map v ≫ M.map z by
          rw [← M.map_comp, ← M.map_comp, hz]) : f.val.2 ≫ M.map z = g.val.2 ≫ M.map z) }
  -- Restricting along W recovers the original diagrams on the final model.
  -- Since W is surjective on objects, the same desc, fac and uniq work on L.
  let W : FinalModel.{w} I ⥤ L := {
    obj := fun a => ⟨a⟩
    map := fun f => pair (T.map f)
    map_id := fun a => Subtype.ext (Prod.ext (by change A.map (T.map (𝟙 a)) = 𝟙 _; simp)
      (by change M.map (T.map (𝟙 a)) = 𝟙 _; simp))
    map_comp := fun f g => Subtype.ext (Prod.ext
      (by change A.map (T.map (f ≫ g)) = A.map (T.map f) ≫ A.map (T.map g); simp)
      (by change M.map (T.map (f ≫ g)) = M.map (T.map f) ≫ M.map (T.map g); simp)) }
  let A' : L ⥤ RingCat.{w} := { obj := fun a => A.obj (V a), map := fun f => f.val.1
                                map_id := fun _ => rfl, map_comp := fun _ _ => rfl }
  let M' : L ⥤ AddCommGrpCat.{w} := { obj := fun a => M.obj (V a), map := fun f => f.val.2
                                      map_id := fun _ => rfl, map_comp := fun _ _ => rfl }
  let c' : Cocone A' := {
    pt := c.pt
    ι := { app := fun a => c.ι.app (V a)
           naturality := by
             intro a b f
             obtain ⟨u, hu, _⟩ := (show Arr a b from f).property
             change f.val.1 ≫ c.ι.app (V b) = c.ι.app (V a) ≫ 𝟙 _
             rw [← hu, c.w, Category.comp_id] } }
  let d' : Cocone M' := {
    pt := d.pt
    ι := { app := fun a => d.ι.app (V a)
           naturality := by
             intro a b f
             obtain ⟨u, _, hu⟩ := (show Arr a b from f).property
             change f.val.2 ≫ d.ι.app (V b) = d.ι.app (V a) ≫ 𝟙 _
             rw [← hu, d.w, Category.comp_id] } }
  let hcW : IsColimit (c'.whisker W) := (Functor.Final.isColimitWhiskerEquiv T c).symm hc
  let hdW : IsColimit (d'.whisker W) := (Functor.Final.isColimitWhiskerEquiv T d).symm hd
  let hc' : IsColimit c' := {
    desc := fun s => hcW.desc (s.whisker W)
    fac := fun s a => hcW.fac (s.whisker W) a.down
    uniq := fun s f h => hcW.uniq (s.whisker W) f fun a => h (W.obj a) }
  let hd' : IsColimit d' := {
    desc := fun s => hdW.desc (s.whisker W)
    fac := fun s a => hdW.fac (s.whisker W) a.down
    uniq := fun s f h => hdW.uniq (s.whisker W) f fun a => h (W.obj a) }
  let modL (a : L) : Module (A'.obj a) (M'.obj a) := mod (V a)
  have sm' : ∀ {a b : L} (f : a ⟶ b) (r : A'.obj a) (m : M'.obj a),
      M'.map f (r • m) = A'.map f r • M'.map f m := by
    intro a b f r m
    obtain ⟨u, hu, hv⟩ := (show Arr a b from f).property
    change f.val.2 (r • m) = f.val.1 r • f.val.2 m
    rw [← hu, ← hv]
    exact sm u r m
  let : Module c.pt d.pt := IsColimit.module A' M' sm' hc' hd'
  refine ⟨inferInstance, ?_, ?_⟩
  · intro a r m
    let f := toLift a
    rw [← d.w_apply f (r • m), sm f, ← c.w_apply f r, ← d.w_apply f m]
    exact IsColimit.ι_smul A' M' sm' hc' hd' (lift a) (A.map f r) (M.map f m)
  · intro r m
    obtain ⟨a, s, hs⟩ := Concrete.isColimit_exists_rep A' hc' r
    obtain ⟨b, x, hx⟩ := Concrete.isColimit_exists_rep M' hd' m
    let f := IsFiltered.leftToMax (V a) (V b)
    let g := IsFiltered.rightToMax (V a) (V b)
    exact ⟨_, A.map f s, M.map g x, (c.w_apply f s).trans hs, (d.w_apply g x).trans hx⟩

-- A skyscraper with pointwise action through the individual ring germs.
private lemma skyTarget
    {C : Type*} [Category C] {J : GrothendieckTopology C} {A : Sheaf J RingCat.{w}}
    {R : Type u} [Ring R]
    (q : GrothendieckTopology.Point.{w} J)
    (i : (q.presheafFiber (A := RingCat.{w})).obj A.obj ≃+* R)
    (X : Type w) [AddCommGroup X] [Module R X] :
    ∃ (P : SheafOfModules.{w} A) (ev : ∀ U : C, P.val.obj (op U) ≃+ (q.fiber.obj U → X)),
      (∀ {U V : C} (f : U ⟶ V) (m : P.val.obj (op V)) (t : q.fiber.obj U),
        ev U (P.val.map f.op m) t = ev V m (q.fiber.map f t)) ∧
      ∀ U (a : A.obj.obj (op U)) (m : P.val.obj (op U)) (t : q.fiber.obj U),
        ev U (a • m) t = i (q.toPresheafFiber U t A.obj a) • ev U m t := by
  let P : Cᵒᵖ ⥤ AddCommGrpCat.{w} := {
    obj := fun U => AddCommGrpCat.of (q.fiber.obj U.unop → X)
    map := fun f => AddCommGrpCat.ofHom {
      toFun := fun m t => m (q.fiber.map f.unop t)
      map_add' := fun _ _ => rfl
      map_zero' := rfl }
    map_id := by
      intro U
      apply AddCommGrpCat.hom_ext
      apply AddMonoidHom.ext
      intro m
      funext t
      change m (q.fiber.map (𝟙 U.unop) t) = m t
      rw [q.fiber.map_id]
      rfl
    map_comp := by
      intro U V W f g
      apply AddCommGrpCat.hom_ext
      apply AddMonoidHom.ext
      intro m
      funext t
      change m (q.fiber.map (g.unop ≫ f.unop) t) = m (q.fiber.map f.unop (q.fiber.map g.unop t))
      rw [q.fiber.map_comp]
      rfl }
  let ρ (U : Cᵒᵖ) : A.obj.obj U →+* (q.fiber.obj U.unop → R) :=
    RingHom.pi fun t => i.toRingHom.comp (q.toPresheafFiber U.unop t A.obj).hom
  let modU (U : Cᵒᵖ) : Module (A.obj.obj U) (P.obj U) :=
    Module.compHom (q.fiber.obj U.unop → X) (ρ U)
  let Q : PresheafOfModules.{w} A.obj := PresheafOfModules.ofPresheaf P (by
    intro U V f a m
    funext t
    change i (q.toPresheafFiber U.unop (q.fiber.map f.unop t) A.obj a) •
        m (q.fiber.map f.unop t) =
      i (q.toPresheafFiber V.unop t A.obj (A.obj.map f a)) • m (q.fiber.map f.unop t)
    exact congrArg (fun z => i z • m (q.fiber.map f.unop t))
      (q.toPresheafFiber_w_apply f.unop t A.obj a).symm)
  let Y := AddCommGrpCat.of X
  let α : P ≅ q.skyscraperPresheaf Y := NatIso.ofComponents
    (fun U => (Stacks.AddCommGrpCat.piIsoPi (fun _ : q.fiber.obj U.unop => Y)).symm)
    (by
      intro U V f
      apply Pi.hom_ext
      intro t
      change (P.map f ≫ (Stacks.AddCommGrpCat.piIsoPi (fun _ : q.fiber.obj V.unop => Y)).inv) ≫
          Pi.π _ t = ((Stacks.AddCommGrpCat.piIsoPi (fun _ : q.fiber.obj U.unop => Y)).inv ≫
            Pi.map' (fun z => q.fiber.map f.unop z) (fun _ => 𝟙 Y)) ≫ Pi.π _ t
      erw [Category.assoc, Category.assoc, Stacks.AddCommGrpCat.piIsoPi_inv_comp_π,
        Pi.map'_comp_π, Category.comp_id, Stacks.AddCommGrpCat.piIsoPi_inv_comp_π]
      rfl)
  have hQ : Presheaf.IsSheaf J Q.presheaf :=
    (Presheaf.isSheaf_of_iso_iff α).mpr (q.isSheaf_skyscraperPresheaf Y)
  exact ⟨⟨Q, hQ⟩, fun U => AddEquiv.refl (q.fiber.obj U → X), fun _ _ _ => rfl,
    fun _ _ _ _ => rfl⟩

variable {C D : Type*} [Category C] [Category D]
  {J : GrothendieckTopology C} {K : GrothendieckTopology D}
  {F : C ⥤ D} [F.IsContinuous J K]
  {A : Sheaf J RingCat.{w}} {B : Sheaf K RingCat.{w}}
  {R : Type u} {S : Type v} [CommRing R] [CommRing S] [Algebra R S]
  (q : GrothendieckTopology.Point.{w} J)
  (i : (q.presheafFiber (A := RingCat.{w})).obj A.obj ≃+* R)

private structure GermLaws (M : SheafOfModules.{w} A)
    [Module R ((q.presheafFiber (A := AddCommGrpCat.{w})).obj M.val.presheaf)] : Prop where
  smul : ∀ U (t : q.fiber.obj U) (a : A.obj.obj (op U)) (m : M.val.obj (op U)),
    q.toPresheafFiber U t M.val.presheaf (a • m) =
      i (q.toPresheafFiber U t A.obj a) • q.toPresheafFiber U t M.val.presheaf m
  rep : ∀ (r : R) (x : ((q.presheafFiber (A := AddCommGrpCat.{w})).obj M.val.presheaf)),
    ∃ (U : C) (t : q.fiber.obj U) (a : A.obj.obj (op U)) (m : M.val.obj (op U)),
      i (q.toPresheafFiber U t A.obj a) = r ∧
        q.toPresheafFiber U t M.val.presheaf m = x

private lemma stalkAction (M : SheafOfModules.{w} A) :
    ∃ _act : Module R ((q.presheafFiber (A := AddCommGrpCat.{w})).obj M.val.presheaf),
      GermLaws q i M := by
  let π := (Functor.Elements.π q.fiber).op
  let modI (a : q.fiber.Elementsᵒᵖ) :
      Module ((π ⋙ A.obj).obj a) ((π ⋙ M.val.presheaf).obj a) :=
    (M.val.obj (π.obj a)).isModule
  obtain ⟨act, sm, rep⟩ := filteredAction (π ⋙ A.obj) (π ⋙ M.val.presheaf)
    (fun f r m => M.val.map_smul (π.map f) r m)
    (q.isColimitPresheafFiberCocone A.obj) (q.isColimitPresheafFiberCocone M.val.presheaf)
  let : Module ((q.presheafFiber (A := RingCat.{w})).obj A.obj)
      ((q.presheafFiber (A := AddCommGrpCat.{w})).obj M.val.presheaf) := act
  let : Module R ((q.presheafFiber (A := AddCommGrpCat.{w})).obj M.val.presheaf) :=
    Module.compHom _ i.symm.toRingHom
  refine ⟨inferInstance, ⟨?_, ?_⟩⟩
  · intro U t a m
    change _ = i.symm (i (q.toPresheafFiber U t A.obj a)) • q.toPresheafFiber U t M.val.presheaf m
    rw [i.symm_apply_apply]
    exact sm (op (q.fiber.elementsMk U t)) a m
  · intro r x
    obtain ⟨b, a, m, ha, hm⟩ := rep (i.symm r) x
    exact ⟨b.unop.obj, b.unop.val, a, m, (congrArg i ha).trans (i.apply_symm_apply r), hm⟩

variable {q i} {M N : SheafOfModules.{w} A}
  [Module R ((q.presheafFiber (A := AddCommGrpCat.{w})).obj M.val.presheaf)]
  [Module R ((q.presheafFiber (A := AddCommGrpCat.{w})).obj N.val.presheaf)]

private lemma stalkLinear (hm : GermLaws q i M) (hn : GermLaws q i N) (f : M ⟶ N) :
    ∃ g : ((q.presheafFiber (A := AddCommGrpCat.{w})).obj M.val.presheaf) →ₗ[R]
        ((q.presheafFiber (A := AddCommGrpCat.{w})).obj N.val.presheaf), ∀ z,
      g z = (q.presheafFiber (A := AddCommGrpCat.{w})).map ((SheafOfModules.toSheaf A).map f).hom z := by
  let u : M.val.presheaf ⟶ N.val.presheaf := ((SheafOfModules.toSheaf A).map f).hom
  let l := (q.presheafFiber (A := AddCommGrpCat.{w})).map u
  refine ⟨{ toFun := l, map_add' := l.hom.map_add, map_smul' := ?_ }, fun _ => rfl⟩
  intro r x
  obtain ⟨U, t, a, m, rfl, rfl⟩ := hm.rep r x
  erw [← hm.smul]
  change l (q.toPresheafFiber U t M.val.presheaf (a • m)) =
    i (q.toPresheafFiber U t A.obj a) • l (q.toPresheafFiber U t M.val.presheaf m)
  erw [q.toPresheafFiber_naturality_apply u, q.toPresheafFiber_naturality_apply u]
  change q.toPresheafFiber U t N.val.presheaf (f.val.app (op U) (a • m)) =
    i (q.toPresheafFiber U t A.obj a) • q.toPresheafFiber U t N.val.presheaf (f.val.app (op U) m)
  erw [(f.val.app (op U)).hom.map_smul, hn.smul]

private lemma skyHom (hm : GermLaws q i M) (X : Type w) [AddCommGroup X] [Module R X]
    (P : SheafOfModules.{w} A) (ev : ∀ U : C, P.val.obj (op U) ≃+ (q.fiber.obj U → X))
    (nat : ∀ {U V : C} (f : U ⟶ V) (m : P.val.obj (op V)) (t : q.fiber.obj U),
      ev U (P.val.map f.op m) t = ev V m (q.fiber.map f t))
    (sm : ∀ U (a : A.obj.obj (op U)) (m : P.val.obj (op U)) (t : q.fiber.obj U),
      ev U (a • m) t = i (q.toPresheafFiber U t A.obj a) • ev U m t) :
    ∃ E : (((q.presheafFiber (A := AddCommGrpCat.{w})).obj M.val.presheaf) →ₗ[R] X) ≃ (M ⟶ P),
      ∀ l U (t : q.fiber.obj U) (m : M.val.obj (op U)),
      ev U ((E l).val.app (op U) m) t = l (q.toPresheafFiber U t M.val.presheaf m) := by
  have forward (l : ((q.presheafFiber (A := AddCommGrpCat.{w})).obj M.val.presheaf) →ₗ[R] X) :
      ∃ g : M ⟶ P, ∀ U (t : q.fiber.obj U)
      (m : M.val.obj (op U)), ev U (g.val.app (op U) m) t =
        l (q.toPresheafFiber U t M.val.presheaf m) := by
    let a (U : C) : M.val.obj (op U) →+ P.val.obj (op U) :=
      (ev U).symm.toAddMonoidHom.comp (AddMonoidHom.pi fun t =>
        l.toAddMonoidHom.comp (q.toPresheafFiber U t M.val.presheaf).hom)
    have ha (U : C) (m : M.val.obj (op U)) (t : q.fiber.obj U) :
        ev U (a U m) t = l (q.toPresheafFiber U t M.val.presheaf m) :=
      congrFun ((ev U).apply_symm_apply _) t
    let b : M.val.presheaf ⟶ P.val.presheaf := {
      app := fun U => AddCommGrpCat.ofHom (a U.unop)
      naturality := by
        intro U V f
        apply AddCommGrpCat.hom_ext
        apply AddMonoidHom.ext
        intro m
        apply (ev V.unop).injective
        funext t
        change ev V.unop (a V.unop (M.val.presheaf.map f m)) t =
          ev V.unop (P.val.map f (a U.unop m)) t
        erw [ha, nat f.unop, ha, q.toPresheafFiber_w_apply f.unop] }
    refine ⟨⟨PresheafOfModules.homMk b ?_⟩, fun U t m => ha U m t⟩
    intro U r m
    apply (ev U.unop).injective
    funext t
    change ev U.unop (a U.unop (r • m)) t = ev U.unop (r • a U.unop m) t
    erw [ha, sm, ha, hm.smul, map_smul]
  choose E he using forward
  have bij : Function.Bijective E := by
    constructor
    · intro l k h
      apply LinearMap.ext
      intro x
      obtain ⟨U, t, _, m, _, rfl⟩ := hm.rep 0 x
      erw [← he, ← he, h]
    · intro g
      let a (U : C) (t : q.fiber.obj U) :
          M.val.presheaf.obj (op U) ⟶ AddCommGrpCat.of X :=
        AddCommGrpCat.ofHom ((Pi.evalAddMonoidHom (fun _ : q.fiber.obj U => X) t).comp
          ((ev U).toAddMonoidHom.comp (g.val.app (op U)).hom.toAddMonoidHom))
      have ha : ∀ ⦃U V : C⦄ (f : U ⟶ V) (t : q.fiber.obj U),
          M.val.presheaf.map f.op ≫ a U t = a V (q.fiber.map f t) := by
        intro U V f t
        apply AddCommGrpCat.hom_ext
        apply AddMonoidHom.ext
        intro m
        have h : g.val.app (op U) (M.val.map f.op m) = P.val.map f.op (g.val.app (op V) m) :=
          ConcreteCategory.congr_hom (g.val.naturality f.op) m
        change ev U (g.val.app (op U) (M.val.map f.op m)) t =
          ev V (g.val.app (op V) m) (q.fiber.map f t)
        rw [h, nat]
      let b : ((q.presheafFiber (A := AddCommGrpCat.{w})).obj M.val.presheaf) ⟶
          AddCommGrpCat.of X := q.presheafFiberDesc (P := M.val.presheaf) a ha
      have hb (U : C) (t : q.fiber.obj U) (m : M.val.obj (op U)) :
          b (q.toPresheafFiber U t M.val.presheaf m) = ev U (g.val.app (op U) m) t :=
        ConcreteCategory.congr_hom
          (q.toPresheafFiber_presheafFiberDesc (P := M.val.presheaf) a ha U t) m
      have hs (r : R) (x : ((q.presheafFiber (A := AddCommGrpCat.{w})).obj M.val.presheaf)) :
          b (r • x) = r • (b x : X) := by
        obtain ⟨U, t, s, m, rfl, rfl⟩ := hm.rep r x
        erw [← hm.smul, hb, hb, (g.val.app (op U)).hom.map_smul, sm]
      let l : ((q.presheafFiber (A := AddCommGrpCat.{w})).obj M.val.presheaf) →ₗ[R] X :=
        { toFun := b, map_add' := b.hom.map_add, map_smul' := hs }
      refine ⟨l, SheafOfModules.hom_ext (PresheafOfModules.hom_ext ?_)⟩
      intro U
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro m
      apply (ev U.unop).injective
      funext t
      exact (he l U.unop t m).trans (hb U.unop t m)
  exact ⟨Equiv.ofBijective E bij, he⟩

variable (φ : A ⟶ (F.sheafPushforwardContinuous RingCat J K).obj B)
  [(SheafOfModules.pushforward.{w} φ).IsRightAdjoint]
  {p : GrothendieckTopology.Point.{w} K}
  (e : q.fiber ≅ F ⋙ p.fiber)
  {j : (p.presheafFiber (A := RingCat.{w})).obj B.obj ≃+* S}
  (h : ∀ (U : C) (t : q.fiber.obj U) (a : A.obj.obj (op U)),
    algebraMap R S (i (q.toPresheafFiber U t A.obj a)) =
      j (p.toPresheafFiber (F.obj U) (e.hom.app U t) B.obj (φ.hom.app (op U) a)))

local notation "PB(" M ")" => Functor.obj (SheafOfModules.pullback φ) M
local notation "unitMap" => Adjunction.unit (SheafOfModules.pullbackPushforwardAdjunction φ)

include h in
private lemma pullbackHom (hm : GermLaws q i M)
    [Module S ((p.presheafFiber (A := AddCommGrpCat.{w})).obj (PB(M)).val.presheaf)]
    (hp : GermLaws p j PB(M)) (X : Type w) [AddCommGroup X]
    [Module S X] [Module R X] [IsScalarTower R S X] :
    ∃ E : (((p.presheafFiber (A := AddCommGrpCat.{w})).obj (PB(M)).val.presheaf) →ₗ[S] X) ≃
        (((q.presheafFiber (A := AddCommGrpCat.{w})).obj M.val.presheaf) →ₗ[R] X),
      ∀ k U (t : q.fiber.obj U) (m : M.val.obj (op U)),
        E k (q.toPresheafFiber U t M.val.presheaf m) =
          k (p.toPresheafFiber (F.obj U) (e.hom.app U t) (PB(M)).val.presheaf
            (((unitMap).app M).val.app (op U) m)) := by
  obtain ⟨P, ev, nat, sm⟩ := skyTarget p j X
  obtain ⟨a, ha⟩ := skyHom hp X P ev nat sm
  let Q := (SheafOfModules.pushforward φ).obj P
  let v (U : C) : Q.val.obj (op U) ≃+ (q.fiber.obj U → X) :=
    (ev (F.obj U)).trans (AddEquiv.arrowCongr (e.app U).toEquiv.symm (AddEquiv.refl X))
  have nv : ∀ {U V : C} (f : U ⟶ V) (m : Q.val.obj (op V)) (t : q.fiber.obj U),
      v U (Q.val.map f.op m) t = v V m (q.fiber.map f t) := by
    intro U V f m t
    change ev (F.obj U) (P.val.map (F.map f).op m) (e.hom.app U t) =
      ev (F.obj V) m (e.hom.app V (q.fiber.map f t))
    exact (nat (F.map f) m (e.hom.app U t)).trans
      (congrArg (ev (F.obj V) m) (e.hom.naturality_apply f t).symm)
  have sv : ∀ U (r : A.obj.obj (op U)) (m : Q.val.obj (op U)) (t : q.fiber.obj U),
      v U (r • m) t = i (q.toPresheafFiber U t A.obj r) • v U m t := by
    intro U r m t
    refine (sm (F.obj U) (φ.hom.app (op U) r) m (e.hom.app U t)).trans ?_
    exact (congrArg (fun a : S => a • v U m t) (h U t r).symm).trans
      (IsScalarTower.algebraMap_smul S _ _)
  obtain ⟨b, hb⟩ := skyHom hm X Q v nv sv
  let c := (SheafOfModules.pullbackPushforwardAdjunction φ).homEquiv M P
  refine ⟨a.trans (c.trans b.symm), ?_⟩
  intro k U t m
  change b.symm (c (a k)) _ = _
  erw [← hb, b.apply_symm_apply]
  exact ha k (F.obj U) (e.hom.app U t) (((unitMap).app M).val.app (op U) m)

-- Only small test modules occur in the site adjunction. Test on H and on a
-- small copy of the tensor product to obtain both inverse identities.
private lemma tensorComparison [Small.{w} S] {G H : Type w}
    [AddCommGroup G] [AddCommGroup H] [Module R G] [Module S H]
    {I : Type*} (x : I → G) (y : I → H) (hx : Function.Surjective x)
    (univ : ∀ (X : Type w) [AddCommGroup X] [Module S X] [Module R X] [IsScalarTower R S X],
      ∃ E : (H →ₗ[S] X) ≃ (G →ₗ[R] X), ∀ k t, E k (x t) = k (y t)) :
    ∃ a : S ⊗[R] G ≃ₗ[S] H, ∀ s t, a (s ⊗ₜ[R] x t) = s • y t := by
  let : Module R H := Module.compHom H (algebraMap R S)
  let : IsScalarTower R S H := IsScalarTower.of_compHom R S H
  obtain ⟨E, he⟩ := univ H
  let η := E LinearMap.id
  let L := η.liftBaseChange S
  have hl (s : S) (t : I) : L (s ⊗ₜ[R] x t) = s • y t := by
    rw [show L = η.liftBaseChange S from rfl, LinearMap.liftBaseChange_tmul]
    exact congrArg (s • ·) (he LinearMap.id t)
  obtain ⟨T, _, _, d⟩ : ∃ (T : Type w) (_ : AddCommGroup T) (_ : Module S T),
      Nonempty (T ≃ₗ[S] S ⊗[R] G) :=
    ⟨Shrink.{w} (S ⊗[R] G), inferInstance, inferInstance, ⟨Shrink.linearEquiv S _⟩⟩
  obtain ⟨d⟩ := d
  let : Module R T := Module.compHom T (algebraMap R S)
  let : IsScalarTower R S T := IsScalarTower.of_compHom R S T
  obtain ⟨E', he'⟩ := univ T
  let l : G →ₗ[R] T := (d.symm.toLinearMap.restrictScalars R).comp (TensorProduct.mk R S G 1)
  let K := d.toLinearMap.comp (E'.symm l)
  have hk (t : I) : K (y t) = 1 ⊗ₜ[R] x t := by
    change d (E'.symm l (y t)) = _
    rw [← he', E'.apply_symm_apply]
    exact d.apply_symm_apply _
  have left : Function.LeftInverse K L := by
    intro z
    induction z using TensorProduct.inductionOn with
    | tmul s m =>
      obtain ⟨t, rfl⟩ := hx m
      rw [hl, map_smul, hk, TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    | add z z' hz hz' => rw [map_add, map_add, hz, hz']
  have right : L.comp K = LinearMap.id := by
    apply E.injective
    apply LinearMap.ext
    intro m
    obtain ⟨t, rfl⟩ := hx m
    rw [he, he, LinearMap.comp_apply, hk, hl, one_smul, LinearMap.id_apply]
  have surj : Function.Surjective L := fun z => ⟨K z, DFunLike.congr_fun right z⟩
  exact ⟨LinearEquiv.ofBijective L ⟨left.injective, surj⟩, hl⟩

include h in
private lemma stalkComparison (hm : GermLaws q i M)
    [Module S ((p.presheafFiber (A := AddCommGrpCat.{w})).obj (PB(M)).val.presheaf)]
    (hp : GermLaws p j PB(M)) :
    ∃ a : S ⊗[R] ((q.presheafFiber (A := AddCommGrpCat.{w})).obj M.val.presheaf) ≃ₗ[S]
        ((p.presheafFiber (A := AddCommGrpCat.{w})).obj (PB(M)).val.presheaf),
      ∀ s U (t : q.fiber.obj U) (m : M.val.obj (op U)),
      a (s ⊗ₜ[R] q.toPresheafFiber U t M.val.presheaf m) =
        s • p.toPresheafFiber (F.obj U) (e.hom.app U t) (PB(M)).val.presheaf
          (((unitMap).app M).val.app (op U) m) := by
  let : Small.{w} S := small_of_injective j.symm.injective
  let I := Σ U : C, q.fiber.obj U × (M.val.obj (op U) : Type w)
  let x : I → ((q.presheafFiber (A := AddCommGrpCat.{w})).obj M.val.presheaf) :=
    fun z => q.toPresheafFiber z.1 z.2.1 M.val.presheaf z.2.2
  let y : I → ((p.presheafFiber (A := AddCommGrpCat.{w})).obj (PB(M)).val.presheaf) := fun z =>
    p.toPresheafFiber (F.obj z.1) (e.hom.app z.1 z.2.1) (PB(M)).val.presheaf
      (((unitMap).app M).val.app (op z.1) z.2.2)
  have hx : Function.Surjective x := by
    intro m
    obtain ⟨U, t, _, u, _, hu⟩ := hm.rep 0 m
    exact ⟨⟨U, t, u⟩, hu⟩
  obtain ⟨a, ha⟩ := tensorComparison (R := R) (S := S) x y hx (by
    intro X _ _ _ _
    obtain ⟨E, he⟩ := pullbackHom φ e h hm hp X
    exact ⟨E, fun k z => he k z.1 z.2.1 z.2.2⟩)
  exact ⟨a, fun s U t m => ha s ⟨U, t, m⟩⟩

end SiteStalk

open SiteStalk

/-- On compatible site points, the underlying additive map of a pulled-back module
morphism is identified with extension of scalars along the map of stalk rings. -/
@[blueprint "site_module_pullback_stalk_base_change"]
theorem siteModulePullback_stalk_baseChange
    {C D : Type*} [Category C] [Category D]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D}
    {F : C ⥤ D} [F.IsContinuous J K]
    {A : Sheaf J RingCat.{w}} {B : Sheaf K RingCat.{w}}
    (φ : A ⟶ (F.sheafPushforwardContinuous RingCat J K).obj B)
    [(SheafOfModules.pushforward.{w} φ).IsRightAdjoint]
    (q : GrothendieckTopology.Point.{w} J) (p : GrothendieckTopology.Point.{w} K)
    (e : q.fiber ≅ F ⋙ p.fiber)
    {R : Type u} {S : Type v} [CommRing R] [CommRing S] [Algebra R S]
    (i : (q.presheafFiber (A := RingCat.{w})).obj A.obj ≃+* R)
    (j : (p.presheafFiber (A := RingCat.{w})).obj B.obj ≃+* S)
    (h : ∀ (U : C) (t : q.fiber.obj U) (a : A.obj.obj (op U)),
      algebraMap R S (i (q.toPresheafFiber U t A.obj a)) =
        j (p.toPresheafFiber (F.obj U) (e.hom.app U t) B.obj (φ.hom.app (op U) a)))
    {M N : SheafOfModules.{w} A} (f : M ⟶ N) :
    let G := SheafOfModules.toSheaf A ⋙ q.sheafFiber (A := AddCommGrpCat.{w})
    let H := SheafOfModules.pullback φ ⋙ SheafOfModules.toSheaf B ⋙
      p.sheafFiber (A := AddCommGrpCat.{w})
    ∃ (_m : Module R (G.obj M)) (_n : Module R (G.obj N))
      (g : G.obj M →ₗ[R] G.obj N)
      (a : H.obj M ≃+ S ⊗[R] G.obj M) (b : H.obj N ≃+ S ⊗[R] G.obj N),
      (∀ z, g z = G.map f z) ∧ ∀ z, b (H.map f z) = g.lTensor S (a z) := by
  let P := SheafOfModules.pullback φ
  obtain ⟨mM, hm⟩ := stalkAction q i M
  obtain ⟨mN, hn⟩ := stalkAction q i N
  obtain ⟨pM, hu⟩ := stalkAction p j (P.obj M)
  obtain ⟨pN, hv⟩ := stalkAction p j (P.obj N)
  obtain ⟨g, hg⟩ := stalkLinear hm hn f
  obtain ⟨k, hk⟩ := stalkLinear hu hv (P.map f)
  obtain ⟨a, ha⟩ := stalkComparison φ e h hm hu
  obtain ⟨b, hb⟩ := stalkComparison φ e h hn hv
  refine ⟨mM, mN, g, a.symm.toAddEquiv, b.symm.toAddEquiv, hg, ?_⟩
  have square : ∀ z, k (a z) = b (g.lTensor S z) := by
    intro z
    induction z using TensorProduct.inductionOn with
    | tmul s x =>
      obtain ⟨U, t, _, m, _, rfl⟩ := hm.rep 0 x
      erw [ha, map_smul, hk, p.toPresheafFiber_naturality_apply, LinearMap.lTensor_tmul,
        hg, q.toPresheafFiber_naturality_apply, hb]
      let η := (SheafOfModules.pullbackPushforwardAdjunction φ).unit
      have heq := congrArg
        (fun l : M ⟶ (SheafOfModules.pushforward φ).obj (P.obj N) => l.val.app (op U) m)
        (η.naturality f)
      exact congrArg (fun z => s • p.toPresheafFiber (F.obj U) (e.hom.app U t)
        (P.obj N).val.presheaf z) heq.symm
    | add x y hx hy => rw [map_add, map_add, map_add, map_add, hx, hy]
  intro z
  exact b.symm_apply_eq.mpr ((hk z).symm.trans
    ((congrArg k (a.apply_symm_apply z)).symm.trans (square (a.symm z))))

end HodgeAtoms
