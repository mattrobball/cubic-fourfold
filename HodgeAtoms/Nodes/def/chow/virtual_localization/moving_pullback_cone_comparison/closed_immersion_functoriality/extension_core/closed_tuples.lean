module
public import HodgeAtoms.Nodes.«def».stack_layer.relative_cech_fibre_public.RelativeCechFibre
public import TauCeti.CategoryTheory.Limits.Shapes.Pullback.Categorical.Groupoid

public section
open CategoryTheory CategoryTheory.Limits
namespace HodgeAtoms.Stack
universe v w

variable {U V X Y : Type w} [Category.{v} U] [Category.{v} V] [Category.{v} X] [Category.{v} Y]
    {I : Type} {a : U ⥤ X} {b : V ⥤ Y} (f : X ⥤ Y) (k : U ⥤ V)
    (e : ∀ u, f.obj (a.obj u) ≅ b.obj (k.obj u))

/-- Send all the lifts of a point through the specified atlas comparison. -/
def cechTuple_closedMap (x : RelativeCechFibre (𝟭 X) a I) : RelativeCechFibre (𝟭 Y) b I :=
  let θ (i : I) := f.mapIso (show x.fst ≅ a.obj (x.snd i) from
    ⟨x.iso.hom i, x.iso.inv i, congrFun x.iso.hom_inv_id i, congrFun x.iso.inv_hom_id i⟩) ≪≫ e (x.snd i)
  ⟨f.obj x.fst, fun i => k.obj (x.snd i),
    ⟨fun i => (θ i).hom, fun i => (θ i).inv,
      funext fun i => (θ i).hom_inv_id, funext fun i => (θ i).inv_hom_id⟩⟩

variable [f.Full] [f.Faithful]

set_option backward.isDefEq.respectTransparency false in
theorem cechTuple_closedLift
    (hk : ∀ (x : X) (y : V), (f.obj x ≅ b.obj y) → ∃ u, k.obj u = y)
    (y : RelativeCechFibre (𝟭 Y) b I) (x : X) (h : f.obj x ≅ y.fst) :
    ∃ z : RelativeCechFibre (𝟭 X) a I, Nonempty (cechTuple_closedMap f k e z ≅ y) := by
  rcases y with ⟨w, s, t⟩
  change f.obj x ≅ w at h
  choose u hu using fun i : I => hk x (s i) (h ≪≫
    ⟨t.hom i, t.inv i, congrFun t.hom_inv_id i, congrFun t.inv_hom_id i⟩)
  have hs : (fun i => k.obj (u i)) = s := funext hu
  subst s
  let d (i : I) : f.obj x ≅ f.obj (a.obj (u i)) :=
    h ≪≫ (show w ≅ b.obj (k.obj (u i)) from
      ⟨t.hom i, t.inv i, congrFun t.hom_inv_id i, congrFun t.inv_hom_id i⟩) ≪≫ (e (u i)).symm
  let r (i : I) := f.preimageIso (d i)
  let z : RelativeCechFibre (𝟭 X) a I :=
    ⟨x, u, ⟨fun i => (r i).hom, fun i => (r i).inv,
       funext fun i => (r i).hom_inv_id, funext fun i => (r i).inv_hom_id⟩⟩
  refine ⟨z, ⟨CategoricalPullback.mkIso h (Iso.refl _) ?_⟩⟩
  funext i
  change h.hom ≫ t.hom i = (f.map (f.preimage (d i).hom) ≫ (e (u i)).hom) ≫ b.map (𝟙 _)
  rw [f.map_preimage, b.map_id, Category.comp_id]
  change _ = (h.hom ≫ t.hom i ≫ (e (u i)).inv) ≫ (e (u i)).hom
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]

set_option backward.isDefEq.respectTransparency false in
theorem cechTuple_closedReflect [IsDiscrete V] (hk : Function.Injective k.obj)
    (x y : RelativeCechFibre (𝟭 X) a I)
    (h : cechTuple_closedMap f k e x ≅ cechTuple_closedMap f k e y) :
    Nonempty (x ≅ y) := by
  rcases x with ⟨x, s, r⟩
  rcases y with ⟨y, t, q⟩
  have ht : s = t := funext fun i => hk (IsDiscrete.eq_of_hom (h.hom.snd i))
  subst t
  let d : f.obj x ≅ f.obj y := ⟨h.hom.fst, h.inv.fst,
    congrArg CategoricalPullback.Hom.fst h.hom_inv_id, congrArg CategoricalPullback.Hom.fst h.inv_hom_id⟩
  refine ⟨CategoricalPullback.mkIso (f.preimageIso d) (Iso.refl _) ?_⟩
  funext i
  change f.preimage d.hom ≫ q.hom i = r.hom i ≫ a.map (𝟙 _)
  apply f.map_injective
  erw [a.map_id, Category.comp_id, f.map_comp, f.map_preimage]
  have hi := congrFun h.hom.w i
  change d.hom ≫ f.map (q.hom i) ≫ (e (s i)).hom =
    (f.map (r.hom i) ≫ (e (s i)).hom) ≫ b.map (h.hom.snd i) at hi
  have hh : h.hom.snd i = 𝟙 (k.obj (s i)) := Subsingleton.elim _ _
  erw [hh, b.map_id, Category.comp_id, ← Category.assoc] at hi
  exact (cancel_mono (e (s i)).hom).mp hi

set_option backward.isDefEq.respectTransparency false in
omit [f.Full] [f.Faithful] in
theorem cechTuple_closedCongr [IsDiscrete U]
    (x y : RelativeCechFibre (𝟭 X) a I) (h : x ≅ y) :
    Nonempty (cechTuple_closedMap f k e x ≅ cechTuple_closedMap f k e y) := by
  rcases x with ⟨x, s, r⟩
  rcases y with ⟨y, t, q⟩
  have ht : s = t := funext fun i => IsDiscrete.eq_of_hom (h.hom.snd i)
  subst t
  let d : x ≅ y := ⟨h.hom.fst, h.inv.fst,
    congrArg CategoricalPullback.Hom.fst h.hom_inv_id, congrArg CategoricalPullback.Hom.fst h.inv_hom_id⟩
  refine ⟨CategoricalPullback.mkIso (f.mapIso d) (Iso.refl _) ?_⟩
  funext i
  have hi := congrFun h.hom.w i
  change d.hom ≫ q.hom i = r.hom i ≫ a.map (h.hom.snd i) at hi
  have hh : h.hom.snd i = 𝟙 (s i) := Subsingleton.elim _ _
  erw [hh, a.map_id, Category.comp_id] at hi
  change f.map d.hom ≫ f.map (q.hom i) ≫ (e (s i)).hom =
    (f.map (r.hom i) ≫ (e (s i)).hom) ≫ b.map (𝟙 _)
  erw [b.map_id, Category.comp_id, ← Category.assoc, ← f.map_comp, hi]

set_option backward.isDefEq.respectTransparency false in
theorem cechTuple_closed_isEquivalence [IsDiscrete U] [IsDiscrete V]
    {L N : Type w} [Category.{v} L] [Category.{v} N] [IsDiscrete L] [IsDiscrete N]
    (hk : Function.Injective k.obj)
    (hl : ∀ (x : X) (y : V), (f.obj x ≅ b.obj y) → ∃ u, k.obj u = y)
    (P : L ⥤ RelativeCechFibre (𝟭 X) a I) (hP : P.IsEquivalence)
    (Q : N ⥤ RelativeCechFibre (𝟭 Y) b I) (hQ : Q.IsEquivalence)
    (t : N ⥤ Y) (G : L ⥤ CategoricalPullback f t)
    (ht : ∀ y, (Q.obj y).fst = t.obj y)
    (hm : ∀ l, Nonempty (Q.obj (G.obj l).snd ≅ cechTuple_closedMap f k e (P.obj l))) :
    G.IsEquivalence := by
  have he (x y : L) (u : (G.obj x).snd ≅ (G.obj y).snd) : x = y := by
    obtain ⟨i⟩ := hm x
    obtain ⟨j⟩ := hm y
    obtain ⟨r⟩ := cechTuple_closedReflect f k e hk _ _ (i.symm ≪≫ Q.mapIso u ≪≫ j)
    exact IsDiscrete.eq_of_hom (P.preimage r.hom)
  refine ⟨⟨fun {_ _ _ _} _ => Subsingleton.elim _ _⟩, ⟨?_⟩, ⟨?_⟩⟩
  · intro x y u
    obtain rfl := he x y (eqToIso (IsDiscrete.eq_of_hom u.snd))
    refine ⟨𝟙 x, CategoricalPullback.hom_ext (f.map_injective ?_) (Subsingleton.elim _ _)⟩
    apply (cancel_mono (G.obj x).iso.hom).mp
    rw [(G.map (𝟙 x)).w, u.w, Subsingleton.elim (G.map (𝟙 x)).snd u.snd]
  · intro y
    obtain ⟨z, ⟨hz⟩⟩ := cechTuple_closedLift f k e hl (Q.obj y.snd) y.fst
      (y.iso ≪≫ eqToIso (ht y.snd).symm)
    let l := P.objPreimage z
    obtain ⟨u⟩ := cechTuple_closedCongr f k e (P.obj l) z (P.objObjPreimageIso z)
    obtain ⟨v⟩ := hm l
    let j := Q.preimageIso (v ≪≫ u ≪≫ hz)
    let d := (G.obj l).iso ≪≫ t.mapIso j ≪≫ y.iso.symm
    refine ⟨l, ⟨CategoricalPullback.mkIso (f.preimageIso d) j ?_⟩⟩
    refine (congrArg (· ≫ y.iso.hom) (f.map_preimage d.hom)).trans ?_
    change ((G.obj l).iso.hom ≫ t.map j.hom ≫ y.iso.inv) ≫ y.iso.hom = _
    rw [Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id]

end HodgeAtoms.Stack
