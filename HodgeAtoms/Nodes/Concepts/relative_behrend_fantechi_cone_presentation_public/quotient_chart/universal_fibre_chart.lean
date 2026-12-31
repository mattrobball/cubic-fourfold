module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Bicategory.Grothendieck
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.two_fibre_product_stack
public import HodgeAtoms.Nodes.«def».stack_layer.scheme_stack
public import HodgeAtoms.Nodes.«def».stack_layer.discrete_hom
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.point_trans_public.pointTrans
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.pt
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.homOfEq
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.hom_eq
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.instSubsingletonHom_CategoryObjLocallyDiscreteOppositeCatPre
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.expected_dimension_and_chow_degree.smooth_artin_dimension_step.scheme_stack_map_points
import HodgeAtoms.Nodes.Concepts.relative_behrend_fantechi_cone_presentation_public.quotient_chart.total_category

/-! # A universal map to a point represents the 2-fibre product with that point -/

public section

open CategoryTheory Opposite AlgebraicGeometry Limits TauCeti.AlgebraicGeometry
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

set_option backward.isDefEq.respectTransparency false in
/-- The functor on total categories of a composite, on maps. -/
theorem total_map_comp {F G H : SchPseudofunctor.{u}} (α : F ⟶ G) (β : G ⟶ H)
    {x y : Pseudofunctor.CoGrothendieck F} (m : x ⟶ y) :
    (Pseudofunctor.CoGrothendieck.map (α ≫ β)).map m =
      (Pseudofunctor.CoGrothendieck.map β).map ((Pseudofunctor.CoGrothendieck.map α).map m) := by
  have h := (Pseudofunctor.CoGrothendieck.mapCompIso α β).hom.naturality m
  simpa [Pseudofunctor.CoGrothendieck.mapCompIso] using h

/-- Two maps in the total category of a scheme stack with the same base are equal. -/
private theorem schemeStack_total_hom_ext {U : Scheme.{u}}
    {a b : Pseudofunctor.CoGrothendieck (schemeStack U).toSchPseudofunctor} {f g : a ⟶ b}
    (h : f.base = g.base) : f = g :=
  Pseudofunctor.CoGrothendieck.Hom.ext _ _ h
    ((instSubsingletonHomαCategoryObjLocallyDiscreteOppositeCatPresheafPseudofunctorMkOp
      (yoneda.obj U) _ _).elim _ _)

set_option backward.isDefEq.respectTransparency false in
/-- Every object of the total category of the stack of `U` has a unique map to the identity point,
and its base is the point itself. -/
private theorem schemeStack_total_terminal (U : Scheme.{u}) :
    ∃ t : ∀ c : Pseudofunctor.CoGrothendieck (schemeStack U).toSchPseudofunctor,
        c ⟶ ⟨U, show ULift.{u + 1} (Discrete (U ⟶ U)) from ⟨⟨𝟙 U⟩⟩⟩,
      (∀ c, (t c).base = pt (yoneda.obj U) (T := c.base) c.fiber) ∧ ∀ c (s : c ⟶ _), s = t c := by
  refine ⟨fun c => ⟨pt (yoneda.obj U) (T := c.base) c.fiber, homOfEq (yoneda.obj U)
    (Category.comp_id _).symm⟩, fun _ => rfl, fun c s => schemeStack_total_hom_ext ?_⟩
  have h := hom_eq (yoneda.obj U) s.fiber
  exact (h.trans (Category.comp_id s.base)).symm

set_option backward.isDefEq.respectTransparency false in
/-- Two maps in the total category of `Y ×_Z U` with the same image in that of `Y` are equal. -/
private theorem fibreProduct_total_hom_ext {Y Z : SchPseudofunctor.{u}} {U : Scheme.{u}}
    (f : Y ⟶ Z) (a : (schemeStack U).toSchPseudofunctor ⟶ Z)
    {c d : Pseudofunctor.CoGrothendieck (TauCeti.Stack.twoFiberProduct.{u + 1, u} f a)}
    {m m' : c ⟶ d}
    (h : (Pseudofunctor.CoGrothendieck.map (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f a)).map m =
      (Pseudofunctor.CoGrothendieck.map (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f a)).map m') :
    m = m' := by
  obtain ⟨b, w⟩ := m
  obtain ⟨b', w'⟩ := m'
  obtain rfl : b = b' := congrArg (fun k => k.base) h
  refine Pseudofunctor.CoGrothendieck.Hom.ext _ _ rfl ?_
  have h1 := Pseudofunctor.CoGrothendieck.Hom.congr h
  have h2 : w.fst = w'.fst := by
    have h3 : w.fst ≫ 𝟙 _ = (w'.fst ≫ 𝟙 _) ≫ 𝟙 _ := h1
    exact (Category.comp_id _).symm.trans (h3.trans ((Category.comp_id _).trans
      (Category.comp_id _)))
  refine Eq.trans ?_ (Category.comp_id _).symm
  exact CategoricalPullback.hom_ext h2
    ((instSubsingletonHomαCategoryObjLocallyDiscreteOppositeCatPresheafPseudofunctorMkOp
      (yoneda.obj U) _ _).elim _ _)

set_option backward.isDefEq.respectTransparency false in
/-- Let `f : Y ⟶ Z` be a map of stacks and `a : h_U ⟶ Z` a point. If a map in the total category of
`Z` from the image of `y₀` to the point `a` is universal among maps from images of objects of `Y`,
then the base of `y₀` represents `Y ×_Z U`, and its projection to `U` is the base of that map. -/
theorem exists_fiberwiseEquiv_of_universal_point {Y Z : StackInGroupoids.{u}}
    (f : StackInGroupoids.Hom Y Z) (U : Scheme.{u}) (a : StackInGroupoids.Hom (schemeStack U) Z)
    (y₀ : Pseudofunctor.CoGrothendieck Y.toSchPseudofunctor)
    (Φ₀ : (Pseudofunctor.CoGrothendieck.map f).obj y₀ ⟶
      (Pseudofunctor.CoGrothendieck.map a).obj
        ⟨U, show ULift.{u + 1} (Discrete (U ⟶ U)) from ⟨⟨𝟙 U⟩⟩⟩)
    (h : ∀ (y : Pseudofunctor.CoGrothendieck Y.toSchPseudofunctor)
      (p : (Pseudofunctor.CoGrothendieck.map f).obj y ⟶ (Pseudofunctor.CoGrothendieck.map a).obj
        ⟨U, show ULift.{u + 1} (Discrete (U ⟶ U)) from ⟨⟨𝟙 U⟩⟩⟩),
      ∃! n : y ⟶ y₀, (Pseudofunctor.CoGrothendieck.map f).map n ≫ Φ₀ = p) :
    ∃ L : StackInGroupoids.Hom (schemeStack y₀.base) (twoFibreProductStack f a),
      L.IsFiberwiseEquiv ∧
      yoneda.preimage (homOfStrongTrans (X := yoneda.obj y₀.base) (Y := yoneda.obj U)
        (Pseudofunctor.StrongTrans.vcomp L (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f a))) = Φ₀.base := by
  have hZ : ∀ X, IsGroupoid (Z.toSchPseudofunctor.obj X) := fun X => Z.isGroupoid X.as.unop
  let PS : StackInGroupoids.{u} := twoFibreProductStack f a
  let P : SchPseudofunctor.{u} := TauCeti.Stack.twoFiberProduct.{u + 1, u} f a
  have hP : ∀ X, IsGroupoid (P.obj X) := fun X => PS.isGroupoid X.as.unop
  let p₁ : P ⟶ Y.toSchPseudofunctor := TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f a
  let p₂ : P ⟶ (schemeStack U).toSchPseudofunctor :=
    TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f a
  let f' : Y.toSchPseudofunctor ⟶ Z.toSchPseudofunctor := f
  let a' : (schemeStack U).toSchPseudofunctor ⟶ Z.toSchPseudofunctor := a
  obtain ⟨σ, hσ⟩ := exists_total_natTrans (TauCeti.Stack.twoFiberProduct.iso.{u + 1, u} f' a').hom
  obtain ⟨t, htb, ht⟩ := schemeStack_total_terminal U
  let Ψ (c : Pseudofunctor.CoGrothendieck P) :
      (Pseudofunctor.CoGrothendieck.map f').obj ((Pseudofunctor.CoGrothendieck.map p₁).obj c) ⟶
        (Pseudofunctor.CoGrothendieck.map a').obj
          ⟨U, show ULift.{u + 1} (Discrete (U ⟶ U)) from ⟨⟨𝟙 U⟩⟩⟩ :=
    (Pseudofunctor.CoGrothendieck.ι Z.toSchPseudofunctor c.base).map
        (show CategoricalPullback (f'.app ⟨op c.base⟩).toFunctor (a'.app ⟨op c.base⟩).toFunctor
          from c.fiber).iso.hom ≫
      (Pseudofunctor.CoGrothendieck.map a').map (t ((Pseudofunctor.CoGrothendieck.map p₂).obj c))
  have hΨ : ∀ {c d : Pseudofunctor.CoGrothendieck P} (m : c ⟶ d),
      (Pseudofunctor.CoGrothendieck.map f').map ((Pseudofunctor.CoGrothendieck.map p₁).map m) ≫
        Ψ d = Ψ c := by
    intro c d m
    have h1 := σ.naturality m
    rw [hσ, hσ, total_map_comp, total_map_comp] at h1
    have h2 : (Pseudofunctor.CoGrothendieck.map p₂).map m ≫
        t ((Pseudofunctor.CoGrothendieck.map p₂).obj d) =
          t ((Pseudofunctor.CoGrothendieck.map p₂).obj c) := ht _ _
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ (Pseudofunctor.CoGrothendieck.map a').map
      (t ((Pseudofunctor.CoGrothendieck.map p₂).obj d))) h1).trans ?_)
    refine (Category.assoc _ _ _).trans ?_
    refine congrArg (_ ≫ ·) ?_
    exact ((Pseudofunctor.CoGrothendieck.map a').map_comp _ _).symm.trans
      (congrArg (Pseudofunctor.CoGrothendieck.map a').map h2)
  -- the object of the fibre product over the base of `y₀`
  let κ₀ : (schemeStack U).toSchPseudofunctor.obj ⟨op y₀.base⟩ :=
    show ULift.{u + 1} (Discrete (y₀.base ⟶ U)) from ⟨⟨Φ₀.base⟩⟩
  obtain ⟨φ₀, hφ₀, -⟩ := existsUnique_vertical_comp
    (x := (f'.app ⟨op y₀.base⟩).toFunctor.obj y₀.fiber) (y := (a'.app ⟨op y₀.base⟩).toFunctor.obj κ₀)
    ((Pseudofunctor.CoGrothendieck.map a').map (t ⟨y₀.base, κ₀⟩)) Φ₀ (htb ⟨y₀.base, κ₀⟩).symm
  have : IsGroupoid (Z.toSchPseudofunctor.obj ⟨op y₀.base⟩) := hZ _
  let o : P.obj ⟨op y₀.base⟩ :=
    show CategoricalPullback (f'.app ⟨op y₀.base⟩).toFunctor (a'.app ⟨op y₀.base⟩).toFunctor from
      ⟨y₀.fiber, κ₀, asIso φ₀⟩
  have hΨo : Ψ ⟨y₀.base, o⟩ = Φ₀ := hφ₀
  have huniq : ∀ (c : Pseudofunctor.CoGrothendieck P)
      (m m' : c ⟶ (⟨y₀.base, o⟩ : Pseudofunctor.CoGrothendieck P)), m = m' := by
    intro c m m'
    refine fibreProduct_total_hom_ext f' a' ((h _ (Ψ c)).unique ?_ ?_)
    · exact (congrArg (_ ≫ ·) hΨo.symm).trans (hΨ m)
    · exact (congrArg (_ ≫ ·) hΨo.symm).trans (hΨ m')
  let L : StackInGroupoids.Hom (schemeStack y₀.base) PS := pointTrans P y₀.base o
  refine ⟨L, ?_, ?_⟩
  · rw [StackInGroupoids.Hom.isFiberwiseEquiv_iff]
    intro T
    have hfaith : (L.app ⟨op T⟩).toFunctor.Faithful := ⟨fun _ =>
      (instSubsingletonHomαCategoryObjLocallyDiscreteOppositeCatPresheafPseudofunctorMkOp
        (yoneda.obj y₀.base) _ _).elim _ _⟩
    have hfull : (L.app ⟨op T⟩).toFunctor.Full := ⟨fun {n n'} ψ => by
      obtain ⟨⟨n⟩⟩ := n
      obtain ⟨⟨n'⟩⟩ := n'
      let mn (n : T ⟶ y₀.base) : (Pseudofunctor.CoGrothendieck.ι P T).obj
          ((P.map n.op.toLoc).toFunctor.obj o) ⟶ ⟨y₀.base, o⟩ := ⟨n, 𝟙 _⟩
      have h1 : (Pseudofunctor.CoGrothendieck.ι P T).map ψ ≫ mn n' = mn n := huniq _ _ _
      obtain rfl : n' = n := (Category.id_comp n').symm.trans (congrArg (fun k => k.base) h1)
      refine ⟨𝟙 _, ?_⟩
      refine ((L.app ⟨op T⟩).toFunctor.map_id _).trans ?_
      refine (existsUnique_vertical_comp (mn n') (mn n') rfl).unique ?_ h1
      refine (congrArg (· ≫ mn n') ((Pseudofunctor.CoGrothendieck.ι P T).map_id _)).trans ?_
      exact Category.id_comp _⟩
    have hess : (L.app ⟨op T⟩).toFunctor.EssSurj := ⟨fun c => by
      let c₁ : CategoricalPullback (f'.app ⟨op T⟩).toFunctor (a'.app ⟨op T⟩).toFunctor := c
      let cc : Pseudofunctor.CoGrothendieck P := ⟨T, c⟩
      obtain ⟨n, hn, -⟩ := h ((Pseudofunctor.CoGrothendieck.map p₁).obj cc) (Ψ cc)
      let c' : P.obj ⟨op T⟩ := (P.map n.base.op.toLoc).toFunctor.obj o
      let c₂ : CategoricalPullback (f'.app ⟨op T⟩).toFunctor (a'.app ⟨op T⟩).toFunctor := c'
      let m : (⟨T, c'⟩ : Pseudofunctor.CoGrothendieck P) ⟶ ⟨y₀.base, o⟩ := ⟨n.base, 𝟙 _⟩
      let w : c₁.fst ⟶ c₂.fst := n.fiber
      have hnm : (Pseudofunctor.CoGrothendieck.ι Y.toSchPseudofunctor T).map w ≫
          (Pseudofunctor.CoGrothendieck.map p₁).map m = n := by
        refine (total_vertical_comp w n.base _).trans ?_
        refine Pseudofunctor.CoGrothendieck.Hom.ext _ _ rfl ?_
        refine Eq.trans ?_ (Category.comp_id _).symm
        change w ≫ 𝟙 _ ≫ 𝟙 _ = n.fiber
        exact (congrArg (w ≫ ·) (Category.comp_id _)).trans (Category.comp_id _)
      have hΨc : (Pseudofunctor.CoGrothendieck.ι Z.toSchPseudofunctor T).map
          ((f'.app ⟨op T⟩).toFunctor.map w) ≫ Ψ ⟨T, c'⟩ = Ψ cc := by
        rw [← hΨ m, hΨo, ← total_map_vertical, ← Category.assoc, ← Functor.map_comp, hnm]
        exact hn
      have hb : pt (yoneda.obj U) (T := T) c₁.snd = pt (yoneda.obj U) (T := T) c₂.snd := by
        have h1 := congrArg (fun k => k.base) hΨc
        have h2 : 𝟙 T ≫ 𝟙 T ≫ (t ⟨T, c₂.snd⟩).base = 𝟙 T ≫ (t ⟨T, c₁.snd⟩).base := h1
        rw [Category.id_comp, Category.id_comp, Category.id_comp, htb, htb] at h2
        exact h2.symm
      let v : c₁.snd ⟶ c₂.snd := homOfEq (yoneda.obj U) hb
      have hv : (Pseudofunctor.CoGrothendieck.map a').map (t ⟨T, c₁.snd⟩) =
          (Pseudofunctor.CoGrothendieck.ι Z.toSchPseudofunctor T).map
            ((a'.app ⟨op T⟩).toFunctor.map v) ≫
              (Pseudofunctor.CoGrothendieck.map a').map (t ⟨T, c₂.snd⟩) := by
        rw [← total_map_vertical, ← Functor.map_comp]
        exact congrArg _ (ht _ _).symm
      have hw : (f'.app ⟨op T⟩).toFunctor.map w ≫ c₂.iso.hom =
          c₁.iso.hom ≫ (a'.app ⟨op T⟩).toFunctor.map v := by
        refine (existsUnique_vertical_comp ((Pseudofunctor.CoGrothendieck.map a').map
          (t ⟨T, c₂.snd⟩)) (Ψ cc) ?_).unique ?_ ?_
        · exact (Category.id_comp _).trans ((htb ⟨T, c₁.snd⟩).trans (hb.trans (htb ⟨T, c₂.snd⟩).symm))
        · rw [Functor.map_comp, Category.assoc]
          exact hΨc
        · rw [Functor.map_comp, Category.assoc, ← hv]
          rfl
      have : IsGroupoid (P.obj ⟨op T⟩) := hP _
      let g : c ⟶ c' := show c₁ ⟶ c₂ from ⟨w, v, hw⟩
      exact ⟨show ULift.{u + 1} (Discrete (T ⟶ y₀.base)) from ⟨⟨n.base⟩⟩, ⟨(asIso g).symm⟩⟩⟩
    exact {}
  · have h1 := comp_preimage_homOfStrongTrans (Pseudofunctor.StrongTrans.vcomp L
      (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f a)) (𝟙 y₀.base)
    rw [Category.id_comp] at h1
    exact h1.trans (Category.id_comp Φ₀.base)

end HodgeAtoms.Stack
