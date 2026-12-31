module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.Concepts.scheme_stack_pullback_pair
import HodgeAtoms.Nodes.Concepts.stable_map_slice_action_morphism
import HodgeAtoms.Nodes.Concepts.stable_map_slice_action_private.helpers_1
import HodgeAtoms.Nodes.Concepts.stable_map_slice_action_private.helpers_2
public import HodgeAtoms.Nodes.Concepts.stable_map_slice_action_public.fiber_pull_map
public import HodgeAtoms.Nodes.Concepts.stable_map_slice_action_public.totalObj.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.relative_cone_comparison_pullback_public.cat_strongTrans_nat_comp_ext
import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.fiber_core
import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.fiber_core_public.pullComp.api
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.stackInGroupoidsCategory
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_slice_public.ofSlice
import HodgeAtoms.Nodes.«def».stack_layer.stack_two_fibre_products_public.twoFibreProductMapId_app
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.equivariant_qcoh_derived_category_public.groupSchemeActionProduct
public import TauCeti.CategoryTheory.ObjectProperty.FullSubcategory

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Limits Opposite
open TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open HodgeAtoms.Nodes.def.stack_layer.slice_extension
open scoped Bicategory MonObj
open CategoricalPullback

namespace HodgeAtoms

universe u r

/-- For a scheme `S`, a group scheme `T` over `S`, and a groupoid-valued fppf stack `F`
on `Sch/S`, let `X` be its slice extension as a stack over `S`. An object over `V` of
the fiber product of `T` and `X` over the representable stack `h_S` gives a `V`-point
of `T` over `S` and an object of the total category of `F` over some `U`, together
with its map `U ⟶ V` in `X`. This returns the `U`-point of `T` obtained by composing
`U ⟶ V` with the given `V`-point. The compatibility over `S` makes this composite a
point of `T` over `S`. -/
def sliceExtensionActionGroupPoint {S : Scheme.{u}} {T : Grp (Over S)}
    {F : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1}}
    (hG : ∀ U : (Over S)ᵒᵖ, IsGroupoid (F.obj ⟨U⟩))
    (hS : F.IsStack (Scheme.fppfTopology.over S))
    (V : Scheme.{u})
    (x : CategoricalPullback
      ((schemeOverStack T.X).toBase.app ⟨op V⟩).toFunctor
      ((StackOver.ofSlice F hG hS).toBase.app ⟨op V⟩).toFunctor) :
    (yonedaGrp.obj T).obj (op x.snd.1.base) := by
  let p := eqToHom x.snd.2
  let t := x.fst.down.as
  exact Over.homMk (p ≫ t) (by
    rcases x with ⟨gx, ⟨⟨⟨U, ⟨⟨⟩⟩, fU⟩, ξ⟩, hleft⟩, iso⟩
    change U = V at hleft
    subst U
    let ghom : V ⟶ T.X.left := gx.down.as
    have ht' : Discrete.mk (ghom ≫ T.X.hom) ⟶ Discrete.mk fU := iso.hom
    have ht : ghom ≫ T.X.hom = fU := Discrete.eq_of_hom ht'
    change (eqToHom (rfl : V = V) ≫ ghom) ≫ T.X.hom = fU
    rw [eqToHom_refl, Category.id_comp]
    exact ht)

/-- Let `S` be a scheme, `T` a group scheme over `S`, and `F` a groupoid-valued fppf
stack on `Sch/S`. For `X = StackOver.ofSlice F`, a scheme `V`, and objects `x` and `y`
of the fibre over `V` of `T ×_S X`, a morphism `φ : x ⟶ y` induces an arrow
`u : Uₓ ⟶ Uᵧ` between the base schemes of their total-category components. The
`sliceExtensionActionGroupPoint` extracted from `x` equals the pullback along `u` of
the point extracted from `y`. -/
theorem sliceExtensionActionGroupPoint_comp {S : Scheme.{u}} {T : Grp (Over S)}
    {F : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1}}
    (hG : ∀ U : (Over S)ᵒᵖ, IsGroupoid (F.obj ⟨U⟩))
    (hS : F.IsStack (Scheme.fppfTopology.over S))
    (V : Scheme.{u})
    {x y : CategoricalPullback
      ((schemeOverStack T.X).toBase.app ⟨op V⟩).toFunctor
      ((StackOver.ofSlice F hG hS).toBase.app ⟨op V⟩).toFunctor}
    (φ : x ⟶ y) :
    (yonedaGrp.obj T).map φ.snd.1.base.op (sliceExtensionActionGroupPoint hG hS V y) =
      sliceExtensionActionGroupPoint hG hS V x := by
  have hbase_left : ∀ {a b : (totalProj F).Fiber V} (ψ : a ⟶ b),
      (totalProj F).map ψ.1 ≫ eqToHom b.2 = eqToHom a.2 := by
    intro a b ψ
    rcases a with ⟨⟨⟨Ua, ⟨⟨⟩⟩, fa⟩, ξa⟩, ha⟩
    rcases b with ⟨⟨⟨Ub, ⟨⟨⟩⟩, fb⟩, ξb⟩, hb⟩
    change Ua = V at ha
    change Ub = V at hb
    subst Ua; subst Ub
    have h : (𝟙 V : V ⟶ V) = (totalProj F).map ψ.1 :=
      @CategoryTheory.IsHomLift.eq_of_isHomLift _ _ _ _ (totalProj F)
        ⟨⟨V, ⟨⟨⟩⟩, fa⟩, ξa⟩ ⟨⟨V, ⟨⟨⟩⟩, fb⟩, ξb⟩ (𝟙 V) ψ.1 ψ.2
    have h' : (totalProj F).map ψ.1 ≫ 𝟙 V = 𝟙 V :=
      (Category.comp_id _).trans h.symm
    exact h'
  apply Over.OverMorphism.ext
  let xhom : V ⟶ T.X.left := x.fst.down.as
  let yhom : V ⟶ T.X.left := y.fst.down.as
  have hfst' : x.fst.down ⟶ y.fst.down := φ.fst
  have hfst : xhom = yhom := Discrete.eq_of_hom hfst'
  change (totalProj F).map φ.snd.1 ≫ (eqToHom y.snd.2 ≫ yhom) =
    eqToHom x.snd.2 ≫ xhom
  rw [← Category.assoc, hbase_left φ.snd, hfst]

/-- Let `S` be a scheme, `T` a group scheme over `S`, and `F` a groupoid-valued fppf stack on
`Sch/S`. Write `X = StackOver.ofSlice F` for its slice extension and `T ×_S X` for the product
stack over `S`. For schemes `V` and `V'`, a morphism `h : V' ⟶ V`, and an object `x` of the
fibre of `T ×_S X` over `V`, restricting the `T`-point extracted from `x` along the induced
morphism `(V' → S) ⟶ (U → S)` between the pulled-back and original total-category bases equals
the `T`-point extracted over `V'` from the pullback of `x` along `h` in `T ×_S X`. -/
theorem sliceExtensionActionGroupPoint_pull {S : Scheme.{u}} {T : Grp (Over S)}
    {F : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1}}
    (hG : ∀ U : (Over S)ᵒᵖ, IsGroupoid (F.obj ⟨U⟩))
    (hS : F.IsStack (Scheme.fppfTopology.over S))
    {V V' : Scheme.{u}} (h : V' ⟶ V)
    (x : CategoricalPullback
      ((schemeOverStack T.X).toBase.app ⟨op V⟩).toFunctor
      ((StackOver.ofSlice F hG hS).toBase.app ⟨op V⟩).toFunctor) :
    (yonedaGrp.obj T).map
        (Over.homMk (h ≫ eqToHom x.snd.2.symm) (by
          rcases x.snd with ⟨⟨⟨U, ⟨⟨⟩⟩, fU⟩, ξ⟩, hleft⟩
          change U = V at hleft
          subst U
          change (h ≫ eqToHom (rfl : V = V)) ≫ fU = h ≫ fU
          rw [eqToHom_refl, Category.comp_id]) :
        ((SliceExtension.pull h).obj x.snd).1.base ⟶ x.snd.1.base).op
        (sliceExtensionActionGroupPoint hG hS V x) =
      sliceExtensionActionGroupPoint hG hS V'
        (((groupSchemeActionProduct T.X (StackOver.ofSlice F hG hS)).X.toSchPseudofunctor.map
          h.op.toLoc).toFunctor.obj x) := by
  rcases x with ⟨gV, ⟨⟨⟨U, ⟨⟨⟩⟩, fU⟩, ξ⟩, hleft⟩, iso⟩
  change U = V at hleft
  subst U
  apply Over.OverMorphism.ext
  let ghom : V ⟶ T.X.left := gV.down.as
  change (h ≫ eqToHom (rfl : V = V)) ≫ (eqToHom (rfl : V = V) ≫ ghom) =
    eqToHom (rfl : V' = V') ≫ (h ≫ ghom)
  rw [eqToHom_refl, eqToHom_refl, Category.comp_id, Category.id_comp, Category.id_comp]

/-- Fibrewise action functor `(T ×_S StackOver.ofSlice F)(V) ⥤ (StackOver.ofSlice F)(V)`. -/
def sliceExtensionActionApp {S : Scheme.{u}} {T : Grp (Over S)}
    {F : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1}}
    (hG : ∀ U : (Over S)ᵒᵖ, IsGroupoid (F.obj ⟨U⟩))
    (hS : F.IsStack (Scheme.fppfTopology.over S))
    (act : StrictSliceGroupAction T F)
    (V : LocallyDiscrete Scheme.{u}ᵒᵖ) :
    (groupSchemeActionProduct T.X (StackOver.ofSlice F hG hS)).X.toSchPseudofunctor.obj V ⥤
      (StackOver.ofSlice F hG hS).X.toSchPseudofunctor.obj V where
  obj x := act.fiberObj x.snd (sliceExtensionActionGroupPoint hG hS V.as.unop x)
  map {x y} φ := act.fiberMap φ.snd (sliceExtensionActionGroupPoint_comp hG hS V.as.unop φ)
  map_id x :=
    SliceExtension.hom_ext
      (act.totalMap_id x.snd.1 (sliceExtensionActionGroupPoint hG hS V.as.unop x) (by simp))
  map_comp {x y z} φ ψ :=
    SliceExtension.hom_ext
      (act.totalMap_comp φ.snd.1 ψ.snd.1
        (sliceExtensionActionGroupPoint_comp hG hS V.as.unop φ)
        (sliceExtensionActionGroupPoint_comp hG hS V.as.unop ψ)
        (sliceExtensionActionGroupPoint_comp hG hS V.as.unop (φ ≫ ψ)))

/-- For pseudofunctors from the locally discrete opposite scheme category to `Cat`
and strong transformations `p` and `q`, the restriction functor of their 2-fibre
product along `w` has second object coordinate given by the restriction along `w`
in `K₃`. -/
theorem twoFibreProduct_map_obj_snd
    {K₁ K₂ K₃ : LocallyDiscrete Scheme.{u}ᵒᵖ ⥤ᵖ Cat.{u, u + 1}}
    (p : K₁.StrongTrans K₂) (q : K₃.StrongTrans K₂) {a b : Scheme.{u}ᵒᵖ} (w : a ⟶ b)
    (c : CategoricalPullback (p.app ⟨a⟩).toFunctor (q.app ⟨a⟩).toFunctor) :
    ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} p q w).obj c).snd = (K₃.map w.toLoc).toFunctor.obj c.snd :=
  rfl

/-- Let `act` be a strict slice action of a group scheme `T` over `S` on `F`, and let
`h : V' ⟶ V` be a morphism of schemes over `S`. For a projection-fiber object `a` over
`V`, an object `a'` over `V'` together with an equality `ha' : a' = pull h a`, a group
point `g` over the base of `a`, and a group point `g'` over the base of `a'`, suppose
that `g'` is heterogeneous-equal to the restriction of `g` along the map from the base
of `pull h a` to the base of `a` induced by `h` and `a`'s structure map. Then pulling
back the result of acting by `g` on `a` gives the result of acting by `g'` on `a'`, with
the equality `ha'` used to identify the input objects. -/
theorem StrictSliceGroupAction.fiber_pull_obj_of_eq {S : Scheme.{u}} {T : Grp (Over S)}
    {F : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1}}
    (act : StrictSliceGroupAction T F)
    {V V' : Scheme.{u}} (h : V' ⟶ V) (a : (totalProj F).Fiber V)
    {a' : (totalProj F).Fiber V'} (ha' : a' = (SliceExtension.pull h).obj a)
    (g : (yonedaGrp.obj T).obj (op a.1.base))
    (g' : (yonedaGrp.obj T).obj (op a'.1.base))
    (hpull : HEq ((yonedaGrp.obj T).map
      (Over.homMk (h ≫ eqToHom a.2.symm) (by
        rcases a with ⟨⟨⟨U, ⟨⟨⟩⟩, fU⟩, ξ⟩, hleft⟩
        change U = V at hleft; subst U
        change (h ≫ eqToHom (rfl : V = V)) ≫ fU = h ≫ fU
        rw [eqToHom_refl, Category.comp_id]) :
      ((SliceExtension.pull h).obj a).1.base ⟶ a.1.base).op g) g') :
    (SliceExtension.pull h).obj (act.fiberObj a g) = act.fiberObj a' g' := by
  subst ha'
  exact act.fiber_pull_obj h a g g' (eq_of_heq hpull)

/-- Let `S` be a scheme, `T` a group scheme over `S`, and `F` a groupoid-valued fppf
stack on the category of schemes over `S`. Write `X = StackOver.ofSlice F hG hS` for
the slice extension of `F`, and let `P = groupSchemeActionProduct T.X X`, the product
of `T` and `X` over the representable stack of `S`. For schemes `V` and `V'` and a
map `w : V ⟶ V'` in `LocallyDiscrete Schemeᵒᵖ` (whose underlying scheme map is
`V' ⟶ V`), let `x` be an object of `P` over `V` and let `x'` be its image under the
induced pullback map `P(V) ⟶ P(V')`. The point extracted from `x` has type
`(yonedaGrp.obj T).obj (op x.snd.1.base)`, where `x.snd.1.base` is the total-category
base over `S` of its `X` component. The pullback of `x.snd` has total-category base
`(SliceExtension.pull w.as.unop).obj x.snd |>.1.base`; the map from this base to
`x.snd.1.base` is the morphism in `Over S` induced by `w.as.unop` and the structure
map of `x.snd`. Restrict the point extracted from `x` along this morphism using
`yonedaGrp.obj T`. Its type is the same as the type of the point extracted from `x'`.
These two points are heterogeneously equal. -/
theorem sliceExtensionActionGroupPoint_pull_heq {S : Scheme.{u}} {T : Grp (Over S)}
    {F : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1}}
    (hG : ∀ U : (Over S)ᵒᵖ, IsGroupoid (F.obj ⟨U⟩))
    (hS : F.IsStack (Scheme.fppfTopology.over S))
    {V V' : LocallyDiscrete Scheme.{u}ᵒᵖ} (w : V ⟶ V')
    (x : (groupSchemeActionProduct T.X (StackOver.ofSlice F hG hS)).X.toSchPseudofunctor.obj V) :
    HEq ((yonedaGrp.obj T).map
        (Over.homMk (w.as.unop ≫ eqToHom x.snd.2.symm) (by
          rcases x.snd with ⟨⟨⟨U, ⟨⟨⟩⟩, fU⟩, ξ⟩, hleft⟩
          change U = V.as.unop at hleft; subst U
          change (w.as.unop ≫ eqToHom (rfl : V.as.unop = V.as.unop)) ≫ fU = w.as.unop ≫ fU
          rw [eqToHom_refl, Category.comp_id]) :
        ((SliceExtension.pull w.as.unop).obj x.snd).1.base ⟶ x.snd.1.base).op
        (sliceExtensionActionGroupPoint hG hS V.as.unop x))
      (sliceExtensionActionGroupPoint hG hS V'.as.unop
        (((groupSchemeActionProduct T.X (StackOver.ofSlice F hG hS)).X.toSchPseudofunctor.map
          w).toFunctor.obj x)) :=
  heq_of_eq (sliceExtensionActionGroupPoint_pull hG hS w.as.unop x)

/-- Naturality isomorphism for `sliceExtensionActionApp` along `u : V ⟶ V'`. -/
def sliceExtensionActionNatIso {S : Scheme.{u}} {T : Grp (Over S)}
    {F : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1}}
    (hG : ∀ U : (Over S)ᵒᵖ, IsGroupoid (F.obj ⟨U⟩))
    (hS : F.IsStack (Scheme.fppfTopology.over S))
    (act : StrictSliceGroupAction T F)
    {V V' : LocallyDiscrete Scheme.{u}ᵒᵖ} (u : V ⟶ V') :
    ((groupSchemeActionProduct T.X (StackOver.ofSlice F hG hS)).X.toSchPseudofunctor.map
        u).toFunctor ⋙ sliceExtensionActionApp hG hS act V' ≅
      sliceExtensionActionApp hG hS act V ⋙
        ((StackOver.ofSlice F hG hS).X.toSchPseudofunctor.map u).toFunctor :=
  NatIso.ofComponents
    (fun x =>
      let x' := ((groupSchemeActionProduct T.X (StackOver.ofSlice F hG hS)).X.toSchPseudofunctor.map
        u).toFunctor.obj x
      eqToIso (act.fiber_pull_obj_of_eq u.as.unop x.snd
        (twoFibreProduct_map_obj_snd (schemeOverStack T.X).toBase
          (StackOver.ofSlice F hG hS).toBase u.as x)
        (sliceExtensionActionGroupPoint hG hS V.as.unop x)
        (sliceExtensionActionGroupPoint hG hS V'.as.unop x')
        (sliceExtensionActionGroupPoint_pull_heq hG hS u x)).symm)
    (fun {x y} φ => by
      have htwo_snd : ∀ {K₁ K₂ K₃ : LocallyDiscrete Scheme.{u}ᵒᵖ ⥤ᵖ Cat.{u, u + 1}}
          (p : K₁.StrongTrans K₂) (q : K₃.StrongTrans K₂) {a b : Scheme.{u}ᵒᵖ} (w : a ⟶ b)
          {c d : CategoricalPullback (p.app ⟨a⟩).toFunctor (q.app ⟨a⟩).toFunctor} (k : c ⟶ d),
          ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} p q w).map k).snd = (K₃.map w.toLoc).toFunctor.map k.snd := by
        intro K₁ K₂ K₃ p q a b w c d k
        rfl
      let φ' := ((groupSchemeActionProduct T.X (StackOver.ofSlice F hG hS)).X.toSchPseudofunctor.map
        u).toFunctor.map φ
      exact act.fiber_pull_map u.as.unop φ.snd φ'.snd
        (sliceExtensionActionGroupPoint_comp hG hS V.as.unop φ)
        (sliceExtensionActionGroupPoint_comp hG hS V'.as.unop φ')
        (sliceExtensionActionGroupPoint_pull hG hS u.as.unop x)
        (sliceExtensionActionGroupPoint_pull hG hS u.as.unop y)
        (htwo_snd (schemeOverStack T.X).toBase (StackOver.ofSlice F hG hS).toBase u.as φ))



attribute [local irreducible] TauCeti.Stack.twoFiberProduct.map TauCeti.Stack.twoFiberProduct.mapIdIso TauCeti.Stack.twoFiberProduct.mapCompIso in
/-- Let `S` be a scheme, `T` a group scheme over `S`, and `F` a groupoid-valued
fppf stack on schemes over `S`, with a strict slice action of `T`. Put
`M = StackOver.ofSlice F hG hS` and `P = groupSchemeActionProduct T.X M`.
The functors `sliceExtensionActionApp` and natural isomorphisms
`sliceExtensionActionNatIso` form a pseudonatural transformation from `P` to
`M`: for composable pullbacks `u : V₀ ⟶ V₁` and `v : V₁ ⟶ V₂` and
`x : P(V₀)`, the comparison for `u ≫ v` followed by `M`'s pseudofunctor
composition isomorphism equals the image under the action functor at `V₂`
of `P`'s composition isomorphism, followed by the comparison for `v`, then
the pullback along `v` of the comparison for `u`. The equation is stated
componentwise below. -/
theorem sliceExtensionActionNatIso_comp {S : Scheme.{u}} {T : Grp (Over S)}
    {F : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1}}
    (hG : ∀ U : (Over S)ᵒᵖ, IsGroupoid (F.obj ⟨U⟩))
    (hS : F.IsStack (Scheme.fppfTopology.over S))
    (act : StrictSliceGroupAction T F)
    {V₀ V₁ V₂ : LocallyDiscrete Scheme.{u}ᵒᵖ} (u : V₀ ⟶ V₁) (v : V₁ ⟶ V₂)
    (x : (groupSchemeActionProduct T.X (StackOver.ofSlice F hG hS)).X.toSchPseudofunctor.obj V₀) :
    (sliceExtensionActionNatIso hG hS act (u ≫ v)).hom.app x ≫
        ((StackOver.ofSlice F hG hS).X.toSchPseudofunctor.mapComp u v).hom.toNatTrans.app
          ((sliceExtensionActionApp hG hS act V₀).obj x) =
      (sliceExtensionActionApp hG hS act V₂).map
          (((groupSchemeActionProduct T.X (StackOver.ofSlice F hG hS)).X.toSchPseudofunctor.mapComp u
            v).hom.toNatTrans.app x) ≫
        (sliceExtensionActionNatIso hG hS act v).hom.app
            (((groupSchemeActionProduct T.X (StackOver.ofSlice F hG hS)).X.toSchPseudofunctor.map
              u).toFunctor.obj x) ≫
          ((StackOver.ofSlice F hG hS).X.toSchPseudofunctor.map v).toFunctor.map
            ((sliceExtensionActionNatIso hG hS act u).hom.app x) := by
  let M := StackOver.ofSlice F hG hS
  let P := groupSchemeActionProduct T.X M
  let h := u.as.unop
  let h' := v.as.unop
  let x₁ := (P.X.toSchPseudofunctor.map u).toFunctor.obj x
  let x₂ := (P.X.toSchPseudofunctor.map v).toFunctor.obj x₁
  let x₂' := (P.X.toSchPseudofunctor.map (u ≫ v)).toFunctor.obj x
  have key := act.fiber_pullComp_of_eq h h' x.snd
    (twoFibreProduct_map_obj_snd (schemeOverStack T.X).toBase M.toBase u.as x)
    (twoFibreProduct_map_obj_snd (schemeOverStack T.X).toBase M.toBase v.as x₁)
    (twoFibreProduct_map_obj_snd (schemeOverStack T.X).toBase M.toBase (u ≫ v).as x)
    ((P.X.toSchPseudofunctor.mapComp u v).hom.toNatTrans.app x).snd
    (sliceExtensionActionGroupPoint hG hS V₀.as.unop x)
    (sliceExtensionActionGroupPoint hG hS V₁.as.unop x₁)
    (sliceExtensionActionGroupPoint hG hS V₂.as.unop x₂)
    (sliceExtensionActionGroupPoint hG hS V₂.as.unop x₂')
    (sliceExtensionActionGroupPoint_comp hG hS V₂.as.unop
      ((P.X.toSchPseudofunctor.mapComp u v).hom.toNatTrans.app x))
    (sliceExtensionActionGroupPoint_pull_heq hG hS u x)
    (sliceExtensionActionGroupPoint_pull_heq hG hS v x₁)
    (sliceExtensionActionGroupPoint_pull_heq hG hS (u ≫ v) x)
    (sliceExtension_twoFibreProduct_mapComp_snd_heq hG hS u v x)
    (act.fiber_pull_obj_of_eq h x.snd
      (twoFibreProduct_map_obj_snd (schemeOverStack T.X).toBase M.toBase u.as x)
      (sliceExtensionActionGroupPoint hG hS V₀.as.unop x)
      (sliceExtensionActionGroupPoint hG hS V₁.as.unop x₁)
      (sliceExtensionActionGroupPoint_pull_heq hG hS u x))
    (act.fiber_pull_obj_of_eq h' x₁.snd
      (twoFibreProduct_map_obj_snd (schemeOverStack T.X).toBase M.toBase v.as x₁)
      (sliceExtensionActionGroupPoint hG hS V₁.as.unop x₁)
      (sliceExtensionActionGroupPoint hG hS V₂.as.unop x₂)
      (sliceExtensionActionGroupPoint_pull_heq hG hS v x₁))
    (act.fiber_pull_obj_of_eq (h' ≫ h) x.snd
      (twoFibreProduct_map_obj_snd (schemeOverStack T.X).toBase M.toBase (u ≫ v).as x)
      (sliceExtensionActionGroupPoint hG hS V₀.as.unop x)
      (sliceExtensionActionGroupPoint hG hS V₂.as.unop x₂')
      (sliceExtensionActionGroupPoint_pull_heq hG hS (u ≫ v) x))
  change (sliceExtensionActionNatIso hG hS act (u ≫ v)).hom.app x ≫
      (SliceExtension.pullComp u.as.unop v.as.unop).hom.app
        ((sliceExtensionActionApp hG hS act V₀).obj x) = _
  rw [SliceExtension.pullComp_eq]
  exact key

/-- Identity coherence for `sliceExtensionActionApp` and `sliceExtensionActionNatIso`. -/
theorem sliceExtensionActionNatIso_id {S : Scheme.{u}} {T : Grp (Over S)}
    {F : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1}}
    (hG : ∀ U : (Over S)ᵒᵖ, IsGroupoid (F.obj ⟨U⟩))
    (hS : F.IsStack (Scheme.fppfTopology.over S))
    (act : StrictSliceGroupAction T F)
    (V : LocallyDiscrete Scheme.{u}ᵒᵖ) :
    (Cat.Hom.isoMk (sliceExtensionActionNatIso hG hS act (𝟙 V))).hom ≫
        (sliceExtensionActionApp hG hS act V).toCatHom ◁
          ((StackOver.ofSlice F hG hS).X.toSchPseudofunctor.mapId V).hom =
      ((groupSchemeActionProduct T.X (StackOver.ofSlice F hG hS)).X.toSchPseudofunctor.mapId
            V).hom ▷
          (sliceExtensionActionApp hG hS act V).toCatHom ≫
        (λ_ (sliceExtensionActionApp hG hS act V).toCatHom).hom ≫
          (ρ_ (sliceExtensionActionApp hG hS act V).toCatHom).inv := by
  let M := StackOver.ofSlice F hG hS
  let P := groupSchemeActionProduct T.X M
  apply Cat.Hom₂.ext
  ext x
  let x' := (P.X.toSchPseudofunctor.map (𝟙 V)).toFunctor.obj x
  have hpull_x := act.fiber_pull_obj (𝟙 V.as.unop) x.snd
    (sliceExtensionActionGroupPoint hG hS V.as.unop x)
    (sliceExtensionActionGroupPoint hG hS V.as.unop x')
    (sliceExtensionActionGroupPoint_pull hG hS (𝟙 V.as.unop) x)
  rcases act.fiber_cart (𝟙 V.as.unop) x.snd
    (sliceExtensionActionGroupPoint hG hS V.as.unop x)
    (sliceExtensionActionGroupPoint hG hS V.as.unop x')
    (sliceExtensionActionGroupPoint_pull hG hS (𝟙 V.as.unop) x) with ⟨hgx, hcx⟩
  let ax : (totalProj F).Fiber V.as.unop := (sliceExtensionActionApp hG hS act V).obj x
  change eqToHom hpull_x.symm ≫ (SliceExtension.pullIdApp ax).hom =
    (sliceExtensionActionApp hG hS act V).map
          ((P.X.toSchPseudofunctor.mapId V).hom.toNatTrans.app x) ≫ 𝟙 _ ≫ 𝟙 _
  rw [Category.comp_id, Category.comp_id]
  apply SliceExtension.hom_ext
  change (eqToHom hpull_x.symm).1 ≫ (SliceExtension.pullIdApp ax).hom.1 =
    act.totalMap ((P.X.toSchPseudofunctor.mapId V).hom.toNatTrans.app x).snd.1
      (sliceExtensionActionGroupPoint_comp hG hS V.as.unop _)
  rw [SliceExtension.eqToHom_val, SliceExtension.pullIdApp_hom_val]
  have hmapId :
      ((P.X.toSchPseudofunctor.mapId V).hom.toNatTrans.app x).snd =
        (SliceExtension.pullIdApp x.snd).hom :=
    (twoFibreProductMapId_app.{u, u + 1} (schemeOverStack T.X).toBase M.toBase V.as x).2.1
  have hmapId_val := (congrArg Subtype.val hmapId).trans (SliceExtension.pullIdApp_hom_val x.snd)
  exact ((act.totalMap_congr hmapId_val
    (sliceExtensionActionGroupPoint_comp hG hS V.as.unop _) hgx).trans hcx).symm

/-- Descend a `StrictSliceGroupAction` of `T` on a slice stack `F` to the stack action morphism
`T ×_S StackOver.ofSlice F ⟶ StackOver.ofSlice F`. -/
def sliceExtensionActionMorphism {S : Scheme.{u}} {T : Grp (Over S)}
    {F : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1}}
    (hG : ∀ U : (Over S)ᵒᵖ, IsGroupoid (F.obj ⟨U⟩))
    (hS : F.IsStack (Scheme.fppfTopology.over S))
    (act : StrictSliceGroupAction T F) :
    StackInGroupoids.Hom
      (groupSchemeActionProduct T.X (StackOver.ofSlice F hG hS)).X
      (StackOver.ofSlice F hG hS).X where
  app V := (sliceExtensionActionApp hG hS act V).toCatHom
  naturality u := Cat.Hom.isoMk (sliceExtensionActionNatIso hG hS act u)
  naturality_naturality {a b u v} ζ := by
    cases LocallyDiscrete.eq_of_hom ζ
    cases Subsingleton.elim ζ (𝟙 u)
    simp only [PrelaxFunctor.map₂_id, Bicategory.whiskerLeft_id, Bicategory.id_whiskerRight,
      Category.id_comp, Category.comp_id]
  naturality_id V := sliceExtensionActionNatIso_id hG hS act V
  naturality_comp u v :=
    cat_strongTrans_nat_comp_ext _ _ _ _ _ (sliceExtensionActionNatIso_comp hG hS act u v)

/-- Let `S` be a scheme, `T` a group scheme over `S`, and `F` a groupoid-valued fppf
stack on `Sch/S`. Let `X = StackOver.ofSlice F` be the stack over `S` obtained by extending
`F` from `Sch/S`, and let `A = groupSchemeActionProduct T.X X` be the product stack over
`S`. For a strict slice action of `T` on `F`, the descended morphism `A ⟶ X` lies over
`S`: its composite with the structure morphism `X ⟶ h_S` equals the structure morphism
`A ⟶ h_S`. -/
theorem sliceExtensionActionMorphism_over {S : Scheme.{u}} {T : Grp (Over S)}
    {F : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1}}
    (hG : ∀ U : (Over S)ᵒᵖ, IsGroupoid (F.obj ⟨U⟩))
    (hS : F.IsStack (Scheme.fppfTopology.over S))
    (act : StrictSliceGroupAction T F) :
    Pseudofunctor.StrongTrans.vcomp
        (sliceExtensionActionMorphism hG hS act)
        (StackOver.ofSlice F hG hS).toBase =
      (groupSchemeActionProduct T.X (StackOver.ofSlice F hG hS)).toBase := by
  apply cat_strongTrans_ext
  · intro V
    apply Cat.Hom.ext
    refine CategoryTheory.Functor.ext (fun _ => rfl) (fun _ _ _ => ?_)
    exact Discrete.hom_eq
  · intro a b u x
    exact heq_of_eq Discrete.hom_eq

end HodgeAtoms
