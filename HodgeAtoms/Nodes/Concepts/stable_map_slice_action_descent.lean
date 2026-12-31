module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.stable_map_slice_action_descent_public.sliceExtensionUnitSection
public import HodgeAtoms.Nodes.Concepts.stable_map_slice_action_descent_public.stackActionPair
public import HodgeAtoms.Nodes.Concepts.stable_map_slice_action_morphism_public.sliceExtensionActionGroupPoint
import Mathlib.Analysis.InnerProductSpace.Defs
import Mathlib.CategoryTheory.Center.Basic
import Mathlib.CategoryTheory.Sites.Abelian
import TauCeti.CategoryTheory.Comma.Over

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Limits Opposite
open TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open HodgeAtoms.Nodes.def.stack_layer.slice_extension
open scoped Bicategory MonObj
open CategoricalPullback

namespace HodgeAtoms

universe u r


/-- Recovering the group point from the pairing on `StackOver.ofSlice F` pulls `g` back along
`a.1.base ⟶ Over.mk (SliceExtension.g a)`. -/
theorem sliceExtensionActionGroupPoint_pair {S : Scheme.{u}} (T : Grp (Over S))
    {F : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1}}
    (hG : ∀ U : (Over S)ᵒᵖ, IsGroupoid (F.obj ⟨U⟩))
    (hS : F.IsStack (Scheme.fppfTopology.over S))
    (V : LocallyDiscrete Scheme.{u}ᵒᵖ)
    (a : (StackOver.ofSlice F hG hS).X.toSchPseudofunctor.obj V)
    (g : (yonedaGrp.obj T).obj (op (Over.mk (SliceExtension.g a)))) :
    sliceExtensionActionGroupPoint hG hS V.as.unop (stackActionPair T (StackOver.ofSlice F hG hS) V a g) =
      (yonedaGrp.obj T).map
        (Over.homMk (eqToHom a.2) (by
          rcases a with ⟨⟨⟨U, ⟨⟨⟩⟩, fU⟩, ξ⟩, hleft⟩
          change U = V.as.unop at hleft; subst U
          change eqToHom (rfl : V.as.unop = V.as.unop) ≫ eqToHom (rfl : V.as.unop = V.as.unop) ≫
            fU = fU
          simp) : a.1.base ⟶ Over.mk (SliceExtension.g a)).op g := by
  apply Over.OverMorphism.ext
  rfl

/-- Applying `sliceExtensionActionApp` to the generic pairing specialized to `StackOver.ofSlice F`
acts fibrewise by the pulled back group point. -/
theorem sliceExtensionActionApp_pair {S : Scheme.{u}} {T : Grp (Over S)}
    {F : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1}}
    (hG : ∀ U : (Over S)ᵒᵖ, IsGroupoid (F.obj ⟨U⟩))
    (hS : F.IsStack (Scheme.fppfTopology.over S))
    (act : StrictSliceGroupAction T F)
    (V : LocallyDiscrete Scheme.{u}ᵒᵖ)
    (a : (StackOver.ofSlice F hG hS).X.toSchPseudofunctor.obj V)
    (g : (yonedaGrp.obj T).obj (op (Over.mk (SliceExtension.g a)))) :
    (sliceExtensionActionApp hG hS act V).obj (stackActionPair T (StackOver.ofSlice F hG hS) V a g) =
      act.fiberObj a
        ((yonedaGrp.obj T).map
          (Over.homMk (eqToHom a.2) (by
            rcases a with ⟨⟨⟨U, ⟨⟨⟩⟩, fU⟩, ξ⟩, hleft⟩
            change U = V.as.unop at hleft; subst U
            change eqToHom (rfl : V.as.unop = V.as.unop) ≫ eqToHom (rfl : V.as.unop = V.as.unop) ≫
              fU = fU
            simp) : a.1.base ⟶ Over.mk (SliceExtension.g a)).op g) := by
  change act.fiberObj a (sliceExtensionActionGroupPoint hG hS V.as.unop
      (stackActionPair T (StackOver.ofSlice F hG hS) V a g)) = _
  rw [sliceExtensionActionGroupPoint_pair]



/-- The functor induced by the unit section on the fibre over `V`. -/
def sliceExtensionUnitApp {S : Scheme.{u}} (T : Grp (Over S)) (M : StackOver S)
    (V : LocallyDiscrete Scheme.{u}ᵒᵖ) :
    M.X.toSchPseudofunctor.obj V ⥤
      (groupSchemeActionProduct T.X M).X.toSchPseudofunctor.obj V :=
  ((sliceExtensionUnitSection T M).app V).toFunctor

/-- The comparison of the unit section with restriction along `u : V ⟶ V'`. -/
def sliceExtensionUnitNatIso {S : Scheme.{u}} (T : Grp (Over S)) (M : StackOver S)
    {V V' : LocallyDiscrete Scheme.{u}ᵒᵖ} (u : V ⟶ V') :
    (M.X.toSchPseudofunctor.map u).toFunctor ⋙
        sliceExtensionUnitApp T M V' ≅
      sliceExtensionUnitApp T M V ⋙
        ((groupSchemeActionProduct T.X M).X.toSchPseudofunctor.map u).toFunctor :=
  Cat.Hom.toNatIso ((sliceExtensionUnitSection T M).naturality u)

/-- Abstract component formula for the naturality isomorphism of `Pseudofunctor.StrongTrans.id`
in `Cat`. -/
theorem cat_strongTrans_id_nat_app
    {B : Type*} [Bicategory B] {K : B ⥤ᵖ Cat}
    {V V' : B} (u : V ⟶ V') (a : K.obj V) :
    ((Pseudofunctor.StrongTrans.id K).naturality u).hom.toNatTrans.app a =
      𝟙 ((K.map u).toFunctor.obj a) := by
  simp only [Pseudofunctor.StrongTrans.id, Iso.trans_hom, Iso.symm_hom, Cat.Hom₂.comp_app,
    Cat.rightUnitor_hom_app, Cat.leftUnitor_inv_app, eqToHom_refl, Category.id_comp]


/-- Helper lemma: acting by the identity section in `StrictSliceGroupAction` fixes fibre objects. -/
theorem StrictSliceGroupAction.fiberObj_one {S : Scheme.{u}} {T : Grp (Over S)}
    {F : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1}}
    (act : StrictSliceGroupAction T F) {V : Scheme.{u}}
    (a : (totalProj F).Fiber V) (g : (yonedaGrp.obj T).obj (op a.1.base)) (hg : g = 1) :
    act.fiberObj a g = a := by
  subst hg
  have h1 : ((act.fiberAction_V a.1.base ▸ (act.fiberAction a.1.base).ρ 1).asHom).toFunctor =
      𝟭 (F.obj ⟨op a.1.base⟩) := by
    rw [map_one]
    have aux : ∀ {C D : Cat.{u, u + 1}} (h : C = D),
        ((h ▸ (1 : End C)).asHom).toFunctor = 𝟭 D := by
      intro C D h; subst h; rfl
    exact aux (act.fiberAction_V a.1.base)
  apply Subtype.ext
  apply Pseudofunctor.CoGrothendieck.ext
  · rfl
  · exact heq_of_eq (congrArg (fun H => H.obj a.1.fiber) h1)

/-- Helper lemma: acting by the identity section in `StrictSliceGroupAction` fixes total
morphisms heterogeneously. -/
theorem StrictSliceGroupAction.totalMap_one {S : Scheme.{u}} {T : Grp (Over S)}
    {F : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1}}
    (act : StrictSliceGroupAction T F) {a b : Pseudofunctor.CoGrothendieck F}
    (φ : a ⟶ b)
    (ga : (yonedaGrp.obj T).obj (op a.base)) (gb : (yonedaGrp.obj T).obj (op b.base))
    (hga : ga = 1) (hgb : gb = 1)
    (h : (yonedaGrp.obj T).map φ.base.op gb = ga) :
    HEq (act.totalMap φ h) φ := by
  subst hga; subst hgb
  have hone : ∀ (U : Over S),
      ((act.fiberAction_V U ▸ (act.fiberAction U).ρ 1).asHom).toFunctor = 𝟭 (F.obj ⟨op U⟩) := by
    intro U
    rw [map_one]
    have aux : ∀ {C D : Cat.{u, u + 1}} (h : C = D),
        ((h ▸ (1 : End C)).asHom).toFunctor = 𝟭 D := by
      intro C D h; subst h; rfl
    exact aux (act.fiberAction_V U)
  have hobj : ∀ (z : Pseudofunctor.CoGrothendieck F), act.totalObj z 1 = z := fun z => by
    apply Pseudofunctor.CoGrothendieck.ext
    · rfl
    · exact heq_of_eq (congrArg (fun H => H.obj z.fiber) (hone z.base))
  have hrec : ∀ {x y x' y' : Pseudofunctor.CoGrothendieck F}
      (hx : x = x') (hy : y = y') (α : x ⟶ y) (β : x' ⟶ y'),
      (α.base = (eqToHom (congrArg Pseudofunctor.CoGrothendieck.base hx)) ≫ β.base ≫
        (eqToHom (congrArg Pseudofunctor.CoGrothendieck.base hy.symm))) →
      HEq α.fiber β.fiber → HEq α β := by
    intro x y x' y' hx hy α β hbase hfib
    subst hx; subst hy
    simp only [eqToHom_refl, Category.id_comp, Category.comp_id] at hbase
    apply heq_of_eq
    refine Pseudofunctor.CoGrothendieck.Hom.ext α β hbase ?_
    exact eq_of_heq (hfib.trans (comp_eqToHom_heq _ _).symm)
  refine hrec (hobj a) (hobj b) _ _ (by
    change φ.base = eqToHom rfl ≫ φ.base ≫ eqToHom rfl
    simp) ?_
  have h1 : ((act.fiberAction_V a.base ▸ (act.fiberAction a.base).ρ 1).asHom).toFunctor = 𝟭 _ :=
    hone a.base
  have hcomp_eq : ∀ {w₁ w₂ w₃ : F.obj ⟨op a.base⟩} (f : w₁ ⟶ w₂) (e : w₂ = w₃),
      HEq (f ≫ eqToHom e) f := by
    intro _ _ _ f e; subst e; simp
  have hmap_one : ∀ (H : F.obj ⟨op a.base⟩ ⥤ F.obj ⟨op a.base⟩) (hH : H = 𝟭 _)
      {w₁ w₂ : F.obj ⟨op a.base⟩} (f : w₁ ⟶ w₂), HEq (H.map f) f := by
    intro H hH _ _ f; subst hH; exact HEq.rfl
  exact (hcomp_eq (((act.fiberAction_V a.base ▸ (act.fiberAction a.base).ρ 1).asHom).toFunctor.map
      φ.fiber) _).trans
    (hmap_one ((act.fiberAction_V a.base ▸ (act.fiberAction a.base).ρ 1).asHom).toFunctor h1 φ.fiber)

/-- The second component of `sliceExtensionUnitNatIso` is heterogeneously the identity morphism. -/
theorem sliceExtensionUnitNatIso_snd_heq {S : Scheme.{u}} (T : Grp (Over S))
    {F : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1}}
    (hG : ∀ U : (Over S)ᵒᵖ, IsGroupoid (F.obj ⟨U⟩))
    (hS : F.IsStack (Scheme.fppfTopology.over S))
    {V V' : LocallyDiscrete Scheme.{u}ᵒᵖ} (u : V ⟶ V')
    (a : (StackOver.ofSlice F hG hS).X.toSchPseudofunctor.obj V) :
    HEq ((sliceExtensionUnitNatIso T (StackOver.ofSlice F hG hS) u).hom.app a).snd
      (𝟙 ((SliceExtension.pull u.as.unop).obj a)) :=
  heq_of_eq (cat_strongTrans_id_nat_app u a)





end HodgeAtoms
