module

public import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.Pseudo
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.relative_cone_action_pullback_public.sliceOverMapFiberFunctor_g
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.relative_cone_action_pullback_public.sliceOverMapLiftIso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.relative_cone_action_pullback_public.sliceOverMapLiftIso.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.relative_cone_comparison_actions_public.RelativeConePointedActionData
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.relative_cone_comparison_pullback_public.homOfVector_comp_a1BaseChange
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.relative_cone_comparison_pullback_public.liftStrongTransToSlicePullback
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.relative_cone_comparison_pullback_public.schemeStackHom_eq
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.relative_cone_pointed_action_pullback_private.helpers_0
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.slice_over_map_is_stack
public import HodgeAtoms.Nodes.«def».stack_layer.stack_two_fibre_products_public.twoFibreProductMapComp_app
public import HodgeAtoms.Nodes.«def».stack_layer.stack_two_fibre_products_public.twoFibreProductMapId_app
public import Mathlib.AlgebraicGeometry.Group.Affine
public import Mathlib.CategoryTheory.Monoidal.Subcategory
public import Mathlib.CategoryTheory.Sites.Abelian
public import Mathlib.CategoryTheory.Subobject.Lattice
public import Mathlib.CategoryTheory.Triangulated.HomologicalFunctor
public import TauCeti.CategoryTheory.Sites.Descent.TwoFiberProduct

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite MonoidalCategory Limits Bicategory
open TauCeti.AlgebraicGeometry
open HodgeAtoms.Nodes.def.stack_layer.slice_extension
open HodgeAtoms.Cones CategoricalPullback
open scoped Bicategory Pseudofunctor.StrongTrans AlgebraicGeometry

namespace HodgeAtoms.Stack

set_option quotPrecheck false in
local notation "OverMap" g:arg => (Over.map g).op.toPseudofunctor


attribute [local instance] CategoryTheory.uliftCategory

/-! ### Generic morphism of 2-fibre products over a discrete-fibre target -/

section TwoFibreProductFun

variable {C : Type*} [Category* C]
  {F₁ G₁ H₁ F₂ G₂ H₂ : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{0, 1}}
  {f₁ : F₁ ⟶ G₁} {g₁ : H₁ ⟶ G₁} {f₂ : F₂ ⟶ G₂} {g₂ : H₂ ⟶ G₂}
  (α : F₁ ⟶ F₂) (β : G₁ ⟶ G₂) (γ : H₁ ⟶ H₂)
  (eF : α ≫ f₂ ≅ f₁ ≫ β) (eH : γ ≫ g₂ ≅ g₁ ≫ β)
  (hSub : ∀ (V : LocallyDiscrete Cᵒᵖ) (a b : G₂.obj V) (u v : a ⟶ b), u = v)

include α β γ eF eH hSub in
/-- Fibrewise functor on categorical pullbacks induced by a commutative diagram of
strong transformations when the target `G₂` has subsingleton hom-sets. -/
def twoFibreProductFunApp (V : LocallyDiscrete Cᵒᵖ) :
    (TauCeti.Stack.twoFiberProduct f₁ g₁).obj V ⥤ (TauCeti.Stack.twoFiberProduct f₂ g₂).obj V :=
  let _ := hSub
  (CatCommSqOver.toFunctorToCategoricalPullback
    (f₂.app V).toFunctor (g₂.app V).toFunctor ((TauCeti.Stack.twoFiberProduct f₁ g₁).obj V)).obj
    { fst := π₁ (f₁.app V).toFunctor (g₁.app V).toFunctor ⋙ (α.app V).toFunctor
      snd := π₂ (f₁.app V).toFunctor (g₁.app V).toFunctor ⋙ (γ.app V).toFunctor
      iso :=
        Functor.associator _ _ _ ≪≫
          Functor.isoWhiskerLeft (π₁ (f₁.app V).toFunctor (g₁.app V).toFunctor)
            (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp eF V)) ≪≫
          (Functor.associator _ _ _).symm ≪≫
          Functor.isoWhiskerRight
            (CategoricalPullback.catCommSq (f₁.app V).toFunctor (g₁.app V).toFunctor).iso
            (β.app V).toFunctor ≪≫
          Functor.associator _ _ _ ≪≫
          Functor.isoWhiskerLeft (π₂ (f₁.app V).toFunctor (g₁.app V).toFunctor)
            (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp eH V)).symm ≪≫
          (Functor.associator _ _ _).symm }

include α β γ eF eH hSub in
/-- Naturality isomorphism for `twoFibreProductFunDiscrete`. -/
def twoFibreProductFunNat {V V' : LocallyDiscrete Cᵒᵖ} (u : V ⟶ V') :
    ((TauCeti.Stack.twoFiberProduct f₁ g₁).map u).toFunctor ⋙ twoFibreProductFunApp α β γ eF eH hSub V' ≅
      twoFibreProductFunApp α β γ eF eH hSub V ⋙ ((TauCeti.Stack.twoFiberProduct f₂ g₂).map u).toFunctor :=
  NatIso.ofComponents
    (fun x => CategoricalPullback.mkIso
      ((Cat.Hom.toNatIso (α.naturality u)).app x.fst)
      ((Cat.Hom.toNatIso (γ.naturality u)).app x.snd)
      (hSub V' _ _ _ _))
    (fun {_ _} k => CategoricalPullback.hom_ext
      ((α.naturality u).hom.toNatTrans.naturality k.fst)
      ((γ.naturality u).hom.toNatTrans.naturality k.snd))

include α β γ eF eH hSub in
/-- Strong transformation between 2-fibre products induced by a diagram of strong
transformations when the target `G₂` has subsingleton hom-sets. -/
def twoFibreProductFunDiscrete :
    TauCeti.Stack.twoFiberProduct f₁ g₁ ⟶ TauCeti.Stack.twoFiberProduct f₂ g₂ where
  app V := (twoFibreProductFunApp α β γ eF eH hSub V).toCatHom
  naturality u := Cat.Hom.isoMk (twoFibreProductFunNat α β γ eF eH hSub u)
  naturality_naturality {V V' u v} η := by
    obtain rfl : u = v := LocallyDiscrete.eq_of_hom η
    obtain rfl : η = 𝟙 _ := Subsingleton.elim _ _
    apply Cat.Hom₂.ext
    ext x
    simp only [Cat.Hom₂.comp_app, Cat.whiskerLeft_app, Cat.whiskerRight_app,
      PrelaxFunctor.map₂_id, Cat.Hom₂.id_app]
    dsimp only [Functor.toCatHom_toFunctor]
    rw [CategoryTheory.Functor.map_id]
    erw [Category.id_comp, Category.comp_id]
  naturality_id V := cat_strongTrans_nat_id_ext _ _ _ (fun x => by
    apply CategoricalPullback.hom_ext
    · refine (CategoricalPullback.comp_fst _ _).trans ?_
      have h2 := (twoFibreProductMapId_app f₂ g₂ V.as
        ((twoFibreProductFunApp α β γ eF eH hSub V).obj x)).1
      have h1 := (twoFibreProductMapId_app f₁ g₁ V.as x).1
      exact (congrArg _ h2).trans ((cat_strongTrans_nat_id_app α V x.fst).trans
        (congrArg (α.app V).toFunctor.map h1.symm))
    · refine (CategoricalPullback.comp_snd _ _).trans ?_
      have h2 := (twoFibreProductMapId_app f₂ g₂ V.as
        ((twoFibreProductFunApp α β γ eF eH hSub V).obj x)).2.1
      have h1 := (twoFibreProductMapId_app f₁ g₁ V.as x).2.1
      exact (congrArg _ h2).trans ((cat_strongTrans_nat_id_app γ V x.snd).trans
        (congrArg (γ.app V).toFunctor.map h1.symm)))
  naturality_comp {V₀ V₁ V₂} u v := cat_strongTrans_nat_comp_ext _ _ _ _ _ (fun x => by
    apply CategoricalPullback.hom_ext
    · refine (CategoricalPullback.comp_fst _ _).trans ?_
      have h2 : ((TauCeti.Stack.twoFiberProduct.mapCompIso f₂ g₂ u.as v.as (u.as ≫ v.as) rfl).hom.app
            ((twoFibreProductFunApp α β γ eF eH hSub V₀).obj x)).fst =
          (F₂.mapComp u v).hom.toNatTrans.app
            ((twoFibreProductFunApp α β γ eF eH hSub V₀).obj x).fst :=
        (twoFibreProductMapComp_app f₂ g₂ u.as v.as
          ((twoFibreProductFunApp α β γ eF eH hSub V₀).obj x)).1
      have h1 : ((TauCeti.Stack.twoFiberProduct.mapCompIso f₁ g₁ u.as v.as (u.as ≫ v.as) rfl).hom.app x).fst =
          (F₁.mapComp u v).hom.toNatTrans.app x.fst :=
        (twoFibreProductMapComp_app f₁ g₁ u.as v.as x).1
      refine (congrArg _ h2).trans ((cat_strongTrans_nat_comp_app α u v x.fst).trans ?_)
      rw [← h1]
      symm
      refine (CategoricalPullback.comp_fst _ _).trans ?_
      exact congrArg _ (CategoricalPullback.comp_fst _ _)
    · refine (CategoricalPullback.comp_snd _ _).trans ?_
      have h2 : ((TauCeti.Stack.twoFiberProduct.mapCompIso f₂ g₂ u.as v.as (u.as ≫ v.as) rfl).hom.app
            ((twoFibreProductFunApp α β γ eF eH hSub V₀).obj x)).snd =
          (H₂.mapComp u v).hom.toNatTrans.app
            ((twoFibreProductFunApp α β γ eF eH hSub V₀).obj x).snd :=
        (twoFibreProductMapComp_app f₂ g₂ u.as v.as
          ((twoFibreProductFunApp α β γ eF eH hSub V₀).obj x)).2.1
      have h1 : ((TauCeti.Stack.twoFiberProduct.mapCompIso f₁ g₁ u.as v.as (u.as ≫ v.as) rfl).hom.app x).snd =
          (H₁.mapComp u v).hom.toNatTrans.app x.snd :=
        (twoFibreProductMapComp_app f₁ g₁ u.as v.as x).2.1
      refine (congrArg _ h2).trans ((cat_strongTrans_nat_comp_app γ u v x.snd).trans ?_)
      rw [← h1]
      symm
      refine (CategoricalPullback.comp_snd _ _).trans ?_
      exact congrArg _ (CategoricalPullback.comp_snd _ _))

end TwoFibreProductFun

/-! ### Base change on `a1OfX` and `actionDomain` -/

/-- At a test scheme `V`, the fibre of the scheme stack of `T` is discrete, so every
pair of objects has at most one morphism between them. -/
lemma schemeStack_hom_subsingleton {T : Scheme.{0}} (V : LocallyDiscrete Scheme.{0}ᵒᵖ)
    (a b : (schemeStack T).toSchPseudofunctor.obj V) (u v : a ⟶ b) : u = v :=
  Discrete.hom_eq (X := a.down) (Y := b.down)

def schemeStack_iso_mk {T : Scheme.{0}} {V : LocallyDiscrete Scheme.{0}ᵒᵖ}
    {a b : (schemeStack T).toSchPseudofunctor.obj V}
    (h : schemeStackObj a = schemeStackObj b) : a ≅ b :=
  ULift.upFunctor.mapIso (Discrete.eqToIso' h)

def schemeStackStrongTransIso {T : Scheme.{0}}
    {K : LocallyDiscrete Scheme.{0}ᵒᵖ ⥤ᵖ Cat.{0, 1}}
    {α β : K ⟶ (schemeStack T).toSchPseudofunctor}
    (h : ∀ (V : LocallyDiscrete Scheme.{0}ᵒᵖ) (x : K.obj V),
      schemeStackObj ((α.app V).toFunctor.obj x) =
        schemeStackObj ((β.app V).toFunctor.obj x)) :
    α ≅ β :=
  Pseudofunctor.StrongTrans.isoMk
    (fun V => Cat.Hom.isoMk (NatIso.ofComponents
      (fun x => schemeStack_iso_mk (h V x))
      (fun _ => schemeStack_hom_subsingleton V _ _ _ _)))
    (fun {V V'} f => by
      apply Cat.Hom₂.ext
      ext x
      exact schemeStack_hom_subsingleton V' _ _ _ _)

/-- Base-change strong transformation `a1OfX W ⟶ a1OfX T` along `r : W ⟶ T`. -/
def a1OfXBaseChange {T W : Scheme.{0}} (r : W ⟶ T) :
    a1OfX (schemeStack W) (schemeStackMap (𝟙 W)) ⟶
      a1OfX (schemeStack T) (schemeStackMap (𝟙 T)) :=
  twoFibreProductFunDiscrete
    (schemeStackMap (AffineSpace.map PUnit.{1} r))
    (schemeStackMap r)
    (schemeStackMap r)
    (schemeStackStrongTransIso (fun _ x => by
      change (schemeStackObj x ≫ AffineSpace.map PUnit.{1} r) ≫ (AffineSpace PUnit.{1} T ↘ T) =
        (schemeStackObj x ≫ (AffineSpace PUnit.{1} W ↘ W)) ≫ r
      rw [Category.assoc, AffineSpace.map_over, Category.assoc]))
    (schemeStackStrongTransIso (fun _ x => by
      change (schemeStackObj x ≫ r) ≫ 𝟙 T = (schemeStackObj x ≫ 𝟙 W) ≫ r
      rw [Category.comp_id, Category.comp_id]))
    (fun V => schemeStack_hom_subsingleton V)

lemma a1OfX_hom_subsingleton {T : Scheme.{0}} (V : LocallyDiscrete Scheme.{0}ᵒᵖ)
    (a b : (a1OfX (schemeStack T) (schemeStackMap (𝟙 T))).obj V) (u v : a ⟶ b) : u = v := by
  apply CategoricalPullback.hom_ext
  · exact schemeStack_hom_subsingleton V _ _ _ _
  · exact schemeStack_hom_subsingleton V _ _ _ _



/-- Component isomorphism for `restrictSectionOfStackOver`. -/
@[no_expose] def restrictSectionOfStackOverObj {W : Scheme.{0}} (Z : StackOver.{0} W)
    {V V' : Scheme.{0}} (f : V' ⟶ V) (s : Γ(V, ⊤))
    (z : Z.X.toSchPseudofunctor.obj ⟨op V⟩) :
    ((Z.X.toSchPseudofunctor.map f.op.toLoc).toFunctor ⋙
        scalarSectionOnTest Z.toBase (schemeStackMap (𝟙 W)) V' (f.appTop s)).obj z ≅
      (scalarSectionOnTest Z.toBase (schemeStackMap (𝟙 W)) V s ⋙
        ((actionDomain (schemeStack W) Z.X Z.toBase
          (schemeStackMap (𝟙 W))).map f.op.toLoc).toFunctor).obj z :=
  CategoricalPullback.mkIso
    (CategoricalPullback.mkIso
      (schemeStack_iso_mk (by
        change AffineSpace.homOfVector
            (schemeStackObj ((Z.toBase.app ⟨op V'⟩).toFunctor.obj
              ((Z.X.toSchPseudofunctor.map f.op.toLoc).toFunctor.obj z)))
            (fun _ : PUnit.{1} => f.appTop s) =
          f ≫ AffineSpace.homOfVector
            (schemeStackObj ((Z.toBase.app ⟨op V⟩).toFunctor.obj z))
            (fun _ : PUnit.{1} => s)
        rw [AffineSpace.comp_homOfVector]
        exact congrArg (fun g => AffineSpace.homOfVector g (fun _ : PUnit.{1} => f.appTop s))
          (schemeStackHom_eq ((Z.toBase.naturality f.op.toLoc).hom.toNatTrans.app z))))
      (schemeStack_iso_mk
        (schemeStackHom_eq ((Z.toBase.naturality f.op.toLoc).hom.toNatTrans.app z)))
      (schemeStack_hom_subsingleton ⟨op V'⟩ _ _ _ _))
    (Iso.refl _)
    (schemeStack_hom_subsingleton ⟨op V'⟩ _ _ _ _)


lemma restrictSectionOfStackOver_natural {W : Scheme.{0}} (Z : StackOver.{0} W)
    {V V' : Scheme.{0}} (f : V' ⟶ V) (s : Γ(V, ⊤))
    {z₁ z₂ : Z.X.toSchPseudofunctor.obj ⟨op V⟩} (u : z₁ ⟶ z₂) :
    ((Z.X.toSchPseudofunctor.map f.op.toLoc).toFunctor ⋙
        scalarSectionOnTest Z.toBase (schemeStackMap (𝟙 W)) V' (f.appTop s)).map u ≫
      (restrictSectionOfStackOverObj Z f s z₂).hom =
    (restrictSectionOfStackOverObj Z f s z₁).hom ≫
      (scalarSectionOnTest Z.toBase (schemeStackMap (𝟙 W)) V s ⋙
        ((actionDomain (schemeStack W) Z.X Z.toBase
          (schemeStackMap (𝟙 W))).map f.op.toLoc).toFunctor).map u := by
  apply CategoricalPullback.hom_ext
  · exact a1OfX_hom_subsingleton ⟨op V'⟩ _ _ _ _
  · have hL : (((Z.X.toSchPseudofunctor.map f.op.toLoc).toFunctor ⋙
          scalarSectionOnTest Z.toBase (schemeStackMap (𝟙 W)) V' (f.appTop s)).map u ≫
        (restrictSectionOfStackOverObj Z f s z₂).hom).snd =
        (Z.X.toSchPseudofunctor.map f.op.toLoc).toFunctor.map u :=
      (CategoricalPullback.comp_snd _ _).trans
        ((Category.comp_id _).trans (scalarSectionOnTest_map_snd _ _ _ _ _))
    have hR : ((restrictSectionOfStackOverObj Z f s z₁).hom ≫
        (scalarSectionOnTest Z.toBase (schemeStackMap (𝟙 W)) V s ⋙
          ((actionDomain (schemeStack W) Z.X Z.toBase
            (schemeStackMap (𝟙 W))).map f.op.toLoc).toFunctor).map u).snd =
        (Z.X.toSchPseudofunctor.map f.op.toLoc).toFunctor.map u :=
      (CategoricalPullback.comp_snd _ _).trans
        ((Category.id_comp _).trans
          ((twoFibreProductMap_map_snd _ _ _ _).trans
            (congrArg (Z.X.toSchPseudofunctor.map f.op.toLoc).toFunctor.map
              (scalarSectionOnTest_map_snd _ _ _ _ _))))
    exact hL.trans hR.symm

/-- Generic scalar-section restriction isomorphism for any stack over a scheme `W`,
with identity in the cone-point coordinate. -/
@[no_expose] def restrictSectionOfStackOver {W : Scheme.{0}} (Z : StackOver.{0} W)
    {V V' : Scheme.{0}} (f : V' ⟶ V) (s : Γ(V, ⊤)) :
    (Z.X.toSchPseudofunctor.map f.op.toLoc).toFunctor ⋙
        scalarSectionOnTest Z.toBase (schemeStackMap (𝟙 W)) V' (f.appTop s) ≅
      scalarSectionOnTest Z.toBase (schemeStackMap (𝟙 W)) V s ⋙
        ((actionDomain (schemeStack W) Z.X Z.toBase
          (schemeStackMap (𝟙 W))).map f.op.toLoc).toFunctor :=
  NatIso.ofComponents
    (restrictSectionOfStackOverObj Z f s)
    (fun {_ _} u => restrictSectionOfStackOver_natural Z f s u)

universe u

/-- Restrict a hom-shrunk fppf stack in groupoids from the slice over `T` to the slice
over `W` along postcomposition with `r`. -/
def pullbackStackOver {T W : Scheme.{u}} (r : W ⟶ T)
    {F : LocallyDiscrete (Over T)ᵒᵖ ⥤ᵖ Cat.{u + 1, u + 1}}
    (hLoc : ∀ U, LocallySmall.{u} (F.obj U))
    (hGroupoid : letI : ∀ U, LocallySmall.{u} (F.obj U) := hLoc
      ∀ U : (Over T)ᵒᵖ, IsGroupoid ((Pseudofunctor.shrinkHoms F).obj ⟨U⟩))
    (hStack : letI : ∀ U, LocallySmall.{u} (F.obj U) := hLoc
      (Pseudofunctor.shrinkHoms F).IsStack (Scheme.fppfTopology.over T)) : StackOver.{u} W :=
  letI : ∀ U, LocallySmall.{u} (F.obj U) := hLoc
  StackOver.ofSlice (shrinkOverMap r F hLoc)
    (fun U => hGroupoid (op ((Over.map r).obj U.unop)))
    (private_decl% (sliceOverMap_shrinkHoms_isStack r F hStack))

/-! ### Pullback of a `RelativeConePointedActionData` along `r : W ⟶ T` -/

section PullbackAction

variable {T W : Scheme.{0}} (r : W ⟶ T)
  {F : LocallyDiscrete (Over T)ᵒᵖ ⥤ᵖ Cat.{1, 1}}
  (A : RelativeConePointedActionData F)

abbrev targetStackOver : StackOver.{0} T :=
  letI : ∀ U, LocallySmall.{0} (F.obj U) := A.locallySmall
  StackOver.ofSlice (Pseudofunctor.shrinkHoms F) A.groupoid A.stack

/-- Base-change strong transformation on `actionDomain` along `r : W ⟶ T`. -/
def actionDomainBaseChange :
    actionDomain (schemeStack W) (pullbackStackOver r A.locallySmall A.groupoid A.stack).X
      (pullbackStackOver r A.locallySmall A.groupoid A.stack).toBase
      (schemeStackMap (𝟙 W)) ⟶
      actionDomain (schemeStack T) (targetStackOver A).X (targetStackOver A).toBase
        (schemeStackMap (𝟙 T)) :=
  twoFibreProductFunDiscrete
    (a1OfXBaseChange r)
    (schemeStackMap r)
    (sliceOverMapShrink r F A.locallySmall)
    (schemeStackStrongTransIso (fun _ _ => rfl))
    (schemeStackStrongTransIso (fun V z =>
      sliceOverMapFiberFunctor_g r F A.locallySmall V.as.unop z))
    (fun V => schemeStack_hom_subsingleton V)

/-- `actionDomainBaseChange` intertwines `scalarSectionOnTest` with `sliceOverMapShrink`,
with the identity in the cone-point coordinate. -/
@[no_expose] def actionDomainBaseChange_scalarSection (V : Scheme.{0}) (s : Γ(V, ⊤)) :
    scalarSectionOnTest (pullbackStackOver r A.locallySmall A.groupoid A.stack).toBase
      (schemeStackMap (𝟙 W)) V s ⋙
        ((actionDomainBaseChange r A).app ⟨op V⟩).toFunctor ≅
      ((sliceOverMapShrink r F A.locallySmall).app ⟨op V⟩).toFunctor ⋙
        scalarSectionOnTest (targetStackOver A).toBase (schemeStackMap (𝟙 T)) V s :=
  NatIso.ofComponents
    (fun z => CategoricalPullback.mkIso
      (CategoricalPullback.mkIso
        (schemeStack_iso_mk (by
          change AffineSpace.homOfVector (SliceExtension.g z) (fun _ : PUnit.{1} => s) ≫
              AffineSpace.map PUnit.{1} r =
            AffineSpace.homOfVector
              (SliceExtension.g ((sliceOverMapFiberFunctor r F A.locallySmall V).obj z))
              (fun _ : PUnit.{1} => s)
          rw [homOfVector_comp_a1BaseChange]
          exact congrArg (fun g => AffineSpace.homOfVector g (fun _ : PUnit.{1} => s))
            (sliceOverMapFiberFunctor_g r F A.locallySmall V z).symm))
        (schemeStack_iso_mk (by
          change SliceExtension.g z ≫ r =
            SliceExtension.g ((sliceOverMapFiberFunctor r F A.locallySmall V).obj z)
          exact (sliceOverMapFiberFunctor_g r F A.locallySmall V z).symm))
        (schemeStack_hom_subsingleton ⟨op V⟩ _ _ _ _))
      (Iso.refl _)
      (schemeStack_hom_subsingleton ⟨op V⟩ _ _ _ _))
    (fun {z₁ z₂} u => CategoricalPullback.hom_ext
      (a1OfX_hom_subsingleton ⟨op V⟩ _ _ _ _)
      ((Category.comp_id _).trans (Category.id_comp _).symm))

/-- Base equation for lifting the pulled-back zero section. -/
lemma pullbackZeroBase (V : LocallyDiscrete Scheme.{0}ᵒᵖ)
    (w : (schemeStack W).toSchPseudofunctor.obj V) :
    letI : ∀ U, LocallySmall.{0} (F.obj U) := A.locallySmall
    SliceExtension.g (show (totalProj (Pseudofunctor.shrinkHoms F :
          LocallyDiscrete (Over T)ᵒᵖ ⥤ᵖ Cat.{0, 1})).Fiber V.as.unop from
        (((schemeStackMap r ≫ A.action.zeroSection).app V).toFunctor.obj w)) =
      schemeStackObj (((Pseudofunctor.StrongTrans.id (schemeStack W).toSchPseudofunctor).app V).toFunctor.obj w) ≫ r :=
  schemeStackHom_eq ((A.action.zeroSection_over.hom.as.app V).toNatTrans.app
    (((schemeStackMap r).app V).toFunctor.obj w))

/-- The zero section of the pullback stack. -/
def pullbackZeroSection :
    (schemeStack W).toSchPseudofunctor ⟶
      (pullbackStackOver r A.locallySmall A.groupoid A.stack).X.toSchPseudofunctor :=
  liftStrongTransToSlicePullback r F A.locallySmall
    (schemeStackMap r ≫ A.action.zeroSection)
    (Pseudofunctor.StrongTrans.id (schemeStack W).toSchPseudofunctor)
    (pullbackZeroBase r A)

@[no_expose] def pullbackZeroSectionFac :
    pullbackZeroSection r A ≫ sliceOverMapShrink r F A.locallySmall ≅
      schemeStackMap r ≫ A.action.zeroSection :=
  liftStrongTransToSlicePullbackFac r F A.locallySmall
    (schemeStackMap r ≫ A.action.zeroSection)
    (Pseudofunctor.StrongTrans.id (schemeStack W).toSchPseudofunctor)
    (pullbackZeroBase r A)

@[no_expose] def pullbackZeroSectionOver :
    pullbackZeroSection r A ≫ (pullbackStackOver r A.locallySmall A.groupoid A.stack).toBase ≅
      𝟙 (schemeStack W).toSchPseudofunctor :=
  schemeStackStrongTransIso (fun V w =>
    sliceOverMapLiftObj_g r F A.locallySmall _ _ (pullbackZeroBase r A V w))

/-- Base equation for lifting the pulled-back action. -/
lemma pullbackActionBase (V : LocallyDiscrete Scheme.{0}ᵒᵖ)
    (p : (actionDomain (schemeStack W) (pullbackStackOver r A.locallySmall A.groupoid A.stack).X
      (pullbackStackOver r A.locallySmall A.groupoid A.stack).toBase
      (schemeStackMap (𝟙 W))).obj V) :
    letI : ∀ U, LocallySmall.{0} (F.obj U) := A.locallySmall
    SliceExtension.g (show (totalProj (Pseudofunctor.shrinkHoms F :
          LocallyDiscrete (Over T)ᵒᵖ ⥤ᵖ Cat.{0, 1})).Fiber V.as.unop from
        (((actionDomainBaseChange r A ≫ A.action.action).app V).toFunctor.obj p)) =
      schemeStackObj (((TauCeti.Stack.twoFiberProduct.snd.{1, 0}
        (TauCeti.Stack.twoFiberProduct.snd.{1, 0}
          (schemeStackMap (AffineSpace PUnit.{1} W ↘ W)) (schemeStackMap (𝟙 W)))
        (pullbackStackOver r A.locallySmall A.groupoid A.stack).toBase ≫
        (pullbackStackOver r A.locallySmall A.groupoid A.stack).toBase).app V).toFunctor.obj p) ≫ r := by
  have h1 := schemeStackHom_eq
    ((A.action.action_over.hom.as.app V).toNatTrans.app
      (((actionDomainBaseChange r A).app V).toFunctor.obj p))
  have h2 := sliceOverMapFiberFunctor_g r F A.locallySmall V.as.unop p.snd
  exact h1.trans h2

/-- The `𝔸¹`-action on the pullback stack. -/
def pullbackActionMap :
    actionDomain (schemeStack W) (pullbackStackOver r A.locallySmall A.groupoid A.stack).X
      (pullbackStackOver r A.locallySmall A.groupoid A.stack).toBase
      (schemeStackMap (𝟙 W)) ⟶
        (pullbackStackOver r A.locallySmall A.groupoid A.stack).X.toSchPseudofunctor :=
  liftStrongTransToSlicePullback r F A.locallySmall
    (actionDomainBaseChange r A ≫ A.action.action)
    (TauCeti.Stack.twoFiberProduct.snd.{1, 0}
      (TauCeti.Stack.twoFiberProduct.snd.{1, 0}
        (schemeStackMap (AffineSpace PUnit.{1} W ↘ W)) (schemeStackMap (𝟙 W)))
      (pullbackStackOver r A.locallySmall A.groupoid A.stack).toBase ≫
      (pullbackStackOver r A.locallySmall A.groupoid A.stack).toBase)
    (pullbackActionBase r A)

@[no_expose] def pullbackActionMapFac :
    pullbackActionMap r A ≫ sliceOverMapShrink r F A.locallySmall ≅
      actionDomainBaseChange r A ≫ A.action.action :=
  liftStrongTransToSlicePullbackFac r F A.locallySmall
    (actionDomainBaseChange r A ≫ A.action.action)
    (TauCeti.Stack.twoFiberProduct.snd.{1, 0}
      (TauCeti.Stack.twoFiberProduct.snd.{1, 0}
        (schemeStackMap (AffineSpace PUnit.{1} W ↘ W)) (schemeStackMap (𝟙 W)))
      (pullbackStackOver r A.locallySmall A.groupoid A.stack).toBase ≫
      (pullbackStackOver r A.locallySmall A.groupoid A.stack).toBase)
    (pullbackActionBase r A)

@[no_expose] def pullbackActionOver :
    pullbackActionMap r A ≫ (pullbackStackOver r A.locallySmall A.groupoid A.stack).toBase ≅
      TauCeti.Stack.twoFiberProduct.snd.{1, 0}
        (TauCeti.Stack.twoFiberProduct.snd.{1, 0}
          (schemeStackMap (AffineSpace PUnit.{1} W ↘ W)) (schemeStackMap (𝟙 W)))
        (pullbackStackOver r A.locallySmall A.groupoid A.stack).toBase ≫
      (pullbackStackOver r A.locallySmall A.groupoid A.stack).toBase :=
  schemeStackStrongTransIso (fun V p =>
    sliceOverMapLiftObj_g r F A.locallySmall _ _ (pullbackActionBase r A V p))

/-- On the pullback stack evaluated at `V`, insert `s` over each object's map to `W` using
`HodgeAtoms.Cones.scalarSectionOnTest`, then apply the component of the pulled-back action at `V`. -/
def pullbackScalarFun (V : Scheme.{0}) (s : Γ(V, ⊤)) :
    (pullbackStackOver r A.locallySmall A.groupoid A.stack).X.toSchPseudofunctor.obj ⟨op V⟩ ⥤
      (pullbackStackOver r A.locallySmall A.groupoid A.stack).X.toSchPseudofunctor.obj ⟨op V⟩ :=
  HodgeAtoms.Cones.scalarSectionOnTest (pullbackStackOver r A.locallySmall A.groupoid A.stack).toBase
    (schemeStackMap (𝟙 W)) V s ⋙
    ((pullbackActionMap r A).app ⟨op V⟩).toFunctor

lemma pullbackπ_map_liftIso_hom (V : Scheme.{0})
    {a b : (pullbackStackOver r A.locallySmall A.groupoid A.stack).X.toSchPseudofunctor.obj ⟨op V⟩}
    (hg : SliceExtension.g (show (totalProj (shrinkOverMap r F A.locallySmall)).Fiber V from a) =
      SliceExtension.g (show (totalProj (shrinkOverMap r F A.locallySmall)).Fiber V from b))
    (e : (sliceOverMapFiberFunctor r F A.locallySmall V).obj a ≅
      (sliceOverMapFiberFunctor r F A.locallySmall V).obj b) :
    (sliceOverMapFiberFunctor r F A.locallySmall V).map (sliceOverMapLiftIso r F A.locallySmall V hg e).hom =
      e.hom :=
  (congrArg (sliceOverMapFiberFunctor r F A.locallySmall V).map
    (sliceOverMapLiftIso_hom r F A.locallySmall V hg e)).trans
    (sliceOverMapFiberFunctor_map_liftHom r F A.locallySmall V hg e.hom)

/-- Identification of `pullbackScalarFun r A V s ⋙ π_V` with `π_V ⋙ A.action.m V s`. -/
@[no_expose] def pullbackScalarFac (V : Scheme.{0}) (s : Γ(V, ⊤)) :
    pullbackScalarFun r A V s ⋙ sliceOverMapFiberFunctor r F A.locallySmall V ≅
      sliceOverMapFiberFunctor r F A.locallySmall V ⋙
        (scalarSectionOnTest (targetStackOver A).toBase (schemeStackMap (𝟙 T)) V s ⋙
          (A.action.action.app ⟨op V⟩).toFunctor) :=
  by
    let S₁ := scalarSectionOnTest
      (pullbackStackOver r A.locallySmall A.groupoid A.stack).toBase (schemeStackMap (𝟙 W)) V s
    let F₁ := ((pullbackActionMap r A).app ⟨op V⟩).toFunctor
    let G := sliceOverMapFiberFunctor r F A.locallySmall V
    let H := ((actionDomainBaseChange r A).app ⟨op V⟩).toFunctor
    let F₂ := (A.action.action.app ⟨op V⟩).toFunctor
    let G' := sliceOverMapFiberFunctor r F A.locallySmall V
    let S₂ := scalarSectionOnTest (targetStackOver A).toBase (schemeStackMap (𝟙 T)) V s
    letI : CategoryTheory.CatCommSq S₁ G' H S₂ :=
      ⟨actionDomainBaseChange_scalarSection r A V s⟩
    letI : CategoryTheory.CatCommSq F₁ H G F₂ :=
      ⟨Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp (pullbackActionMapFac r A) ⟨op V⟩)⟩
    exact (CategoryTheory.CatCommSq.hComp S₁ F₁ G' H G S₂ F₂).iso

lemma pullbackScalarFun_g (V : Scheme.{0}) (s : Γ(V, ⊤))
    (z : (pullbackStackOver r A.locallySmall A.groupoid A.stack).X.toSchPseudofunctor.obj ⟨op V⟩) :
    SliceExtension.g (show (totalProj (shrinkOverMap r F A.locallySmall)).Fiber V from
        (pullbackScalarFun r A V s).obj z) =
      SliceExtension.g (show (totalProj (shrinkOverMap r F A.locallySmall)).Fiber V from z) :=
  sliceOverMapLiftObj_g r F A.locallySmall
    (SliceExtension.g (show (totalProj (shrinkOverMap r F A.locallySmall)).Fiber V from z)) _ _

lemma pullbackZeroObj_g (V : Scheme.{0})
    (z : (pullbackStackOver r A.locallySmall A.groupoid A.stack).X.toSchPseudofunctor.obj ⟨op V⟩) :
    SliceExtension.g (show (totalProj (shrinkOverMap r F A.locallySmall)).Fiber V from
        (((pullbackStackOver r A.locallySmall A.groupoid A.stack).toBase.app ⟨op V⟩).toFunctor ⋙
          ((pullbackZeroSection r A).app ⟨op V⟩).toFunctor).obj z) =
      SliceExtension.g (show (totalProj (shrinkOverMap r F A.locallySmall)).Fiber V from z) :=
  sliceOverMapLiftObj_g r F A.locallySmall
    (SliceExtension.g (show (totalProj (shrinkOverMap r F A.locallySmall)).Fiber V from z)) _ _

/-- Abstractly lift a natural isomorphism `F₁ ⋙ π ≅ F₂ ⋙ π` along a faithful functor `π`
given objectwise lifts of isomorphisms. -/
def liftNatIsoOfFaithful {C D E : Type*} [Category* C] [Category* D] [Category* E]
    (π : D ⥤ E) [π.Faithful] (F₁ F₂ : C ⥤ D)
    (liftIso : ∀ x : C, (π.obj (F₁.obj x) ≅ π.obj (F₂.obj x)) → (F₁.obj x ≅ F₂.obj x))
    (hLift : ∀ x e, π.map (liftIso x e).hom = e.hom)
    (e : F₁ ⋙ π ≅ F₂ ⋙ π) : F₁ ≅ F₂ :=
  NatIso.ofComponents (fun x => liftIso x (e.app x)) (fun {_ _} u => by
    apply π.map_injective
    rw [π.map_comp, π.map_comp, hLift, hLift]
    exact e.hom.naturality u)


/-- Abstractly assemble the target isomorphism for `pullbackUnitIso`. -/
@[no_expose] def unitIsoTarget {C D : Type*} [Category* C] [Category* D]
    (π : C ⥤ D) (mC : C ⥤ C) (mD : D ⥤ D)
    (uD : 𝟭 D ≅ mD) (fac : mC ⋙ π ≅ π ⋙ mD) :
    𝟭 C ⋙ π ≅ mC ⋙ π :=
  Functor.leftUnitor π ≪≫ (Functor.rightUnitor π).symm ≪≫
    Functor.isoWhiskerLeft π uD ≪≫ fac.symm

/-- Abstractly assemble the target isomorphism for `pullbackZeroIso`. -/
@[no_expose] def zeroIsoTarget {C D B₁ B₂ : Type*} [Category* C] [Category* D] [Category* B₁] [Category* B₂]
    (π : C ⥤ D) (mC : C ⥤ C) (mD : D ⥤ D)
    (pC : C ⥤ B₁) (pD : D ⥤ B₂) (rB : B₁ ⥤ B₂) (zC : B₁ ⥤ C) (zD : B₂ ⥤ D)
    (zIsoD : mD ≅ pD ⋙ zD) (facM : mC ⋙ π ≅ π ⋙ mD)
    (facB : π ⋙ pD ≅ pC ⋙ rB) (facZ : zC ⋙ π ≅ rB ⋙ zD) :
    mC ⋙ π ≅ (pC ⋙ zC) ⋙ π :=
  facM ≪≫ Functor.isoWhiskerLeft π zIsoD ≪≫ (Functor.associator π pD zD).symm ≪≫
    Functor.isoWhiskerRight facB zD ≪≫ Functor.associator pC rB zD ≪≫
    Functor.isoWhiskerLeft pC facZ.symm ≪≫ (Functor.associator pC zC π).symm

/-- Abstractly assemble the target isomorphism for `pullbackAssocIso`. -/
@[no_expose] def assocIsoTarget {C D : Type*} [Category* C] [Category* D]
    (π : C ⥤ D) (mCs mCt mCst : C ⥤ C) (mDs mDt mDst : D ⥤ D)
    (aD : mDst ≅ mDt ⋙ mDs)
    (facS : mCs ⋙ π ≅ π ⋙ mDs) (facT : mCt ⋙ π ≅ π ⋙ mDt) (facST : mCst ⋙ π ≅ π ⋙ mDst) :
    mCst ⋙ π ≅ (mCt ⋙ mCs) ⋙ π :=
  facST ≪≫ Functor.isoWhiskerLeft π aD ≪≫ (Functor.associator π mDt mDs).symm ≪≫
    Functor.isoWhiskerRight facT.symm mDs ≪≫ Functor.associator mCt π mDs ≪≫
    Functor.isoWhiskerLeft mCt facS.symm ≪≫ (Functor.associator mCt mCs π).symm

/-- Pulled-back unit isomorphism in each test fibre. -/
@[no_expose] def pullbackUnitIso (V : Scheme.{0}) :
    𝟭 ((pullbackStackOver r A.locallySmall A.groupoid A.stack).X.toSchPseudofunctor.obj ⟨op V⟩) ≅
      pullbackScalarFun r A V 1 :=
  letI : (sliceOverMapFiberFunctor r F A.locallySmall V).Faithful :=
    ⟨fun h => sliceOverMapFiberFunctor_map_injective r F A.locallySmall V h⟩
  liftNatIsoOfFaithful (sliceOverMapFiberFunctor r F A.locallySmall V)
    (𝟭 _) (pullbackScalarFun r A V 1)
    (fun z e => sliceOverMapLiftIso r F A.locallySmall V (pullbackScalarFun_g r A V 1 z).symm e)
    (fun z e => pullbackπ_map_liftIso_hom r A V (pullbackScalarFun_g r A V 1 z).symm e)
    (unitIsoTarget (sliceOverMapFiberFunctor r F A.locallySmall V) (pullbackScalarFun r A V 1) _
      (A.action.unitIso V) (pullbackScalarFac r A V 1))

/-- Fibrewise base identification `π_V ⋙ toBase_T ≅ toBase_W ⋙ schemeStackMap r`. -/
@[no_expose] def pullbackBaseFac (V : Scheme.{0}) :
    sliceOverMapFiberFunctor r F A.locallySmall V ⋙
        ((targetStackOver A).toBase.app ⟨op V⟩).toFunctor ≅
      ((pullbackStackOver r A.locallySmall A.groupoid A.stack).toBase.app ⟨op V⟩).toFunctor ⋙
        ((schemeStackMap r).app ⟨op V⟩).toFunctor :=
  NatIso.ofComponents
    (fun z => schemeStack_iso_mk (sliceOverMapFiberFunctor_g r F A.locallySmall V z))
    (fun _ => schemeStack_hom_subsingleton ⟨op V⟩ _ _ _ _)

/-- Pulled-back zero isomorphism in each test fibre. -/
@[no_expose] def pullbackZeroIso (V : Scheme.{0}) :
    pullbackScalarFun r A V 0 ≅
      ((pullbackStackOver r A.locallySmall A.groupoid A.stack).toBase.app ⟨op V⟩).toFunctor ⋙
        ((pullbackZeroSection r A).app ⟨op V⟩).toFunctor :=
  letI : (sliceOverMapFiberFunctor r F A.locallySmall V).Faithful :=
    ⟨fun h => sliceOverMapFiberFunctor_map_injective r F A.locallySmall V h⟩
  liftNatIsoOfFaithful (sliceOverMapFiberFunctor r F A.locallySmall V)
    (pullbackScalarFun r A V 0) _
    (fun z e => sliceOverMapLiftIso r F A.locallySmall V
      ((pullbackScalarFun_g r A V 0 z).trans (pullbackZeroObj_g r A V z).symm) e)
    (fun z e => pullbackπ_map_liftIso_hom r A V
      ((pullbackScalarFun_g r A V 0 z).trans (pullbackZeroObj_g r A V z).symm) e)
    (zeroIsoTarget (sliceOverMapFiberFunctor r F A.locallySmall V)
      (pullbackScalarFun r A V 0) _
      ((pullbackStackOver r A.locallySmall A.groupoid A.stack).toBase.app ⟨op V⟩).toFunctor
      ((targetStackOver A).toBase.app ⟨op V⟩).toFunctor
      ((schemeStackMap r).app ⟨op V⟩).toFunctor
      ((pullbackZeroSection r A).app ⟨op V⟩).toFunctor
      (A.action.zeroSection.app ⟨op V⟩).toFunctor
      (A.action.zeroIso V) (pullbackScalarFac r A V 0)
      (pullbackBaseFac r A V) (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp (pullbackZeroSectionFac r A) ⟨op V⟩)))

/-- The action associator induces the associativity isomorphism between the pulled-back scalar
    multiplication functors on each test fibre. -/
@[no_expose] def pullbackAssocIso (V : Scheme.{0}) (s t : Γ(V, ⊤)) :
    pullbackScalarFun r A V (s * t) ≅
      pullbackScalarFun r A V t ⋙ pullbackScalarFun r A V s :=
  letI : (sliceOverMapFiberFunctor r F A.locallySmall V).Faithful :=
    ⟨fun h => sliceOverMapFiberFunctor_map_injective r F A.locallySmall V h⟩
  liftNatIsoOfFaithful (sliceOverMapFiberFunctor r F A.locallySmall V)
    (pullbackScalarFun r A V (s * t))
    (pullbackScalarFun r A V t ⋙ pullbackScalarFun r A V s)
    (fun z e => sliceOverMapLiftIso r F A.locallySmall V
      ((pullbackScalarFun_g r A V (s * t) z).trans
        ((pullbackScalarFun_g r A V t z).symm.trans
          (pullbackScalarFun_g r A V s ((pullbackScalarFun r A V t).obj z)).symm)) e)
    (fun z e => pullbackπ_map_liftIso_hom r A V
      ((pullbackScalarFun_g r A V (s * t) z).trans
        ((pullbackScalarFun_g r A V t z).symm.trans
          (pullbackScalarFun_g r A V s ((pullbackScalarFun r A V t).obj z)).symm)) e)
    (assocIsoTarget (sliceOverMapFiberFunctor r F A.locallySmall V)
      (pullbackScalarFun r A V s) (pullbackScalarFun r A V t) (pullbackScalarFun r A V (s * t))
      _ _ _ (A.action.assocIso V s t)
      (pullbackScalarFac r A V s) (pullbackScalarFac r A V t) (pullbackScalarFac r A V (s * t)))

/-- Pulled-back scalar-section restriction isomorphism, with identity in the cone-point
coordinate. -/
@[no_expose] def pullbackRestrictSection {V V' : Scheme.{0}} (f : V' ⟶ V) (s : Γ(V, ⊤)) :
    ((pullbackStackOver r A.locallySmall A.groupoid A.stack).X.toSchPseudofunctor.map f.op.toLoc).toFunctor ⋙
        scalarSectionOnTest (pullbackStackOver r A.locallySmall A.groupoid A.stack).toBase
          (schemeStackMap (𝟙 W)) V' (f.appTop s) ≅
      scalarSectionOnTest (pullbackStackOver r A.locallySmall A.groupoid A.stack).toBase
        (schemeStackMap (𝟙 W)) V s ⋙
        ((actionDomain (schemeStack W) (pullbackStackOver r A.locallySmall A.groupoid A.stack).X
          (pullbackStackOver r A.locallySmall A.groupoid A.stack).toBase
          (schemeStackMap (𝟙 W))).map f.op.toLoc).toFunctor :=
  restrictSectionOfStackOver (pullbackStackOver r A.locallySmall A.groupoid A.stack) f s

end PullbackAction

end HodgeAtoms.Stack
