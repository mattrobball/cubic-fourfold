module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.Stack.StackInGroupoids
public import HodgeAtoms.Nodes.«def».stack_layer.cat_universe_lift_strong_trans
public import HodgeAtoms.Nodes.«def».stack_layer.lift_strong_trans_iso
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.vector_quotient_stack_algebraic.slice_inclusion
import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.effective_descent.iso_p_hom_induced_pull_incl_map
import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.effective_descent.cartesian_lift_comp_cartesian_lift
import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.effective_descent.iota_map_comp_cg_hom
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.stack_two_fibre_products.lift.api
import TauCeti.CategoryTheory.Bicategory.FunctorBicategory.Precomp
import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.Cat
import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.fiber_core
import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.fiber_core_public.instIsHomLiftCoGrothendieckOverTotalProjIdValHomEqObj
import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.is_prestack
import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.is_prestack_public.isoP.api
import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.is_prestack_public.isoP_hom_fac
import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.is_prestack_public.isoP_inv_fac
import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.is_prestack_public.map_comp_cartesianLift
import HodgeAtoms.Nodes.«def».stack_layer.stack_two_fibre_products.is_stack_public.twoFibreProduct_map_obj_iso_hom
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.stack_two_fibre_products_public.twoFibreProductComm

public noncomputable section

open CategoryTheory Limits Opposite Bicategory AlgebraicGeometry TauCeti.AlgebraicGeometry
open CategoryTheory.Pseudofunctor.CoGrothendieck
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension.SliceExtension
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

section GenericStrongTrans

private lemma cat_strongTrans_naturality_id_of_app
    {B : Type*} [Bicategory B] (F G : B ⥤ᵖ Cat)
    (app : ∀ a, F.obj a ⟶ G.obj a)
    (nat : ∀ {a b} (h : a ⟶ b), F.map h ≫ app b ≅ app a ≫ G.map h)
    (a : B)
    (h : ∀ x : F.obj a,
      (nat (𝟙 a)).hom.toNatTrans.app x ≫ (G.mapId a).hom.toNatTrans.app ((app a).toFunctor.obj x) =
        (app a).toFunctor.map ((F.mapId a).hom.toNatTrans.app x)) :
    (nat (𝟙 a)).hom ≫ app a ◁ (G.mapId a).hom =
      (F.mapId a).hom ▷ app a ≫ (λ_ (app a)).hom ≫ (ρ_ (app a)).inv := by
  apply Cat.Hom₂.ext
  ext x
  simpa only [Cat.Hom₂.comp_app, Cat.whiskerLeft_app, Cat.whiskerRight_app,
    Cat.leftUnitor_hom_app, Cat.rightUnitor_inv_app, eqToHom_refl,
    Category.id_comp, Category.comp_id] using h x

private lemma cat_strongTrans_naturality_comp_of_app
    {B : Type*} [Bicategory B] (F G : B ⥤ᵖ Cat)
    (app : ∀ a, F.obj a ⟶ G.obj a)
    (nat : ∀ {a b} (h : a ⟶ b), F.map h ≫ app b ≅ app a ≫ G.map h)
    {a b c : B} (f : a ⟶ b) (g : b ⟶ c)
    (h : ∀ x : F.obj a,
      (nat (f ≫ g)).hom.toNatTrans.app x ≫
          (G.mapComp f g).hom.toNatTrans.app ((app a).toFunctor.obj x) =
        (app c).toFunctor.map ((F.mapComp f g).hom.toNatTrans.app x) ≫
          (nat g).hom.toNatTrans.app ((F.map f).toFunctor.obj x) ≫
          (G.map g).toFunctor.map ((nat f).hom.toNatTrans.app x)) :
    (nat (f ≫ g)).hom ≫ app a ◁ (G.mapComp f g).hom =
      (F.mapComp f g).hom ▷ app c ≫
        (α_ (F.map f) (F.map g) (app c)).hom ≫
        F.map f ◁ (nat g).hom ≫
        (α_ (F.map f) (app b) (G.map g)).inv ≫
        (nat f).hom ▷ G.map g ≫
        (α_ (app a) (G.map f) (G.map g)).hom := by
  apply Cat.Hom₂.ext
  ext x
  simpa only [Cat.Hom₂.comp_app, Cat.whiskerLeft_app, Cat.whiskerRight_app,
    Cat.associator_hom_app, Cat.associator_inv_app, eqToHom_refl,
    Category.id_comp, Category.comp_id] using h x

end GenericStrongTrans

section CanonicalSliceInclusion

universe w

variable {C : Type 1} [Category.{0} C] {S : C}

set_option backward.isDefEq.respectTransparency false in
private lemma canonicalSliceInclusion_naturality_comp_app
    (Q : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{w, 1})
    {a b c : LocallyDiscrete (Over S)ᵒᵖ} (f : a ⟶ b) (g : b ⟶ c) (x : Q.obj a) :
    (isoP (F := Q) (f ≫ g).as.unop x).hom ≫
        (pullCompComponent (F := Q) f.as.unop.left g.as.unop.left
          (SliceExtension.mk a.as.unop.hom x)).hom =
      (inclFibre (F := Q) c.as.unop.left c.as.unop.hom).map
          ((Q.mapComp f g).hom.toNatTrans.app x) ≫
        (isoP (F := Q) g.as.unop ((Q.map f).toFunctor.obj x)).hom ≫
        (pull g.as.unop.left).map (isoP (F := Q) f.as.unop x).hom := by
  let f' : b.as.unop ⟶ a.as.unop := f.as.unop
  let g' : c.as.unop ⟶ b.as.unop := g.as.unop
  let a0 := SliceExtension.mk (F := Q) a.as.unop.hom x
  have s1 := isoP_inv_fac (F := Q) (g' ≫ f') x
  have s2 := pullCompComponent_inv_fac (F := Q) f'.left g'.left a0
  have s3 := pullMap_fac (F := Q) g'.left (isoP (F := Q) f' x).inv
  have s4 := isoP_inv_fac (F := Q) g' ((Q.map f).toFunctor.obj x)
  have s5 := isoP_inv_fac (F := Q) f' x
  let ψ : ((pull g'.left).obj ((pull f'.left).obj a0)).1 ⟶ (⟨a.as.unop, x⟩ : ∫ᶜ Q) :=
    (pullCompComponent (F := Q) f'.left g'.left a0).inv.1 ≫
      (isoP (F := Q) (g' ≫ f') x).inv.1 ≫ cartesianLift x (g' ≫ f')
  have hψ_cart : ψ = _ := (congrArg ((pullCompComponent (F := Q) f'.left g'.left a0).inv.1 ≫ ·) s1).trans s2
  have hsc : CategoryTheory.Functor.IsStronglyCartesian (totalProj Q) (g'.left ≫ f'.left) ψ := by
    rw [hψ_cart]
    exact cart_comp_isStronglyCartesian (F := Q) f'.left g'.left a0
  have hψ_eq1 : ψ = ((pullCompComponent (F := Q) f'.left g'.left a0).inv ≫
      (isoP (F := Q) (g' ≫ f') x).inv).1 ≫ cartesianLift x (g' ≫ f') := by
    simp only [ψ, SliceExtension.comp_val, Category.assoc]
  have hψ_eq2 : ψ =
      ((pull g'.left).map (isoP (F := Q) f' x).inv ≫
        (isoP (F := Q) g' ((Q.map f).toFunctor.obj x)).inv).1 ≫
        cartesianLift ((Q.map f).toFunctor.obj x) g' ≫ cartesianLift x f' := by
    rw [hψ_cart, ← s5, ← Category.assoc, ← s3, Category.assoc]
    erw [← s4]
    simp only [SliceExtension.comp_val, Category.assoc]
  refine SliceExtension.ext_of_cart (g'.left ≫ f'.left) ψ ?_
  have hL : ((isoP (F := Q) (g' ≫ f') x).hom ≫
      (pullCompComponent (F := Q) f'.left g'.left a0).hom).1 ≫ ψ =
      cartesianLift x (g' ≫ f') := by
    rw [hψ_eq1, ← Category.assoc, ← SliceExtension.comp_val]
    have hcancel : ((isoP (F := Q) (g' ≫ f') x).hom ≫
        (pullCompComponent (F := Q) f'.left g'.left a0).hom) ≫
        ((pullCompComponent (F := Q) f'.left g'.left a0).inv ≫
        (isoP (F := Q) (g' ≫ f') x).inv) = 𝟙 _ := by
      rw [Category.assoc, Iso.hom_inv_id_assoc, Iso.hom_inv_id]
    rw [hcancel, SliceExtension.id_val, Category.id_comp]
  have hR : (((inclFibre (F := Q) c.as.unop.left c.as.unop.hom).map
      ((Q.mapComp f g).hom.toNatTrans.app x)) ≫
      (isoP (F := Q) g' ((Q.map f).toFunctor.obj x)).hom ≫
      (pull g'.left).map (isoP (F := Q) f' x).hom).1 ≫ ψ =
      cartesianLift x (g' ≫ f') := by
    rw [hψ_eq2, ← Category.assoc, ← SliceExtension.comp_val]
    have hcancel : (((inclFibre (F := Q) c.as.unop.left c.as.unop.hom).map
        ((Q.mapComp f g).hom.toNatTrans.app x)) ≫
        (isoP (F := Q) g' ((Q.map f).toFunctor.obj x)).hom ≫
        (pull g'.left).map (isoP (F := Q) f' x).hom) ≫
        ((pull g'.left).map (isoP (F := Q) f' x).inv ≫
        (isoP (F := Q) g' ((Q.map f).toFunctor.obj x)).inv) =
        (inclFibre (F := Q) c.as.unop.left c.as.unop.hom).map
          ((Q.mapComp f g).hom.toNatTrans.app x) := by
      rw [Category.assoc, Category.assoc, ← CategoryTheory.Functor.map_comp_assoc,
        Iso.hom_inv_id, CategoryTheory.Functor.map_id, Category.id_comp,
        Iso.hom_inv_id, Category.comp_id]
    rw [hcancel]
    erw [cartesianLift_comp_cartesianLift (G := Q) g' f' (g' ≫ f') rfl]
    change (ι Q c.as.unop).map ((Q.mapComp f g).hom.toNatTrans.app x) ≫ _ = _
    rw [ι_map_comp_cgHom]
    fapply Pseudofunctor.CoGrothendieck.Hom.ext
    · rfl
    · erw [eqToHom_refl, Category.comp_id, Pseudofunctor.mapComp'_eq_mapComp]
      exact Cat.Hom.hom_inv_id_toNatTrans_app (Q.mapComp f g) x
  exact hL.trans hR.symm

set_option backward.isDefEq.respectTransparency false in
private def canonicalSliceInclusionApp
    (Q : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{w, 1})
    (t : LocallyDiscrete (Over S)ᵒᵖ) :
    Q.obj t ⟶ ((Over.forget S).op.toPseudofunctor.comp (sliceExtension Q)).obj t :=
  (inclFibre (F := Q) t.as.unop.left t.as.unop.hom).toCatHom

set_option backward.isDefEq.respectTransparency false in
private def canonicalSliceInclusionNat
    (Q : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{w, 1})
    {a b : LocallyDiscrete (Over S)ᵒᵖ} (f : a ⟶ b) :
    Q.map f ≫ canonicalSliceInclusionApp Q b ≅
      canonicalSliceInclusionApp Q a ≫
        ((Over.forget S).op.toPseudofunctor.comp (sliceExtension Q)).map f :=
  Cat.Hom.isoMk (NatIso.ofComponents
    (fun q => isoP (F := Q) f.as.unop q)
    (fun u => (isoP_hom_inducedPull_inclMap (F := Q) f.as.unop u).symm))

set_option backward.isDefEq.respectTransparency false in
private lemma canonicalSliceInclusion_naturality_id_app
    (Q : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{w, 1})
    (a : LocallyDiscrete (Over S)ᵒᵖ) (x : Q.obj a) :
    (canonicalSliceInclusionNat Q (𝟙 a)).hom.toNatTrans.app x ≫
        (((Over.forget S).op.toPseudofunctor.comp (sliceExtension Q)).mapId a).hom.toNatTrans.app
          ((canonicalSliceInclusionApp Q a).toFunctor.obj x) =
      (canonicalSliceInclusionApp Q a).toFunctor.map ((Q.mapId a).hom.toNatTrans.app x) := by
  have hmapId : (((Over.forget S).op.toPseudofunctor.comp (sliceExtension Q)).mapId a).hom.toNatTrans.app
      ((canonicalSliceInclusionApp Q a).toFunctor.obj x) =
      (pullIdApp (F := Q) (SliceExtension.mk a.as.unop.hom x)).hom := by
    have hp : ((Over.forget S).op.toPseudofunctor.mapId a).hom =
        𝟙 ((Over.forget S).op.toPseudofunctor.map (𝟙 a)) := rfl
    simp only [Pseudofunctor.comp_mapId, Iso.trans_hom, PrelaxFunctor.map₂Iso_hom, hp,
      PrelaxFunctor.map₂_id, Cat.Hom₂.comp_app, Cat.Hom₂.id_app]
    exact Category.id_comp _
  rw [hmapId]
  apply SliceExtension.hom_ext
  have hL : ((isoP (F := Q) (𝟙 a.as.unop) x).hom ≫
      (pullIdApp (F := Q) (SliceExtension.mk a.as.unop.hom x)).hom).1 =
      cartesianLift x (𝟙 a.as.unop) := by
    erw [SliceExtension.comp_val, pullIdApp_hom_val]
    exact isoP_hom_fac (F := Q) (𝟙 a.as.unop) x
  have hR : ((inclFibre (F := Q) a.as.unop.left a.as.unop.hom).map
      ((Q.mapId a).hom.toNatTrans.app x)).1 =
      cartesianLift x (𝟙 a.as.unop) := by
    change (ι Q a.as.unop).map ((Q.mapId a).hom.toNatTrans.app x) = _
    fapply Pseudofunctor.CoGrothendieck.Hom.ext
    · rfl
    · erw [eqToHom_refl, Category.comp_id]
      exact Cat.Hom.hom_inv_id_toNatTrans_app (Q.mapId a) x
  exact hL.trans hR.symm

set_option backward.isDefEq.respectTransparency false in
private lemma canonicalSliceInclusion_naturality_comp_app_eq
    (Q : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{w, 1})
    {a b c : LocallyDiscrete (Over S)ᵒᵖ} (f : a ⟶ b) (g : b ⟶ c) (x : Q.obj a) :
    (canonicalSliceInclusionNat Q (f ≫ g)).hom.toNatTrans.app x ≫
        (((Over.forget S).op.toPseudofunctor.comp (sliceExtension Q)).mapComp f g).hom.toNatTrans.app
          ((canonicalSliceInclusionApp Q a).toFunctor.obj x) =
      (canonicalSliceInclusionApp Q c).toFunctor.map ((Q.mapComp f g).hom.toNatTrans.app x) ≫
        (canonicalSliceInclusionNat Q g).hom.toNatTrans.app ((Q.map f).toFunctor.obj x) ≫
        (((Over.forget S).op.toPseudofunctor.comp (sliceExtension Q)).map g).toFunctor.map
          ((canonicalSliceInclusionNat Q f).hom.toNatTrans.app x) := by
  have hmapComp : (((Over.forget S).op.toPseudofunctor.comp (sliceExtension Q)).mapComp f g).hom.toNatTrans.app
      ((canonicalSliceInclusionApp Q a).toFunctor.obj x) =
      (pullCompComponent (F := Q) f.as.unop.left g.as.unop.left
        (SliceExtension.mk a.as.unop.hom x)).hom := by
    have hp : ((Over.forget S).op.toPseudofunctor.mapComp f g).hom =
        𝟙 ((Over.forget S).op.toPseudofunctor.map (f ≫ g)) := rfl
    simp only [Pseudofunctor.comp_mapComp, Iso.trans_hom, PrelaxFunctor.map₂Iso_hom, hp,
      PrelaxFunctor.map₂_id, Cat.Hom₂.comp_app, Cat.Hom₂.id_app,
      sliceExtension, LocallyDiscrete.mkPseudofunctor_mapComp, Cat.Hom.isoMk_hom,
      NatTrans.toCatHom₂_toNatTrans, SliceExtension.pullComp_hom_app,
      Category.id_comp, Category.comp_id]
    exact Category.id_comp _
  rw [hmapComp]
  change (isoP (F := Q) (f ≫ g).as.unop x).hom ≫
      (pullCompComponent (F := Q) f.as.unop.left g.as.unop.left
        (SliceExtension.mk a.as.unop.hom x)).hom =
    (inclFibre (F := Q) c.as.unop.left c.as.unop.hom).map
        ((Q.mapComp f g).hom.toNatTrans.app x) ≫
      (isoP (F := Q) g.as.unop ((Q.map f).toFunctor.obj x)).hom ≫
      (pull g.as.unop.left).map (isoP (F := Q) f.as.unop x).hom
  exact canonicalSliceInclusion_naturality_comp_app Q f g x

/-- The canonical strong transformation from a pseudofunctor `Q` on `Scheme / S` to the restriction
of its slice extension `sliceExtension Q`, sending `x` over `(T, g)` to `(g, x)` with naturality
given by `isoP`. -/
private def canonicalSliceInclusion
    (Q : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{w, 1}) :
    Q ⟶ (Over.forget S).op.toPseudofunctor.comp (sliceExtension Q) where
  app := canonicalSliceInclusionApp Q
  naturality := canonicalSliceInclusionNat Q
  naturality_naturality {a b f g} η := by
    obtain rfl : f = g := LocallyDiscrete.eq_of_hom η
    obtain rfl : η = 𝟙 _ := Subsingleton.elim _ _
    apply Cat.Hom₂.ext
    ext x
    simp only [PrelaxFunctor.map₂_id, Cat.Hom₂.comp_app, Cat.whiskerLeft_app,
      Cat.whiskerRight_app, Cat.Hom₂.id_app]
    erw [CategoryTheory.Functor.map_id, Category.id_comp, Category.comp_id]
  naturality_id a :=
    cat_strongTrans_naturality_id_of_app Q
      ((Over.forget S).op.toPseudofunctor.comp (sliceExtension Q))
      (canonicalSliceInclusionApp Q) (canonicalSliceInclusionNat Q) a
      (canonicalSliceInclusion_naturality_id_app Q a)
  naturality_comp {a b c} f g :=
    cat_strongTrans_naturality_comp_of_app Q
      ((Over.forget S).op.toPseudofunctor.comp (sliceExtension Q))
      (canonicalSliceInclusionApp Q) (canonicalSliceInclusionNat Q) f g
      (canonicalSliceInclusion_naturality_comp_app_eq Q f g)

set_option backward.isDefEq.respectTransparency false in
/-- `canonicalSliceInclusion Q` satisfies `IsSliceInclusion`. -/
private lemma canonicalSliceInclusion_isSliceInclusion
    (Q : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{w, 1}) :
    IsSliceInclusion.{1, 0, w, 1} Q (canonicalSliceInclusion Q) := by
  refine ⟨fun _ => rfl, ?_⟩
  intro T T' c c' f q
  dsimp only
  erw [eqToHom_refl, Category.id_comp, eqToHom_refl, CategoryTheory.Functor.map_id, Category.comp_id]
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- Any strong transformation satisfying `IsSliceInclusion` is canonically isomorphic to
`canonicalSliceInclusion`. -/
private def isoCanonicalSliceInclusion
    {Q : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{w, 1}}
    {i : Q ⟶ (Over.forget S).op.toPseudofunctor.comp (sliceExtension Q)}
    (hi : IsSliceInclusion.{1, 0, w, 1} Q i) :
    i ≅ canonicalSliceInclusion Q :=
  Pseudofunctor.StrongTrans.isoMk
    (fun t => Cat.Hom.isoMk (eqToIso (hi.choose t.as.unop)))
    (by
      intro a b f
      apply Cat.Hom₂.ext
      ext x
      have hspec := hi.choose_spec (c := a.as.unop.hom) (c' := b.as.unop.hom) f.as.unop x
      have heq : ∀ {A B : Type 1} [Category.{w} A] [Category.{w} B] {F₁ F₂ : A ⥤ B} (h : F₁ = F₂) (z : A),
          (eqToIso h).hom.app z = eqToHom (congrArg (fun F => F.obj z) h) := by
        rintro _ _ _ _ _ _ rfl _; rfl
      have hcalc : (i.naturality f).hom.toNatTrans.app x ≫
            ((sliceExtension Q).map f.as.unop.left.op.toLoc).toFunctor.map
              ((eqToIso (hi.choose a.as.unop)).hom.app x) =
          (eqToIso (hi.choose b.as.unop)).hom.app ((Q.map f).toFunctor.obj x) ≫
            (isoP (F := Q) f.as.unop x).hom := by
        rw [heq (hi.choose a.as.unop) x, heq (hi.choose b.as.unop) ((Q.map f).toFunctor.obj x)]
        erw [hspec]
        rw [Category.assoc, Category.assoc, ← CategoryTheory.Functor.map_comp,
          eqToHom_trans, eqToHom_refl, CategoryTheory.Functor.map_id, Category.comp_id]
      exact hcalc.symm)

/-- Every slice pseudofunctor has a canonical slice inclusion. -/
theorem exists_isSliceInclusion (Q : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{w, 1}) :
    ∃ i : Q ⟶ (Over.forget S).op.toPseudofunctor.comp (sliceExtension Q),
      IsSliceInclusion.{1, 0, w, 1} Q i :=
  ⟨canonicalSliceInclusion Q, canonicalSliceInclusion_isSliceInclusion Q⟩

end CanonicalSliceInclusion

section SliceExtensionMapDown

variable {C : Type 1} [Category.{0} C] {S : C}
  {Q₁ : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{1, 1}}
  {Q₂ : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{0, 1}}

universe w v u

set_option backward.isDefEq.respectTransparency false in
/-- The functor on Grothendieck constructions induced by forgetting the universe lift of
morphisms in the fibres: identity on base objects, base morphisms, and fibre objects,
`ULift.down` on fibre morphisms. -/
private def coGrothendieckDownCompULift {𝒮 : Type u} [Category.{v} 𝒮]
    (F : LocallyDiscrete 𝒮ᵒᵖ ⥤ᵖ Cat.{v, u}) :
    ∫ᶜ (F.comp catULift.{w}) ⥤ ∫ᶜ F where
  obj X := ⟨X.base, X.fiber⟩
  map {X Y} φ := Pseudofunctor.CoGrothendieck.Hom.mk φ.base φ.fiber.down
  map_id X := by
    fapply Pseudofunctor.CoGrothendieck.Hom.ext
    · rfl
    · erw [eqToHom_refl, Category.comp_id]
      simp [Pseudofunctor.comp_mapId, catULift, StrictPseudofunctor.mk'',
        NatTrans.toCatHom₂_toNatTrans, CategoryTheory.Functor.whiskerLeft_app,
        CategoryTheory.Functor.whiskerRight_app]
      rfl
  map_comp {X Y Z} φ ψ := by
    fapply Pseudofunctor.CoGrothendieck.Hom.ext
    · rfl
    · erw [eqToHom_refl, Category.comp_id]
      simp [Pseudofunctor.comp_mapComp, catULift, StrictPseudofunctor.mk'',
        NatTrans.toCatHom₂_toNatTrans, CategoryTheory.Functor.whiskerLeft_app,
        CategoryTheory.Functor.whiskerRight_app]
      rfl

set_option backward.isDefEq.respectTransparency false in
/-- The functor on Grothendieck constructions induced by a strong transformation
`η : Q₁ ⟶ Q₂.comp catULift.{1}`: Mathlib's `CoGrothendieck.map` followed by forgetting
the universe lift of fibre morphisms. -/
private def sliceExtensionCoGrothMap (η : Q₁ ⟶ Q₂.comp catULift.{1}) : ∫ᶜ Q₁ ⥤ ∫ᶜ Q₂ :=
  Pseudofunctor.CoGrothendieck.map η ⋙ coGrothendieckDownCompULift Q₂

set_option backward.isDefEq.respectTransparency false in
/-- Fibrewise functor on strict fibres of `totalProj` induced by `η : Q₁ ⟶ Q₂.comp catULift.{1}`. -/
private def sliceExtensionFiberMap (η : Q₁ ⟶ Q₂.comp catULift.{1}) (T : C) :
    (totalProj Q₁).Fiber T ⥤ (totalProj Q₂).Fiber T :=
  CategoryTheory.Functor.Fiber.inducedFunctor
    (p := totalProj Q₂) (S := T)
    (F := CategoryTheory.Functor.Fiber.fiberInclusion (p := totalProj Q₁) (S := T) ⋙
        sliceExtensionCoGrothMap η)
    (by
      refine CategoryTheory.Functor.ext ?_ ?_
      · intro a
        exact a.2
      · intro X Y f
        exact IsHomLift.fac' (totalProj Q₁) (𝟙 T) f.1)

set_option backward.isDefEq.respectTransparency false in
/-- The fibrewise naturality isomorphism of `sliceExtensionFiberMap η` along `f : T' ⟶ T`. -/
private def sliceExtensionFiberMapNat (η : Q₁ ⟶ Q₂.comp catULift.{1})
    {T T' : C} (f : T' ⟶ T) :
    ∀ (a : (totalProj Q₁).Fiber T),
      (sliceExtensionFiberMap η T').obj ((pull f).obj a) ≅
        (pull f).obj ((sliceExtensionFiberMap η T).obj a)
  | ⟨⟨⟨_, ⟨⟨⟩⟩, g⟩, x⟩, rfl⟩ =>
    let f' : Over.mk (f ≫ g) ⟶ Over.mk g := Over.homMk f rfl
    let eFib : @Iso (Q₂.obj ⟨op (Over.mk (f ≫ g))⟩) _
        ((η.app ⟨op (Over.mk (f ≫ g))⟩).toFunctor.obj ((Q₁.map f'.op.toLoc).toFunctor.obj x))
        ((Q₂.map f'.op.toLoc).toFunctor.obj ((η.app ⟨op (Over.mk g)⟩).toFunctor.obj x)) :=
      { hom := ((η.naturality f'.op.toLoc).hom.toNatTrans.app x).down
        inv := ((η.naturality f'.op.toLoc).inv.toNatTrans.app x).down
        hom_inv_id := congrArg ULift.down (Cat.Hom.hom_inv_id_toNatTrans_app (η.naturality f'.op.toLoc) x)
        inv_hom_id := congrArg ULift.down (Cat.Hom.inv_hom_id_toNatTrans_app (η.naturality f'.op.toLoc) x) }
    (inclFibre (F := Q₂) T' (f ≫ g)).mapIso eFib

set_option backward.isDefEq.respectTransparency false in
/-- Factorization of `sliceExtensionFiberMapNat` through the chosen Cartesian lifts on
strict-fibre representatives `SliceExtension.mk g x`. -/
private lemma sliceExtensionFiberMapNat_fac_mk (η : Q₁ ⟶ Q₂.comp catULift.{1})
    {T T' : C} (f : T' ⟶ T) (g : T ⟶ S) (x : Q₁.obj ⟨op (Over.mk g)⟩) :
    let f' : Over.mk (f ≫ g) ⟶ Over.mk g := Over.homMk f rfl
    let y : Q₂.obj ⟨op (Over.mk g)⟩ := (η.app ⟨op (Over.mk g)⟩).toFunctor.obj x
    (sliceExtensionFiberMapNat η f (SliceExtension.mk g x)).hom.1 ≫
        cartesianLift y f' =
      (sliceExtensionCoGrothMap η).map (cartesianLift x f') := by
  let f' : Over.mk (f ≫ g) ⟶ Over.mk g := Over.homMk f rfl
  let y : Q₂.obj ⟨op (Over.mk g)⟩ := (η.app ⟨op (Over.mk g)⟩).toFunctor.obj x
  change (ι Q₂ (Over.mk (f ≫ g))).map (((η.naturality f'.op.toLoc).hom.toNatTrans.app x).down) ≫
      cartesianLift y f' =
    (sliceExtensionCoGrothMap η).map (cartesianLift x f')
  erw [ι_map_comp_cartesianLift (G := Q₂) f' (((η.naturality f'.op.toLoc).hom.toNatTrans.app x).down)]
  fapply Pseudofunctor.CoGrothendieck.Hom.ext
  · rfl
  · erw [eqToHom_refl, Category.comp_id]
    change (((η.naturality f'.op.toLoc).hom.toNatTrans.app x).down) =
      (((η.app ⟨op (Over.mk (f ≫ g))⟩).toFunctor.map (𝟙 _) ≫
        (η.naturality f'.op.toLoc).hom.toNatTrans.app x).down)
    rw [CategoryTheory.Functor.map_id, Category.id_comp]

private def fiber_rec (Q : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{w, 1}) {T : C}
    {P : (totalProj Q).Fiber T → Sort*}
    (h : ∀ (g : T ⟶ S) (x : Q.obj ⟨op (Over.mk g)⟩), P (SliceExtension.mk g x))
    (a : (totalProj Q).Fiber T) : P a := by
  rcases a with ⟨⟨⟨T', ⟨⟨⟩⟩, g⟩, x⟩, hT⟩
  change T' = T at hT
  subst hT
  exact h g x

set_option backward.isDefEq.respectTransparency false in
private lemma sliceExtensionFiberMapNat_naturality (η : Q₁ ⟶ Q₂.comp catULift.{1})
    {T T' : C} (f : T' ⟶ T) {a b : (totalProj Q₁).Fiber T} (φ : a ⟶ b) :
    (sliceExtensionFiberMap η T').map ((pull f).map φ) ≫
        (sliceExtensionFiberMapNat η f b).hom =
      (sliceExtensionFiberMapNat η f a).hom ≫
        (pull f).map ((sliceExtensionFiberMap η T).map φ) := by
  induction a using fiber_rec with
  | h ga xa =>
    induction b using fiber_rec with
    | h gb xb =>
      let fb : Over.mk (f ≫ gb) ⟶ Over.mk gb := Over.homMk f rfl
      let yb : Q₂.obj ⟨op (Over.mk gb)⟩ := (η.app ⟨op (Over.mk gb)⟩).toFunctor.obj xb
      have _ : CategoryTheory.Functor.IsStronglyCartesian (totalProj Q₂) f
          (cartesianLift yb fb) :=
        cartesianLift_isStronglyCartesian (F := Q₂) fb yb
      refine SliceExtension.ext_of_cart f (cartesianLift yb fb) ?_
      have h1 := sliceExtensionFiberMapNat_fac_mk η f gb xb
      have h2 := sliceExtensionFiberMapNat_fac_mk η f ga xa
      have h3 := pullMap_fac (F := Q₁) f φ
      have h4 := pullMap_fac (F := Q₂) f ((sliceExtensionFiberMap η T).map φ)
      change ((sliceExtensionCoGrothMap η).map ((pull f).map φ).1 ≫
          (sliceExtensionFiberMapNat η f (SliceExtension.mk gb xb)).hom.1) ≫ cartesianLift yb fb =
        ((sliceExtensionFiberMapNat η f (SliceExtension.mk ga xa)).hom.1 ≫
          ((pull f).map ((sliceExtensionFiberMap η T).map φ)).1) ≫ cartesianLift yb fb
      rw [Category.assoc, h1, ← CategoryTheory.Functor.map_comp]
      erw [h3]
      rw [CategoryTheory.Functor.map_comp, Category.assoc]
      erw [h4]
      rw [← Category.assoc]
      erw [h2]
      rfl

set_option backward.isDefEq.respectTransparency false in
private def sliceExtensionMapDownApp (η : Q₁ ⟶ Q₂.comp catULift.{1})
    (b : LocallyDiscrete Cᵒᵖ) :
    (sliceExtension Q₁).obj b ⟶ ((sliceExtension Q₂).comp catULift.{1}).obj b :=
  (sliceExtensionFiberMap η b.as.unop ⋙ ULiftHom.up).toCatHom

set_option backward.isDefEq.respectTransparency false in
private def sliceExtensionMapDownNat (η : Q₁ ⟶ Q₂.comp catULift.{1})
    {a b : LocallyDiscrete Cᵒᵖ} (f : a ⟶ b) :
    (sliceExtension Q₁).map f ≫ sliceExtensionMapDownApp η b ≅
      sliceExtensionMapDownApp η a ≫ ((sliceExtension Q₂).comp catULift.{1}).map f :=
  Cat.Hom.isoMk (NatIso.ofComponents
    (fun x => ULiftHom.up.mapIso (sliceExtensionFiberMapNat η f.as.unop x))
    (fun φ => congrArg ULift.up (sliceExtensionFiberMapNat_naturality η f.as.unop φ)))

set_option backward.isDefEq.respectTransparency false in
private lemma sliceExtensionMapDown_naturality_id_app (η : Q₁ ⟶ Q₂.comp catULift.{1})
    (a : LocallyDiscrete Cᵒᵖ) (x : (sliceExtension Q₁).obj a) :
    (sliceExtensionMapDownNat η (𝟙 a)).hom.toNatTrans.app x ≫
        (((sliceExtension Q₂).comp catULift.{1}).mapId a).hom.toNatTrans.app
          ((sliceExtensionMapDownApp η a).toFunctor.obj x) =
      (sliceExtensionMapDownApp η a).toFunctor.map
        (((sliceExtension Q₁).mapId a).hom.toNatTrans.app x) := by
  apply ULift.ext
  rcases a with ⟨⟨T⟩⟩
  change (totalProj Q₁).Fiber T at x
  induction x using fiber_rec with
  | h g x =>
    have hmapId : ((((sliceExtension Q₂).comp catULift.{1}).mapId ⟨op T⟩).hom.toNatTrans.app
        ((sliceExtensionMapDownApp η ⟨op T⟩).toFunctor.obj (SliceExtension.mk g x))).down =
        (pullIdApp (F := Q₂) ((sliceExtensionFiberMap η T).obj (SliceExtension.mk g x))).hom := by
      simp only [Pseudofunctor.comp_mapId, Iso.trans_hom, PrelaxFunctor.map₂Iso_hom,
        catULift, StrictPseudofunctor.mk'', eqToIso.hom, eqToHom_refl,
        NatTrans.toCatHom₂_toNatTrans, Cat.Hom₂.comp_app,
        CategoryTheory.Functor.whiskerLeft_app, CategoryTheory.Functor.whiskerRight_app,
        CategoryTheory.Functor.toCatHom_toFunctor]
      exact Category.comp_id _
    change (sliceExtensionFiberMapNat η (𝟙 T) (SliceExtension.mk g x)).hom ≫
        ((((sliceExtension Q₂).comp catULift.{1}).mapId ⟨op T⟩).hom.toNatTrans.app
          ((sliceExtensionMapDownApp η ⟨op T⟩).toFunctor.obj (SliceExtension.mk g x))).down =
      (sliceExtensionFiberMap η T).map (pullIdApp (F := Q₁) (SliceExtension.mk g x)).hom
    rw [hmapId]
    apply SliceExtension.hom_ext
    change (sliceExtensionFiberMapNat η (𝟙 T) (SliceExtension.mk g x)).hom.1 ≫
        (pullIdApp (F := Q₂) ((sliceExtensionFiberMap η T).obj (SliceExtension.mk g x))).hom.1 =
      (sliceExtensionCoGrothMap η).map (pullIdApp (F := Q₁) (SliceExtension.mk g x)).hom.1
    rw [pullIdApp_hom_val, pullIdApp_hom_val]
    exact sliceExtensionFiberMapNat_fac_mk η (𝟙 T) g x

set_option backward.isDefEq.respectTransparency false in
private lemma sliceExtensionFiberMapNat_comp (η : Q₁ ⟶ Q₂.comp catULift.{1})
    {Ta Tb Tc : C} (f' : Tb ⟶ Ta) (g' : Tc ⟶ Tb) (gx : Ta ⟶ S)
    (x : Q₁.obj ⟨op (Over.mk gx)⟩) :
    (sliceExtensionFiberMapNat η (g' ≫ f') (SliceExtension.mk gx x)).hom ≫
        (pullCompComponent (F := Q₂) f' g'
          ((sliceExtensionFiberMap η Ta).obj (SliceExtension.mk gx x))).hom =
      (sliceExtensionFiberMap η Tc).map
          (pullCompComponent (F := Q₁) f' g' (SliceExtension.mk gx x)).hom ≫
        (sliceExtensionFiberMapNat η g' ((pull f').obj (SliceExtension.mk gx x))).hom ≫
        (pull g').map (sliceExtensionFiberMapNat η f' (SliceExtension.mk gx x)).hom := by
  let y : Q₂.obj ⟨op (Over.mk gx)⟩ := (η.app ⟨op (Over.mk gx)⟩).toFunctor.obj x
  let fy : Over.mk (f' ≫ gx) ⟶ Over.mk gx := Over.homMk f' rfl
  let gy : Over.mk (g' ≫ f' ≫ gx) ⟶ Over.mk (f' ≫ gx) := Over.homMk g' rfl
  let y1 : Q₂.obj ⟨op (Over.mk (f' ≫ gx))⟩ := (Q₂.map fy.op.toLoc).toFunctor.obj y
  have _ : CategoryTheory.Functor.IsStronglyCartesian (totalProj Q₂) (g' ≫ f')
      (cartesianLift (F := Q₂) y1 gy ≫ cartesianLift (F := Q₂) y fy) :=
    cart_comp_isStronglyCartesian (F := Q₂) f' g' (SliceExtension.mk gx y)
  refine SliceExtension.ext_of_cart (g' ≫ f')
    (cartesianLift (F := Q₂) y1 gy ≫ cartesianLift (F := Q₂) y fy) ?_
  have hL : ((sliceExtensionFiberMapNat η (g' ≫ f') (SliceExtension.mk gx x)).hom ≫
      (pullCompComponent (F := Q₂) f' g' (SliceExtension.mk gx y)).hom).1 ≫
      (cartesianLift (F := Q₂) y1 gy ≫ cartesianLift (F := Q₂) y fy) =
      (sliceExtensionCoGrothMap η).map
        (cartesianLift x (Over.homMk (g' ≫ f') rfl : Over.mk ((g' ≫ f') ≫ gx) ⟶ Over.mk gx)) := by
    rw [SliceExtension.comp_val, Category.assoc]
    erw [pullCompComponent_hom_fac (F := Q₂) f' g' (SliceExtension.mk gx y)]
    exact sliceExtensionFiberMapNat_fac_mk η (g' ≫ f') gx x
  have hR : ((sliceExtensionFiberMap η Tc).map
        (pullCompComponent (F := Q₁) f' g' (SliceExtension.mk gx x)).hom ≫
      (sliceExtensionFiberMapNat η g' ((pull f').obj (SliceExtension.mk gx x))).hom ≫
      (pull g').map (sliceExtensionFiberMapNat η f' (SliceExtension.mk gx x)).hom).1 ≫
      (cartesianLift (F := Q₂) y1 gy ≫ cartesianLift (F := Q₂) y fy) =
      (sliceExtensionCoGrothMap η).map
        (cartesianLift x (Over.homMk (g' ≫ f') rfl : Over.mk ((g' ≫ f') ≫ gx) ⟶ Over.mk gx)) := by
    let x1 : Q₁.obj ⟨op (Over.mk (f' ≫ gx))⟩ := (Q₁.map fy.op.toLoc).toFunctor.obj x
    let y1' : Q₂.obj ⟨op (Over.mk (f' ≫ gx))⟩ := (η.app ⟨op (Over.mk (f' ≫ gx))⟩).toFunctor.obj x1
    let p1 := ((sliceExtensionFiberMap η Tc).map
      (pullCompComponent (F := Q₁) f' g' (SliceExtension.mk gx x)).hom).1
    let p2 := (sliceExtensionFiberMapNat η g' ((pull f').obj (SliceExtension.mk gx x))).hom.1
    let p3 := ((pull g').map (sliceExtensionFiberMapNat η f' (SliceExtension.mk gx x)).hom).1
    have hp3 : p3 ≫ cartesianLift (F := Q₂) y1 gy =
        cartesianLift (F := Q₂) y1' gy ≫
          (sliceExtensionFiberMapNat η f' (SliceExtension.mk gx x)).hom.1 :=
      pullMap_fac (F := Q₂) g' (sliceExtensionFiberMapNat η f' (SliceExtension.mk gx x)).hom
    have hf1 : (sliceExtensionFiberMapNat η f' (SliceExtension.mk gx x)).hom.1 ≫
        cartesianLift (F := Q₂) y fy = (sliceExtensionCoGrothMap η).map (cartesianLift x fy) :=
      sliceExtensionFiberMapNat_fac_mk η f' gx x
    have hg1 : p2 ≫ cartesianLift (F := Q₂) y1' gy =
        (sliceExtensionCoGrothMap η).map (cartesianLift x1 gy) :=
      sliceExtensionFiberMapNat_fac_mk η g' (f' ≫ gx) x1
    have hcomp1 : (pullCompComponent (F := Q₁) f' g' (SliceExtension.mk gx x)).hom.1 ≫
        (cartesianLift x1 gy ≫ cartesianLift x fy) =
        cartesianLift x (Over.homMk (g' ≫ f') rfl : Over.mk ((g' ≫ f') ≫ gx) ⟶ Over.mk gx) :=
      pullCompComponent_hom_fac (F := Q₁) f' g' (SliceExtension.mk gx x)
    calc (p1 ≫ p2 ≫ p3) ≫ (cartesianLift (F := Q₂) y1 gy ≫ cartesianLift (F := Q₂) y fy)
        = p1 ≫ p2 ≫ (p3 ≫ cartesianLift (F := Q₂) y1 gy) ≫ cartesianLift (F := Q₂) y fy := by
            simp only [Category.assoc]
      _ = p1 ≫ p2 ≫ (cartesianLift (F := Q₂) y1' gy ≫
            (sliceExtensionFiberMapNat η f' (SliceExtension.mk gx x)).hom.1) ≫
            cartesianLift (F := Q₂) y fy := by rw [hp3]
      _ = p1 ≫ (p2 ≫ cartesianLift (F := Q₂) y1' gy) ≫
            ((sliceExtensionFiberMapNat η f' (SliceExtension.mk gx x)).hom.1 ≫
              cartesianLift (F := Q₂) y fy) := by simp only [Category.assoc]
      _ = (sliceExtensionCoGrothMap η).map
            (pullCompComponent (F := Q₁) f' g' (SliceExtension.mk gx x)).hom.1 ≫
          (sliceExtensionCoGrothMap η).map (cartesianLift x1 gy) ≫
          (sliceExtensionCoGrothMap η).map (cartesianLift x fy) := by
            rw [hg1, hf1]; rfl
      _ = (sliceExtensionCoGrothMap η).map
            ((pullCompComponent (F := Q₁) f' g' (SliceExtension.mk gx x)).hom.1 ≫
              (cartesianLift x1 gy ≫ cartesianLift x fy)) := by
            rw [← CategoryTheory.Functor.map_comp, ← CategoryTheory.Functor.map_comp]
      _ = _ := congrArg (sliceExtensionCoGrothMap η).map hcomp1
  exact hL.trans hR.symm

private lemma sliceExtensionMapDown_naturality_comp_app (η : Q₁ ⟶ Q₂.comp catULift.{1})
    {a b c : LocallyDiscrete Cᵒᵖ} (f : a ⟶ b) (g : b ⟶ c)
    (x : (sliceExtension Q₁).obj a) :
    (sliceExtensionMapDownNat η (f ≫ g)).hom.toNatTrans.app x ≫
        (((sliceExtension Q₂).comp catULift.{1}).mapComp f g).hom.toNatTrans.app
          ((sliceExtensionMapDownApp η a).toFunctor.obj x) =
      (sliceExtensionMapDownApp η c).toFunctor.map
          (((sliceExtension Q₁).mapComp f g).hom.toNatTrans.app x) ≫
        (sliceExtensionMapDownNat η g).hom.toNatTrans.app
          (((sliceExtension Q₁).map f).toFunctor.obj x) ≫
        (((sliceExtension Q₂).comp catULift.{1}).map g).toFunctor.map
          ((sliceExtensionMapDownNat η f).hom.toNatTrans.app x) := by
  apply ULift.ext
  rw [catULift_comp_down (sliceExtension Q₂) c, catULift_comp_down (sliceExtension Q₂) c,
    catULift_comp_down (sliceExtension Q₂) c]
  rcases a with ⟨⟨Ta⟩⟩
  rcases b with ⟨⟨Tb⟩⟩
  rcases c with ⟨⟨Tc⟩⟩
  change (totalProj Q₁).Fiber Ta at x
  induction x using fiber_rec with
  | h gx x =>
    let f' : Tb ⟶ Ta := f.as.unop
    let g' : Tc ⟶ Tb := g.as.unop
    have hL1 : ((sliceExtensionMapDownNat η (f ≫ g)).hom.toNatTrans.app (SliceExtension.mk gx x)).down =
        (sliceExtensionFiberMapNat η (g' ≫ f') (SliceExtension.mk gx x)).hom := rfl
    have hmapComp_inner : ((sliceExtension Q₂).mapComp f g).hom.toNatTrans.app
        ((sliceExtensionFiberMap η Ta).obj (SliceExtension.mk gx x)) =
        (pullCompComponent (F := Q₂) f' g'
          ((sliceExtensionFiberMap η Ta).obj (SliceExtension.mk gx x))).hom := by
      simp only [sliceExtension, LocallyDiscrete.mkPseudofunctor_mapComp, Cat.Hom.isoMk_hom,
        NatTrans.toCatHom₂_toNatTrans, SliceExtension.pullComp_hom_app]
      rfl
    have hmapComp : ((((sliceExtension Q₂).comp catULift.{1}).mapComp f g).hom.toNatTrans.app
        ((sliceExtensionMapDownApp η ⟨op Ta⟩).toFunctor.obj (SliceExtension.mk gx x))).down =
        (pullCompComponent (F := Q₂) f' g'
          ((sliceExtensionFiberMap η Ta).obj (SliceExtension.mk gx x))).hom := by
      erw [Pseudofunctor.comp_mapComp]
      change ((sliceExtension Q₂).mapComp f g).hom.toNatTrans.app
          ((sliceExtensionFiberMap η Ta).obj (SliceExtension.mk gx x)) ≫ 𝟙 _ = _
      rw [Category.comp_id]
      exact hmapComp_inner
    have hR1_inner : ((sliceExtension Q₁).mapComp f g).hom.toNatTrans.app (SliceExtension.mk gx x) =
        (pullCompComponent (F := Q₁) f' g' (SliceExtension.mk gx x)).hom := by
      simp only [sliceExtension, LocallyDiscrete.mkPseudofunctor_mapComp, Cat.Hom.isoMk_hom,
        NatTrans.toCatHom₂_toNatTrans, SliceExtension.pullComp_hom_app]
      rfl
    have hR1 : ((sliceExtensionMapDownApp η ⟨op Tc⟩).toFunctor.map
          (((sliceExtension Q₁).mapComp f g).hom.toNatTrans.app (SliceExtension.mk gx x))).down =
        (sliceExtensionFiberMap η Tc).map
          (pullCompComponent (F := Q₁) f' g' (SliceExtension.mk gx x)).hom :=
      congrArg (fun φ =>
        ((sliceExtensionMapDownApp η ⟨op Tc⟩).toFunctor.map φ).down) hR1_inner
    have hR2 : ((sliceExtensionMapDownNat η g).hom.toNatTrans.app
          (((sliceExtension Q₁).map f).toFunctor.obj (SliceExtension.mk gx x))).down =
        (sliceExtensionFiberMapNat η g' ((pull f').obj (SliceExtension.mk gx x))).hom := rfl
    have hR3 : ((((sliceExtension Q₂).comp catULift.{1}).map g).toFunctor.map
          ((sliceExtensionMapDownNat η f).hom.toNatTrans.app (SliceExtension.mk gx x))).down =
        (pull g').map (sliceExtensionFiberMapNat η f' (SliceExtension.mk gx x)).hom := rfl
    rw [hL1, hmapComp, hR1, hR2, hR3]
    exact sliceExtensionFiberMapNat_comp η f' g' gx x

/-- The strong transformation `sliceExtension Q₁ ⟶ (sliceExtension Q₂).comp catULift.{1}` induced
by a strong transformation `η : Q₁ ⟶ Q₂.comp catULift.{1}`. -/
private def sliceExtensionMapDown (η : Q₁ ⟶ Q₂.comp catULift.{1}) :
    sliceExtension Q₁ ⟶ (sliceExtension Q₂).comp catULift.{1} where
  app := sliceExtensionMapDownApp η
  naturality := sliceExtensionMapDownNat η
  naturality_naturality {a b f g} θ := by
    obtain rfl : f = g := LocallyDiscrete.eq_of_hom θ
    obtain rfl : θ = 𝟙 _ := Subsingleton.elim _ _
    apply Cat.Hom₂.ext
    ext x
    simp only [PrelaxFunctor.map₂_id, Cat.Hom₂.comp_app, Cat.whiskerLeft_app,
      Cat.whiskerRight_app, Cat.Hom₂.id_app]
    erw [CategoryTheory.Functor.map_id, Category.id_comp, Category.comp_id]
  naturality_id a :=
    cat_strongTrans_naturality_id_of_app (sliceExtension Q₁) ((sliceExtension Q₂).comp catULift.{1})
      (sliceExtensionMapDownApp η) (sliceExtensionMapDownNat η) a
      (sliceExtensionMapDown_naturality_id_app η a)
  naturality_comp {a b c} f g :=
    cat_strongTrans_naturality_comp_of_app (sliceExtension Q₁) ((sliceExtension Q₂).comp catULift.{1})
      (sliceExtensionMapDownApp η) (sliceExtensionMapDownNat η) f g
      (sliceExtensionMapDown_naturality_comp_app η f g)

set_option backward.isDefEq.respectTransparency false in
private lemma sliceExtensionCoGrothMap_map_ι (η : Q₁ ⟶ Q₂.comp catULift.{1})
    (U : Over S) {x y : Q₁.obj ⟨op U⟩} (u : x ⟶ y) :
    (sliceExtensionCoGrothMap η).map ((ι Q₁ U).map u) =
      (ι Q₂ U).map (((η.app ⟨op U⟩).toFunctor.map u).down) := by
  fapply Pseudofunctor.CoGrothendieck.Hom.ext
  · rfl
  · erw [eqToHom_refl, Category.comp_id]
    have hid := congrArg (fun τ => (τ.toNatTrans.app y).down) (η.naturality_id ⟨op U⟩)
    have hid' : ((η.naturality (𝟙 ⟨op U⟩)).hom.toNatTrans.app y).down ≫
        (Q₂.mapId ⟨op U⟩).hom.toNatTrans.app ((η.app ⟨op U⟩).toFunctor.obj y) =
        ((η.app ⟨op U⟩).toFunctor.map ((Q₁.mapId ⟨op U⟩).hom.toNatTrans.app y)).down := by
      simp only [Cat.Hom₂.comp_app, Cat.whiskerLeft_app, Cat.whiskerRight_app,
        Cat.leftUnitor_hom_app, Cat.rightUnitor_inv_app, Pseudofunctor.comp_mapId,
        Iso.trans_hom, PrelaxFunctor.map₂Iso_hom, catULift, StrictPseudofunctor.mk'',
        eqToIso.hom, eqToHom_refl, NatTrans.toCatHom₂_toNatTrans,
        CategoryTheory.Functor.whiskerLeft_app, CategoryTheory.Functor.whiskerRight_app,
        CategoryTheory.Functor.toCatHom_toFunctor] at hid
      change ((η.naturality (𝟙 ⟨op U⟩)).hom.toNatTrans.app y).down ≫
          ((Q₂.mapId ⟨op U⟩).hom.toNatTrans.app ((η.app ⟨op U⟩).toFunctor.obj y) ≫ 𝟙 _) =
          ((η.app ⟨op U⟩).toFunctor.map ((Q₁.mapId ⟨op U⟩).hom.toNatTrans.app y)).down ≫
            𝟙 _ ≫ 𝟙 _ at hid
      simpa only [Category.comp_id] using hid
    have hinv : ((η.app ⟨op U⟩).toFunctor.map
          ((Q₁.mapId ⟨op U⟩).inv.toNatTrans.app y)).down ≫
        ((η.app ⟨op U⟩).toFunctor.map
          ((Q₁.mapId ⟨op U⟩).hom.toNatTrans.app y)).down = 𝟙 _ :=
      congrArg ULift.down
        ((CategoryTheory.Functor.map_comp (η.app ⟨op U⟩).toFunctor
          ((Q₁.mapId ⟨op U⟩).inv.toNatTrans.app y)
          ((Q₁.mapId ⟨op U⟩).hom.toNatTrans.app y)).symm.trans
          (by rw [Cat.Hom.inv_hom_id_toNatTrans_app, CategoryTheory.Functor.map_id]; rfl))
    have hstep : ((η.app ⟨op U⟩).toFunctor.map ((Q₁.mapId ⟨op U⟩).inv.toNatTrans.app y)).down ≫
        ((η.naturality (𝟙 ⟨op U⟩)).hom.toNatTrans.app y).down =
        (Q₂.mapId ⟨op U⟩).inv.toNatTrans.app ((η.app ⟨op U⟩).toFunctor.obj y) := by
      calc ((η.app ⟨op U⟩).toFunctor.map ((Q₁.mapId ⟨op U⟩).inv.toNatTrans.app y)).down ≫
            ((η.naturality (𝟙 ⟨op U⟩)).hom.toNatTrans.app y).down
          = (((η.app ⟨op U⟩).toFunctor.map ((Q₁.mapId ⟨op U⟩).inv.toNatTrans.app y)).down ≫
              ((η.naturality (𝟙 ⟨op U⟩)).hom.toNatTrans.app y).down) ≫
            ((Q₂.mapId ⟨op U⟩).hom.toNatTrans.app ((η.app ⟨op U⟩).toFunctor.obj y) ≫
              (Q₂.mapId ⟨op U⟩).inv.toNatTrans.app ((η.app ⟨op U⟩).toFunctor.obj y)) := by
            rw [Cat.Hom.hom_inv_id_toNatTrans_app, Category.comp_id]
        _ = ((η.app ⟨op U⟩).toFunctor.map ((Q₁.mapId ⟨op U⟩).inv.toNatTrans.app y)).down ≫
            (((η.naturality (𝟙 ⟨op U⟩)).hom.toNatTrans.app y).down ≫
              (Q₂.mapId ⟨op U⟩).hom.toNatTrans.app ((η.app ⟨op U⟩).toFunctor.obj y)) ≫
            (Q₂.mapId ⟨op U⟩).inv.toNatTrans.app ((η.app ⟨op U⟩).toFunctor.obj y) := by
            simp only [Category.assoc]
        _ = (((η.app ⟨op U⟩).toFunctor.map ((Q₁.mapId ⟨op U⟩).inv.toNatTrans.app y)).down ≫
              ((η.app ⟨op U⟩).toFunctor.map ((Q₁.mapId ⟨op U⟩).hom.toNatTrans.app y)).down) ≫
            (Q₂.mapId ⟨op U⟩).inv.toNatTrans.app ((η.app ⟨op U⟩).toFunctor.obj y) := by
            rw [hid', Category.assoc]
        _ = _ := by rw [hinv, Category.id_comp]
    change (((η.app ⟨op U⟩).toFunctor.map (u ≫ (Q₁.mapId ⟨op U⟩).inv.toNatTrans.app y) ≫
        (η.naturality (𝟙 ⟨op U⟩)).hom.toNatTrans.app y).down) =
      ((η.app ⟨op U⟩).toFunctor.map u).down ≫
        (Q₂.mapId ⟨op U⟩).inv.toNatTrans.app ((η.app ⟨op U⟩).toFunctor.obj y)
    rw [CategoryTheory.Functor.map_comp]
    exact (Category.assoc _ _ _).trans (congrArg _ hstep)

set_option backward.isDefEq.respectTransparency false in
private lemma sliceExtensionMapDown_inclIso_nat_app (η : Q₁ ⟶ Q₂.comp catULift.{1})
    {a b : LocallyDiscrete (Over S)ᵒᵖ} (f : a ⟶ b) (x : Q₁.obj a) :
    (sliceExtensionFiberMap η b.as.unop.left).map (isoP (F := Q₁) f.as.unop x).hom ≫
        (sliceExtensionFiberMapNat η f.as.unop.left (SliceExtension.mk a.as.unop.hom x)).hom =
      (inclFibre (F := Q₂) b.as.unop.left b.as.unop.hom).map
          (((η.naturality f).hom.toNatTrans.app x).down) ≫
        (isoP (F := Q₂) f.as.unop ((η.app a).toFunctor.obj x)).hom := by
  have hgen : ∀ (Ta Tb : C) (ga : Ta ⟶ S) (gb : Tb ⟶ S) (f' : Tb ⟶ Ta)
      (hf : f' ≫ ga = gb) (x : Q₁.obj ⟨op (Over.mk ga)⟩),
      let fOver : Over.mk gb ⟶ Over.mk ga := Over.homMk f' hf
      (sliceExtensionFiberMap η Tb).map (isoP (F := Q₁) fOver x).hom ≫
          (sliceExtensionFiberMapNat η f' (SliceExtension.mk ga x)).hom =
        (inclFibre (F := Q₂) Tb gb).map
            (((η.naturality fOver.op.toLoc).hom.toNatTrans.app x).down) ≫
          (isoP (F := Q₂) fOver ((η.app ⟨op (Over.mk ga)⟩).toFunctor.obj x)).hom := by
    rintro Ta Tb ga _ f' rfl x
    let fOver : Over.mk (f' ≫ ga) ⟶ Over.mk ga := Over.homMk f' rfl
    let y : Q₂.obj ⟨op (Over.mk ga)⟩ := (η.app ⟨op (Over.mk ga)⟩).toFunctor.obj x
    have _ : CategoryTheory.Functor.IsStronglyCartesian (totalProj Q₂) f'
        (cartesianLift (F := Q₂) y fOver) :=
      cartesianLift_isStronglyCartesian (F := Q₂) fOver y
    refine SliceExtension.ext_of_cart f' (cartesianLift (F := Q₂) y fOver) ?_
    have hL : ((sliceExtensionFiberMap η Tb).map (isoP (F := Q₁) fOver x).hom ≫
          (sliceExtensionFiberMapNat η f' (SliceExtension.mk ga x)).hom).1 ≫
        cartesianLift (F := Q₂) y fOver =
        (sliceExtensionCoGrothMap η).map (cartesianLift (F := Q₁) x fOver) := by
      rw [SliceExtension.comp_val, Category.assoc]
      erw [sliceExtensionFiberMapNat_fac_mk η f' ga x]
      change (sliceExtensionCoGrothMap η).map (isoP (F := Q₁) fOver x).hom.1 ≫
          (sliceExtensionCoGrothMap η).map (cartesianLift (F := Q₁) x fOver) = _
      rw [← CategoryTheory.Functor.map_comp]
      congr 1
      exact isoP_hom_fac (F := Q₁) fOver x
    have hR : ((inclFibre (F := Q₂) Tb (f' ≫ ga)).map
            (((η.naturality fOver.op.toLoc).hom.toNatTrans.app x).down) ≫
          (isoP (F := Q₂) fOver y).hom).1 ≫
        cartesianLift (F := Q₂) y fOver =
        (sliceExtensionCoGrothMap η).map (cartesianLift (F := Q₁) x fOver) := by
      rw [SliceExtension.comp_val, Category.assoc]
      erw [isoP_hom_fac (F := Q₂) fOver y]
      exact sliceExtensionFiberMapNat_fac_mk η f' ga x
    exact hL.trans hR.symm
  exact hgen a.as.unop.left b.as.unop.left a.as.unop.hom b.as.unop.hom f.as.unop.left f.as.unop.w x

/-- Canonical fibrewise isomorphism identifying the restriction of `sliceExtensionMapDown η` along
`canonicalSliceInclusion Q₁` with `η ≫ liftStrongTrans.{1} (canonicalSliceInclusion Q₂)`. -/
private def sliceExtensionMapDown_inclIsoApp (η : Q₁ ⟶ Q₂.comp catULift.{1})
    (t : LocallyDiscrete (Over S)ᵒᵖ) :
    (canonicalSliceInclusion Q₁ ≫
        (Over.forget S).op.toPseudofunctor.whiskerLeft (sliceExtensionMapDown η)).app t ≅
      (η ≫ liftStrongTrans.{1} (canonicalSliceInclusion Q₂)).app t :=
  Cat.Hom.isoMk (NatIso.ofComponents (fun _ => Iso.refl _) (fun u => by
    apply ULift.ext
    rw [Iso.refl_hom, Iso.refl_hom]
    erw [catULift_comp_down ((Over.forget S).op.toPseudofunctor.comp (sliceExtension Q₂)) t,
      catULift_comp_down ((Over.forget S).op.toPseudofunctor.comp (sliceExtension Q₂)) t]
    erw [Category.comp_id, Category.id_comp]
    exact SliceExtension.hom_ext (sliceExtensionCoGrothMap_map_ι η t.as.unop u)))

set_option backward.isDefEq.respectTransparency false in
/-- Naturality of `sliceExtensionMapDown_inclIsoApp` along morphisms in `(Over S)ᵒᵖ`. -/
private lemma sliceExtensionMapDown_inclIso_nat (η : Q₁ ⟶ Q₂.comp catULift.{1})
    {a b : LocallyDiscrete (Over S)ᵒᵖ} (f : a ⟶ b) :
    Q₁.map f ◁ (sliceExtensionMapDown_inclIsoApp η b).hom ≫
        ((η ≫ liftStrongTrans.{1} (canonicalSliceInclusion Q₂)).naturality f).hom =
      ((canonicalSliceInclusion Q₁ ≫
          (Over.forget S).op.toPseudofunctor.whiskerLeft (sliceExtensionMapDown η)).naturality f).hom ≫
        (sliceExtensionMapDown_inclIsoApp η a).hom ▷
          (((Over.forget S).op.toPseudofunctor.comp (sliceExtension Q₂)).comp catULift.{1}).map f := by
  apply Cat.Hom₂.ext
  ext x
  simp only [Cat.Hom₂.comp_app, Cat.whiskerLeft_app, Cat.whiskerRight_app]
  rw [Pseudofunctor.StrongTrans.comp_naturality_hom_app η (liftStrongTrans.{1} (canonicalSliceInclusion Q₂)) f x,
    Pseudofunctor.StrongTrans.comp_naturality_hom_app (canonicalSliceInclusion Q₁)
      ((Over.forget S).op.toPseudofunctor.whiskerLeft (sliceExtensionMapDown η)) f x]
  apply ULift.ext
  have h1 : ((sliceExtensionMapDown_inclIsoApp η b).hom.toNatTrans.app
      ((Q₁.map f).toFunctor.obj x)).down = 𝟙 _ := rfl
  have h2 : (((((Over.forget S).op.toPseudofunctor.comp (sliceExtension Q₂)).comp catULift.{1}).map f).toFunctor.map
      ((sliceExtensionMapDown_inclIsoApp η a).hom.toNatTrans.app x)).down = 𝟙 _ := by
    change (pull f.as.unop.left).map (𝟙 _) = 𝟙 _
    exact CategoryTheory.Functor.map_id _ _
  have hL : ((((liftStrongTrans.{1} (canonicalSliceInclusion Q₂)).app b).toFunctor.map
        ((η.naturality f).hom.toNatTrans.app x) ≫
      ((liftStrongTrans.{1} (canonicalSliceInclusion Q₂)).naturality f).hom.toNatTrans.app
        ((η.app a).toFunctor.obj x))).down =
      (inclFibre (F := Q₂) b.as.unop.left b.as.unop.hom).map
          (((η.naturality f).hom.toNatTrans.app x).down) ≫
        (isoP (F := Q₂) f.as.unop ((η.app a).toFunctor.obj x)).hom := by
    change (inclFibre (F := Q₂) b.as.unop.left b.as.unop.hom).map
          (((η.naturality f).hom.toNatTrans.app x).down) ≫
        (𝟙 _ ≫ (isoP (F := Q₂) f.as.unop ((η.app a).toFunctor.obj x)).hom ≫ 𝟙 _) = _
    simp only [Category.id_comp, Category.comp_id]
  have hR : (((((Over.forget S).op.toPseudofunctor.whiskerLeft (sliceExtensionMapDown η)).app b).toFunctor.map
        (((canonicalSliceInclusion Q₁).naturality f).hom.toNatTrans.app x) ≫
      (((Over.forget S).op.toPseudofunctor.whiskerLeft (sliceExtensionMapDown η)).naturality f).hom.toNatTrans.app
        (((canonicalSliceInclusion Q₁).app a).toFunctor.obj x))).down =
      (sliceExtensionFiberMap η b.as.unop.left).map (isoP (F := Q₁) f.as.unop x).hom ≫
        (sliceExtensionFiberMapNat η f.as.unop.left (SliceExtension.mk a.as.unop.hom x)).hom := by
    change (sliceExtensionFiberMap η b.as.unop.left).map (isoP (F := Q₁) f.as.unop x).hom ≫
        (sliceExtensionFiberMapNat η f.as.unop.left (SliceExtension.mk a.as.unop.hom x)).hom = _
    rfl
  conv_lhs => rw [catULift_comp_down ((Over.forget S).op.toPseudofunctor.comp (sliceExtension Q₂)) b]
  conv_rhs => rw [catULift_comp_down ((Over.forget S).op.toPseudofunctor.comp (sliceExtension Q₂)) b]
  rw [h1, h2, hL, hR]
  erw [Category.id_comp, Category.comp_id]
  exact (sliceExtensionMapDown_inclIso_nat_app η f x).symm

set_option backward.isDefEq.respectTransparency false in
/-- Any morphism in the strict fibre `(totalProj Q).Fiber T` preserves the structure morphism to `S`. -/
private lemma sliceExtension_g_eq_of_hom
    {Q : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{w, 1}} {T : C}
    {a b : (totalProj Q).Fiber T} (φ : a ⟶ b) :
    SliceExtension.g a = SliceExtension.g b := by
  induction a using fiber_rec with
  | h ga xa =>
    induction b using fiber_rec with
    | h gb xb =>
      have hfac : φ.1.base.left = 𝟙 T := by
        have h := IsHomLift.fac (totalProj Q) (𝟙 T) φ.1
        simp only [eqToHom_refl, Category.id_comp, Category.comp_id] at h
        exact h.symm
      have hw : φ.1.base.left ≫ gb = ga := φ.1.base.w
      exact (hw.symm.trans (congrArg (· ≫ gb) hfac)).trans (Category.id_comp gb)

end SliceExtensionMapDown

section TwoFibreProductULift

variable {C : Type 1} [Category.{0} C]

set_option backward.isDefEq.respectTransparency false in
private lemma twoFibreProduct_mapId_fst
    {M B C' : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{v, max v w}} (p : M ⟶ B) (q : C' ⟶ B)
    (a : LocallyDiscrete Cᵒᵖ) (x : (TauCeti.Stack.twoFiberProduct.{w, v, 0, 1} p q).obj a) :
    (((TauCeti.Stack.twoFiberProduct.{w, v, 0, 1} p q).mapId a).hom.toNatTrans.app x).fst =
      (M.mapId a).hom.toNatTrans.app x.fst := by
  have h := congrArg (fun τ => τ.toNatTrans.app x) ((TauCeti.Stack.twoFiberProduct.fst.{w, v, 0, 1} p q).naturality_id a)
  change 𝟙 _ ≫ (M.mapId a).hom.toNatTrans.app x.fst =
    (((TauCeti.Stack.twoFiberProduct.{w, v, 0, 1} p q).mapId a).hom.toNatTrans.app x).fst ≫ 𝟙 _ ≫ 𝟙 _ at h
  simp only [Category.id_comp, Category.comp_id] at h
  exact h.symm

set_option backward.isDefEq.respectTransparency false in
private lemma twoFibreProduct_mapId_snd
    {M B C' : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{v, max v w}} (p : M ⟶ B) (q : C' ⟶ B)
    (a : LocallyDiscrete Cᵒᵖ) (x : (TauCeti.Stack.twoFiberProduct.{w, v, 0, 1} p q).obj a) :
    (((TauCeti.Stack.twoFiberProduct.{w, v, 0, 1} p q).mapId a).hom.toNatTrans.app x).snd =
      (C'.mapId a).hom.toNatTrans.app x.snd := by
  have h := congrArg (fun τ => τ.toNatTrans.app x) ((TauCeti.Stack.twoFiberProduct.snd.{w, v, 0, 1} p q).naturality_id a)
  change 𝟙 _ ≫ (C'.mapId a).hom.toNatTrans.app x.snd =
    (((TauCeti.Stack.twoFiberProduct.{w, v, 0, 1} p q).mapId a).hom.toNatTrans.app x).snd ≫ 𝟙 _ ≫ 𝟙 _ at h
  simp only [Category.id_comp, Category.comp_id] at h
  exact h.symm

set_option backward.isDefEq.respectTransparency false in
private lemma twoFibreProduct_mapComp_fst
    {M B C' : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{v, max v w}} (p : M ⟶ B) (q : C' ⟶ B)
    {a b c : LocallyDiscrete Cᵒᵖ} (f : a ⟶ b) (g : b ⟶ c)
    (x : (TauCeti.Stack.twoFiberProduct.{w, v, 0, 1} p q).obj a) :
    (((TauCeti.Stack.twoFiberProduct.{w, v, 0, 1} p q).mapComp f g).hom.toNatTrans.app x).fst =
      (M.mapComp f g).hom.toNatTrans.app x.fst := by
  have h := congrArg (fun τ => τ.toNatTrans.app x) ((TauCeti.Stack.twoFiberProduct.fst.{w, v, 0, 1} p q).naturality_comp f g)
  change 𝟙 _ ≫ (M.mapComp f g).hom.toNatTrans.app x.fst =
    (((TauCeti.Stack.twoFiberProduct.{w, v, 0, 1} p q).mapComp f g).hom.toNatTrans.app x).fst ≫
      𝟙 _ ≫ 𝟙 _ ≫ 𝟙 _ ≫ (M.map g).toFunctor.map (𝟙 _) ≫ 𝟙 _ at h
  erw [CategoryTheory.Functor.map_id, Category.id_comp, Category.comp_id,
    Category.comp_id, Category.comp_id, Category.comp_id, Category.comp_id] at h
  exact h.symm

set_option backward.isDefEq.respectTransparency false in
private lemma twoFibreProduct_mapComp_snd
    {M B C' : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{v, max v w}} (p : M ⟶ B) (q : C' ⟶ B)
    {a b c : LocallyDiscrete Cᵒᵖ} (f : a ⟶ b) (g : b ⟶ c)
    (x : (TauCeti.Stack.twoFiberProduct.{w, v, 0, 1} p q).obj a) :
    (((TauCeti.Stack.twoFiberProduct.{w, v, 0, 1} p q).mapComp f g).hom.toNatTrans.app x).snd =
      (C'.mapComp f g).hom.toNatTrans.app x.snd := by
  have h := congrArg (fun τ => τ.toNatTrans.app x) ((TauCeti.Stack.twoFiberProduct.snd.{w, v, 0, 1} p q).naturality_comp f g)
  change 𝟙 _ ≫ (C'.mapComp f g).hom.toNatTrans.app x.snd =
    (((TauCeti.Stack.twoFiberProduct.{w, v, 0, 1} p q).mapComp f g).hom.toNatTrans.app x).snd ≫
      𝟙 _ ≫ 𝟙 _ ≫ 𝟙 _ ≫ (C'.map g).toFunctor.map (𝟙 _) ≫ 𝟙 _ at h
  erw [CategoryTheory.Functor.map_id, Category.id_comp, Category.comp_id,
    Category.comp_id, Category.comp_id, Category.comp_id, Category.comp_id] at h
  exact h.symm

variable {M B C' : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{0, 1}}
  (p : M ⟶ B) (q : C' ⟶ B)

private def twoFibreProductULiftFunctor (b : LocallyDiscrete Cᵒᵖ) :
    (TauCeti.Stack.twoFiberProduct.{0, 1} (liftStrongTrans.{1} p) (liftStrongTrans.{1} q)).obj b ⥤
      ((TauCeti.Stack.twoFiberProduct.{1, 0} p q).comp catULift.{1}).obj b where
  obj x :=
    { fst := x.fst
      snd := x.snd
      iso :=
        { hom := x.iso.hom.down
          inv := x.iso.inv.down
          hom_inv_id := congrArg ULift.down x.iso.hom_inv_id
          inv_hom_id := congrArg ULift.down x.iso.inv_hom_id } }
  map φ := ULift.up ⟨φ.fst.down, φ.snd.down, congrArg ULift.down φ.w⟩
  map_id _ := by apply ULift.ext; apply CategoricalPullback.hom_ext <;> rfl
  map_comp _ _ := by apply ULift.ext; apply CategoricalPullback.hom_ext <;> rfl

private def twoFibreProductULiftInvFunctor (b : LocallyDiscrete Cᵒᵖ) :
    ((TauCeti.Stack.twoFiberProduct.{1, 0} p q).comp catULift.{1}).obj b ⥤
      (TauCeti.Stack.twoFiberProduct.{0, 1} (liftStrongTrans.{1} p) (liftStrongTrans.{1} q)).obj b where
  obj x :=
    { fst := x.fst
      snd := x.snd
      iso := (ULiftHom.up (C := B.obj b)).mapIso x.iso }
  map φ := ⟨ULift.up φ.down.fst, ULift.up φ.down.snd, congrArg ULift.up φ.down.w⟩
  map_id _ := by apply CategoricalPullback.hom_ext <;> rfl
  map_comp _ _ := by apply CategoricalPullback.hom_ext <;> rfl

private lemma liftStrongTrans_naturality_inv_down
    {B : Type*} [Bicategory B] {F G : B ⥤ᵖ Cat.{0, 1}}
    (η : F ⟶ G) {a b : B} (f : a ⟶ b) (x : F.obj a) :
    (((liftStrongTrans.{1} η).naturality f).inv.toNatTrans.app x).down =
      (η.naturality f).inv.toNatTrans.app x := by
  change ((𝟙 _ ≫ (η.naturality f).inv.toNatTrans.app x) ≫ 𝟙 _) = _
  simp only [Category.id_comp, Category.comp_id]

private lemma twoFibreProductULiftFunctor_isEquivalence (b : LocallyDiscrete Cᵒᵖ) :
    (twoFibreProductULiftFunctor p q b).IsEquivalence := by
  refine (CategoryTheory.Equivalence.mk
    (twoFibreProductULiftFunctor p q b) (twoFibreProductULiftInvFunctor p q b)
    (NatIso.ofComponents
      (fun x => CategoricalPullback.mkIso (Iso.refl _) (Iso.refl _) (by
        erw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id,
          Category.id_comp, Category.comp_id]
        rfl))
      (fun φ => by
        apply CategoricalPullback.hom_ext
        · apply ULift.ext; change φ.fst.down ≫ 𝟙 _ = 𝟙 _ ≫ φ.fst.down
          simp only [Category.id_comp, Category.comp_id]
        · apply ULift.ext; change φ.snd.down ≫ 𝟙 _ = 𝟙 _ ≫ φ.snd.down
          simp only [Category.id_comp, Category.comp_id]))
    (NatIso.ofComponents
      (fun x => (ULiftHom.up (C := (TauCeti.Stack.twoFiberProduct.{1, 0} p q).obj b)).mapIso
        (CategoricalPullback.mkIso (Iso.refl _) (Iso.refl _) (by
          change (p.app b).toFunctor.map (𝟙 x.fst) ≫ x.iso.hom =
            x.iso.hom ≫ (q.app b).toFunctor.map (𝟙 x.snd)
          simp only [CategoryTheory.Functor.map_id, Category.id_comp, Category.comp_id])))
      (fun φ => by
        apply ULift.ext
        apply CategoricalPullback.hom_ext
        · change φ.down.fst ≫ 𝟙 _ = 𝟙 _ ≫ φ.down.fst
          simp only [Category.id_comp, Category.comp_id]
        · change φ.down.snd ≫ 𝟙 _ = 𝟙 _ ≫ φ.down.snd
          simp only [Category.id_comp, Category.comp_id]))).isEquivalence_functor

private def twoFibreProductULiftApp (b : LocallyDiscrete Cᵒᵖ) :
    (TauCeti.Stack.twoFiberProduct.{0, 1} (liftStrongTrans.{1} p) (liftStrongTrans.{1} q)).obj b ⟶
      ((TauCeti.Stack.twoFiberProduct.{1, 0} p q).comp catULift.{1}).obj b :=
  (twoFibreProductULiftFunctor p q b).toCatHom

set_option backward.isDefEq.respectTransparency false in
private def twoFibreProductULiftNat {a b : LocallyDiscrete Cᵒᵖ} (f : a ⟶ b) :
    (TauCeti.Stack.twoFiberProduct.{0, 1} (liftStrongTrans.{1} p) (liftStrongTrans.{1} q)).map f ≫
        twoFibreProductULiftApp p q b ≅
      twoFibreProductULiftApp p q a ≫ ((TauCeti.Stack.twoFiberProduct.{1, 0} p q).comp catULift.{1}).map f :=
  Cat.Hom.isoMk (NatIso.ofComponents
    (fun x => (ULiftHom.up (C := (TauCeti.Stack.twoFiberProduct.{1, 0} p q).obj b)).mapIso
      (CategoricalPullback.mkIso (Iso.refl _) (Iso.refl _) (by
        have h1 := congrArg ULift.down
          (twoFibreProduct_map_obj_iso_hom.{1, 0} (liftStrongTrans.{1} p) (liftStrongTrans.{1} q) f.as x)
        have h2 := twoFibreProduct_map_obj_iso_hom.{0, 1} p q f.as
          ((twoFibreProductULiftFunctor p q a).obj x)
        change (p.app b).toFunctor.map (𝟙 _) ≫
            (((TauCeti.Stack.twoFiberProduct.{1, 0} p q).map f).toFunctor.obj
              ((twoFibreProductULiftFunctor p q a).obj x)).iso.hom =
          (((TauCeti.Stack.twoFiberProduct.{0, 1} (liftStrongTrans.{1} p) (liftStrongTrans.{1} q)).map f).toFunctor.obj
              x).iso.hom.down ≫
            (q.app b).toFunctor.map (𝟙 _)
        rw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id, Category.id_comp]
        erw [Category.comp_id, h2, h1]
        rw [catULift_comp_down B b, catULift_comp_down B b,
          liftStrongTrans_naturality_hom_down p f.as.toLoc x.fst,
          liftStrongTrans_naturality_inv_down q f.as.toLoc x.snd]
        rfl)))
    (fun φ => by
      apply ULift.ext
      apply CategoricalPullback.hom_ext
      · change ((M.map f).toFunctor.map φ.fst.down) ≫ 𝟙 _ =
            𝟙 _ ≫ ((M.map f).toFunctor.map φ.fst.down)
        simp only [Category.id_comp, Category.comp_id]
      · change ((C'.map f).toFunctor.map φ.snd.down) ≫ 𝟙 _ =
            𝟙 _ ≫ ((C'.map f).toFunctor.map φ.snd.down)
        simp only [Category.id_comp, Category.comp_id]))

set_option backward.isDefEq.respectTransparency false in
/-- Canonical strong transformation identifying the 2-fibre product of `liftStrongTrans.{1} p` and
`liftStrongTrans.{1} q` with `(TauCeti.Stack.twoFiberProduct.{1, 0} p q).comp catULift.{1}`. -/
private def twoFibreProductULift :
    TauCeti.Stack.twoFiberProduct.{0, 1} (liftStrongTrans.{1} p) (liftStrongTrans.{1} q) ⟶
      (TauCeti.Stack.twoFiberProduct.{1, 0} p q).comp catULift.{1} where
  app := twoFibreProductULiftApp p q
  naturality := twoFibreProductULiftNat p q
  naturality_naturality {a b f g} θ := by
    obtain rfl : f = g := LocallyDiscrete.eq_of_hom θ
    obtain rfl : θ = 𝟙 _ := Subsingleton.elim _ _
    apply Cat.Hom₂.ext
    ext x
    simp only [PrelaxFunctor.map₂_id, Cat.Hom₂.comp_app, Cat.whiskerLeft_app,
      Cat.whiskerRight_app, Cat.Hom₂.id_app]
    erw [CategoryTheory.Functor.map_id, Category.id_comp]
  naturality_id a :=
    cat_strongTrans_naturality_id_of_app
      (TauCeti.Stack.twoFiberProduct.{0, 1} (liftStrongTrans.{1} p) (liftStrongTrans.{1} q))
      ((TauCeti.Stack.twoFiberProduct.{1, 0} p q).comp catULift.{1})
      (twoFibreProductULiftApp p q) (twoFibreProductULiftNat p q) a fun x => by
      apply ULift.ext
      rw [catULift_comp_down (TauCeti.Stack.twoFiberProduct.{1, 0} p q) a]
      have h1 : (((TauCeti.Stack.twoFiberProduct.{1, 0} p q).comp catULift.{1}).mapId a).hom.toNatTrans.app
          ((twoFibreProductULiftApp p q a).toFunctor.obj x) =
          ULift.up (((TauCeti.Stack.twoFiberProduct.{1, 0} p q).mapId a).hom.toNatTrans.app
            ((twoFibreProductULiftFunctor p q a).obj x)) := by
        apply ULift.ext; exact Category.comp_id _
      rw [h1]
      let x0 : (TauCeti.Stack.twoFiberProduct.{1, 0, 0, 1} p q).obj a := (twoFibreProductULiftFunctor p q a).obj x
      apply CategoricalPullback.hom_ext
      · erw [CategoricalPullback.comp_fst]
        have hL : (((twoFibreProductULiftNat p q (𝟙 a)).hom.toNatTrans.app x).down).fst = 𝟙 _ := rfl
        have hL2 := twoFibreProduct_mapId_fst.{1, 0} p q a x0
        have hR : (((twoFibreProductULiftApp p q a).toFunctor.map
            (((TauCeti.Stack.twoFiberProduct.{0, 1} (liftStrongTrans.{1} p) (liftStrongTrans.{1} q)).mapId a).hom.toNatTrans.app x)).down).fst =
            ((((TauCeti.Stack.twoFiberProduct.{0, 1} (liftStrongTrans.{1} p) (liftStrongTrans.{1} q)).mapId a).hom.toNatTrans.app x).fst).down := rfl
        rw [hL, hR, Category.id_comp,
          twoFibreProduct_mapId_fst.{0, 1} (liftStrongTrans.{1} p) (liftStrongTrans.{1} q) a x]
        exact hL2.trans (Category.comp_id _).symm
      · erw [CategoricalPullback.comp_snd]
        have hL : (((twoFibreProductULiftNat p q (𝟙 a)).hom.toNatTrans.app x).down).snd = 𝟙 _ := rfl
        have hL2 := twoFibreProduct_mapId_snd.{1, 0} p q a x0
        have hR : (((twoFibreProductULiftApp p q a).toFunctor.map
            (((TauCeti.Stack.twoFiberProduct.{0, 1} (liftStrongTrans.{1} p) (liftStrongTrans.{1} q)).mapId a).hom.toNatTrans.app x)).down).snd =
            ((((TauCeti.Stack.twoFiberProduct.{0, 1} (liftStrongTrans.{1} p) (liftStrongTrans.{1} q)).mapId a).hom.toNatTrans.app x).snd).down := rfl
        rw [hL, hR, Category.id_comp,
          twoFibreProduct_mapId_snd.{0, 1} (liftStrongTrans.{1} p) (liftStrongTrans.{1} q) a x]
        exact hL2.trans (Category.comp_id _).symm
  naturality_comp {a b c} f g :=
    cat_strongTrans_naturality_comp_of_app
      (TauCeti.Stack.twoFiberProduct.{0, 1} (liftStrongTrans.{1} p) (liftStrongTrans.{1} q))
      ((TauCeti.Stack.twoFiberProduct.{1, 0} p q).comp catULift.{1})
      (twoFibreProductULiftApp p q) (twoFibreProductULiftNat p q) f g fun x => by
      apply ULift.ext
      rw [catULift_comp_down (TauCeti.Stack.twoFiberProduct.{1, 0} p q) c,
        catULift_comp_down (TauCeti.Stack.twoFiberProduct.{1, 0} p q) c,
        catULift_comp_down (TauCeti.Stack.twoFiberProduct.{1, 0} p q) c]
      have h1 : (((TauCeti.Stack.twoFiberProduct.{1, 0} p q).comp catULift.{1}).mapComp f g).hom.toNatTrans.app
          ((twoFibreProductULiftApp p q a).toFunctor.obj x) =
          ULift.up (((TauCeti.Stack.twoFiberProduct.{1, 0} p q).mapComp f g).hom.toNatTrans.app
            ((twoFibreProductULiftFunctor p q a).obj x)) := by
        apply ULift.ext; exact Category.comp_id _
      rw [h1]
      let x0 : (TauCeti.Stack.twoFiberProduct.{1, 0, 0, 1} p q).obj a := (twoFibreProductULiftFunctor p q a).obj x
      apply CategoricalPullback.hom_ext
      · conv_lhs => erw [CategoricalPullback.comp_fst]
        conv_rhs => erw [CategoricalPullback.comp_fst, CategoricalPullback.comp_fst]
        have hL1 : (((twoFibreProductULiftNat p q (f ≫ g)).hom.toNatTrans.app x).down).fst = 𝟙 _ := rfl
        have hL2 := twoFibreProduct_mapComp_fst.{1, 0} p q f g x0
        have hR1 : (((twoFibreProductULiftApp p q c).toFunctor.map
            (((TauCeti.Stack.twoFiberProduct.{0, 1} (liftStrongTrans.{1} p) (liftStrongTrans.{1} q)).mapComp f g).hom.toNatTrans.app x)).down).fst =
            ((((TauCeti.Stack.twoFiberProduct.{0, 1} (liftStrongTrans.{1} p) (liftStrongTrans.{1} q)).mapComp f g).hom.toNatTrans.app x).fst).down := rfl
        have hR2 : (((twoFibreProductULiftNat p q g).hom.toNatTrans.app
            (((TauCeti.Stack.twoFiberProduct.{0, 1} (liftStrongTrans.{1} p) (liftStrongTrans.{1} q)).map f).toFunctor.obj x)).down).fst = 𝟙 _ := rfl
        have hR3 : (((((TauCeti.Stack.twoFiberProduct.{1, 0} p q).comp catULift.{1}).map g).toFunctor.map
            ((twoFibreProductULiftNat p q f).hom.toNatTrans.app x)).down).fst = (M.map g).toFunctor.map (𝟙 _) := rfl
        rw [hL1, hR1, hR2, hR3, CategoryTheory.Functor.map_id, Category.id_comp]
        erw [Category.comp_id, Category.comp_id]
        rw [twoFibreProduct_mapComp_fst.{0, 1} (liftStrongTrans.{1} p) (liftStrongTrans.{1} q) f g x]
        exact hL2.trans (Category.comp_id _).symm
      · conv_lhs => erw [CategoricalPullback.comp_snd]
        conv_rhs => erw [CategoricalPullback.comp_snd, CategoricalPullback.comp_snd]
        have hL1 : (((twoFibreProductULiftNat p q (f ≫ g)).hom.toNatTrans.app x).down).snd = 𝟙 _ := rfl
        have hL2 := twoFibreProduct_mapComp_snd.{1, 0} p q f g x0
        have hR1 : (((twoFibreProductULiftApp p q c).toFunctor.map
            (((TauCeti.Stack.twoFiberProduct.{0, 1} (liftStrongTrans.{1} p) (liftStrongTrans.{1} q)).mapComp f g).hom.toNatTrans.app x)).down).snd =
            ((((TauCeti.Stack.twoFiberProduct.{0, 1} (liftStrongTrans.{1} p) (liftStrongTrans.{1} q)).mapComp f g).hom.toNatTrans.app x).snd).down := rfl
        have hR2 : (((twoFibreProductULiftNat p q g).hom.toNatTrans.app
            (((TauCeti.Stack.twoFiberProduct.{0, 1} (liftStrongTrans.{1} p) (liftStrongTrans.{1} q)).map f).toFunctor.obj x)).down).snd = 𝟙 _ := rfl
        have hR3 : (((((TauCeti.Stack.twoFiberProduct.{1, 0} p q).comp catULift.{1}).map g).toFunctor.map
            ((twoFibreProductULiftNat p q f).hom.toNatTrans.app x)).down).snd = (C'.map g).toFunctor.map (𝟙 _) := rfl
        rw [hL1, hR1, hR2, hR3, CategoryTheory.Functor.map_id, Category.id_comp]
        erw [Category.comp_id, Category.comp_id]
        rw [twoFibreProduct_mapComp_snd.{0, 1} (liftStrongTrans.{1} p) (liftStrongTrans.{1} q) f g x]
        exact hL2.trans (Category.comp_id _).symm

set_option backward.isDefEq.respectTransparency false in
private def twoFibreProductULift_fstIso :
    twoFibreProductULift p q ≫ liftStrongTrans.{1} (TauCeti.Stack.twoFiberProduct.fst.{1, 0, 0, 1} p q) ≅
      TauCeti.Stack.twoFiberProduct.fst.{0, 1, 0, 1} (liftStrongTrans.{1} p) (liftStrongTrans.{1} q) :=
  Pseudofunctor.StrongTrans.isoMk
    (fun _ => Cat.Hom.isoMk (NatIso.ofComponents (fun _ => Iso.refl _)
      (fun _ => (Category.comp_id _).trans (Category.id_comp _).symm)))
    (by
      intro a b f
      apply Cat.Hom₂.ext
      ext x
      simp only [Cat.Hom₂.comp_app, Cat.whiskerLeft_app, Cat.whiskerRight_app]
      rw [Pseudofunctor.StrongTrans.comp_naturality_hom_app (twoFibreProductULift p q)
        (liftStrongTrans.{1} (TauCeti.Stack.twoFiberProduct.fst.{1, 0, 0, 1} p q)) f x]
      apply ULift.ext
      rw [catULift_comp_down M b, catULift_comp_down M b, catULift_comp_down M b,
        liftStrongTrans_naturality_hom_down (TauCeti.Stack.twoFiberProduct.fst.{1, 0, 0, 1} p q) f _]
      change 𝟙 _ ≫ 𝟙 _ = (𝟙 _ ≫ 𝟙 _) ≫ (M.map f).toFunctor.map (𝟙 _)
      simp only [CategoryTheory.Functor.map_id, Category.comp_id])

set_option backward.isDefEq.respectTransparency false in
private def twoFibreProductULift_sndIso :
    twoFibreProductULift p q ≫ liftStrongTrans.{1} (TauCeti.Stack.twoFiberProduct.snd.{1, 0, 0, 1} p q) ≅
      TauCeti.Stack.twoFiberProduct.snd.{0, 1, 0, 1} (liftStrongTrans.{1} p) (liftStrongTrans.{1} q) :=
  Pseudofunctor.StrongTrans.isoMk
    (fun _ => Cat.Hom.isoMk (NatIso.ofComponents (fun _ => Iso.refl _)
      (fun _ => (Category.comp_id _).trans (Category.id_comp _).symm)))
    (by
      intro a b f
      apply Cat.Hom₂.ext
      ext x
      simp only [Cat.Hom₂.comp_app, Cat.whiskerLeft_app, Cat.whiskerRight_app]
      rw [Pseudofunctor.StrongTrans.comp_naturality_hom_app (twoFibreProductULift p q)
        (liftStrongTrans.{1} (TauCeti.Stack.twoFiberProduct.snd.{1, 0, 0, 1} p q)) f x]
      apply ULift.ext
      rw [catULift_comp_down C' b, catULift_comp_down C' b, catULift_comp_down C' b,
        liftStrongTrans_naturality_hom_down (TauCeti.Stack.twoFiberProduct.snd.{1, 0, 0, 1} p q) f _]
      change 𝟙 _ ≫ 𝟙 _ = (𝟙 _ ≫ 𝟙 _) ≫ (C'.map f).toFunctor.map (𝟙 _)
      simp only [CategoryTheory.Functor.map_id, Category.comp_id])

end TwoFibreProductULift

section SliceComparisonGamma

variable {C : Type 1} [Category.{0} C] {S : C}

set_option backward.isDefEq.respectTransparency false in
private lemma isoP_homMk_rfl {Q : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{w, 1}}
    {T T' : C} (f : T' ⟶ T) (g : T ⟶ S) (z : Q.obj ⟨op (Over.mk g)⟩) :
    (isoP (F := Q) (Over.homMk f rfl : Over.mk (f ≫ g) ⟶ Over.mk g) z).hom =
      𝟙 (SliceExtension.mk (f ≫ g)
        ((Q.map (Over.homMk f rfl : Over.mk (f ≫ g) ⟶ Over.mk g).op.toLoc).toFunctor.obj z)) := by
  exact isoP_homMk_hom (F := Q) f z

set_option backward.isDefEq.respectTransparency false in
private lemma pull_map_inclFibre_map {Q : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{w, 1}}
    {T T' : C} (f : T' ⟶ T) (g : T ⟶ S) {x y : Q.obj ⟨op (Over.mk g)⟩} (u : x ⟶ y) :
    let f' : Over.mk (f ≫ g) ⟶ Over.mk g := Over.homMk f rfl
    (pull (F := Q) f).map ((inclFibre (F := Q) T g).map u) =
      (inclFibre (F := Q) T' (f ≫ g)).map ((Q.map f'.op.toLoc).toFunctor.map u) := by
  let f' : Over.mk (f ≫ g) ⟶ Over.mk g := Over.homMk f rfl
  have h := isoP_hom_inducedPull_inclMap (F := Q) f' u
  rw [isoP_homMk_rfl f g x, isoP_homMk_rfl f g y] at h
  change 𝟙 _ ≫ (pull (F := Q) f).map ((inclFibre (F := Q) T g).map u) =
    (inclFibre (F := Q) T' (f ≫ g)).map ((Q.map f'.op.toLoc).toFunctor.map u) ≫ 𝟙 _ at h
  simpa only [Category.id_comp, Category.comp_id] using h

private def modIsoApp {B : Type*} [Bicategory B] {F G : B ⥤ᵖ Cat}
    {η ξ : F ⟶ G} (α : η ≅ ξ) (t : B) (x : F.obj t) :
    (η.app t).toFunctor.obj x ≅ (ξ.app t).toFunctor.obj x :=
  (CategoryTheory.Cat.Hom.toNatIso
    (CategoryTheory.Pseudofunctor.StrongTrans.isoApp α t)).app x

section LiftCommIso

variable {M₀ B₀ C₀ : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{0, 1}}
  {F : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{1, 1}}
  (p₀ : M₀ ⟶ B₀) (q₀ : C₀ ⟶ B₀)
  (L : B₀.comp catULift.{1} ⟶ F)
  (hLfull : ∀ t, (L.app t).toFunctor.Full)
  (hLfaith : ∀ t, (L.app t).toFunctor.Faithful)
  (pLarge : M₀.comp catULift.{1} ⟶ F)
  (mp : liftStrongTrans.{1} p₀ ≫ L ≅ pLarge)

private def liftCommIso (t : LocallyDiscrete (Over S)ᵒᵖ)
    (x : (TauCeti.Stack.twoFiberProduct.{0, 1, 0, 1} pLarge (liftStrongTrans.{1} q₀ ≫ L)).obj t) :
    (p₀.app t).toFunctor.obj x.fst ≅ (q₀.app t).toFunctor.obj x.snd :=
  letI := hLfull t
  letI := hLfaith t
  let eF : (L.app t).toFunctor.obj ((p₀.app t).toFunctor.obj x.fst) ≅
      (L.app t).toFunctor.obj ((q₀.app t).toFunctor.obj x.snd) :=
    modIsoApp mp t x.fst ≪≫ x.iso
  let eU := (CategoryTheory.Functor.FullyFaithful.ofFullyFaithful (L.app t).toFunctor).preimageIso eF
  { hom := eU.hom.down
    inv := eU.inv.down
    hom_inv_id := congrArg ULift.down eU.hom_inv_id
    inv_hom_id := congrArg ULift.down eU.inv_hom_id }

set_option backward.isDefEq.respectTransparency false in
private lemma liftCommIso_spec (t : LocallyDiscrete (Over S)ᵒᵖ)
    (x : (TauCeti.Stack.twoFiberProduct.{0, 1, 0, 1} pLarge (liftStrongTrans.{1} q₀ ≫ L)).obj t) :
    (L.app t).toFunctor.map
        ((ULiftHom.up (C := B₀.obj t)).map (liftCommIso p₀ q₀ L hLfull hLfaith pLarge mp t x).hom) =
      (mp.hom.as.app t).toNatTrans.app x.fst ≫ x.iso.hom := by
  have _ := hLfull t
  have _ := hLfaith t
  have h := (CategoryTheory.Functor.FullyFaithful.ofFullyFaithful (L.app t).toFunctor).map_preimage
    (modIsoApp mp t x.fst ≪≫ x.iso).hom
  have h1 : (ULiftHom.up (C := B₀.obj t)).map (liftCommIso p₀ q₀ L hLfull hLfaith pLarge mp t x).hom =
      (CategoryTheory.Functor.FullyFaithful.ofFullyFaithful (L.app t).toFunctor).preimage
        (modIsoApp mp t x.fst ≪≫ x.iso).hom := rfl
  have h2 : (modIsoApp mp t x.fst ≪≫ x.iso).hom =
      (mp.hom.as.app t).toNatTrans.app x.fst ≫ x.iso.hom := by simp [modIsoApp]
  rw [h1]
  exact h.trans h2

set_option backward.isDefEq.respectTransparency false in
private lemma liftCommIso_naturality (t : LocallyDiscrete (Over S)ᵒᵖ)
    {x y : (TauCeti.Stack.twoFiberProduct.{0, 1, 0, 1} pLarge (liftStrongTrans.{1} q₀ ≫ L)).obj t}
    (u : x ⟶ y) :
    (p₀.app t).toFunctor.map u.fst.down ≫
        (liftCommIso p₀ q₀ L hLfull hLfaith pLarge mp t y).hom =
      (liftCommIso p₀ q₀ L hLfull hLfaith pLarge mp t x).hom ≫
        (q₀.app t).toFunctor.map u.snd.down := by
  have _ := hLfaith t
  apply congrArg ULift.down
  apply (L.app t).toFunctor.map_injective
  have h1 : (L.app t).toFunctor.map
      ((ULiftHom.up (C := B₀.obj t)).map
        ((p₀.app t).toFunctor.map u.fst.down ≫
          (liftCommIso p₀ q₀ L hLfull hLfaith pLarge mp t y).hom)) =
      (L.app t).toFunctor.map
        ((ULiftHom.up (C := B₀.obj t)).map ((p₀.app t).toFunctor.map u.fst.down)) ≫
        (mp.hom.as.app t).toNatTrans.app y.fst ≫ y.iso.hom := by
    erw [CategoryTheory.Functor.map_comp,
      liftCommIso_spec p₀ q₀ L hLfull hLfaith pLarge mp t y]
    rfl
  have h2 : (L.app t).toFunctor.map
      ((ULiftHom.up (C := B₀.obj t)).map
        ((liftCommIso p₀ q₀ L hLfull hLfaith pLarge mp t x).hom ≫
          (q₀.app t).toFunctor.map u.snd.down)) =
      ((mp.hom.as.app t).toNatTrans.app x.fst ≫ x.iso.hom) ≫
        ((liftStrongTrans.{1} q₀ ≫ L).app t).toFunctor.map u.snd := by
    erw [CategoryTheory.Functor.map_comp,
      liftCommIso_spec p₀ q₀ L hLfull hLfaith pLarge mp t x]
    rfl
  change (L.app t).toFunctor.map
      ((ULiftHom.up (C := B₀.obj t)).map
        ((p₀.app t).toFunctor.map u.fst.down ≫
          (liftCommIso p₀ q₀ L hLfull hLfaith pLarge mp t y).hom)) =
    (L.app t).toFunctor.map
      ((ULiftHom.up (C := B₀.obj t)).map
        ((liftCommIso p₀ q₀ L hLfull hLfaith pLarge mp t x).hom ≫
          (q₀.app t).toFunctor.map u.snd.down))
  rw [h1, h2]
  have hmp : ((liftStrongTrans.{1} p₀ ≫ L).app t).toFunctor.map u.fst ≫
      (mp.hom.as.app t).toNatTrans.app y.fst =
      (mp.hom.as.app t).toNatTrans.app x.fst ≫ (pLarge.app t).toFunctor.map u.fst :=
    (mp.hom.as.app t).toNatTrans.naturality u.fst
  have huw : (pLarge.app t).toFunctor.map u.fst ≫ y.iso.hom =
      x.iso.hom ≫ ((liftStrongTrans.{1} q₀ ≫ L).app t).toFunctor.map u.snd := u.w
  calc (L.app t).toFunctor.map
          ((ULiftHom.up (C := B₀.obj t)).map ((p₀.app t).toFunctor.map u.fst.down)) ≫
          (mp.hom.as.app t).toNatTrans.app y.fst ≫ y.iso.hom
      = (((liftStrongTrans.{1} p₀ ≫ L).app t).toFunctor.map u.fst ≫
          (mp.hom.as.app t).toNatTrans.app y.fst) ≫ y.iso.hom := by
        rw [Category.assoc]; rfl
    _ = ((mp.hom.as.app t).toNatTrans.app x.fst ≫ (pLarge.app t).toFunctor.map u.fst) ≫
          y.iso.hom := by rw [hmp]
    _ = (mp.hom.as.app t).toNatTrans.app x.fst ≫
          ((pLarge.app t).toFunctor.map u.fst ≫ y.iso.hom) := by rw [Category.assoc]
    _ = (mp.hom.as.app t).toNatTrans.app x.fst ≫
          (x.iso.hom ≫ ((liftStrongTrans.{1} q₀ ≫ L).app t).toFunctor.map u.snd) := by rw [huw]
    _ = ((mp.hom.as.app t).toNatTrans.app x.fst ≫ x.iso.hom) ≫
          ((liftStrongTrans.{1} q₀ ≫ L).app t).toFunctor.map u.snd := by rw [Category.assoc]

set_option backward.isDefEq.respectTransparency false in
private lemma liftCommIso_map {a b : LocallyDiscrete (Over S)ᵒᵖ} (f : a ⟶ b)
    (x : (TauCeti.Stack.twoFiberProduct.{0, 1, 0, 1} pLarge (liftStrongTrans.{1} q₀ ≫ L)).obj a) :
    (liftCommIso p₀ q₀ L hLfull hLfaith pLarge mp b
        (((TauCeti.Stack.twoFiberProduct.{0, 1, 0, 1} pLarge (liftStrongTrans.{1} q₀ ≫ L)).map f).toFunctor.obj x)).hom =
      (p₀.naturality f).hom.toNatTrans.app x.fst ≫
        (B₀.map f).toFunctor.map (liftCommIso p₀ q₀ L hLfull hLfaith pLarge mp a x).hom ≫
        (q₀.naturality f).inv.toNatTrans.app x.snd := by
  have _ := hLfaith b
  let U₀ := TauCeti.Stack.twoFiberProduct.{0, 1, 0, 1} pLarge (liftStrongTrans.{1} q₀ ≫ L)
  apply congrArg ULift.down
  apply (L.app b).toFunctor.map_injective
  let m := liftCommIso p₀ q₀ L hLfull hLfaith pLarge mp a x
  have hspecL := liftCommIso_spec p₀ q₀ L hLfull hLfaith pLarge mp b ((U₀.map f).toFunctor.obj x)
  have hspecA := liftCommIso_spec p₀ q₀ L hLfull hLfaith pLarge mp a x
  have hiso : ((U₀.map f).toFunctor.obj x).iso.hom =
      (pLarge.naturality f).hom.toNatTrans.app x.fst ≫
        (F.map f).toFunctor.map x.iso.hom ≫
        ((liftStrongTrans.{1} q₀ ≫ L).naturality f).inv.toNatTrans.app x.snd :=
    twoFibreProduct_map_obj_iso_hom.{1, 0} pLarge (liftStrongTrans.{1} q₀ ≫ L) f.as x
  have hmp_nat := Pseudofunctor.StrongTrans.app_comp_naturalityObjIso_hom mp.hom f x.fst
  simp only [Pseudofunctor.StrongTrans.naturalityObjIso_hom] at hmp_nat
  have hpL_nat := Pseudofunctor.StrongTrans.comp_naturality_hom_app (liftStrongTrans.{1} p₀) L f x.fst
  have hqL_nat := Pseudofunctor.StrongTrans.comp_naturality_hom_app (liftStrongTrans.{1} q₀) L f x.snd
  have hqL_inv : ((liftStrongTrans.{1} q₀ ≫ L).naturality f).inv.toNatTrans.app x.snd =
      (L.naturality f).inv.toNatTrans.app ((q₀.app a).toFunctor.obj x.snd) ≫
      (L.app b).toFunctor.map (((liftStrongTrans.{1} q₀).naturality f).inv.toNatTrans.app x.snd) := by
    have hcomp : (((liftStrongTrans.{1} q₀ ≫ L).naturality f).hom.toNatTrans.app x.snd) ≫
        ((L.naturality f).inv.toNatTrans.app ((q₀.app a).toFunctor.obj x.snd) ≫
        (L.app b).toFunctor.map (((liftStrongTrans.{1} q₀).naturality f).inv.toNatTrans.app x.snd)) = 𝟙 _ := by
      rw [hqL_nat, Category.assoc, ← Category.assoc ((L.naturality f).hom.toNatTrans.app _)]
      erw [Cat.Hom.hom_inv_id_toNatTrans_app, Category.id_comp, ← CategoryTheory.Functor.map_comp,
        Cat.Hom.hom_inv_id_toNatTrans_app, CategoryTheory.Functor.map_id]
      rfl
    have hinvhom : ((liftStrongTrans.{1} q₀ ≫ L).naturality f).inv.toNatTrans.app x.snd ≫
        ((liftStrongTrans.{1} q₀ ≫ L).naturality f).hom.toNatTrans.app x.snd = 𝟙 _ :=
      Cat.Hom.inv_hom_id_toNatTrans_app _ _
    calc ((liftStrongTrans.{1} q₀ ≫ L).naturality f).inv.toNatTrans.app x.snd
        = ((liftStrongTrans.{1} q₀ ≫ L).naturality f).inv.toNatTrans.app x.snd ≫ 𝟙 _ :=
          (Category.comp_id _).symm
      _ = ((liftStrongTrans.{1} q₀ ≫ L).naturality f).inv.toNatTrans.app x.snd ≫
            (((liftStrongTrans.{1} q₀ ≫ L).naturality f).hom.toNatTrans.app x.snd ≫
              ((L.naturality f).inv.toNatTrans.app ((q₀.app a).toFunctor.obj x.snd) ≫
              (L.app b).toFunctor.map (((liftStrongTrans.{1} q₀).naturality f).inv.toNatTrans.app x.snd))) := by
          rw [hcomp]
      _ = _ := by rw [← Category.assoc, hinvhom, Category.id_comp]
  have hLnat_m : (L.naturality f).hom.toNatTrans.app ((p₀.app a).toFunctor.obj x.fst) ≫
      (F.map f).toFunctor.map ((L.app a).toFunctor.map ((ULiftHom.up (C := B₀.obj a)).map m.hom)) =
      (L.app b).toFunctor.map (((B₀.comp catULift.{1}).map f).toFunctor.map
        ((ULiftHom.up (C := B₀.obj a)).map m.hom)) ≫
      (L.naturality f).hom.toNatTrans.app ((q₀.app a).toFunctor.obj x.snd) :=
    ((L.naturality f).hom.toNatTrans.naturality ((ULiftHom.up (C := B₀.obj a)).map m.hom)).symm
  have hp_up : ULift.up ((p₀.naturality f).hom.toNatTrans.app x.fst) =
      ((liftStrongTrans.{1} p₀).naturality f).hom.toNatTrans.app x.fst :=
    ULift.ext (liftStrongTrans_naturality_hom_down p₀ f x.fst).symm
  have hq_up : ULift.up ((q₀.naturality f).inv.toNatTrans.app x.snd) =
      ((liftStrongTrans.{1} q₀).naturality f).inv.toNatTrans.app x.snd :=
    ULift.ext (liftStrongTrans_naturality_inv_down q₀ f x.snd).symm
  change (L.app b).toFunctor.map
      ((ULiftHom.up (C := B₀.obj b)).map (liftCommIso p₀ q₀ L hLfull hLfaith pLarge mp b
        ((U₀.map f).toFunctor.obj x)).hom) =
    (L.app b).toFunctor.map
      ((ULiftHom.up (C := B₀.obj b)).map
        ((p₀.naturality f).hom.toNatTrans.app x.fst ≫
          (B₀.map f).toFunctor.map m.hom ≫
          (q₀.naturality f).inv.toNatTrans.app x.snd))
  rw [hspecL, hiso]
  erw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp]
  rw [hp_up, hq_up]
  have hmp_nat' : (mp.hom.as.app b).toNatTrans.app ((M₀.map f).toFunctor.obj x.fst) ≫
      (pLarge.naturality f).hom.toNatTrans.app x.fst =
      (L.app b).toFunctor.map (((liftStrongTrans.{1} p₀).naturality f).hom.toNatTrans.app x.fst) ≫
      (L.naturality f).hom.toNatTrans.app ((p₀.app a).toFunctor.obj x.fst) ≫
      (F.map f).toFunctor.map ((mp.hom.as.app a).toNatTrans.app x.fst) := by
    rw [← Category.assoc]
    erw [← hpL_nat]
    exact hmp_nat
  calc (mp.hom.as.app b).toNatTrans.app (((U₀.map f).toFunctor.obj x).fst) ≫
        (pLarge.naturality f).hom.toNatTrans.app x.fst ≫
        (F.map f).toFunctor.map x.iso.hom ≫
        ((liftStrongTrans.{1} q₀ ≫ L).naturality f).inv.toNatTrans.app x.snd
      = ((mp.hom.as.app b).toNatTrans.app ((M₀.map f).toFunctor.obj x.fst) ≫
          (pLarge.naturality f).hom.toNatTrans.app x.fst) ≫
        (F.map f).toFunctor.map x.iso.hom ≫
        ((liftStrongTrans.{1} q₀ ≫ L).naturality f).inv.toNatTrans.app x.snd := by
        rw [Category.assoc]; rfl
    _ = ((L.app b).toFunctor.map (((liftStrongTrans.{1} p₀).naturality f).hom.toNatTrans.app x.fst) ≫
          (L.naturality f).hom.toNatTrans.app ((p₀.app a).toFunctor.obj x.fst) ≫
          (F.map f).toFunctor.map ((mp.hom.as.app a).toNatTrans.app x.fst)) ≫
        (F.map f).toFunctor.map x.iso.hom ≫
        ((L.naturality f).inv.toNatTrans.app ((q₀.app a).toFunctor.obj x.snd) ≫
          (L.app b).toFunctor.map (((liftStrongTrans.{1} q₀).naturality f).inv.toNatTrans.app x.snd)) := by
        rw [hmp_nat', hqL_inv]
    _ = (L.app b).toFunctor.map (((liftStrongTrans.{1} p₀).naturality f).hom.toNatTrans.app x.fst) ≫
        ((L.naturality f).hom.toNatTrans.app ((p₀.app a).toFunctor.obj x.fst) ≫
          (F.map f).toFunctor.map ((mp.hom.as.app a).toNatTrans.app x.fst ≫ x.iso.hom)) ≫
        (L.naturality f).inv.toNatTrans.app ((q₀.app a).toFunctor.obj x.snd) ≫
        (L.app b).toFunctor.map (((liftStrongTrans.{1} q₀).naturality f).inv.toNatTrans.app x.snd) := by
        rw [CategoryTheory.Functor.map_comp]; simp only [Category.assoc]
    _ = (L.app b).toFunctor.map (((liftStrongTrans.{1} p₀).naturality f).hom.toNatTrans.app x.fst) ≫
        ((L.app b).toFunctor.map (((B₀.comp catULift.{1}).map f).toFunctor.map
          ((ULiftHom.up (C := B₀.obj a)).map m.hom)) ≫
          (L.naturality f).hom.toNatTrans.app ((q₀.app a).toFunctor.obj x.snd)) ≫
        (L.naturality f).inv.toNatTrans.app ((q₀.app a).toFunctor.obj x.snd) ≫
        (L.app b).toFunctor.map (((liftStrongTrans.{1} q₀).naturality f).inv.toNatTrans.app x.snd) := by
        rw [← hspecA, hLnat_m]
    _ = (L.app b).toFunctor.map (((liftStrongTrans.{1} p₀).naturality f).hom.toNatTrans.app x.fst) ≫
        (L.app b).toFunctor.map ((ULiftHom.up (C := B₀.obj b)).map ((B₀.map f).toFunctor.map m.hom)) ≫
        (L.app b).toFunctor.map (((liftStrongTrans.{1} q₀).naturality f).inv.toNatTrans.app x.snd) := by
        simp only [Category.assoc]
        rw [← Category.assoc ((L.naturality f).hom.toNatTrans.app _),
          Cat.Hom.hom_inv_id_toNatTrans_app, Category.id_comp]
        rfl

set_option backward.isDefEq.respectTransparency false in
private lemma canonicalSliceInclusion_mod_naturality
    {Q₁ Q₂ : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{0, 1}}
    {η₀ : Q₁ ⟶ Q₂} {η : sliceExtension Q₁ ⟶ sliceExtension Q₂}
    (iη : canonicalSliceInclusion Q₁ ≫ (Over.forget S).op.toPseudofunctor.whiskerLeft η ≅
      η₀ ≫ canonicalSliceInclusion Q₂)
    {Ta Tb : C} (f' : Tb ⟶ Ta) (g : Ta ⟶ S) (z : Q₁.obj ⟨op (Over.mk g)⟩) :
    let fOver : Over.mk (f' ≫ g) ⟶ Over.mk g := Over.homMk f' rfl
    (iη.hom.as.app ⟨op (Over.mk (f' ≫ g))⟩).toNatTrans.app ((Q₁.map fOver.op.toLoc).toFunctor.obj z) ≫
        (inclFibre (F := Q₂) Tb (f' ≫ g)).map ((η₀.naturality fOver.op.toLoc).hom.toNatTrans.app z) =
      (η.naturality f'.op.toLoc).hom.toNatTrans.app (SliceExtension.mk g z) ≫
        (pull (F := Q₂) f').map ((iη.hom.as.app ⟨op (Over.mk g)⟩).toNatTrans.app z) := by
  let fOver : Over.mk (f' ≫ g) ⟶ Over.mk g := Over.homMk f' rfl
  let t : LocallyDiscrete (Over S)ᵒᵖ := ⟨op (Over.mk g)⟩
  let t' : LocallyDiscrete (Over S)ᵒᵖ := ⟨op (Over.mk (f' ≫ g))⟩
  have h := Pseudofunctor.StrongTrans.app_comp_naturalityObjIso_hom iη.hom fOver.op.toLoc z
  simp only [Pseudofunctor.StrongTrans.naturalityObjIso_hom] at h
  rw [Pseudofunctor.StrongTrans.comp_naturality_hom_app η₀ (canonicalSliceInclusion Q₂) fOver.op.toLoc z,
    Pseudofunctor.StrongTrans.comp_naturality_hom_app (canonicalSliceInclusion Q₁)
      ((Over.forget S).op.toPseudofunctor.whiskerLeft η) fOver.op.toLoc z] at h
  have h1 : ((canonicalSliceInclusion Q₂).naturality fOver.op.toLoc).hom.toNatTrans.app
      ((η₀.app t).toFunctor.obj z) = 𝟙 _ :=
    isoP_homMk_rfl (Q := Q₂) f' g ((η₀.app t).toFunctor.obj z)
  have h2 : ((canonicalSliceInclusion Q₁).naturality fOver.op.toLoc).hom.toNatTrans.app z = 𝟙 _ :=
    isoP_homMk_rfl (Q := Q₁) f' g z
  rw [h1, h2] at h
  erw [CategoryTheory.Functor.map_id, Category.comp_id, Category.id_comp] at h
  exact h

set_option backward.isDefEq.respectTransparency false in
private lemma canonicalSliceInclusion_mod_inv_naturality
    {Q₁ Q₂ : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{0, 1}}
    {η₀ : Q₁ ⟶ Q₂} {η : sliceExtension Q₁ ⟶ sliceExtension Q₂}
    (iη : canonicalSliceInclusion Q₁ ≫ (Over.forget S).op.toPseudofunctor.whiskerLeft η ≅
      η₀ ≫ canonicalSliceInclusion Q₂)
    {Ta Tb : C} (f' : Tb ⟶ Ta) (g : Ta ⟶ S) (z : Q₁.obj ⟨op (Over.mk g)⟩) :
    let fOver : Over.mk (f' ≫ g) ⟶ Over.mk g := Over.homMk f' rfl
    (iη.inv.as.app ⟨op (Over.mk (f' ≫ g))⟩).toNatTrans.app ((Q₁.map fOver.op.toLoc).toFunctor.obj z) ≫
        (η.naturality f'.op.toLoc).hom.toNatTrans.app (SliceExtension.mk g z) =
      (inclFibre (F := Q₂) Tb (f' ≫ g)).map ((η₀.naturality fOver.op.toLoc).hom.toNatTrans.app z) ≫
        (pull (F := Q₂) f').map ((iη.inv.as.app ⟨op (Over.mk g)⟩).toNatTrans.app z) := by
  let fOver : Over.mk (f' ≫ g) ⟶ Over.mk g := Over.homMk f' rfl
  let t : LocallyDiscrete (Over S)ᵒᵖ := ⟨op (Over.mk g)⟩
  let t' : LocallyDiscrete (Over S)ᵒᵖ := ⟨op (Over.mk (f' ≫ g))⟩
  have h := canonicalSliceInclusion_mod_naturality iη f' g z
  have hinv_t' : (iη.inv.as.app t').toNatTrans.app ((Q₁.map fOver.op.toLoc).toFunctor.obj z) ≫
      (iη.hom.as.app t').toNatTrans.app ((Q₁.map fOver.op.toLoc).toFunctor.obj z) = 𝟙 _ :=
    congrArg (fun m => (m.as.app t').toNatTrans.app ((Q₁.map fOver.op.toLoc).toFunctor.obj z))
      iη.inv_hom_id
  have hhom_t : (pull (F := Q₂) f').map ((iη.hom.as.app t).toNatTrans.app z) ≫
      (pull (F := Q₂) f').map ((iη.inv.as.app t).toNatTrans.app z) = 𝟙 _ := by
    rw [← CategoryTheory.Functor.map_comp]
    have h := (modIsoApp iη t z).hom_inv_id
    have hhom : (modIsoApp iη t z).hom = (iη.hom.as.app t).toNatTrans.app z := by
      simp [modIsoApp]
    have hinv : (modIsoApp iη t z).inv = (iη.inv.as.app t).toNatTrans.app z := by
      simp [modIsoApp]
    rw [hhom, hinv] at h
    erw [h, CategoryTheory.Functor.map_id]
  calc (iη.inv.as.app t').toNatTrans.app ((Q₁.map fOver.op.toLoc).toFunctor.obj z) ≫
        (η.naturality f'.op.toLoc).hom.toNatTrans.app (SliceExtension.mk g z)
      = (iη.inv.as.app t').toNatTrans.app ((Q₁.map fOver.op.toLoc).toFunctor.obj z) ≫
        ((η.naturality f'.op.toLoc).hom.toNatTrans.app (SliceExtension.mk g z) ≫
          ((pull (F := Q₂) f').map ((iη.hom.as.app t).toNatTrans.app z) ≫
            (pull (F := Q₂) f').map ((iη.inv.as.app t).toNatTrans.app z))) := by
        erw [hhom_t, Category.comp_id]
    _ = (iη.inv.as.app t').toNatTrans.app ((Q₁.map fOver.op.toLoc).toFunctor.obj z) ≫
        (((η.naturality f'.op.toLoc).hom.toNatTrans.app (SliceExtension.mk g z) ≫
          (pull (F := Q₂) f').map ((iη.hom.as.app t).toNatTrans.app z)) ≫
          (pull (F := Q₂) f').map ((iη.inv.as.app t).toNatTrans.app z)) := by
        rw [Category.assoc]
    _ = ((iη.inv.as.app t').toNatTrans.app ((Q₁.map fOver.op.toLoc).toFunctor.obj z) ≫
          (iη.hom.as.app t').toNatTrans.app ((Q₁.map fOver.op.toLoc).toFunctor.obj z)) ≫
        (inclFibre (F := Q₂) Tb (f' ≫ g)).map ((η₀.naturality fOver.op.toLoc).hom.toNatTrans.app z) ≫
        (pull (F := Q₂) f').map ((iη.inv.as.app t).toNatTrans.app z) := by
        erw [← h]; simp only [Category.assoc]; rfl
    _ = _ := by rw [hinv_t', Category.id_comp]

set_option backward.isDefEq.respectTransparency false in
private def sliceComparisonGammaObj
    (p : sliceExtension M₀ ⟶ sliceExtension B₀)
    (q : sliceExtension C₀ ⟶ sliceExtension B₀)
    (ipCan : canonicalSliceInclusion M₀ ≫ (Over.forget S).op.toPseudofunctor.whiskerLeft p ≅
      p₀ ≫ canonicalSliceInclusion B₀)
    (iqCan : canonicalSliceInclusion C₀ ≫ (Over.forget S).op.toPseudofunctor.whiskerLeft q ≅
      q₀ ≫ canonicalSliceInclusion B₀)
    (T : C)
    (a : (totalProj (TauCeti.Stack.twoFiberProduct.{0, 1, 0, 1} pLarge (liftStrongTrans.{1} q₀ ≫ L))).Fiber T) :
    (p.app ⟨op T⟩).toFunctor.obj
        ((sliceExtensionFiberMap (TauCeti.Stack.twoFiberProduct.fst.{0, 1, 0, 1} pLarge (liftStrongTrans.{1} q₀ ≫ L)) T).obj a) ≅
      (q.app ⟨op T⟩).toFunctor.obj
        ((sliceExtensionFiberMap (TauCeti.Stack.twoFiberProduct.snd.{0, 1, 0, 1} pLarge (liftStrongTrans.{1} q₀ ≫ L)) T).obj a) :=
  fiber_rec (TauCeti.Stack.twoFiberProduct.{0, 1, 0, 1} pLarge (liftStrongTrans.{1} q₀ ≫ L))
    (P := fun a =>
      (p.app ⟨op T⟩).toFunctor.obj
          ((sliceExtensionFiberMap (TauCeti.Stack.twoFiberProduct.fst.{0, 1, 0, 1} pLarge (liftStrongTrans.{1} q₀ ≫ L)) T).obj a) ≅
        (q.app ⟨op T⟩).toFunctor.obj
          ((sliceExtensionFiberMap (TauCeti.Stack.twoFiberProduct.snd.{0, 1, 0, 1} pLarge (liftStrongTrans.{1} q₀ ≫ L)) T).obj a))
    (fun g x =>
      let t : LocallyDiscrete (Over S)ᵒᵖ := ⟨op (Over.mk g)⟩
      modIsoApp ipCan t x.fst ≪≫
        (inclFibre (F := B₀) T g).mapIso (liftCommIso p₀ q₀ L hLfull hLfaith pLarge mp t x) ≪≫
        (modIsoApp iqCan t x.snd).symm) a

set_option backward.isDefEq.respectTransparency false in
private lemma sliceComparisonGammaObj_mk
    (p : sliceExtension M₀ ⟶ sliceExtension B₀)
    (q : sliceExtension C₀ ⟶ sliceExtension B₀)
    (ipCan : canonicalSliceInclusion M₀ ≫ (Over.forget S).op.toPseudofunctor.whiskerLeft p ≅
      p₀ ≫ canonicalSliceInclusion B₀)
    (iqCan : canonicalSliceInclusion C₀ ≫ (Over.forget S).op.toPseudofunctor.whiskerLeft q ≅
      q₀ ≫ canonicalSliceInclusion B₀)
    {T : C} (g : T ⟶ S)
    (x : (TauCeti.Stack.twoFiberProduct.{0, 1, 0, 1} pLarge (liftStrongTrans.{1} q₀ ≫ L)).obj ⟨op (Over.mk g)⟩) :
    (sliceComparisonGammaObj p₀ q₀ L hLfull hLfaith pLarge mp p q ipCan iqCan T
        (SliceExtension.mk g x)).hom =
      (ipCan.hom.as.app ⟨op (Over.mk g)⟩).toNatTrans.app x.fst ≫
        (inclFibre (F := B₀) T g).map
          (liftCommIso p₀ q₀ L hLfull hLfaith pLarge mp ⟨op (Over.mk g)⟩ x).hom ≫
        (iqCan.inv.as.app ⟨op (Over.mk g)⟩).toNatTrans.app x.snd := by
  have hhom_ip : (modIsoApp ipCan ⟨op (Over.mk g)⟩ x.fst).hom =
      (ipCan.hom.as.app ⟨op (Over.mk g)⟩).toNatTrans.app x.fst := by simp [modIsoApp]
  have hinv_iq : (modIsoApp iqCan ⟨op (Over.mk g)⟩ x.snd).inv =
      (iqCan.inv.as.app ⟨op (Over.mk g)⟩).toNatTrans.app x.snd := by simp [modIsoApp]
  show (modIsoApp ipCan ⟨op (Over.mk g)⟩ x.fst).hom ≫
      (inclFibre (F := B₀) T g).map
        (liftCommIso p₀ q₀ L hLfull hLfaith pLarge mp ⟨op (Over.mk g)⟩ x).hom ≫
        (modIsoApp iqCan ⟨op (Over.mk g)⟩ x.snd).inv = _
  rw [hhom_ip, hinv_iq]

set_option backward.isDefEq.respectTransparency false in
private lemma sliceComparisonGammaObj_naturality
    (p : sliceExtension M₀ ⟶ sliceExtension B₀)
    (q : sliceExtension C₀ ⟶ sliceExtension B₀)
    (ipCan : canonicalSliceInclusion M₀ ≫ (Over.forget S).op.toPseudofunctor.whiskerLeft p ≅
      p₀ ≫ canonicalSliceInclusion B₀)
    (iqCan : canonicalSliceInclusion C₀ ≫ (Over.forget S).op.toPseudofunctor.whiskerLeft q ≅
      q₀ ≫ canonicalSliceInclusion B₀)
    (T : C)
    {a b : (totalProj (TauCeti.Stack.twoFiberProduct.{0, 1, 0, 1} pLarge (liftStrongTrans.{1} q₀ ≫ L))).Fiber T}
    (φ : a ⟶ b) :
    (p.app ⟨op T⟩).toFunctor.map
        ((sliceExtensionFiberMap (TauCeti.Stack.twoFiberProduct.fst.{0, 1, 0, 1} pLarge (liftStrongTrans.{1} q₀ ≫ L)) T).map φ) ≫
        (sliceComparisonGammaObj p₀ q₀ L hLfull hLfaith pLarge mp p q ipCan iqCan T b).hom =
      (sliceComparisonGammaObj p₀ q₀ L hLfull hLfaith pLarge mp p q ipCan iqCan T a).hom ≫
        (q.app ⟨op T⟩).toFunctor.map
          ((sliceExtensionFiberMap (TauCeti.Stack.twoFiberProduct.snd.{0, 1, 0, 1} pLarge (liftStrongTrans.{1} q₀ ≫ L)) T).map φ) := by
  let U₀ := TauCeti.Stack.twoFiberProduct.{0, 1, 0, 1} pLarge (liftStrongTrans.{1} q₀ ≫ L)
  let π₀ := TauCeti.Stack.twoFiberProduct.fst.{0, 1, 0, 1} pLarge (liftStrongTrans.{1} q₀ ≫ L)
  let p₀' := TauCeti.Stack.twoFiberProduct.snd.{0, 1, 0, 1} pLarge (liftStrongTrans.{1} q₀ ≫ L)
  induction a using fiber_rec with
  | h ga xa =>
    induction b using fiber_rec with
    | h gb xb =>
      have hgab : ga = gb := sliceExtension_g_eq_of_hom φ
      subst hgab
      have _ := inclFibre_full (F := U₀) T ga
      obtain ⟨u, hu⟩ := (inclFibre (F := U₀) T ga).map_surjective φ
      subst hu
      let t : LocallyDiscrete (Over S)ᵒᵖ := ⟨op (Over.mk ga)⟩
      have hπ : (sliceExtensionFiberMap π₀ T).map ((inclFibre (F := U₀) T ga).map u) =
          (inclFibre (F := M₀) T ga).map u.fst.down :=
        SliceExtension.hom_ext (sliceExtensionCoGrothMap_map_ι π₀ (Over.mk ga) u)
      have hp' : (sliceExtensionFiberMap p₀' T).map ((inclFibre (F := U₀) T ga).map u) =
          (inclFibre (F := C₀) T ga).map u.snd.down :=
        SliceExtension.hom_ext (sliceExtensionCoGrothMap_map_ι p₀' (Over.mk ga) u)
      rw [sliceComparisonGammaObj_mk, sliceComparisonGammaObj_mk, hπ, hp']
      have hip_nat : (p.app ⟨op T⟩).toFunctor.map ((inclFibre (F := M₀) T ga).map u.fst.down) ≫
          (ipCan.hom.as.app t).toNatTrans.app xb.fst =
          (ipCan.hom.as.app t).toNatTrans.app xa.fst ≫
          (inclFibre (F := B₀) T ga).map ((p₀.app t).toFunctor.map u.fst.down) :=
        (ipCan.hom.as.app t).toNatTrans.naturality u.fst.down
      have hiq_nat : (inclFibre (F := B₀) T ga).map ((q₀.app t).toFunctor.map u.snd.down) ≫
          (iqCan.inv.as.app t).toNatTrans.app xb.snd =
          (iqCan.inv.as.app t).toNatTrans.app xa.snd ≫
          (q.app ⟨op T⟩).toFunctor.map ((inclFibre (F := C₀) T ga).map u.snd.down) :=
        (iqCan.inv.as.app t).toNatTrans.naturality u.snd.down
      have hm_nat := liftCommIso_naturality p₀ q₀ L hLfull hLfaith pLarge mp t u
      calc (p.app ⟨op T⟩).toFunctor.map ((inclFibre (F := M₀) T ga).map u.fst.down) ≫
            (ipCan.hom.as.app t).toNatTrans.app xb.fst ≫
            (inclFibre (F := B₀) T ga).map (liftCommIso p₀ q₀ L hLfull hLfaith pLarge mp t xb).hom ≫
            (iqCan.inv.as.app t).toNatTrans.app xb.snd
          = ((p.app ⟨op T⟩).toFunctor.map ((inclFibre (F := M₀) T ga).map u.fst.down) ≫
              (ipCan.hom.as.app t).toNatTrans.app xb.fst) ≫
            (inclFibre (F := B₀) T ga).map (liftCommIso p₀ q₀ L hLfull hLfaith pLarge mp t xb).hom ≫
            (iqCan.inv.as.app t).toNatTrans.app xb.snd := by simp only [Category.assoc]
        _ = (ipCan.hom.as.app t).toNatTrans.app xa.fst ≫
            ((inclFibre (F := B₀) T ga).map ((p₀.app t).toFunctor.map u.fst.down) ≫
              (inclFibre (F := B₀) T ga).map (liftCommIso p₀ q₀ L hLfull hLfaith pLarge mp t xb).hom) ≫
            (iqCan.inv.as.app t).toNatTrans.app xb.snd := by rw [hip_nat]; simp only [Category.assoc]
        _ = (ipCan.hom.as.app t).toNatTrans.app xa.fst ≫
            ((inclFibre (F := B₀) T ga).map (liftCommIso p₀ q₀ L hLfull hLfaith pLarge mp t xa).hom ≫
              (inclFibre (F := B₀) T ga).map ((q₀.app t).toFunctor.map u.snd.down)) ≫
            (iqCan.inv.as.app t).toNatTrans.app xb.snd := by
            rw [← CategoryTheory.Functor.map_comp, hm_nat, CategoryTheory.Functor.map_comp]
        _ = (ipCan.hom.as.app t).toNatTrans.app xa.fst ≫
            (inclFibre (F := B₀) T ga).map (liftCommIso p₀ q₀ L hLfull hLfaith pLarge mp t xa).hom ≫
            ((inclFibre (F := B₀) T ga).map ((q₀.app t).toFunctor.map u.snd.down) ≫
              (iqCan.inv.as.app t).toNatTrans.app xb.snd) := by simp only [Category.assoc]
        _ = _ := by rw [hiq_nat]; simp only [Category.assoc]; rfl

set_option backward.isDefEq.respectTransparency false in
private lemma sliceComparisonGamma_modNat
    (p : sliceExtension M₀ ⟶ sliceExtension B₀)
    (q : sliceExtension C₀ ⟶ sliceExtension B₀)
    (ipCan : canonicalSliceInclusion M₀ ≫ (Over.forget S).op.toPseudofunctor.whiskerLeft p ≅
      p₀ ≫ canonicalSliceInclusion B₀)
    (iqCan : canonicalSliceInclusion C₀ ≫ (Over.forget S).op.toPseudofunctor.whiskerLeft q ≅
      q₀ ≫ canonicalSliceInclusion B₀)
    {a b : LocallyDiscrete Cᵒᵖ} (f : a ⟶ b)
    (z : (sliceExtension (TauCeti.Stack.twoFiberProduct.{0, 1, 0, 1} pLarge (liftStrongTrans.{1} q₀ ≫ L))).obj a) :
    (sliceComparisonGammaObj p₀ q₀ L hLfull hLfaith pLarge mp p q ipCan iqCan b.as.unop
        (((sliceExtension (TauCeti.Stack.twoFiberProduct.{0, 1, 0, 1} pLarge (liftStrongTrans.{1} q₀ ≫ L))).map f).toFunctor.obj z)).hom ≫
      (((sliceExtensionMapDown (TauCeti.Stack.twoFiberProduct.snd.{0, 1, 0, 1} pLarge (liftStrongTrans.{1} q₀ ≫ L)) ≫
          liftStrongTrans.{1} q).naturality f).hom.toNatTrans.app z).down =
      (((sliceExtensionMapDown (TauCeti.Stack.twoFiberProduct.fst.{0, 1, 0, 1} pLarge (liftStrongTrans.{1} q₀ ≫ L)) ≫
          liftStrongTrans.{1} p).naturality f).hom.toNatTrans.app z).down ≫
      ((sliceExtension B₀).map f).toFunctor.map
        (sliceComparisonGammaObj p₀ q₀ L hLfull hLfaith pLarge mp p q ipCan iqCan a.as.unop z).hom := by
  let U₀ := TauCeti.Stack.twoFiberProduct.{0, 1, 0, 1} pLarge (liftStrongTrans.{1} q₀ ≫ L)
  let π₀ := TauCeti.Stack.twoFiberProduct.fst.{0, 1, 0, 1} pLarge (liftStrongTrans.{1} q₀ ≫ L)
  let p₀' := TauCeti.Stack.twoFiberProduct.snd.{0, 1, 0, 1} pLarge (liftStrongTrans.{1} q₀ ≫ L)
  rcases a with ⟨⟨Ta⟩⟩
  rcases b with ⟨⟨Tb⟩⟩
  let f' : Tb ⟶ Ta := f.as.unop
  change (totalProj U₀).Fiber Ta at z
  induction z using fiber_rec with
  | h g x =>
    let fOver : Over.mk (f' ≫ g) ⟶ Over.mk g := Over.homMk f' rfl
    let t : LocallyDiscrete (Over S)ᵒᵖ := ⟨op (Over.mk g)⟩
    let t' : LocallyDiscrete (Over S)ᵒᵖ := ⟨op (Over.mk (f' ≫ g))⟩
    let x1 : U₀.obj t' := (U₀.map fOver.op.toLoc).toFunctor.obj x
    have hπnat : (((sliceExtensionMapDown π₀ ≫ liftStrongTrans.{1} p).naturality f).hom.toNatTrans.app
        (SliceExtension.mk g x)).down = (p.naturality f).hom.toNatTrans.app (SliceExtension.mk g x.fst) := by
      rw [Pseudofunctor.StrongTrans.comp_naturality_hom_app (sliceExtensionMapDown π₀) (liftStrongTrans.{1} p) f,
        catULift_comp_down (sliceExtension B₀) ⟨op Tb⟩,
        liftStrongTrans_naturality_hom_down p f]
      have h1 : (((liftStrongTrans.{1} p).app ⟨op Tb⟩).toFunctor.map
          (((sliceExtensionMapDown π₀).naturality f).hom.toNatTrans.app (SliceExtension.mk g x))).down = 𝟙 _ := by
        change (p.app ⟨op Tb⟩).toFunctor.map ((inclFibre (F := M₀) Tb (f' ≫ g)).map (𝟙 _)) = 𝟙 _
        rw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id]
      rw [h1]
      erw [Category.id_comp]
      rfl
    have hp'nat : (((sliceExtensionMapDown p₀' ≫ liftStrongTrans.{1} q).naturality f).hom.toNatTrans.app
        (SliceExtension.mk g x)).down = (q.naturality f).hom.toNatTrans.app (SliceExtension.mk g x.snd) := by
      rw [Pseudofunctor.StrongTrans.comp_naturality_hom_app (sliceExtensionMapDown p₀') (liftStrongTrans.{1} q) f,
        catULift_comp_down (sliceExtension B₀) ⟨op Tb⟩,
        liftStrongTrans_naturality_hom_down q f]
      have h1 : (((liftStrongTrans.{1} q).app ⟨op Tb⟩).toFunctor.map
          (((sliceExtensionMapDown p₀').naturality f).hom.toNatTrans.app (SliceExtension.mk g x))).down = 𝟙 _ := by
        change (q.app ⟨op Tb⟩).toFunctor.map ((inclFibre (F := C₀) Tb (f' ≫ g)).map (𝟙 _)) = 𝟙 _
        rw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id]
      rw [h1]
      erw [Category.id_comp]
      rfl
    have hip_nat := canonicalSliceInclusion_mod_naturality ipCan f' g x.fst
    have hiq_nat := canonicalSliceInclusion_mod_inv_naturality iqCan f' g x.snd
    have hm_map := liftCommIso_map p₀ q₀ L hLfull hLfaith pLarge mp fOver.op.toLoc x
    have hpull_m := pull_map_inclFibre_map (Q := B₀) f' g
      (liftCommIso p₀ q₀ L hLfull hLfaith pLarge mp t x).hom
    rw [hπnat, hp'nat]
    have hLmk : (sliceComparisonGammaObj p₀ q₀ L hLfull hLfaith pLarge mp p q ipCan iqCan Tb
        (((sliceExtension U₀).map f).toFunctor.obj (SliceExtension.mk g x))).hom =
        (ipCan.hom.as.app t').toNatTrans.app x1.fst ≫
          (inclFibre (F := B₀) Tb (f' ≫ g)).map
            (liftCommIso p₀ q₀ L hLfull hLfaith pLarge mp t' x1).hom ≫
          (iqCan.inv.as.app t').toNatTrans.app x1.snd :=
      sliceComparisonGammaObj_mk p₀ q₀ L hLfull hLfaith pLarge mp p q ipCan iqCan (f' ≫ g) x1
    have hRmk : (sliceComparisonGammaObj p₀ q₀ L hLfull hLfaith pLarge mp p q ipCan iqCan Ta
        (SliceExtension.mk g x)).hom =
        (ipCan.hom.as.app t).toNatTrans.app x.fst ≫
          (inclFibre (F := B₀) Ta g).map
            (liftCommIso p₀ q₀ L hLfull hLfaith pLarge mp t x).hom ≫
          (iqCan.inv.as.app t).toNatTrans.app x.snd :=
      sliceComparisonGammaObj_mk p₀ q₀ L hLfull hLfaith pLarge mp p q ipCan iqCan g x
    rw [hLmk, hRmk, hm_map]
    simp only [CategoryTheory.Functor.map_comp, Category.assoc]
    erw [hiq_nat]
    have hcancel : (inclFibre (F := B₀) Tb (f' ≫ g)).map
        ((q₀.naturality fOver.op.toLoc).inv.toNatTrans.app x.snd) ≫
        (inclFibre (F := B₀) Tb (f' ≫ g)).map
          ((q₀.naturality fOver.op.toLoc).hom.toNatTrans.app x.snd) = 𝟙 _ := by
      rw [← CategoryTheory.Functor.map_comp, Cat.Hom.inv_hom_id_toNatTrans_app,
        CategoryTheory.Functor.map_id]
    rw [← Category.assoc ((inclFibre (F := B₀) Tb (f' ≫ g)).map
        ((q₀.naturality fOver.op.toLoc).inv.toNatTrans.app x.snd)),
      hcancel, Category.id_comp, ← Category.assoc ((ipCan.hom.as.app t').toNatTrans.app _)]
    erw [hip_nat]
    rw [Category.assoc]
    erw [hpull_m]
    rfl

set_option backward.isDefEq.respectTransparency false in
/-- The commutation modification `e₁ ≫ liftStrongTrans p ≅ e₂ ≫ liftStrongTrans q` on
`sliceExtension U₀`. -/
private def sliceComparisonGamma
    (p : sliceExtension M₀ ⟶ sliceExtension B₀)
    (q : sliceExtension C₀ ⟶ sliceExtension B₀)
    (ipCan : canonicalSliceInclusion M₀ ≫ (Over.forget S).op.toPseudofunctor.whiskerLeft p ≅
      p₀ ≫ canonicalSliceInclusion B₀)
    (iqCan : canonicalSliceInclusion C₀ ≫ (Over.forget S).op.toPseudofunctor.whiskerLeft q ≅
      q₀ ≫ canonicalSliceInclusion B₀) :
    sliceExtensionMapDown (TauCeti.Stack.twoFiberProduct.fst.{0, 1, 0, 1} pLarge (liftStrongTrans.{1} q₀ ≫ L)) ≫
        liftStrongTrans.{1} p ≅
      sliceExtensionMapDown (TauCeti.Stack.twoFiberProduct.snd.{0, 1, 0, 1} pLarge (liftStrongTrans.{1} q₀ ≫ L)) ≫
        liftStrongTrans.{1} q :=
  Pseudofunctor.StrongTrans.isoMk
    (fun b => Cat.Hom.isoMk (NatIso.ofComponents
      (fun a => (ULiftHom.up (C := (sliceExtension B₀).obj b)).mapIso
        (sliceComparisonGammaObj p₀ q₀ L hLfull hLfaith pLarge mp p q ipCan iqCan b.as.unop a))
      (fun φ => congrArg ULift.up
        (sliceComparisonGammaObj_naturality p₀ q₀ L hLfull hLfaith pLarge mp p q ipCan iqCan b.as.unop φ))))
    (by
      intro a b f
      apply Cat.Hom₂.ext
      ext z
      simp only [Cat.Hom₂.comp_app, Cat.whiskerLeft_app, Cat.whiskerRight_app]
      apply ULift.ext
      rw [catULift_comp_down (sliceExtension B₀) b, catULift_comp_down (sliceExtension B₀) b]
      exact sliceComparisonGamma_modNat p₀ q₀ L hLfull hLfaith pLarge mp p q ipCan iqCan f z)

end LiftCommIso

end SliceComparisonGamma

section SliceComparisonAssembly

variable {C : Type 1} [Category.{0} C] {S : C}

variable {M₀ B₀ C₀ : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{0, 1}}
  {F : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{1, 1}}
  (p₀ : M₀ ⟶ B₀) (q₀ : C₀ ⟶ B₀)
  (L : B₀.comp catULift.{1} ⟶ F)
  (hLfull : ∀ t, (L.app t).toFunctor.Full)
  (hLfaith : ∀ t, (L.app t).toFunctor.Faithful)
  (pLarge : M₀.comp catULift.{1} ⟶ F)
  (mp : liftStrongTrans.{1} p₀ ≫ L ≅ pLarge)
  (p : sliceExtension M₀ ⟶ sliceExtension B₀)
  (q : sliceExtension C₀ ⟶ sliceExtension B₀)

set_option backward.isDefEq.respectTransparency false in
private def sliceComparisonFiberFunctor
    (ipCan : canonicalSliceInclusion M₀ ≫ (Over.forget S).op.toPseudofunctor.whiskerLeft p ≅
      p₀ ≫ canonicalSliceInclusion B₀)
    (iqCan : canonicalSliceInclusion C₀ ≫ (Over.forget S).op.toPseudofunctor.whiskerLeft q ≅
      q₀ ≫ canonicalSliceInclusion B₀)
    (T : C) :
    (totalProj (TauCeti.Stack.twoFiberProduct.{0, 1, 0, 1} pLarge (liftStrongTrans.{1} q₀ ≫ L))).Fiber T ⥤
      (TauCeti.Stack.twoFiberProduct.{0, 1, 0, 1} (liftStrongTrans.{1} p) (liftStrongTrans.{1} q)).obj ⟨op T⟩ where
  obj a :=
    { fst := (sliceExtensionFiberMap (TauCeti.Stack.twoFiberProduct.fst.{0, 1, 0, 1} pLarge (liftStrongTrans.{1} q₀ ≫ L)) T).obj a
      snd := (sliceExtensionFiberMap (TauCeti.Stack.twoFiberProduct.snd.{0, 1, 0, 1} pLarge (liftStrongTrans.{1} q₀ ≫ L)) T).obj a
      iso := (ULiftHom.up (C := (sliceExtension B₀).obj ⟨op T⟩)).mapIso
        (sliceComparisonGammaObj p₀ q₀ L hLfull hLfaith pLarge mp p q ipCan iqCan T a) }
  map φ :=
    { fst := ULift.up
        ((sliceExtensionFiberMap (TauCeti.Stack.twoFiberProduct.fst.{0, 1, 0, 1} pLarge (liftStrongTrans.{1} q₀ ≫ L)) T).map φ)
      snd := ULift.up
        ((sliceExtensionFiberMap (TauCeti.Stack.twoFiberProduct.snd.{0, 1, 0, 1} pLarge (liftStrongTrans.{1} q₀ ≫ L)) T).map φ)
      w := congrArg ULift.up
        (sliceComparisonGammaObj_naturality p₀ q₀ L hLfull hLfaith pLarge mp p q ipCan iqCan T φ) }
  map_id a := by
    apply CategoricalPullback.hom_ext
    · apply ULift.ext
      exact (sliceExtensionFiberMap (TauCeti.Stack.twoFiberProduct.fst.{0, 1, 0, 1} pLarge (liftStrongTrans.{1} q₀ ≫ L)) T).map_id a
    · apply ULift.ext
      exact (sliceExtensionFiberMap (TauCeti.Stack.twoFiberProduct.snd.{0, 1, 0, 1} pLarge (liftStrongTrans.{1} q₀ ≫ L)) T).map_id a
  map_comp φ ψ := by
    apply CategoricalPullback.hom_ext
    · apply ULift.ext
      exact (sliceExtensionFiberMap (TauCeti.Stack.twoFiberProduct.fst.{0, 1, 0, 1} pLarge (liftStrongTrans.{1} q₀ ≫ L)) T).map_comp φ ψ
    · apply ULift.ext
      exact (sliceExtensionFiberMap (TauCeti.Stack.twoFiberProduct.snd.{0, 1, 0, 1} pLarge (liftStrongTrans.{1} q₀ ≫ L)) T).map_comp φ ψ

set_option backward.isDefEq.respectTransparency false in
private def sliceComparisonLift_app_iso
    (ipCan : canonicalSliceInclusion M₀ ≫ (Over.forget S).op.toPseudofunctor.whiskerLeft p ≅
      p₀ ≫ canonicalSliceInclusion B₀)
    (iqCan : canonicalSliceInclusion C₀ ≫ (Over.forget S).op.toPseudofunctor.whiskerLeft q ≅
      q₀ ≫ canonicalSliceInclusion B₀)
    (T : C) :
    let π₀ := TauCeti.Stack.twoFiberProduct.fst.{0, 1, 0, 1} pLarge (liftStrongTrans.{1} q₀ ≫ L)
    let p₀' := TauCeti.Stack.twoFiberProduct.snd.{0, 1, 0, 1} pLarge (liftStrongTrans.{1} q₀ ≫ L)
    let γ := sliceComparisonGamma p₀ q₀ L hLfull hLfaith pLarge mp p q ipCan iqCan
    let eLift := twoFibreProductLift.{1, 0, 0, 1} (liftStrongTrans.{1} p) (liftStrongTrans.{1} q)
      (sliceExtensionMapDown π₀) (sliceExtensionMapDown p₀') γ
    (eLift.app ⟨op T⟩).toFunctor ≅
      sliceComparisonFiberFunctor p₀ q₀ L hLfull hLfaith pLarge mp p q ipCan iqCan T := by
  let π₀ := TauCeti.Stack.twoFiberProduct.fst.{0, 1, 0, 1} pLarge (liftStrongTrans.{1} q₀ ≫ L)
  let p₀' := TauCeti.Stack.twoFiberProduct.snd.{0, 1, 0, 1} pLarge (liftStrongTrans.{1} q₀ ≫ L)
  let γ := sliceComparisonGamma p₀ q₀ L hLfull hLfaith pLarge mp p q ipCan iqCan
  let eLift := twoFibreProductLift.{1, 0, 0, 1} (liftStrongTrans.{1} p) (liftStrongTrans.{1} q)
    (sliceExtensionMapDown π₀) (sliceExtensionMapDown p₀') γ
  let eFst := twoFibreProductLift_fstIso.{1, 0, 0, 1} (liftStrongTrans.{1} p) (liftStrongTrans.{1} q)
    (sliceExtensionMapDown π₀) (sliceExtensionMapDown p₀') γ
  let eSnd := twoFibreProductLift_sndIso.{1, 0, 0, 1} (liftStrongTrans.{1} p) (liftStrongTrans.{1} q)
    (sliceExtensionMapDown π₀) (sliceExtensionMapDown p₀') γ
  have hcomm := twoFibreProductLift_comm.{1, 0, 0, 1} (liftStrongTrans.{1} p) (liftStrongTrans.{1} q)
    (sliceExtensionMapDown π₀) (sliceExtensionMapDown p₀') γ
  refine NatIso.ofComponents
    (fun a => CategoricalPullback.mkIso
      (modIsoApp eFst ⟨op T⟩ a)
      (modIsoApp eSnd ⟨op T⟩ a)
      (by
        have hc := congrArg (fun m => (m.as.app ⟨op T⟩).toNatTrans.app a) hcomm
        change ((liftStrongTrans.{1} p).app ⟨op T⟩).toFunctor.map ((eFst.hom.as.app ⟨op T⟩).toNatTrans.app a) ≫
            (γ.hom.as.app ⟨op T⟩).toNatTrans.app a =
            𝟙 _ ≫ ((eLift.app ⟨op T⟩).toFunctor.obj a).iso.hom ≫ 𝟙 _ ≫
              ((liftStrongTrans.{1} q).app ⟨op T⟩).toFunctor.map ((eSnd.hom.as.app ⟨op T⟩).toNatTrans.app a) at hc
        erw [Category.id_comp, Category.id_comp] at hc
        have hhomF : (modIsoApp eFst ⟨op T⟩ a).hom =
            (eFst.hom.as.app ⟨op T⟩).toNatTrans.app a := by simp [modIsoApp]
        have hhomS : (modIsoApp eSnd ⟨op T⟩ a).hom =
            (eSnd.hom.as.app ⟨op T⟩).toNatTrans.app a := by simp [modIsoApp]
        rw [hhomF, hhomS]
        exact hc))
    (fun {a b} φ => by
      apply CategoricalPullback.hom_ext
      · have hhom_a : (modIsoApp eFst ⟨op T⟩ a).hom =
            (eFst.hom.as.app ⟨op T⟩).toNatTrans.app a := by simp [modIsoApp]
        have hhom_b : (modIsoApp eFst ⟨op T⟩ b).hom =
            (eFst.hom.as.app ⟨op T⟩).toNatTrans.app b := by simp [modIsoApp]
        show ((TauCeti.Stack.twoFiberProduct.fst.{0, 1, 0, 1} (liftStrongTrans.{1} p) (liftStrongTrans.{1} q)).app
              ⟨op T⟩).toFunctor.map
              (((twoFibreProductLift.{1, 0, 0, 1} (liftStrongTrans.{1} p) (liftStrongTrans.{1} q)
                (sliceExtensionMapDown π₀) (sliceExtensionMapDown p₀') γ).app
                ⟨op T⟩).toFunctor.map φ) ≫ (modIsoApp eFst ⟨op T⟩ b).hom =
            ((modIsoApp eFst ⟨op T⟩ a).hom ≫
              ((sliceExtensionMapDown π₀).app ⟨op T⟩).toFunctor.map φ)
        rw [hhom_a, hhom_b]
        exact (eFst.hom.as.app ⟨op T⟩).toNatTrans.naturality φ
      · have hhom_a : (modIsoApp eSnd ⟨op T⟩ a).hom =
            (eSnd.hom.as.app ⟨op T⟩).toNatTrans.app a := by simp [modIsoApp]
        have hhom_b : (modIsoApp eSnd ⟨op T⟩ b).hom =
            (eSnd.hom.as.app ⟨op T⟩).toNatTrans.app b := by simp [modIsoApp]
        show ((TauCeti.Stack.twoFiberProduct.snd.{0, 1, 0, 1} (liftStrongTrans.{1} p) (liftStrongTrans.{1} q)).app
              ⟨op T⟩).toFunctor.map
              (((twoFibreProductLift.{1, 0, 0, 1} (liftStrongTrans.{1} p) (liftStrongTrans.{1} q)
                (sliceExtensionMapDown π₀) (sliceExtensionMapDown p₀') γ).app
                ⟨op T⟩).toFunctor.map φ) ≫ (modIsoApp eSnd ⟨op T⟩ b).hom =
            ((modIsoApp eSnd ⟨op T⟩ a).hom ≫
              ((sliceExtensionMapDown p₀').app ⟨op T⟩).toFunctor.map φ)
        rw [hhom_a, hhom_b]
        exact (eSnd.hom.as.app ⟨op T⟩).toNatTrans.naturality φ)

set_option backward.isDefEq.respectTransparency false in
private lemma sliceComparisonFiberFunctor_faithful
    (ipCan : canonicalSliceInclusion M₀ ≫ (Over.forget S).op.toPseudofunctor.whiskerLeft p ≅
      p₀ ≫ canonicalSliceInclusion B₀)
    (iqCan : canonicalSliceInclusion C₀ ≫ (Over.forget S).op.toPseudofunctor.whiskerLeft q ≅
      q₀ ≫ canonicalSliceInclusion B₀)
    (T : C) :
    (sliceComparisonFiberFunctor p₀ q₀ L hLfull hLfaith pLarge mp p q ipCan iqCan T).Faithful := by
  let U₀ := TauCeti.Stack.twoFiberProduct.{0, 1, 0, 1} pLarge (liftStrongTrans.{1} q₀ ≫ L)
  let π₀ := TauCeti.Stack.twoFiberProduct.fst.{0, 1, 0, 1} pLarge (liftStrongTrans.{1} q₀ ≫ L)
  let p₀' := TauCeti.Stack.twoFiberProduct.snd.{0, 1, 0, 1} pLarge (liftStrongTrans.{1} q₀ ≫ L)
  refine ⟨fun {a b} {φ₁ φ₂} h => ?_⟩
  induction a using fiber_rec with
  | h ga xa =>
    induction b using fiber_rec with
    | h gb xb =>
      have hgab : ga = gb := sliceExtension_g_eq_of_hom φ₁
      subst hgab
      have _ := inclFibre_full (F := U₀) T ga
      obtain ⟨u₁, hu₁⟩ := (inclFibre (F := U₀) T ga).map_surjective φ₁
      obtain ⟨u₂, hu₂⟩ := (inclFibre (F := U₀) T ga).map_surjective φ₂
      subst hu₁ hu₂
      have hfst : (sliceExtensionFiberMap π₀ T).map ((inclFibre (F := U₀) T ga).map u₁) =
          (sliceExtensionFiberMap π₀ T).map ((inclFibre (F := U₀) T ga).map u₂) :=
        congrArg (fun k => k.fst.down) h
      have hsnd : (sliceExtensionFiberMap p₀' T).map ((inclFibre (F := U₀) T ga).map u₁) =
          (sliceExtensionFiberMap p₀' T).map ((inclFibre (F := U₀) T ga).map u₂) :=
        congrArg (fun k => k.snd.down) h
      have hfst1 : (sliceExtensionFiberMap π₀ T).map ((inclFibre (F := U₀) T ga).map u₁) =
          (inclFibre (F := M₀) T ga).map u₁.fst.down :=
        SliceExtension.hom_ext (sliceExtensionCoGrothMap_map_ι π₀ (Over.mk ga) u₁)
      have hfst2 : (sliceExtensionFiberMap π₀ T).map ((inclFibre (F := U₀) T ga).map u₂) =
          (inclFibre (F := M₀) T ga).map u₂.fst.down :=
        SliceExtension.hom_ext (sliceExtensionCoGrothMap_map_ι π₀ (Over.mk ga) u₂)
      have hsnd1 : (sliceExtensionFiberMap p₀' T).map ((inclFibre (F := U₀) T ga).map u₁) =
          (inclFibre (F := C₀) T ga).map u₁.snd.down :=
        SliceExtension.hom_ext (sliceExtensionCoGrothMap_map_ι p₀' (Over.mk ga) u₁)
      have hsnd2 : (sliceExtensionFiberMap p₀' T).map ((inclFibre (F := U₀) T ga).map u₂) =
          (inclFibre (F := C₀) T ga).map u₂.snd.down :=
        SliceExtension.hom_ext (sliceExtensionCoGrothMap_map_ι p₀' (Over.mk ga) u₂)
      rw [hfst1, hfst2] at hfst
      rw [hsnd1, hsnd2] at hsnd
      have _ := inclFibre_faithful (F := M₀) T ga
      have _ := inclFibre_faithful (F := C₀) T ga
      have hu_fst : u₁.fst = u₂.fst :=
        ULift.ext ((inclFibre (F := M₀) T ga).map_injective hfst)
      have hu_snd : u₁.snd = u₂.snd :=
        ULift.ext ((inclFibre (F := C₀) T ga).map_injective hsnd)
      have hu : u₁ = u₂ := CategoricalPullback.hom_ext hu_fst hu_snd
      rw [hu]

set_option backward.isDefEq.respectTransparency false in
private lemma sliceComparisonFiberFunctor_full
    (ipCan : canonicalSliceInclusion M₀ ≫ (Over.forget S).op.toPseudofunctor.whiskerLeft p ≅
      p₀ ≫ canonicalSliceInclusion B₀)
    (iqCan : canonicalSliceInclusion C₀ ≫ (Over.forget S).op.toPseudofunctor.whiskerLeft q ≅
      q₀ ≫ canonicalSliceInclusion B₀)
    (T : C) :
    (sliceComparisonFiberFunctor p₀ q₀ L hLfull hLfaith pLarge mp p q ipCan iqCan T).Full := by
  let U₀ := TauCeti.Stack.twoFiberProduct.{0, 1, 0, 1} pLarge (liftStrongTrans.{1} q₀ ≫ L)
  let π₀ := TauCeti.Stack.twoFiberProduct.fst.{0, 1, 0, 1} pLarge (liftStrongTrans.{1} q₀ ≫ L)
  let p₀' := TauCeti.Stack.twoFiberProduct.snd.{0, 1, 0, 1} pLarge (liftStrongTrans.{1} q₀ ≫ L)
  let E := sliceComparisonFiberFunctor p₀ q₀ L hLfull hLfaith pLarge mp p q ipCan iqCan T
  refine CategoryTheory.Functor.Full.mk fun {a b} ψ => ?_
  have hgen : ∀ (a b : (totalProj U₀).Fiber T) (ψ : E.obj a ⟶ E.obj b),
      ∃ φ : a ⟶ b, E.map φ = ψ := by
    intro a b
    induction a using fiber_rec with
    | h ga xa =>
      induction b using fiber_rec with
      | h gb xb =>
        intro ψ
        have hgab : ga = gb := sliceExtension_g_eq_of_hom ψ.fst.down
        subst hgab
        let t : LocallyDiscrete (Over S)ᵒᵖ := ⟨op (Over.mk ga)⟩
        have _ := inclFibre_full (F := M₀) T ga
        have _ := inclFibre_full (F := C₀) T ga
        have _ := inclFibre_faithful (F := B₀) T ga
        obtain ⟨u₁, hu₁⟩ := (inclFibre (F := M₀) T ga).map_surjective ψ.fst.down
        obtain ⟨u₂, hu₂⟩ := (inclFibre (F := C₀) T ga).map_surjective ψ.snd.down
        have hψw : (p.app ⟨op T⟩).toFunctor.map ((inclFibre (F := M₀) T ga).map u₁) ≫
            ((ipCan.hom.as.app t).toNatTrans.app xb.fst ≫
              (inclFibre (F := B₀) T ga).map
                (liftCommIso p₀ q₀ L hLfull hLfaith pLarge mp t xb).hom ≫
              (iqCan.inv.as.app t).toNatTrans.app xb.snd) =
            ((ipCan.hom.as.app t).toNatTrans.app xa.fst ≫
              (inclFibre (F := B₀) T ga).map
                (liftCommIso p₀ q₀ L hLfull hLfaith pLarge mp t xa).hom ≫
              (iqCan.inv.as.app t).toNatTrans.app xa.snd) ≫
            (q.app ⟨op T⟩).toFunctor.map ((inclFibre (F := C₀) T ga).map u₂) := by
          have hw := congrArg ULift.down ψ.w
          erw [catULift_comp_down (sliceExtension B₀) ⟨op T⟩,
            catULift_comp_down (sliceExtension B₀) ⟨op T⟩] at hw
          have h1 := sliceComparisonGammaObj_mk p₀ q₀ L hLfull hLfaith pLarge mp p q ipCan iqCan ga xa
          have h2 := sliceComparisonGammaObj_mk p₀ q₀ L hLfull hLfaith pLarge mp p q ipCan iqCan ga xb
          change (p.app ⟨op T⟩).toFunctor.map ψ.fst.down ≫
              (sliceComparisonGammaObj p₀ q₀ L hLfull hLfaith pLarge mp p q ipCan iqCan T
                (SliceExtension.mk ga xb)).hom =
              (sliceComparisonGammaObj p₀ q₀ L hLfull hLfaith pLarge mp p q ipCan iqCan T
                (SliceExtension.mk ga xa)).hom ≫
              (q.app ⟨op T⟩).toFunctor.map ψ.snd.down at hw
          rw [h1, h2, ← hu₁, ← hu₂] at hw
          exact hw
        have hip_nat : (p.app ⟨op T⟩).toFunctor.map ((inclFibre (F := M₀) T ga).map u₁) ≫
            (ipCan.hom.as.app t).toNatTrans.app xb.fst =
            (ipCan.hom.as.app t).toNatTrans.app xa.fst ≫
            (inclFibre (F := B₀) T ga).map ((p₀.app t).toFunctor.map u₁) :=
          (ipCan.hom.as.app t).toNatTrans.naturality u₁
        have hiq_nat : (inclFibre (F := B₀) T ga).map ((q₀.app t).toFunctor.map u₂) ≫
            (iqCan.inv.as.app t).toNatTrans.app xb.snd =
            (iqCan.inv.as.app t).toNatTrans.app xa.snd ≫
            (q.app ⟨op T⟩).toFunctor.map ((inclFibre (F := C₀) T ga).map u₂) :=
          (iqCan.inv.as.app t).toNatTrans.naturality u₂
        have hmB_incl : (inclFibre (F := B₀) T ga).map
            ((p₀.app t).toFunctor.map u₁ ≫
              (liftCommIso p₀ q₀ L hLfull hLfaith pLarge mp t xb).hom) =
            (inclFibre (F := B₀) T ga).map
              ((liftCommIso p₀ q₀ L hLfull hLfaith pLarge mp t xa).hom ≫
                (q₀.app t).toFunctor.map u₂) := by
          have heq1 : (ipCan.hom.as.app t).toNatTrans.app xa.fst ≫
              ((inclFibre (F := B₀) T ga).map
                ((p₀.app t).toFunctor.map u₁ ≫
                  (liftCommIso p₀ q₀ L hLfull hLfaith pLarge mp t xb).hom)) ≫
              (iqCan.inv.as.app t).toNatTrans.app xb.snd =
              (ipCan.hom.as.app t).toNatTrans.app xa.fst ≫
              ((inclFibre (F := B₀) T ga).map
                ((liftCommIso p₀ q₀ L hLfull hLfaith pLarge mp t xa).hom ≫
                  (q₀.app t).toFunctor.map u₂)) ≫
              (iqCan.inv.as.app t).toNatTrans.app xb.snd := by
            simp only [CategoryTheory.Functor.map_comp, Category.assoc]
            rw [← Category.assoc ((ipCan.hom.as.app t).toNatTrans.app xa.fst), ← hip_nat,
              Category.assoc, hψw, Category.assoc, Category.assoc, ← hiq_nat]
          have hL_cancel := congrArg ((ipCan.inv.as.app t).toNatTrans.app xa.fst ≫ ·) heq1
          have hR_cancel := congrArg (· ≫ (iqCan.hom.as.app t).toNatTrans.app xb.snd) hL_cancel
          have hip_inv : (ipCan.inv.as.app t).toNatTrans.app xa.fst ≫
              (ipCan.hom.as.app t).toNatTrans.app xa.fst = 𝟙 _ := by
            have h := (modIsoApp ipCan t xa.fst).inv_hom_id
            have hhom : (modIsoApp ipCan t xa.fst).hom =
                (ipCan.hom.as.app t).toNatTrans.app xa.fst := by simp [modIsoApp]
            have hinv : (modIsoApp ipCan t xa.fst).inv =
                (ipCan.inv.as.app t).toNatTrans.app xa.fst := by simp [modIsoApp]
            rw [hhom, hinv] at h
            exact h
          have hiq_inv : (iqCan.inv.as.app t).toNatTrans.app xb.snd ≫
              (iqCan.hom.as.app t).toNatTrans.app xb.snd = 𝟙 _ := by
            have h := (modIsoApp iqCan t xb.snd).inv_hom_id
            have hhom : (modIsoApp iqCan t xb.snd).hom =
                (iqCan.hom.as.app t).toNatTrans.app xb.snd := by simp [modIsoApp]
            have hinv : (modIsoApp iqCan t xb.snd).inv =
                (iqCan.inv.as.app t).toNatTrans.app xb.snd := by simp [modIsoApp]
            rw [hhom, hinv] at h
            exact h
          simp only [← Category.assoc] at hR_cancel
          erw [hip_inv, Category.id_comp, Category.id_comp] at hR_cancel
          simp only [Category.assoc] at hR_cancel
          erw [hiq_inv, Category.comp_id, Category.comp_id] at hR_cancel
          exact hR_cancel
        have hmB : (p₀.app t).toFunctor.map u₁ ≫
            (liftCommIso p₀ q₀ L hLfull hLfaith pLarge mp t xb).hom =
            (liftCommIso p₀ q₀ L hLfull hLfaith pLarge mp t xa).hom ≫
            (q₀.app t).toFunctor.map u₂ :=
          (inclFibre (F := B₀) T ga).map_injective hmB_incl
        have huw : (pLarge.app t).toFunctor.map (ULift.up u₁) ≫ xb.iso.hom =
            xa.iso.hom ≫ ((liftStrongTrans.{1} q₀ ≫ L).app t).toFunctor.map (ULift.up u₂) := by
          have hL := congrArg (fun k => (L.app t).toFunctor.map ((ULiftHom.up (C := B₀.obj t)).map k)) hmB
          erw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp,
            liftCommIso_spec p₀ q₀ L hLfull hLfaith pLarge mp t xb,
            liftCommIso_spec p₀ q₀ L hLfull hLfaith pLarge mp t xa] at hL
          have hmp : ((liftStrongTrans.{1} p₀ ≫ L).app t).toFunctor.map (ULift.up u₁) ≫
              (mp.hom.as.app t).toNatTrans.app xb.fst =
              (mp.hom.as.app t).toNatTrans.app xa.fst ≫
              (pLarge.app t).toFunctor.map (ULift.up u₁) :=
            (mp.hom.as.app t).toNatTrans.naturality (ULift.up u₁)
          have hL' : (mp.hom.as.app t).toNatTrans.app xa.fst ≫
              ((pLarge.app t).toFunctor.map (ULift.up u₁) ≫ xb.iso.hom) =
              (mp.hom.as.app t).toNatTrans.app xa.fst ≫
              (xa.iso.hom ≫ ((liftStrongTrans.{1} q₀ ≫ L).app t).toFunctor.map (ULift.up u₂)) := by
            calc (mp.hom.as.app t).toNatTrans.app xa.fst ≫
                  ((pLarge.app t).toFunctor.map (ULift.up u₁) ≫ xb.iso.hom)
                = (((liftStrongTrans.{1} p₀ ≫ L).app t).toFunctor.map (ULift.up u₁) ≫
                    (mp.hom.as.app t).toNatTrans.app xb.fst) ≫ xb.iso.hom := by
                  rw [← Category.assoc, ← hmp]
              _ = (L.app t).toFunctor.map ((ULiftHom.up (C := B₀.obj t)).map ((p₀.app t).toFunctor.map u₁)) ≫
                    ((mp.hom.as.app t).toNatTrans.app xb.fst ≫ xb.iso.hom) := by
                  rw [Category.assoc]; rfl
              _ = ((mp.hom.as.app t).toNatTrans.app xa.fst ≫ xa.iso.hom) ≫
                    (L.app t).toFunctor.map ((ULiftHom.up (C := B₀.obj t)).map ((q₀.app t).toFunctor.map u₂)) := hL
              _ = _ := by rw [Category.assoc]; rfl
          have hcancel := congrArg ((mp.inv.as.app t).toNatTrans.app xa.fst ≫ ·) hL'
          have hmp_inv : (mp.inv.as.app t).toNatTrans.app xa.fst ≫
              (mp.hom.as.app t).toNatTrans.app xa.fst = 𝟙 _ := by
            have h := (modIsoApp mp t xa.fst).inv_hom_id
            have hhom : (modIsoApp mp t xa.fst).hom =
                (mp.hom.as.app t).toNatTrans.app xa.fst := by simp [modIsoApp]
            have hinv : (modIsoApp mp t xa.fst).inv =
                (mp.inv.as.app t).toNatTrans.app xa.fst := by simp [modIsoApp]
            rw [hhom, hinv] at h
            exact h
          simp only [← Category.assoc] at hcancel
          rw [hmp_inv, Category.id_comp, Category.id_comp] at hcancel
          exact hcancel
        let u : xa ⟶ xb := ⟨ULift.up u₁, ULift.up u₂, huw⟩
        refine ⟨(inclFibre (F := U₀) T ga).map u, ?_⟩
        apply CategoricalPullback.hom_ext
        · apply ULift.ext
          exact (SliceExtension.hom_ext (sliceExtensionCoGrothMap_map_ι π₀ (Over.mk ga) u)).trans hu₁
        · apply ULift.ext
          exact (SliceExtension.hom_ext (sliceExtensionCoGrothMap_map_ι p₀' (Over.mk ga) u)).trans hu₂
  exact hgen a b ψ

set_option backward.isDefEq.respectTransparency false in
private lemma sliceComparisonFiberFunctor_essSurj
    (ipCan : canonicalSliceInclusion M₀ ≫ (Over.forget S).op.toPseudofunctor.whiskerLeft p ≅
      p₀ ≫ canonicalSliceInclusion B₀)
    (iqCan : canonicalSliceInclusion C₀ ≫ (Over.forget S).op.toPseudofunctor.whiskerLeft q ≅
      q₀ ≫ canonicalSliceInclusion B₀)
    (T : C) :
    (sliceComparisonFiberFunctor p₀ q₀ L hLfull hLfaith pLarge mp p q ipCan iqCan T).EssSurj := by
  let U₀ := TauCeti.Stack.twoFiberProduct.{0, 1, 0, 1} pLarge (liftStrongTrans.{1} q₀ ≫ L)
  let E := sliceComparisonFiberFunctor p₀ q₀ L hLfull hLfaith pLarge mp p q ipCan iqCan T
  refine ⟨fun z => ?_⟩
  have hgen : ∀ (a₁ : (totalProj M₀).Fiber T) (a₂ : (totalProj C₀).Fiber T)
      (e : (p.app ⟨op T⟩).toFunctor.obj a₁ ≅ (q.app ⟨op T⟩).toFunctor.obj a₂),
      ∃ a : (totalProj U₀).Fiber T,
        Nonempty (E.obj a ≅
          ({ fst := a₁, snd := a₂,
             iso := (ULiftHom.up (C := (sliceExtension B₀).obj ⟨op T⟩)).mapIso e } :
            (TauCeti.Stack.twoFiberProduct.{0, 1, 0, 1} (liftStrongTrans.{1} p) (liftStrongTrans.{1} q)).obj ⟨op T⟩)) := by
    intro a₁ a₂
    induction a₁ using fiber_rec with
    | h g₁ x₁ =>
      induction a₂ using fiber_rec with
      | h g₂ x₂ =>
        intro e
        let t₁ : LocallyDiscrete (Over S)ᵒᵖ := ⟨op (Over.mk g₁)⟩
        let t₂ : LocallyDiscrete (Over S)ᵒᵖ := ⟨op (Over.mk g₂)⟩
        let β : SliceExtension.mk g₁ ((p₀.app t₁).toFunctor.obj x₁) ≅
            SliceExtension.mk g₂ ((q₀.app t₂).toFunctor.obj x₂) :=
          (modIsoApp ipCan t₁ x₁).symm ≪≫ e ≪≫ modIsoApp iqCan t₂ x₂
        have hg : g₁ = g₂ := sliceExtension_g_eq_of_hom β.hom
        subst hg
        have _ := inclFibre_full (F := B₀) T g₁
        have _ := inclFibre_faithful (F := B₀) T g₁
        let m₀ : (p₀.app t₁).toFunctor.obj x₁ ≅ (q₀.app t₁).toFunctor.obj x₂ :=
          (CategoryTheory.Functor.FullyFaithful.ofFullyFaithful
            (inclFibre (F := B₀) T g₁)).preimageIso β
        have hm₀ : (inclFibre (F := B₀) T g₁).map m₀.hom = β.hom :=
          (CategoryTheory.Functor.FullyFaithful.ofFullyFaithful
            (inclFibre (F := B₀) T g₁)).map_preimage β.hom
        let isoF : (pLarge.app t₁).toFunctor.obj x₁ ≅
            ((liftStrongTrans.{1} q₀ ≫ L).app t₁).toFunctor.obj x₂ :=
          (modIsoApp mp t₁ x₁).symm ≪≫
            (L.app t₁).toFunctor.mapIso ((ULiftHom.up (C := B₀.obj t₁)).mapIso m₀)
        let x : U₀.obj t₁ := ⟨x₁, x₂, isoF⟩
        have hm_eq : (liftCommIso p₀ q₀ L hLfull hLfaith pLarge mp t₁ x).hom = m₀.hom := by
          have _ := hLfaith t₁
          apply congrArg ULift.down
          apply (L.app t₁).toFunctor.map_injective
          change (L.app t₁).toFunctor.map
              ((ULiftHom.up (C := B₀.obj t₁)).map
                (liftCommIso p₀ q₀ L hLfull hLfaith pLarge mp t₁ x).hom) =
            (L.app t₁).toFunctor.map ((ULiftHom.up (C := B₀.obj t₁)).map m₀.hom)
          rw [liftCommIso_spec p₀ q₀ L hLfull hLfaith pLarge mp t₁ x]
          have hhom : (modIsoApp mp t₁ x₁).hom = (mp.hom.as.app t₁).toNatTrans.app x₁ := by
            simp [modIsoApp]
          have hiso : x.iso.hom =
              (modIsoApp mp t₁ x₁).inv ≫
                (L.app t₁).toFunctor.map ((ULiftHom.up (C := B₀.obj t₁)).map m₀.hom) := rfl
          rw [hiso, ← hhom, ← Category.assoc, (modIsoApp mp t₁ x₁).hom_inv_id, Category.id_comp]
        refine ⟨SliceExtension.mk g₁ x, ⟨CategoricalPullback.mkIso (Iso.refl _) (Iso.refl _) ?_⟩⟩
        apply ULift.ext
        have hobj : (sliceComparisonGammaObj p₀ q₀ L hLfull hLfaith pLarge mp p q ipCan iqCan T
            (SliceExtension.mk g₁ x)).hom = e.hom := by
          rw [sliceComparisonGammaObj_mk, hm_eq, hm₀]
          have hhom_ip : (modIsoApp ipCan t₁ x₁).hom =
              (ipCan.hom.as.app t₁).toNatTrans.app x₁ := by simp [modIsoApp]
          have hinv_ip : (modIsoApp ipCan t₁ x₁).inv =
              (ipCan.inv.as.app t₁).toNatTrans.app x₁ := by simp [modIsoApp]
          have hhom_iq : (modIsoApp iqCan t₁ x₂).hom =
              (iqCan.hom.as.app t₁).toNatTrans.app x₂ := by simp [modIsoApp]
          have hinv_iq : (modIsoApp iqCan t₁ x₂).inv =
              (iqCan.inv.as.app t₁).toNatTrans.app x₂ := by simp [modIsoApp]
          have hβ : β.hom =
              (modIsoApp ipCan t₁ x₁).inv ≫ e.hom ≫ (modIsoApp iqCan t₁ x₂).hom := rfl
          rw [hβ, hinv_ip, hhom_iq]
          have hId_ip : (ipCan.hom.as.app t₁).toNatTrans.app x₁ ≫
              (ipCan.inv.as.app t₁).toNatTrans.app x₁ = 𝟙 _ := by
            have h := (modIsoApp ipCan t₁ x₁).hom_inv_id
            rw [hhom_ip, hinv_ip] at h
            exact h
          have hId_iq : (iqCan.hom.as.app t₁).toNatTrans.app x₂ ≫
              (iqCan.inv.as.app t₁).toNatTrans.app x₂ = 𝟙 _ := by
            have h := (modIsoApp iqCan t₁ x₂).hom_inv_id
            rw [hhom_iq, hinv_iq] at h
            exact h
          simp only [Category.assoc]
          erw [← Category.assoc ((ipCan.hom.as.app t₁).toNatTrans.app x₁),
            hId_ip, Category.id_comp,
            hId_iq, Category.comp_id]
        erw [catULift_comp_down (sliceExtension B₀) ⟨op T⟩,
          catULift_comp_down (sliceExtension B₀) ⟨op T⟩,
          CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id,
          Category.id_comp, Category.comp_id]
        exact hobj.symm
  let e0 : (p.app ⟨op T⟩).toFunctor.obj z.fst ≅ (q.app ⟨op T⟩).toFunctor.obj z.snd :=
    { hom := z.iso.hom.down
      inv := z.iso.inv.down
      hom_inv_id := congrArg ULift.down z.iso.hom_inv_id
      inv_hom_id := congrArg ULift.down z.iso.inv_hom_id }
  obtain ⟨a, ⟨iso⟩⟩ := hgen z.fst z.snd e0
  exact ⟨a, ⟨iso⟩⟩

private def sliceComparisonCanIso
    {P₀ : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{0, 1}}
    {r₀ : P₀ ⟶ B₀} {r : sliceExtension P₀ ⟶ sliceExtension B₀}
    {iP : P₀ ⟶ (Over.forget S).op.toPseudofunctor.comp (sliceExtension P₀)}
    {iB : B₀ ⟶ (Over.forget S).op.toPseudofunctor.comp (sliceExtension B₀)}
    (ir : iP ≫ (Over.forget S).op.toPseudofunctor.whiskerLeft r ≅ r₀ ≫ iB)
    (eP : iP ≅ canonicalSliceInclusion P₀)
    (eB : iB ≅ canonicalSliceInclusion B₀) :
    canonicalSliceInclusion P₀ ≫ (Over.forget S).op.toPseudofunctor.whiskerLeft r ≅
      r₀ ≫ canonicalSliceInclusion B₀ :=
  (Bicategory.whiskerRightIso eP.symm ((Over.forget S).op.toPseudofunctor.whiskerLeft r)) ≪≫
    ir ≪≫ (Bicategory.whiskerLeftIso r₀ eB)

private def sliceComparisonEAbs
    (ipCan : canonicalSliceInclusion M₀ ≫ (Over.forget S).op.toPseudofunctor.whiskerLeft p ≅
      p₀ ≫ canonicalSliceInclusion B₀)
    (iqCan : canonicalSliceInclusion C₀ ≫ (Over.forget S).op.toPseudofunctor.whiskerLeft q ≅
      q₀ ≫ canonicalSliceInclusion B₀) :
    sliceExtension (TauCeti.Stack.twoFiberProduct.{0, 1, 0, 1} pLarge (liftStrongTrans.{1} q₀ ≫ L)) ⟶
      (TauCeti.Stack.twoFiberProduct.{1, 0, 0, 1} p q).comp catULift.{1} :=
  twoFibreProductLift.{1, 0, 0, 1} (liftStrongTrans.{1} p) (liftStrongTrans.{1} q)
    (sliceExtensionMapDown (TauCeti.Stack.twoFiberProduct.fst.{0, 1, 0, 1} pLarge (liftStrongTrans.{1} q₀ ≫ L)))
    (sliceExtensionMapDown (TauCeti.Stack.twoFiberProduct.snd.{0, 1, 0, 1} pLarge (liftStrongTrans.{1} q₀ ≫ L)))
    (sliceComparisonGamma p₀ q₀ L hLfull hLfaith pLarge mp p q ipCan iqCan) ≫
  twoFibreProductULift p q

private def sliceComparisonHπAbs
    (ipCan : canonicalSliceInclusion M₀ ≫ (Over.forget S).op.toPseudofunctor.whiskerLeft p ≅
      p₀ ≫ canonicalSliceInclusion B₀)
    (iqCan : canonicalSliceInclusion C₀ ≫ (Over.forget S).op.toPseudofunctor.whiskerLeft q ≅
      q₀ ≫ canonicalSliceInclusion B₀) :
    sliceComparisonEAbs p₀ q₀ L hLfull hLfaith pLarge mp p q ipCan iqCan ≫
        liftStrongTrans.{1} (TauCeti.Stack.twoFiberProduct.fst.{1, 0, 0, 1} p q) ≅
      sliceExtensionMapDown (TauCeti.Stack.twoFiberProduct.fst.{0, 1, 0, 1} pLarge (liftStrongTrans.{1} q₀ ≫ L)) :=
  let π₀ := TauCeti.Stack.twoFiberProduct.fst.{0, 1, 0, 1} pLarge (liftStrongTrans.{1} q₀ ≫ L)
  let p₀' := TauCeti.Stack.twoFiberProduct.snd.{0, 1, 0, 1} pLarge (liftStrongTrans.{1} q₀ ≫ L)
  let γ := sliceComparisonGamma p₀ q₀ L hLfull hLfaith pLarge mp p q ipCan iqCan
  let eLift := twoFibreProductLift.{1, 0, 0, 1} (liftStrongTrans.{1} p) (liftStrongTrans.{1} q)
    (sliceExtensionMapDown π₀) (sliceExtensionMapDown p₀') γ
  (α_ eLift (twoFibreProductULift p q) (liftStrongTrans.{1} (TauCeti.Stack.twoFiberProduct.fst.{1, 0, 0, 1} p q))) ≪≫
    (Bicategory.whiskerLeftIso eLift (twoFibreProductULift_fstIso p q)) ≪≫
    twoFibreProductLift_fstIso.{1, 0, 0, 1} (liftStrongTrans.{1} p) (liftStrongTrans.{1} q)
      (sliceExtensionMapDown π₀) (sliceExtensionMapDown p₀') γ

private def sliceComparisonHpAbs
    (ipCan : canonicalSliceInclusion M₀ ≫ (Over.forget S).op.toPseudofunctor.whiskerLeft p ≅
      p₀ ≫ canonicalSliceInclusion B₀)
    (iqCan : canonicalSliceInclusion C₀ ≫ (Over.forget S).op.toPseudofunctor.whiskerLeft q ≅
      q₀ ≫ canonicalSliceInclusion B₀) :
    sliceComparisonEAbs p₀ q₀ L hLfull hLfaith pLarge mp p q ipCan iqCan ≫
        liftStrongTrans.{1} (TauCeti.Stack.twoFiberProduct.snd.{1, 0, 0, 1} p q) ≅
      sliceExtensionMapDown (TauCeti.Stack.twoFiberProduct.snd.{0, 1, 0, 1} pLarge (liftStrongTrans.{1} q₀ ≫ L)) :=
  let π₀ := TauCeti.Stack.twoFiberProduct.fst.{0, 1, 0, 1} pLarge (liftStrongTrans.{1} q₀ ≫ L)
  let p₀' := TauCeti.Stack.twoFiberProduct.snd.{0, 1, 0, 1} pLarge (liftStrongTrans.{1} q₀ ≫ L)
  let γ := sliceComparisonGamma p₀ q₀ L hLfull hLfaith pLarge mp p q ipCan iqCan
  let eLift := twoFibreProductLift.{1, 0, 0, 1} (liftStrongTrans.{1} p) (liftStrongTrans.{1} q)
    (sliceExtensionMapDown π₀) (sliceExtensionMapDown p₀') γ
  (α_ eLift (twoFibreProductULift p q) (liftStrongTrans.{1} (TauCeti.Stack.twoFiberProduct.snd.{1, 0, 0, 1} p q))) ≪≫
    (Bicategory.whiskerLeftIso eLift (twoFibreProductULift_sndIso p q)) ≪≫
    twoFibreProductLift_sndIso.{1, 0, 0, 1} (liftStrongTrans.{1} p) (liftStrongTrans.{1} q)
      (sliceExtensionMapDown π₀) (sliceExtensionMapDown p₀') γ

private lemma sliceComparisonAbs_isEquivalence
    (ipCan : canonicalSliceInclusion M₀ ≫ (Over.forget S).op.toPseudofunctor.whiskerLeft p ≅
      p₀ ≫ canonicalSliceInclusion B₀)
    (iqCan : canonicalSliceInclusion C₀ ≫ (Over.forget S).op.toPseudofunctor.whiskerLeft q ≅
      q₀ ≫ canonicalSliceInclusion B₀)
    (T : C) :
    ((sliceComparisonEAbs p₀ q₀ L hLfull hLfaith pLarge mp p q ipCan iqCan).app ⟨op T⟩).toFunctor.IsEquivalence := by
  have hFaith := sliceComparisonFiberFunctor_faithful p₀ q₀ L hLfull hLfaith pLarge mp p q ipCan iqCan T
  have hFull := sliceComparisonFiberFunctor_full p₀ q₀ L hLfull hLfaith pLarge mp p q ipCan iqCan T
  have hEss := sliceComparisonFiberFunctor_essSurj p₀ q₀ L hLfull hLfaith pLarge mp p q ipCan iqCan T
  have hFib : (sliceComparisonFiberFunctor p₀ q₀ L hLfull hLfaith pLarge mp p q ipCan iqCan T).IsEquivalence :=
    ⟨hFaith, hFull, hEss⟩
  have hLift := @CategoryTheory.Functor.isEquivalence_of_iso _ _ _ _ _ _
    (sliceComparisonLift_app_iso p₀ q₀ L hLfull hLfaith pLarge mp p q ipCan iqCan T).symm hFib
  have hULift := twoFibreProductULiftFunctor_isEquivalence p q ⟨op T⟩
  exact @CategoryTheory.Functor.isEquivalence_trans _ _ _ _ _ _ _ _ hLift hULift

set_option backward.isDefEq.respectTransparency false in
private def threeStepProjIso
    {U₀ : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{1, 1}}
    {P₀ : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{0, 1}}
    {K : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{1, 1}}
    {H : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{0, 1}}
    (iU : U₀ ⟶ (Over.forget S).op.toPseudofunctor.comp K)
    (π₀ : U₀ ⟶ P₀.comp catULift.{1})
    (iP iP_can : P₀ ⟶ (Over.forget S).op.toPseudofunctor.comp H)
    (eP : iP ≅ iP_can)
    (g g_down : K ⟶ H.comp catULift.{1})
    (hAbs : g ≅ g_down)
    (hMid : ∀ T, (iU ≫ (Over.forget S).op.toPseudofunctor.whiskerLeft g_down).app T ≅
      (π₀ ≫ liftStrongTrans.{1} iP_can).app T)
    (T : LocallyDiscrete (Over S)ᵒᵖ) :
    (iU ≫ (Over.forget S).op.toPseudofunctor.whiskerLeft g).app T ≅
      (π₀ ≫ liftStrongTrans.{1} iP).app T :=
  let abs := (Over.forget S).op.toPseudofunctor
  let hLeft := Bicategory.whiskerLeftIso iU ((Pseudofunctor.precomp Cat abs).map₂Iso hAbs)
  let hRight := Bicategory.whiskerLeftIso π₀ (liftStrongTransIso eP.symm)
  Pseudofunctor.StrongTrans.isoApp hLeft T ≪≫
  hMid T ≪≫
  Pseudofunctor.StrongTrans.isoApp hRight T

set_option backward.isDefEq.respectTransparency false in
private lemma threeStepProjIso_naturality
    {U₀ : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{1, 1}}
    {P₀ : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{0, 1}}
    {K : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{1, 1}}
    {H : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{0, 1}}
    (iU : U₀ ⟶ (Over.forget S).op.toPseudofunctor.comp K)
    (π₀ : U₀ ⟶ P₀.comp catULift.{1})
    (iP iP_can : P₀ ⟶ (Over.forget S).op.toPseudofunctor.comp H)
    (eP : iP ≅ iP_can)
    (g g_down : K ⟶ H.comp catULift.{1})
    (hAbs : g ≅ g_down)
    (hMid : ∀ T, (iU ≫ (Over.forget S).op.toPseudofunctor.whiskerLeft g_down).app T ≅
      (π₀ ≫ liftStrongTrans.{1} iP_can).app T)
    (hMid_nat : ∀ {a b : LocallyDiscrete (Over S)ᵒᵖ} (f : a ⟶ b),
      U₀.map f ◁ (hMid b).hom ≫ ((π₀ ≫ liftStrongTrans.{1} iP_can).naturality f).hom =
        ((iU ≫ (Over.forget S).op.toPseudofunctor.whiskerLeft g_down).naturality f).hom ≫
          (hMid a).hom ▷ (((Over.forget S).op.toPseudofunctor.comp H).comp catULift.{1}).map f)
    {a b : LocallyDiscrete (Over S)ᵒᵖ} (f : a ⟶ b) :
    let abs := (Over.forget S).op.toPseudofunctor
    U₀.map f ◁ (threeStepProjIso iU π₀ iP iP_can eP g g_down hAbs hMid b).hom ≫
        ((π₀ ≫ liftStrongTrans.{1} iP).naturality f).hom =
      ((iU ≫ abs.whiskerLeft g).naturality f).hom ≫
        (threeStepProjIso iU π₀ iP iP_can eP g g_down hAbs hMid a).hom ▷
          ((abs.comp H).comp catULift.{1}).map f := by
  let abs := (Over.forget S).op.toPseudofunctor
  let hLeft := Bicategory.whiskerLeftIso iU ((Pseudofunctor.precomp Cat abs).map₂Iso hAbs)
  let hRight := Bicategory.whiskerLeftIso π₀ (liftStrongTransIso eP.symm)
  simp only [threeStepProjIso, Iso.trans_hom, Pseudofunctor.StrongTrans.isoApp_hom]
  apply Cat.Hom₂.ext
  ext x
  apply ULift.ext
  have h1x := congrArg (fun τ => (τ.toNatTrans.app x).down) (hLeft.hom.as.naturality f)
  have h2x := congrArg (fun τ => (τ.toNatTrans.app x).down) (hMid_nat f)
  have h3x := congrArg (fun τ => (τ.toNatTrans.app x).down) (hRight.hom.as.naturality f)
  change (((hLeft.hom.as.app b).toNatTrans.app ((U₀.map f).toFunctor.obj x)).down ≫
      ((hMid b).hom.toNatTrans.app ((U₀.map f).toFunctor.obj x)).down ≫
      ((hRight.hom.as.app b).toNatTrans.app ((U₀.map f).toFunctor.obj x)).down) ≫
      (((π₀ ≫ liftStrongTrans.{1} iP).naturality f).hom.toNatTrans.app x).down =
      (((iU ≫ abs.whiskerLeft g).naturality f).hom.toNatTrans.app x).down ≫
      (H.map (abs.map f)).toFunctor.map
        (((hLeft.hom.as.app a).toNatTrans.app x).down ≫
          ((hMid a).hom.toNatTrans.app x).down ≫
          ((hRight.hom.as.app a).toNatTrans.app x).down)
  change ((hLeft.hom.as.app b).toNatTrans.app ((U₀.map f).toFunctor.obj x)).down ≫
      (((iU ≫ abs.whiskerLeft g_down).naturality f).hom.toNatTrans.app x).down =
      (((iU ≫ abs.whiskerLeft g).naturality f).hom.toNatTrans.app x).down ≫
      (H.map (abs.map f)).toFunctor.map
        (((hLeft.hom.as.app a).toNatTrans.app x).down) at h1x
  change (((hMid b).hom.toNatTrans.app ((U₀.map f).toFunctor.obj x)).down ≫
      (((π₀ ≫ liftStrongTrans.{1} iP_can).naturality f).hom.toNatTrans.app x).down) =
      (((iU ≫ abs.whiskerLeft g_down).naturality f).hom.toNatTrans.app x).down ≫
      (H.map (abs.map f)).toFunctor.map
        (((hMid a).hom.toNatTrans.app x).down) at h2x
  change ((hRight.hom.as.app b).toNatTrans.app ((U₀.map f).toFunctor.obj x)).down ≫
      (((π₀ ≫ liftStrongTrans.{1} iP).naturality f).hom.toNatTrans.app x).down =
      (((π₀ ≫ liftStrongTrans.{1} iP_can).naturality f).hom.toNatTrans.app x).down ≫
      (H.map (abs.map f)).toFunctor.map
        (((hRight.hom.as.app a).toNatTrans.app x).down) at h3x
  simp only [CategoryTheory.Functor.map_comp, Category.assoc]
  rw [h3x]
  simp only [← Category.assoc]
  rw [Category.assoc (((hLeft.hom.as.app b).toNatTrans.app _).down), h2x]
  simp only [← Category.assoc]
  rw [h1x]

set_option backward.isDefEq.respectTransparency false in
private def sliceComparisonProjIso
    {U₀ : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{1, 1}}
    {P₀ : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{0, 1}}
    (π₀ : U₀ ⟶ P₀.comp catULift.{1})
    (iP : P₀ ⟶ (Over.forget S).op.toPseudofunctor.comp (sliceExtension P₀))
    (eP : iP ≅ canonicalSliceInclusion P₀)
    (g : sliceExtension U₀ ⟶ (sliceExtension P₀).comp catULift.{1})
    (hAbs : g ≅ sliceExtensionMapDown π₀)
    (T : LocallyDiscrete (Over S)ᵒᵖ) :
    (canonicalSliceInclusion U₀ ≫ (Over.forget S).op.toPseudofunctor.whiskerLeft g).app T ≅
      (π₀ ≫ liftStrongTrans.{1} iP).app T :=
  threeStepProjIso (canonicalSliceInclusion U₀) π₀ iP (canonicalSliceInclusion P₀) eP g
    (sliceExtensionMapDown π₀) hAbs (sliceExtensionMapDown_inclIsoApp π₀) T

set_option backward.isDefEq.respectTransparency false in
private lemma sliceComparisonProjIso_app_down
    {U₀ : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{1, 1}}
    {P₀ : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{0, 1}}
    (π₀ : U₀ ⟶ P₀.comp catULift.{1})
    (iP : P₀ ⟶ (Over.forget S).op.toPseudofunctor.comp (sliceExtension P₀))
    (eP : iP ≅ canonicalSliceInclusion P₀)
    (g : sliceExtension U₀ ⟶ (sliceExtension P₀).comp catULift.{1})
    (hAbs : g ≅ sliceExtensionMapDown π₀)
    (T : Over S) (x : U₀.obj ⟨op T⟩) :
    ((sliceComparisonProjIso π₀ iP eP g hAbs ⟨op T⟩).hom.toNatTrans.app x).down =
      ((hAbs.hom.as.app ⟨op T.left⟩).toNatTrans.app
        (((canonicalSliceInclusion U₀).app ⟨op T⟩).toFunctor.obj x)).down ≫
      (eP.inv.as.app ⟨op T⟩).toNatTrans.app ((π₀.app ⟨op T⟩).toFunctor.obj x) := by
  simp only [sliceComparisonProjIso, threeStepProjIso, Iso.trans_hom,
    Pseudofunctor.StrongTrans.isoApp_hom]
  change ((hAbs.hom.as.app ⟨op T.left⟩).toNatTrans.app
      (((canonicalSliceInclusion U₀).app ⟨op T⟩).toFunctor.obj x)).down ≫
    𝟙 _ ≫ (eP.inv.as.app ⟨op T⟩).toNatTrans.app ((π₀.app ⟨op T⟩).toFunctor.obj x) = _
  erw [Category.id_comp]

set_option backward.isDefEq.respectTransparency false in
private lemma sliceComparison_proj_naturality
    {U₀ : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{1, 1}}
    {P₀ : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{0, 1}}
    (π₀ : U₀ ⟶ P₀.comp catULift.{1})
    (iP : P₀ ⟶ (Over.forget S).op.toPseudofunctor.comp (sliceExtension P₀))
    (eP : iP ≅ canonicalSliceInclusion P₀)
    (g : sliceExtension U₀ ⟶ (sliceExtension P₀).comp catULift.{1})
    (hAbs : g ≅ sliceExtensionMapDown π₀)
    {a b : LocallyDiscrete (Over S)ᵒᵖ} (f : a ⟶ b) :
    let abs := (Over.forget S).op.toPseudofunctor
    let iU := canonicalSliceInclusion U₀
    U₀.map f ◁ (sliceComparisonProjIso π₀ iP eP g hAbs b).hom ≫
        ((π₀ ≫ liftStrongTrans.{1} iP).naturality f).hom =
      ((iU ≫ abs.whiskerLeft g).naturality f).hom ≫
        (sliceComparisonProjIso π₀ iP eP g hAbs a).hom ▷
          ((abs.comp (sliceExtension P₀)).comp catULift.{1}).map f :=
  threeStepProjIso_naturality (canonicalSliceInclusion U₀) π₀ iP (canonicalSliceInclusion P₀) eP g
    (sliceExtensionMapDown π₀) hAbs (sliceExtensionMapDown_inclIsoApp π₀)
    (fun f => sliceExtensionMapDown_inclIso_nat π₀ f) f

set_option backward.isDefEq.respectTransparency false in
private lemma sliceComparison_cell
    (iM : M₀ ⟶ (Over.forget S).op.toPseudofunctor.comp (sliceExtension M₀))
    (iB : B₀ ⟶ (Over.forget S).op.toPseudofunctor.comp (sliceExtension B₀))
    (iC : C₀ ⟶ (Over.forget S).op.toPseudofunctor.comp (sliceExtension C₀))
    (ip : iM ≫ (Over.forget S).op.toPseudofunctor.whiskerLeft p ≅ p₀ ≫ iB)
    (iq : iC ≫ (Over.forget S).op.toPseudofunctor.whiskerLeft q ≅ q₀ ≫ iB)
    (eM : iM ≅ canonicalSliceInclusion M₀)
    (eB : iB ≅ canonicalSliceInclusion B₀)
    (eC : iC ≅ canonicalSliceInclusion C₀)
    (T : Over S)
    (x : (TauCeti.Stack.twoFiberProduct.{0, 1, 0, 1} pLarge (liftStrongTrans.{1} q₀ ≫ L)).obj ⟨op T⟩) :
    let U₀ := TauCeti.Stack.twoFiberProduct.{0, 1, 0, 1} pLarge (liftStrongTrans.{1} q₀ ≫ L)
    let π₀ := TauCeti.Stack.twoFiberProduct.fst.{0, 1, 0, 1} pLarge (liftStrongTrans.{1} q₀ ≫ L)
    let p₀' := TauCeti.Stack.twoFiberProduct.snd.{0, 1, 0, 1} pLarge (liftStrongTrans.{1} q₀ ≫ L)
    let π := TauCeti.Stack.twoFiberProduct.fst.{1, 0, 0, 1} p q
    let p' := TauCeti.Stack.twoFiberProduct.snd.{1, 0, 0, 1} p q
    let ipCan := sliceComparisonCanIso ip eM eB
    let iqCan := sliceComparisonCanIso iq eC eB
    let eAbs := sliceComparisonEAbs p₀ q₀ L hLfull hLfaith pLarge mp p q ipCan iqCan
    let hπAbs := sliceComparisonHπAbs p₀ q₀ L hLfull hLfaith pLarge mp p q ipCan iqCan
    let hp'Abs := sliceComparisonHpAbs p₀ q₀ L hLfull hLfaith pLarge mp p q ipCan iqCan
    let t := (⟨op T⟩ : LocallyDiscrete (Over S)ᵒᵖ)
    let b := (⟨op T.left⟩ : LocallyDiscrete Cᵒᵖ)
    let y : (TauCeti.Stack.twoFiberProduct.{1, 0, 0, 1} p q).obj b :=
      (eAbs.app b).toFunctor.obj (((canonicalSliceInclusion U₀).app t).toFunctor.obj x)
    let m := liftCommIso p₀ q₀ L hLfull hLfaith pLarge mp t x
    ((twoFibreProductComm.{0, 1, 0, 1} p q).hom.as.app b).toNatTrans.app y ≫
        (q.app b).toFunctor.map
          (((sliceComparisonProjIso p₀' iC eC (eAbs ≫ liftStrongTrans.{1} p') hp'Abs t).hom.toNatTrans.app x).down) ≫
        (iq.hom.as.app t).toNatTrans.app x.snd =
      (p.app b).toFunctor.map
          (((sliceComparisonProjIso π₀ iM eM (eAbs ≫ liftStrongTrans.{1} π) hπAbs t).hom.toNatTrans.app x).down) ≫
        (ip.hom.as.app t).toNatTrans.app x.fst ≫ (iB.app t).toFunctor.map m.hom := by
  intro U₀ π₀ p₀' π p' ipCan iqCan eAbs hπAbs hp'Abs t b y m
  let γ := sliceComparisonGamma p₀ q₀ L hLfull hLfaith pLarge mp p q ipCan iqCan
  let eFst := twoFibreProductLift_fstIso.{1, 0, 0, 1} (liftStrongTrans.{1} p) (liftStrongTrans.{1} q)
    (sliceExtensionMapDown π₀) (sliceExtensionMapDown p₀') γ
  let eSnd := twoFibreProductLift_sndIso.{1, 0, 0, 1} (liftStrongTrans.{1} p) (liftStrongTrans.{1} q)
    (sliceExtensionMapDown π₀) (sliceExtensionMapDown p₀') γ
  let a : (sliceExtension U₀).obj b := ((canonicalSliceInclusion U₀).app t).toFunctor.obj x
  have hlift_comm := congrArg (fun τ => ((τ.as.app b).toNatTrans.app a).down)
    (twoFibreProductLift_comm.{1, 0, 0, 1} (liftStrongTrans.{1} p) (liftStrongTrans.{1} q)
      (sliceExtensionMapDown π₀) (sliceExtensionMapDown p₀') γ)
  have hcomm_eq : (p.app b).toFunctor.map ((eFst.hom.as.app b).toNatTrans.app a).down ≫
      (sliceComparisonGammaObj p₀ q₀ L hLfull hLfaith pLarge mp p q ipCan iqCan T.left a).hom =
      ((twoFibreProductComm.{0, 1, 0, 1} p q).hom.as.app b).toNatTrans.app y ≫
      (q.app b).toFunctor.map ((eSnd.hom.as.app b).toNatTrans.app a).down := by
    change (p.app b).toFunctor.map ((eFst.hom.as.app b).toNatTrans.app a).down ≫
        (sliceComparisonGammaObj p₀ q₀ L hLfull hLfaith pLarge mp p q ipCan iqCan T.left a).hom =
        𝟙 _ ≫ ((twoFibreProductComm.{0, 1, 0, 1} p q).hom.as.app b).toNatTrans.app y ≫
        𝟙 _ ≫ (q.app b).toFunctor.map ((eSnd.hom.as.app b).toNatTrans.app a).down at hlift_comm
    erw [Category.id_comp, Category.id_comp] at hlift_comm
    exact hlift_comm
  have hhπ : ((hπAbs.hom.as.app b).toNatTrans.app a).down =
      ((eFst.hom.as.app b).toNatTrans.app a).down := by
    change 𝟙 _ ≫ 𝟙 _ ≫ ((eFst.hom.as.app b).toNatTrans.app a).down = _
    erw [Category.id_comp, Category.id_comp]
  have hhp' : ((hp'Abs.hom.as.app b).toNatTrans.app a).down =
      ((eSnd.hom.as.app b).toNatTrans.app a).down := by
    change 𝟙 _ ≫ 𝟙 _ ≫ ((eSnd.hom.as.app b).toNatTrans.app a).down = _
    erw [Category.id_comp, Category.id_comp]
  have heπ : ((sliceComparisonProjIso π₀ iM eM (eAbs ≫ liftStrongTrans.{1} π) hπAbs t).hom.toNatTrans.app x).down =
      ((eFst.hom.as.app b).toNatTrans.app a).down ≫ (eM.inv.as.app t).toNatTrans.app x.fst := by
    rw [sliceComparisonProjIso_app_down, hhπ]
    rfl
  have hep' : ((sliceComparisonProjIso p₀' iC eC (eAbs ≫ liftStrongTrans.{1} p') hp'Abs t).hom.toNatTrans.app x).down =
      ((eSnd.hom.as.app b).toNatTrans.app a).down ≫ (eC.inv.as.app t).toNatTrans.app x.snd := by
    rw [sliceComparisonProjIso_app_down, hhp']
    rfl
  have hγ_mk : (sliceComparisonGammaObj p₀ q₀ L hLfull hLfaith pLarge mp p q ipCan iqCan T.left a).hom =
      (ipCan.hom.as.app t).toNatTrans.app x.fst ≫
        ((canonicalSliceInclusion B₀).app t).toFunctor.map m.hom ≫
        (iqCan.inv.as.app t).toNatTrans.app x.snd :=
    sliceComparisonGammaObj_mk p₀ q₀ L hLfull hLfaith pLarge mp p q ipCan iqCan T.hom x
  have hipCan : (ipCan.hom.as.app t).toNatTrans.app x.fst =
      (p.app b).toFunctor.map ((eM.inv.as.app t).toNatTrans.app x.fst) ≫
        (ip.hom.as.app t).toNatTrans.app x.fst ≫
        (eB.hom.as.app t).toNatTrans.app ((p₀.app t).toFunctor.obj x.fst) := rfl
  have hiqCan : (iqCan.inv.as.app t).toNatTrans.app x.snd =
      (eB.inv.as.app t).toNatTrans.app ((q₀.app t).toFunctor.obj x.snd) ≫
        (iq.inv.as.app t).toNatTrans.app x.snd ≫
        (q.app b).toFunctor.map ((eC.hom.as.app t).toNatTrans.app x.snd) := by
    change (((eB.inv.as.app t).toNatTrans.app ((q₀.app t).toFunctor.obj x.snd) ≫
        (iq.inv.as.app t).toNatTrans.app x.snd) ≫
        (q.app b).toFunctor.map ((eC.hom.as.app t).toNatTrans.app x.snd)) = _
    rw [Category.assoc]
  have heB_nat : (eB.hom.as.app t).toNatTrans.app ((p₀.app t).toFunctor.obj x.fst) ≫
      ((canonicalSliceInclusion B₀).app t).toFunctor.map m.hom =
      (iB.app t).toFunctor.map m.hom ≫
        (eB.hom.as.app t).toNatTrans.app ((q₀.app t).toFunctor.obj x.snd) :=
    ((eB.hom.as.app t).toNatTrans.naturality m.hom).symm
  have hγ_cell :
      (sliceComparisonGammaObj p₀ q₀ L hLfull hLfaith pLarge mp p q ipCan iqCan T.left a).hom ≫
        (q.app b).toFunctor.map ((eC.inv.as.app t).toNatTrans.app x.snd) ≫
        (iq.hom.as.app t).toNatTrans.app x.snd =
      (p.app b).toFunctor.map ((eM.inv.as.app t).toNatTrans.app x.fst) ≫
        (ip.hom.as.app t).toNatTrans.app x.fst ≫ (iB.app t).toFunctor.map m.hom := by
    rw [hγ_mk, hipCan, hiqCan]
    simp only [Category.assoc]
    have hId_eC : (eC.hom.as.app t).toNatTrans.app x.snd ≫
        (eC.inv.as.app t).toNatTrans.app x.snd = 𝟙 _ := by
      have h := (modIsoApp eC t x.snd).hom_inv_id
      have hhom : (modIsoApp eC t x.snd).hom = (eC.hom.as.app t).toNatTrans.app x.snd := by
        simp [modIsoApp]
      have hinv : (modIsoApp eC t x.snd).inv = (eC.inv.as.app t).toNatTrans.app x.snd := by
        simp [modIsoApp]
      rw [hhom, hinv] at h
      exact h
    have hId_iq : (iq.inv.as.app t).toNatTrans.app x.snd ≫
        (iq.hom.as.app t).toNatTrans.app x.snd = 𝟙 _ := by
      have h := (modIsoApp iq t x.snd).inv_hom_id
      have hhom : (modIsoApp iq t x.snd).hom = (iq.hom.as.app t).toNatTrans.app x.snd := by
        simp [modIsoApp]
      have hinv : (modIsoApp iq t x.snd).inv = (iq.inv.as.app t).toNatTrans.app x.snd := by
        simp [modIsoApp]
      rw [hhom, hinv] at h
      exact h
    have hId_eB : (eB.hom.as.app t).toNatTrans.app ((q₀.app t).toFunctor.obj x.snd) ≫
        (eB.inv.as.app t).toNatTrans.app ((q₀.app t).toFunctor.obj x.snd) = 𝟙 _ := by
      have h := (modIsoApp eB t ((q₀.app t).toFunctor.obj x.snd)).hom_inv_id
      have hhom : (modIsoApp eB t ((q₀.app t).toFunctor.obj x.snd)).hom =
          (eB.hom.as.app t).toNatTrans.app ((q₀.app t).toFunctor.obj x.snd) := by simp [modIsoApp]
      have hinv : (modIsoApp eB t ((q₀.app t).toFunctor.obj x.snd)).inv =
          (eB.inv.as.app t).toNatTrans.app ((q₀.app t).toFunctor.obj x.snd) := by simp [modIsoApp]
      rw [hhom, hinv] at h
      exact h
    erw [← Category.assoc ((q.app b).toFunctor.map ((eC.hom.as.app t).toNatTrans.app x.snd)),
      ← CategoryTheory.Functor.map_comp, hId_eC,
      CategoryTheory.Functor.map_id, Category.id_comp,
      hId_iq, Category.comp_id,
      ← Category.assoc ((eB.hom.as.app t).toNatTrans.app _), heB_nat,
      Category.assoc, hId_eB, Category.comp_id]
  rw [heπ, hep', CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp]
  simp only [Category.assoc]
  erw [← Category.assoc (((twoFibreProductComm.{0, 1, 0, 1} p q).hom.as.app b).toNatTrans.app _),
    ← hcomm_eq, Category.assoc, hγ_cell]

set_option backward.isDefEq.respectTransparency false in
private theorem twoFibreProduct_sliceExtension_comparison_pack
    {U₀ : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{1, 1}}
    {U : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{0, 1}}
    (π₀ : U₀ ⟶ M₀.comp catULift.{1})
    (p₀' : U₀ ⟶ C₀.comp catULift.{1})
    (π : U ⟶ sliceExtension M₀)
    (p' : U ⟶ sliceExtension C₀)
    (iM : M₀ ⟶ (Over.forget S).op.toPseudofunctor.comp (sliceExtension M₀))
    (iC : C₀ ⟶ (Over.forget S).op.toPseudofunctor.comp (sliceExtension C₀))
    (eM : iM ≅ canonicalSliceInclusion M₀)
    (eC : iC ≅ canonicalSliceInclusion C₀)
    (eAbs : sliceExtension U₀ ⟶ U.comp catULift.{1})
    (hπAbs : eAbs ≫ liftStrongTrans.{1} π ≅ sliceExtensionMapDown π₀)
    (hp'Abs : eAbs ≫ liftStrongTrans.{1} p' ≅ sliceExtensionMapDown p₀')
    (heq : ∀ T : C, (eAbs.app ⟨op T⟩).toFunctor.IsEquivalence)
    (P : (iU : U₀ ⟶ (Over.forget S).op.toPseudofunctor.comp (sliceExtension U₀)) →
      (eAbs' : sliceExtension U₀ ⟶ U.comp catULift.{1}) →
      (∀ T, (iU ≫ (Over.forget S).op.toPseudofunctor.whiskerLeft (eAbs' ≫ liftStrongTrans.{1} π)).app T ≅
        (π₀ ≫ liftStrongTrans.{1} iM).app T) →
      (∀ T, (iU ≫ (Over.forget S).op.toPseudofunctor.whiskerLeft (eAbs' ≫ liftStrongTrans.{1} p')).app T ≅
        (p₀' ≫ liftStrongTrans.{1} iC).app T) → Prop)
    (hP : P (canonicalSliceInclusion U₀) eAbs
      (sliceComparisonProjIso π₀ iM eM (eAbs ≫ liftStrongTrans.{1} π) hπAbs)
      (sliceComparisonProjIso p₀' iC eC (eAbs ≫ liftStrongTrans.{1} p') hp'Abs)) :
    let abs : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ LocallyDiscrete Cᵒᵖ :=
      (Over.forget S).op.toPseudofunctor
    ∃ (iU : U₀ ⟶ abs.comp (sliceExtension U₀))
      (eAbs' : sliceExtension U₀ ⟶ U.comp catULift.{1}),
      let leftπ := iU ≫ abs.whiskerLeft (eAbs' ≫ liftStrongTrans.{1} π)
      let rightπ := π₀ ≫ liftStrongTrans.{1} iM
      let leftp' := iU ≫ abs.whiskerLeft (eAbs' ≫ liftStrongTrans.{1} p')
      let rightp' := p₀' ≫ liftStrongTrans.{1} iC
      ∃ (eπ : ∀ T, leftπ.app T ≅ rightπ.app T)
        (ep' : ∀ T, leftp'.app T ≅ rightp'.app T),
        (∀ {a b : LocallyDiscrete (Over S)ᵒᵖ} (f : a ⟶ b),
          U₀.map f ◁ (eπ b).hom ≫ (rightπ.naturality f).hom =
            (leftπ.naturality f).hom ≫
              (eπ a).hom ▷ ((abs.comp (sliceExtension M₀)).comp catULift.{1}).map f) ∧
        (∀ {a b : LocallyDiscrete (Over S)ᵒᵖ} (f : a ⟶ b),
          U₀.map f ◁ (ep' b).hom ≫ (rightp'.naturality f).hom =
            (leftp'.naturality f).hom ≫
              (ep' a).hom ▷ ((abs.comp (sliceExtension C₀)).comp catULift.{1}).map f) ∧
        IsSliceInclusion.{1, 0, 1, 1} U₀ iU ∧
        (∀ T : C, (eAbs'.app ⟨op T⟩).toFunctor.IsEquivalence) ∧
        P iU eAbs' eπ ep' :=
  ⟨canonicalSliceInclusion U₀, eAbs,
    sliceComparisonProjIso π₀ iM eM (eAbs ≫ liftStrongTrans.{1} π) hπAbs,
    sliceComparisonProjIso p₀' iC eC (eAbs ≫ liftStrongTrans.{1} p') hp'Abs,
    fun f => sliceComparison_proj_naturality π₀ iM eM (eAbs ≫ liftStrongTrans.{1} π) hπAbs f,
    fun f => sliceComparison_proj_naturality p₀' iC eC (eAbs ≫ liftStrongTrans.{1} p') hp'Abs f,
    canonicalSliceInclusion_isSliceInclusion U₀,
    heq, hP⟩

set_option backward.isDefEq.respectTransparency false in
include hLfull hLfaith in
private theorem twoFibreProduct_sliceExtension_comparison_of_isos
    (iM : M₀ ⟶ (Over.forget S).op.toPseudofunctor.comp (sliceExtension M₀))
    (iB : B₀ ⟶ (Over.forget S).op.toPseudofunctor.comp (sliceExtension B₀))
    (iC : C₀ ⟶ (Over.forget S).op.toPseudofunctor.comp (sliceExtension C₀))
    (ip : iM ≫ (Over.forget S).op.toPseudofunctor.whiskerLeft p ≅ p₀ ≫ iB)
    (iq : iC ≫ (Over.forget S).op.toPseudofunctor.whiskerLeft q ≅ q₀ ≫ iB)
    (eM : iM ≅ canonicalSliceInclusion M₀)
    (eB : iB ≅ canonicalSliceInclusion B₀)
    (eC : iC ≅ canonicalSliceInclusion C₀) :
    let abs : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ LocallyDiscrete Cᵒᵖ :=
      (Over.forget S).op.toPseudofunctor
    let U₀ := TauCeti.Stack.twoFiberProduct.{0, 1, 0, 1} pLarge (liftStrongTrans.{1} q₀ ≫ L)
    let π₀ := TauCeti.Stack.twoFiberProduct.fst.{0, 1, 0, 1} pLarge (liftStrongTrans.{1} q₀ ≫ L)
    let p₀' := TauCeti.Stack.twoFiberProduct.snd.{0, 1, 0, 1} pLarge (liftStrongTrans.{1} q₀ ≫ L)
    let U := TauCeti.Stack.twoFiberProduct.{1, 0, 0, 1} p q
    let π := TauCeti.Stack.twoFiberProduct.fst.{1, 0, 0, 1} p q
    let p' := TauCeti.Stack.twoFiberProduct.snd.{1, 0, 0, 1} p q
    let comm := twoFibreProductComm.{0, 1, 0, 1} p q
    ∃ (iU : U₀ ⟶ abs.comp (sliceExtension U₀))
      (eAbs' : sliceExtension U₀ ⟶ U.comp catULift.{1}),
      let leftπ := iU ≫ abs.whiskerLeft (eAbs' ≫ liftStrongTrans.{1} π)
      let rightπ := π₀ ≫ liftStrongTrans.{1} iM
      let leftp' := iU ≫ abs.whiskerLeft (eAbs' ≫ liftStrongTrans.{1} p')
      let rightp' := p₀' ≫ liftStrongTrans.{1} iC
      ∃ (eπ : ∀ T, leftπ.app T ≅ rightπ.app T)
        (ep' : ∀ T, leftp'.app T ≅ rightp'.app T),
        (∀ {a b : LocallyDiscrete (Over S)ᵒᵖ} (f : a ⟶ b),
          U₀.map f ◁ (eπ b).hom ≫ (rightπ.naturality f).hom =
            (leftπ.naturality f).hom ≫
              (eπ a).hom ▷ ((abs.comp (sliceExtension M₀)).comp catULift.{1}).map f) ∧
        (∀ {a b : LocallyDiscrete (Over S)ᵒᵖ} (f : a ⟶ b),
          U₀.map f ◁ (ep' b).hom ≫ (rightp'.naturality f).hom =
            (leftp'.naturality f).hom ≫
              (ep' a).hom ▷ ((abs.comp (sliceExtension C₀)).comp catULift.{1}).map f) ∧
        IsSliceInclusion.{1, 0, 1, 1} U₀ iU ∧
        (∀ T : C, (eAbs'.app ⟨op T⟩).toFunctor.IsEquivalence) ∧
        ∀ (T : Over S) (x : U₀.obj ⟨op T⟩),
          let t := (⟨op T⟩ : LocallyDiscrete (Over S)ᵒᵖ)
          let b := (⟨op T.left⟩ : LocallyDiscrete Cᵒᵖ)
          let y : U.obj b := (eAbs'.app b).toFunctor.obj ((iU.app t).toFunctor.obj x)
          ∃ m : (p₀.app t).toFunctor.obj x.fst ≅ (q₀.app t).toFunctor.obj x.snd,
            (L.app t).toFunctor.map ((ULiftHom.up (C := B₀.obj t)).map m.hom) =
              (mp.hom.as.app t).toNatTrans.app x.fst ≫ x.iso.hom ∧
            (comm.hom.as.app b).toNatTrans.app y ≫
                (q.app b).toFunctor.map (((ep' t).hom.toNatTrans.app x).down) ≫
                (iq.hom.as.app t).toNatTrans.app x.snd =
              (p.app b).toFunctor.map (((eπ t).hom.toNatTrans.app x).down) ≫
                (ip.hom.as.app t).toNatTrans.app x.fst ≫ (iB.app t).toFunctor.map m.hom :=
  let π₀ := TauCeti.Stack.twoFiberProduct.fst.{0, 1, 0, 1} pLarge (liftStrongTrans.{1} q₀ ≫ L)
  let p₀' := TauCeti.Stack.twoFiberProduct.snd.{0, 1, 0, 1} pLarge (liftStrongTrans.{1} q₀ ≫ L)
  let π := TauCeti.Stack.twoFiberProduct.fst.{1, 0, 0, 1} p q
  let p' := TauCeti.Stack.twoFiberProduct.snd.{1, 0, 0, 1} p q
  let ipCan := sliceComparisonCanIso ip eM eB
  let iqCan := sliceComparisonCanIso iq eC eB
  let eAbs := sliceComparisonEAbs p₀ q₀ L hLfull hLfaith pLarge mp p q ipCan iqCan
  let hπAbs := sliceComparisonHπAbs p₀ q₀ L hLfull hLfaith pLarge mp p q ipCan iqCan
  let hp'Abs := sliceComparisonHpAbs p₀ q₀ L hLfull hLfaith pLarge mp p q ipCan iqCan
  twoFibreProduct_sliceExtension_comparison_pack π₀ p₀' π p' iM iC eM eC eAbs hπAbs hp'Abs
    (fun T => sliceComparisonAbs_isEquivalence p₀ q₀ L hLfull hLfaith pLarge mp p q ipCan iqCan T)
    (fun iU eAbs' eπ ep' =>
      ∀ (T : Over S) (x : (TauCeti.Stack.twoFiberProduct.{0, 1, 0, 1} pLarge (liftStrongTrans.{1} q₀ ≫ L)).obj ⟨op T⟩),
        let t := (⟨op T⟩ : LocallyDiscrete (Over S)ᵒᵖ)
        let b := (⟨op T.left⟩ : LocallyDiscrete Cᵒᵖ)
        let y : (TauCeti.Stack.twoFiberProduct.{1, 0, 0, 1} p q).obj b := (eAbs'.app b).toFunctor.obj ((iU.app t).toFunctor.obj x)
        ∃ m : (p₀.app t).toFunctor.obj x.fst ≅ (q₀.app t).toFunctor.obj x.snd,
          (L.app t).toFunctor.map ((ULiftHom.up (C := B₀.obj t)).map m.hom) =
            (mp.hom.as.app t).toNatTrans.app x.fst ≫ x.iso.hom ∧
          ((twoFibreProductComm.{0, 1, 0, 1} p q).hom.as.app b).toNatTrans.app y ≫
              (q.app b).toFunctor.map (((ep' t).hom.toNatTrans.app x).down) ≫
              (iq.hom.as.app t).toNatTrans.app x.snd =
            (p.app b).toFunctor.map (((eπ t).hom.toNatTrans.app x).down) ≫
              (ip.hom.as.app t).toNatTrans.app x.fst ≫ (iB.app t).toFunctor.map m.hom)
    (fun T x => ⟨liftCommIso p₀ q₀ L hLfull hLfaith pLarge mp ⟨op T⟩ x,
      liftCommIso_spec p₀ q₀ L hLfull hLfaith pLarge mp ⟨op T⟩ x,
      sliceComparison_cell p₀ q₀ L hLfull hLfaith pLarge mp p q iM iB iC ip iq eM eB eC T x⟩)

set_option backward.isDefEq.respectTransparency false in
include hLfull hLfaith in
private theorem twoFibreProduct_sliceExtension_comparison_aux
    (iM : M₀ ⟶ (Over.forget S).op.toPseudofunctor.comp (sliceExtension M₀))
    (iB : B₀ ⟶ (Over.forget S).op.toPseudofunctor.comp (sliceExtension B₀))
    (iC : C₀ ⟶ (Over.forget S).op.toPseudofunctor.comp (sliceExtension C₀))
    (ip : iM ≫ (Over.forget S).op.toPseudofunctor.whiskerLeft p ≅ p₀ ≫ iB)
    (iq : iC ≫ (Over.forget S).op.toPseudofunctor.whiskerLeft q ≅ q₀ ≫ iB)
    (hiM : IsSliceInclusion.{1, 0, 0, 1} M₀ iM)
    (hiB : IsSliceInclusion.{1, 0, 0, 1} B₀ iB)
    (hiC : IsSliceInclusion.{1, 0, 0, 1} C₀ iC) :
    let abs : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ LocallyDiscrete Cᵒᵖ :=
      (Over.forget S).op.toPseudofunctor
    let U₀ := TauCeti.Stack.twoFiberProduct.{0, 1, 0, 1} pLarge (liftStrongTrans.{1} q₀ ≫ L)
    let π₀ := TauCeti.Stack.twoFiberProduct.fst.{0, 1, 0, 1} pLarge (liftStrongTrans.{1} q₀ ≫ L)
    let p₀' := TauCeti.Stack.twoFiberProduct.snd.{0, 1, 0, 1} pLarge (liftStrongTrans.{1} q₀ ≫ L)
    let U := TauCeti.Stack.twoFiberProduct.{1, 0, 0, 1} p q
    let π := TauCeti.Stack.twoFiberProduct.fst.{1, 0, 0, 1} p q
    let p' := TauCeti.Stack.twoFiberProduct.snd.{1, 0, 0, 1} p q
    let comm := twoFibreProductComm.{0, 1, 0, 1} p q
    let U₀abs := sliceExtension U₀
    ∃ (iU : U₀ ⟶ abs.comp U₀abs)
      (eAbs : U₀abs ⟶ U.comp catULift.{1}),
      let leftπ := iU ≫ abs.whiskerLeft (eAbs ≫ liftStrongTrans.{1} π)
      let rightπ := π₀ ≫ liftStrongTrans.{1} iM
      let leftp' := iU ≫ abs.whiskerLeft (eAbs ≫ liftStrongTrans.{1} p')
      let rightp' := p₀' ≫ liftStrongTrans.{1} iC
      ∃ (eπ : ∀ T, leftπ.app T ≅ rightπ.app T)
        (ep' : ∀ T, leftp'.app T ≅ rightp'.app T),
        (∀ {a b : LocallyDiscrete (Over S)ᵒᵖ} (f : a ⟶ b),
          U₀.map f ◁ (eπ b).hom ≫ (rightπ.naturality f).hom =
            (leftπ.naturality f).hom ≫
              (eπ a).hom ▷ ((abs.comp (sliceExtension M₀)).comp catULift.{1}).map f) ∧
        (∀ {a b : LocallyDiscrete (Over S)ᵒᵖ} (f : a ⟶ b),
          U₀.map f ◁ (ep' b).hom ≫ (rightp'.naturality f).hom =
            (leftp'.naturality f).hom ≫
              (ep' a).hom ▷ ((abs.comp (sliceExtension C₀)).comp catULift.{1}).map f) ∧
        IsSliceInclusion.{1, 0, 1, 1} U₀ iU ∧
        (∀ T : C, (eAbs.app ⟨op T⟩).toFunctor.IsEquivalence) ∧
        ∀ (T : Over S) (x : U₀.obj ⟨op T⟩),
          let t := (⟨op T⟩ : LocallyDiscrete (Over S)ᵒᵖ)
          let b := (⟨op T.left⟩ : LocallyDiscrete Cᵒᵖ)
          let y : U.obj b := (eAbs.app b).toFunctor.obj ((iU.app t).toFunctor.obj x)
          ∃ m : (p₀.app t).toFunctor.obj x.fst ≅ (q₀.app t).toFunctor.obj x.snd,
            (L.app t).toFunctor.map ((ULiftHom.up (C := B₀.obj t)).map m.hom) =
              (mp.hom.as.app t).toNatTrans.app x.fst ≫ x.iso.hom ∧
            (comm.hom.as.app b).toNatTrans.app y ≫
                (q.app b).toFunctor.map (((ep' t).hom.toNatTrans.app x).down) ≫
                (iq.hom.as.app t).toNatTrans.app x.snd =
              (p.app b).toFunctor.map (((eπ t).hom.toNatTrans.app x).down) ≫
                (ip.hom.as.app t).toNatTrans.app x.fst ≫ (iB.app t).toFunctor.map m.hom :=
  twoFibreProduct_sliceExtension_comparison_of_isos p₀ q₀ L hLfull hLfaith pLarge mp p q
    iM iB iC ip iq (isoCanonicalSliceInclusion hiM) (isoCanonicalSliceInclusion hiB)
    (isoCanonicalSliceInclusion hiC)

end SliceComparisonAssembly

set_option backward.isDefEq.respectTransparency false in
/-- Slice-extension comparison for a 2-fibre product of pseudofunctors over `Over S`: given a
fibrewise fully faithful embedding `L : B₀.comp catULift ⟶ F` and absolute slice-extension
realizations `Mabs, Babs, Cabs` with slice inclusions `iM, iB, iC` and compatible morphisms
`p, q`, the slice extension `sliceExtension U₀₁` of the 2-fibre product over `Over S` is
canonically equivalent to the 2-fibre product of `p` and `q` over `Scheme`, compatibly with
both projections and the lifted commutation isomorphism. -/
@[blueprint "two_fibre_product_slice_extension_comparison"]
theorem twoFibreProduct_sliceExtension_comparison
    {S : Scheme.{0}}
    {M₀ B₀ C₀ : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{0, 1}}
    {F : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{1, 1}}
    (p₀ : M₀ ⟶ B₀) (q₀ : C₀ ⟶ B₀)
    (L : B₀.comp catULift.{1} ⟶ F)
    (hLfull : ∀ t, (L.app t).toFunctor.Full)
    (hLfaith : ∀ t, (L.app t).toFunctor.Faithful)
    (pLarge : M₀.comp catULift.{1} ⟶ F)
    (mp : liftStrongTrans.{1} p₀ ≫ L ≅ pLarge)
    (U₀₁ : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{1, 1})
    (π₀ : U₀₁ ⟶ M₀.comp catULift.{1})
    (p₀' : U₀₁ ⟶ C₀.comp catULift.{1})
    (hU₀₁ : U₀₁ = TauCeti.Stack.twoFiberProduct.{0, 1, 0, 1} pLarge (liftStrongTrans.{1} q₀ ≫ L))
    (hπ₀ : π₀ ≍ TauCeti.Stack.twoFiberProduct.fst.{0, 1, 0, 1} pLarge (liftStrongTrans.{1} q₀ ≫ L))
    (hp₀' : p₀' ≍ TauCeti.Stack.twoFiberProduct.snd.{0, 1, 0, 1} pLarge (liftStrongTrans.{1} q₀ ≫ L))
    (Mabs Babs Cabs : SchPseudofunctor.{0})
    (hMabs : Mabs = sliceExtension M₀)
    (hBabs : Babs = sliceExtension B₀)
    (hCabs : Cabs = sliceExtension C₀)
    (iM : M₀ ⟶ (Over.forget S).op.toPseudofunctor.comp Mabs)
    (iB : B₀ ⟶ (Over.forget S).op.toPseudofunctor.comp Babs)
    (iC : C₀ ⟶ (Over.forget S).op.toPseudofunctor.comp Cabs)
    (p : Mabs ⟶ Babs)
    (q : Cabs ⟶ Babs)
    (ip : iM ≫ (Over.forget S).op.toPseudofunctor.whiskerLeft p ≅ p₀ ≫ iB)
    (iq : iC ≫ (Over.forget S).op.toPseudofunctor.whiskerLeft q ≅ q₀ ≫ iB)
    (hiM : IsSliceInclusion.{1, 0, 0, 1} M₀ (hMabs ▸ iM))
    (hiB : IsSliceInclusion.{1, 0, 0, 1} B₀ (hBabs ▸ iB))
    (hiC : IsSliceInclusion.{1, 0, 0, 1} C₀ (hCabs ▸ iC)) :
    let abs : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ LocallyDiscrete Scheme.{0}ᵒᵖ :=
      (Over.forget S).op.toPseudofunctor
    let U := TauCeti.Stack.twoFiberProduct.{1, 0} p q
    let π := TauCeti.Stack.twoFiberProduct.fst p q
    let p' := TauCeti.Stack.twoFiberProduct.snd p q
    let comm := twoFibreProductComm p q
    let U₀abs := sliceExtension U₀₁
    ∃ (iU : U₀₁ ⟶ abs.comp U₀abs)
      (eAbs : U₀abs ⟶ U.comp catULift.{1}),
      let leftπ := iU ≫ abs.whiskerLeft (eAbs ≫ liftStrongTrans.{1} π)
      let rightπ := π₀ ≫ liftStrongTrans.{1} iM
      let leftp' := iU ≫ abs.whiskerLeft (eAbs ≫ liftStrongTrans.{1} p')
      let rightp' := p₀' ≫ liftStrongTrans.{1} iC
      ∃ (eπ : ∀ T, leftπ.app T ≅ rightπ.app T)
        (ep' : ∀ T, leftp'.app T ≅ rightp'.app T),
        (∀ {a b : LocallyDiscrete (Over S)ᵒᵖ} (f : a ⟶ b),
          U₀₁.map f ◁ (eπ b).hom ≫ (rightπ.naturality f).hom =
            (leftπ.naturality f).hom ≫
              (eπ a).hom ▷ ((abs.comp Mabs).comp catULift.{1}).map f) ∧
        (∀ {a b : LocallyDiscrete (Over S)ᵒᵖ} (f : a ⟶ b),
          U₀₁.map f ◁ (ep' b).hom ≫ (rightp'.naturality f).hom =
            (leftp'.naturality f).hom ≫
              (ep' a).hom ▷ ((abs.comp Cabs).comp catULift.{1}).map f) ∧
        IsSliceInclusion.{1, 0, 1, 1} U₀₁ iU ∧
        (∀ T : Scheme.{0}, (eAbs.app ⟨op T⟩).toFunctor.IsEquivalence) ∧
        ∀ (T : Over S) (x : U₀₁.obj ⟨op T⟩)
          (x' : (TauCeti.Stack.twoFiberProduct.{0, 1, 0, 1} pLarge (liftStrongTrans.{1} q₀ ≫ L)).obj ⟨op T⟩)
          (_hx : x ≍ x')
          (hπx : (π₀.app ⟨op T⟩).toFunctor.obj x = x'.fst)
          (hp'x : (p₀'.app ⟨op T⟩).toFunctor.obj x = x'.snd),
          let t := (⟨op T⟩ : LocallyDiscrete (Over S)ᵒᵖ)
          let b := (⟨op T.left⟩ : LocallyDiscrete Scheme.{0}ᵒᵖ)
          let y : U.obj b := (eAbs.app b).toFunctor.obj ((iU.app t).toFunctor.obj x)
          ∃ m : (p₀.app t).toFunctor.obj x'.fst ≅ (q₀.app t).toFunctor.obj x'.snd,
            (L.app t).toFunctor.map ((ULiftHom.up (C := B₀.obj t)).map m.hom) =
              (mp.hom.as.app t).toNatTrans.app x'.fst ≫ x'.iso.hom ∧
            (comm.hom.as.app b).toNatTrans.app y ≫
                (q.app b).toFunctor.map (((ep' t).hom.toNatTrans.app x).down ≫
                  eqToHom (congrArg (iC.app t).toFunctor.obj hp'x)) ≫
                (iq.hom.as.app t).toNatTrans.app x'.snd =
              (p.app b).toFunctor.map (((eπ t).hom.toNatTrans.app x).down ≫
                  eqToHom (congrArg (iM.app t).toFunctor.obj hπx)) ≫
                (ip.hom.as.app t).toNatTrans.app x'.fst ≫ (iB.app t).toFunctor.map m.hom := by
  subst hU₀₁ hMabs hBabs hCabs
  obtain rfl := eq_of_heq hπ₀
  obtain rfl := eq_of_heq hp₀'
  obtain ⟨iU, eAbs, eπ, ep', hnatπ, hnatp', hiU, heq, hcell⟩ :=
    twoFibreProduct_sliceExtension_comparison_aux p₀ q₀ L hLfull hLfaith pLarge mp p q
      iM iB iC ip iq hiM hiB hiC
  refine ⟨iU, eAbs, eπ, ep', hnatπ, hnatp', hiU, heq, ?_⟩
  intro T x x' hx hπx hp'x
  obtain rfl := eq_of_heq hx
  obtain ⟨m, hmL, hmc⟩ := hcell T x
  refine ⟨m, hmL, ?_⟩
  simpa only [eqToHom_refl, Category.comp_id] using hmc

end HodgeAtoms.Stack
