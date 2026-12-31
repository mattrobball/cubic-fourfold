module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.deligne_mumford_stack
public import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
public import Mathlib.CategoryTheory.Bicategory.FunctorBicategory.Pseudo
public import Mathlib.CategoryTheory.Bicategory.Modification.Pseudo
import HodgeAtoms.Nodes.Concepts.equivariant_marked_cotangent_line.dm_etale_thickening_points
import HodgeAtoms.Nodes.Concepts.equivariant_marked_cotangent_line.dm_stack_automorphism_thickening
import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.api
public import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.Cat
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map.api

public section

open CategoryTheory Opposite Limits AlgebraicGeometry TauCeti.AlgebraicGeometry

open scoped Bicategory Pseudofunctor.StrongTrans

universe u

namespace HodgeAtoms.Stack

/-- The restriction of a component of a modification, in terms of its component after
restriction. -/
private theorem map_modification_app {H Y : SchPseudofunctor.{u}} {θ ω : H ⟶ Y} (Γ : Pseudofunctor.StrongTrans.Modification θ ω)
    {T T0 : Scheme.{u}} (j : T0 ⟶ T) (x : H.obj (.mk (op T))) :
    (Γ.app (.mk (op T0))).toNatTrans.app ((H.map j.op.toLoc).toFunctor.obj x) ≫
        (ω.naturality j.op.toLoc).hom.toNatTrans.app x =
      (θ.naturality j.op.toLoc).hom.toNatTrans.app x ≫
        (Y.map j.op.toLoc).toFunctor.map ((Γ.app (.mk (op T))).toNatTrans.app x) :=
  congrArg (fun τ => τ.toNatTrans.app x) (Γ.naturality j.op.toLoc)

/-- A naturality square conjugated on both sides by the same isomorphisms. -/
private theorem cancel_conjugations {D : Type*} [Category D]
    {d₀ d₁ d₂ d₃ d₄ d₅ d₆ d₇ d₈ d₉ d₁₀ d₁₁ : D} (u : d₀ ⟶ d₁) (v : d₁ ⟶ d₂) (c₁ : d₂ ⟶ d₃)
    (a : d₃ ≅ d₄) (b : d₄ ≅ d₅) (k' : d₃ ⟶ d₆) (k : d₂ ⟶ d₇) (e : d₇ ≅ d₈) (w : d₈ ≅ d₉)
    (c₂ : d₇ ⟶ d₆) (a' : d₆ ⟶ d₁₀) (b' : d₁₀ ⟶ d₁₁) (h : k ≫ c₂ = c₁ ≫ k') :
    ((u ≫ v) ≫ c₁ ≫ a.hom ≫ b.hom) ≫ b.inv ≫ (a.inv ≫ k' ≫ a') ≫ b' =
      (u ≫ (v ≫ k ≫ e.hom) ≫ w.hom) ≫ (w.inv ≫ e.inv) ≫ c₂ ≫ a' ≫ b' := by
  simp only [Category.assoc, Iso.hom_inv_id_assoc, reassoc_of% h]

/-- The component at an object of the component isomorphism of an invertible modification. -/
private theorem isoApp_component_hom {H Y : SchPseudofunctor.{u}} {θ ω : H ⟶ Y}
    (Γ : @Iso (H ⟶ Y) Pseudofunctor.StrongTrans.homCategory θ ω)
    (W : LocallyDiscrete Scheme.{u}ᵒᵖ) (x : H.obj W) :
    ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp Γ W)).app x).hom =
      (Γ.hom.as.app W).toNatTrans.app x := by
  change (Pseudofunctor.StrongTrans.isoApp Γ W).hom.toNatTrans.app x = _
  rw [Pseudofunctor.StrongTrans.isoApp_hom]

/-- Restricting a component of an invertible modification gives the component at the restricted
point, conjugated by the pseudonaturality isomorphisms. -/
private theorem map_isoApp_app {H Y : SchPseudofunctor.{u}} {θ ω : H ⟶ Y}
    (Γ : @Iso (H ⟶ Y) Pseudofunctor.StrongTrans.homCategory θ ω) {T T0 : Scheme.{u}}
    (j : T0 ⟶ T) (x : H.obj (.mk (op T))) :
    (Y.map j.op.toLoc).toFunctor.mapIso (((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp Γ (.mk (op T)))).app
          x)) =
      ((Cat.Hom.toNatIso (θ.naturality j.op.toLoc)).app x).symm ≪≫
        ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp Γ (.mk (op T0)))).app
          ((H.map j.op.toLoc).toFunctor.obj x)) ≪≫
          (Cat.Hom.toNatIso (ω.naturality j.op.toLoc)).app x := by
  apply Iso.ext
  refine (Iso.eq_inv_comp ((Cat.Hom.toNatIso (θ.naturality j.op.toLoc)).app x)).2 ?_
  rw [Iso.trans_hom, Functor.mapIso_hom, isoApp_component_hom, isoApp_component_hom]
  exact (map_modification_app Γ.hom.as j x).symm

/-- Restricting the comparison of two points which have the same image under `φ`: through an
isomorphism `φ ≫ θ ≅ ω`, the resulting morphism between their images under `ω` restricts to the
canonical one when the two points agree after restriction. -/
theorem map_comparison_of_eq {H K Y : SchPseudofunctor.{u}} (φ : H ⟶ K) (θ : K ⟶ Y)
    (ω : H ⟶ Y)
    (Γ : @Iso (H ⟶ Y) Pseudofunctor.StrongTrans.homCategory (φ.vcomp θ) ω) {T T0 : Scheme.{u}} (j : T0 ⟶ T)
    (x₁ x₂ : H.obj (.mk (op T)))
    (hz : (φ.app (.mk (op T))).toFunctor.obj x₁ = (φ.app (.mk (op T))).toFunctor.obj x₂)
    (hF : (H.map j.op.toLoc).toFunctor.obj x₁ = (H.map j.op.toLoc).toFunctor.obj x₂)
    (hK : ∀ a b : K.obj (.mk (op T0)), Subsingleton (a ⟶ b)) :
    (Y.map j.op.toLoc).toFunctor.map
        (((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp Γ (.mk (op T)))).app x₁).inv ≫
          eqToHom (congrArg (θ.app (.mk (op T))).toFunctor.obj hz) ≫
            ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp Γ (.mk (op T)))).app x₂).hom) =
      (ω.naturality j.op.toLoc).inv.toNatTrans.app x₁ ≫
        eqToHom (congrArg (ω.app (.mk (op T0))).toFunctor.obj hF) ≫
          (ω.naturality j.op.toLoc).hom.toNatTrans.app x₂ := by
  have hmid : ∀ (z₁ z₂ : K.obj (.mk (op T))) (hz : z₁ = z₂) (k₁ k₂ : K.obj (.mk (op T0)))
      (hk : k₁ = k₂) (a₁ : k₁ ≅ (K.map j.op.toLoc).toFunctor.obj z₁)
      (a₂ : k₂ ≅ (K.map j.op.toLoc).toFunctor.obj z₂),
      ((θ.app (.mk (op T0))).toFunctor.mapIso a₁ ≪≫
          (Cat.Hom.toNatIso (θ.naturality j.op.toLoc)).app z₁).hom ≫
        (Y.map j.op.toLoc).toFunctor.map
          (eqToHom (congrArg (θ.app (.mk (op T))).toFunctor.obj hz)) ≫
        ((θ.app (.mk (op T0))).toFunctor.mapIso a₂ ≪≫
          (Cat.Hom.toNatIso (θ.naturality j.op.toLoc)).app z₂).inv =
        eqToHom (congrArg (θ.app (.mk (op T0))).toFunctor.obj hk) := by
    intro z₁ z₂ hz k₁ k₂ hk a₁ a₂
    subst hz hk
    obtain rfl : a₁ = a₂ := Iso.ext ((hK _ _).elim _ _)
    rw [eqToHom_refl, eqToHom_refl, CategoryTheory.Functor.map_id]
    erw [Category.id_comp, Iso.hom_inv_id]
  have hends : ∀ (k₁ k₂ : H.obj (.mk (op T0))) (hk : k₁ = k₂),
      (((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp Γ (.mk (op T0)))).app
          k₁)).inv ≫
        eqToHom (congrArg (fun k => (θ.app (.mk (op T0))).toFunctor.obj
          ((φ.app (.mk (op T0))).toFunctor.obj k)) hk) ≫
        (((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp Γ (.mk (op T0)))).app
          k₂)).hom =
        eqToHom (congrArg (ω.app (.mk (op T0))).toFunctor.obj hk) := by
    intro k₁ k₂ hk
    subst hk
    exact (congrArg (fun m => _ ≫ m) (Category.id_comp _)).trans
      (((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp Γ (.mk (op T0)))).app
          k₁)).inv_hom_id
  have h₁ : (Y.map j.op.toLoc).toFunctor.map (((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp Γ (.mk (op T)))).app
          x₁)).inv =
      (((Cat.Hom.toNatIso (ω.naturality j.op.toLoc)).app x₁).inv ≫
        (((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp Γ (.mk (op T0)))).app
          ((H.map j.op.toLoc).toFunctor.obj x₁))).inv) ≫
          ((Cat.Hom.toNatIso ((φ.vcomp θ).naturality j.op.toLoc)).app x₁).hom :=
    congrArg Iso.inv (map_isoApp_app Γ j x₁)
  have h₂ : (Y.map j.op.toLoc).toFunctor.map (((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp Γ (.mk (op T)))).app
          x₂)).hom =
      ((Cat.Hom.toNatIso ((φ.vcomp θ).naturality j.op.toLoc)).app x₂).inv ≫
        (((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp Γ (.mk (op T0)))).app
          ((H.map j.op.toLoc).toFunctor.obj x₂))).hom ≫
          ((Cat.Hom.toNatIso (ω.naturality j.op.toLoc)).app x₂).hom :=
    congrArg Iso.hom (map_isoApp_app Γ j x₂)
  have hcomp := fun x => (Iso.ext (Pseudofunctor.StrongTrans.comp_naturality_hom_app φ θ
      j.op.toLoc x) :
    (Cat.Hom.toNatIso ((φ.vcomp θ).naturality j.op.toLoc)).app x =
      (θ.app _).toFunctor.mapIso ((Cat.Hom.toNatIso (φ.naturality j.op.toLoc)).app x) ≪≫
        (Cat.Hom.toNatIso (θ.naturality j.op.toLoc)).app ((φ.app _).toFunctor.obj x))
  have key := hmid _ _ hz _ _
    (congrArg (φ.app (.mk (op T0))).toFunctor.obj hF)
    ((Cat.Hom.toNatIso (φ.naturality j.op.toLoc)).app x₁)
    ((Cat.Hom.toNatIso (φ.naturality j.op.toLoc)).app x₂)
  rw [← hcomp, ← hcomp] at key
  erw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp, h₁, h₂]
  simp only [Category.assoc]
  erw [reassoc_of% key]
  refine congrArg (fun m => _ ≫ m) ?_
  refine (congrArg (fun m => _ ≫ m) (Category.assoc _ _ _).symm).trans ?_
  refine (Category.assoc _ _ _).symm.trans ?_
  exact congrArg (fun m => m ≫ _) (hends _ _ hF)

/-- In a 2-cartesian square of stacks over a Deligne–Mumford stack, two points of an étale
chart of the fibre product which agree on a thickening and have the same images in charts of
the two factors are equal. -/
@[blueprint "dm_cartesian_chart_points"]
theorem dmCartesianChartPoints_eq_of_surjective {X Y X' Y' : StackInGroupoids.{u}}
    (hX : IsDeligneMumford X)
    {p : StackInGroupoids.Hom Y X} {p' : StackInGroupoids.Hom Y' X'}
    {f : StackInGroupoids.Hom X' X} {g : StackInGroupoids.Hom Y' Y}
    (cart : IsTwoCartesian g p' p f) {A B C : Scheme.{u}}
    (w : StackInGroupoids.Hom (schemeStack A) Y')
    (hw : IsRepresentableWith (HoldsViaSome @Etale) w)
    (v : StackInGroupoids.Hom (schemeStack B) Y) (c : StackInGroupoids.Hom (schemeStack C) X')
    (φ : A ⟶ B)
    (α : @Iso ((schemeStack A).toSchPseudofunctor ⟶ Y.toSchPseudofunctor)
      Pseudofunctor.StrongTrans.homCategory
      ((HodgeAtoms.schemeStackMap φ).vcomp v) (w.vcomp g))
    (ψ : A ⟶ C)
    (β : @Iso ((schemeStack A).toSchPseudofunctor ⟶ X'.toSchPseudofunctor)
      Pseudofunctor.StrongTrans.homCategory
      ((HodgeAtoms.schemeStackMap ψ).vcomp c) (w.vcomp p'))
    {T T0 : Scheme.{u}} (j : T0 ⟶ T) [Surjective j] (u₁ u₂ : T ⟶ A)
    (hu : j ≫ u₁ = j ≫ u₂) (hφ : u₁ ≫ φ = u₂ ≫ φ) (hψ : u₁ ≫ ψ = u₂ ≫ ψ) :
    u₁ = u₂ := by
  obtain ⟨cell, hcell⟩ := cart.exists_lift_isEquivalence
  let o : (T ⟶ A) → (schemeStack A).toSchPseudofunctor.obj (.mk (op T)) := fun u =>
    (Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj A) (op T)).symm u
  have hpt : ∀ {D : Scheme.{u}} (χ : A ⟶ D), u₁ ≫ χ = u₂ ≫ χ →
      ((HodgeAtoms.schemeStackMap χ).app (.mk (op T))).toFunctor.obj (o u₁) =
        ((HodgeAtoms.schemeStackMap χ).app (.mk (op T))).toFunctor.obj (o u₂) := by
    intro D χ h
    apply (Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj D) (op T)).injective
    rw [HodgeAtoms.schemeStackMap_def]
    refine (Pseudofunctor.ofPresheaf.objEquiv_ofPresheafMap_app_toFunctor_obj
      (yoneda.map χ) (o u₁)).trans (Eq.trans ?_
        (Pseudofunctor.ofPresheaf.objEquiv_ofPresheafMap_app_toFunctor_obj
          (yoneda.map χ) (o u₂)).symm)
    simp only [o, Equiv.apply_symm_apply]
    exact h
  have hF : ((schemeStack A).toSchPseudofunctor.map j.op.toLoc).toFunctor.obj (o u₁) =
      ((schemeStack A).toSchPseudofunctor.map j.op.toLoc).toFunctor.obj (o u₂) := by
    apply (Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj A) (op T0)).injective
    refine (Pseudofunctor.ofPresheaf.objEquiv_map_toFunctor_obj j.op.toLoc (o u₁)).trans
      (Eq.trans ?_
        (Pseudofunctor.ofPresheaf.objEquiv_map_toFunctor_obj j.op.toLoc (o u₂)).symm)
    simp only [o, Equiv.apply_symm_apply]
    exact hu
  have hdisc : ∀ {D : Scheme.{u}} (a b : (schemeStack D).toSchPseudofunctor.obj (.mk (op T0))),
      Subsingleton (a ⟶ b) := fun a b =>
    ⟨fun p q => @Subsingleton.elim (a.down ⟶ b.down) inferInstance p q⟩
  let x₁ := o u₁
  let x₂ := o u₂
  let y₁ := (w.app (.mk (op T))).toFunctor.obj x₁
  let y₂ := (w.app (.mk (op T))).toFunctor.obj x₂
  -- the two points have the same images in the two factors
  let a : (g.app (.mk (op T))).toFunctor.obj y₁ ≅ (g.app (.mk (op T))).toFunctor.obj y₂ :=
    (((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp α (.mk (op T)))).app
          x₁)).symm ≪≫
      eqToIso (congrArg (v.app (.mk (op T))).toFunctor.obj (hpt φ hφ)) ≪≫
        ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp α (.mk (op T)))).app
          x₂)
  let b : (p'.app (.mk (op T))).toFunctor.obj y₁ ≅ (p'.app (.mk (op T))).toFunctor.obj y₂ :=
    (((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp β (.mk (op T)))).app
          x₁)).symm ≪≫
      eqToIso (congrArg (c.app (.mk (op T))).toFunctor.obj (hpt ψ hψ)) ≪≫
        ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp β (.mk (op T)))).app
          x₂)
  -- over the thickening the two points are canonically identified
  let Nw := fun x => (Cat.Hom.toNatIso (w.naturality j.op.toLoc)).app x
  let κ : (Y'.toSchPseudofunctor.map j.op.toLoc).toFunctor.obj y₁ ≅
      (Y'.toSchPseudofunctor.map j.op.toLoc).toFunctor.obj y₂ :=
    (Nw x₁).symm ≪≫ eqToIso (congrArg (w.app (.mk (op T0))).toFunctor.obj hF) ≪≫ Nw x₂
  let Ng := fun y => (Cat.Hom.toNatIso (g.naturality j.op.toLoc)).app y
  let Np := fun y => (Cat.Hom.toNatIso (p.naturality j.op.toLoc)).app y
  let Np' := fun y => (Cat.Hom.toNatIso (p'.naturality j.op.toLoc)).app y
  let Nf := fun y => (Cat.Hom.toNatIso (f.naturality j.op.toLoc)).app y
  have hres : ∀ {Z : StackInGroupoids.{u}} (q : StackInGroupoids.Hom Y' Z)
      (x : (schemeStack A).toSchPseudofunctor.obj (.mk (op T))),
      (Cat.Hom.toNatIso ((w.vcomp q).naturality j.op.toLoc)).app x =
        (q.app (.mk (op T0))).toFunctor.mapIso (Nw x) ≪≫
          (Cat.Hom.toNatIso (q.naturality j.op.toLoc)).app
            ((w.app (.mk (op T))).toFunctor.obj x) := by
    intro Z q x
    exact Iso.ext (Pseudofunctor.StrongTrans.comp_naturality_hom_app w q j.op.toLoc x)
  have hcanon : ∀ {Z : StackInGroupoids.{u}} (q : StackInGroupoids.Hom Y' Z),
      ((Cat.Hom.toNatIso ((w.vcomp q).naturality j.op.toLoc)).app x₁).inv ≫
        eqToHom (congrArg ((w.vcomp q).app (.mk (op T0))).toFunctor.obj hF) ≫
          ((Cat.Hom.toNatIso ((w.vcomp q).naturality j.op.toLoc)).app x₂).hom =
      ((Cat.Hom.toNatIso (q.naturality j.op.toLoc)).app y₁).inv ≫
        (q.app (.mk (op T0))).toFunctor.map κ.hom ≫
          ((Cat.Hom.toNatIso (q.naturality j.op.toLoc)).app y₂).hom := by
    intro Z q
    rw [hres q x₁, hres q x₂]
    simp only [κ, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, eqToIso.hom,
      Functor.mapIso_inv, Functor.mapIso_hom, CategoryTheory.Functor.map_comp,
      eqToHom_map]
    refine (Category.assoc _ _ _).trans (congrArg (fun m => _ ≫ m) ?_)
    exact (congrArg (fun m => _ ≫ m) (Category.assoc _ _ _).symm).trans
      (Category.assoc _ _ _).symm
  have ha : (Y.toSchPseudofunctor.map j.op.toLoc).toFunctor.map a.hom =
      (Ng y₁).inv ≫ (g.app (.mk (op T0))).toFunctor.map κ.hom ≫ (Ng y₂).hom :=
    (map_comparison_of_eq (HodgeAtoms.schemeStackMap φ) v (w.vcomp g) α j x₁ x₂ (hpt φ hφ) hF
      hdisc).trans (hcanon g)
  have hb : (X'.toSchPseudofunctor.map j.op.toLoc).toFunctor.map b.hom =
      (Np' y₁).inv ≫ (p'.app (.mk (op T0))).toFunctor.map κ.hom ≫ (Np' y₂).hom :=
    (map_comparison_of_eq (HodgeAtoms.schemeStackMap ψ) c (w.vcomp p') β j x₁ x₂ (hpt ψ hψ) hF
      hdisc).trans (hcanon p')
  -- the two identifications are compatible over `X`
  let cl := fun y => ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp cell (.mk (op T)))).app
          y)
  let cl₀ := fun z => ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp cell (.mk (op T0)))).app
          z)
  have hcl : ∀ y, (X.toSchPseudofunctor.map j.op.toLoc).toFunctor.map (cl y).hom =
      ((Np ((g.app (.mk (op T))).toFunctor.obj y)).inv ≫
          (p.app (.mk (op T0))).toFunctor.map (Ng y).inv) ≫
        (cl₀ ((Y'.toSchPseudofunctor.map j.op.toLoc).toFunctor.obj y)).hom ≫
          (f.app (.mk (op T0))).toFunctor.map (Np' y).hom ≫
            (Nf ((p'.app (.mk (op T))).toFunctor.obj y)).hom := by
    intro y
    have h := congrArg Iso.hom (map_isoApp_app cell j y)
    refine h.trans ?_
    have e₁ : ((Cat.Hom.toNatIso ((g.vcomp p).naturality j.op.toLoc)).app y).inv =
        (Np ((g.app (.mk (op T))).toFunctor.obj y)).inv ≫
          (p.app (.mk (op T0))).toFunctor.map (Ng y).inv := by
      have h : (Cat.Hom.toNatIso ((g.vcomp p).naturality j.op.toLoc)).app y =
          (p.app (.mk (op T0))).toFunctor.mapIso (Ng y) ≪≫
            Np ((g.app (.mk (op T))).toFunctor.obj y) :=
        Iso.ext (Pseudofunctor.StrongTrans.comp_naturality_hom_app g p j.op.toLoc y)
      rw [h]
      rfl
    have e₂ : ((Cat.Hom.toNatIso ((p'.vcomp f).naturality j.op.toLoc)).app y).hom =
        (f.app (.mk (op T0))).toFunctor.map (Np' y).hom ≫
          (Nf ((p'.app (.mk (op T))).toFunctor.obj y)).hom := by
      have h : (Cat.Hom.toNatIso ((p'.vcomp f).naturality j.op.toLoc)).app y =
          (f.app (.mk (op T0))).toFunctor.mapIso (Np' y) ≪≫
            Nf ((p'.app (.mk (op T))).toFunctor.obj y) :=
        Iso.ext (Pseudofunctor.StrongTrans.comp_naturality_hom_app p' f j.op.toLoc y)
      rw [h]
      rfl
    simp only [Iso.trans_hom, Iso.symm_hom]
    rw [e₁, e₂]
    rfl
  have hfb : (X.toSchPseudofunctor.map j.op.toLoc).toFunctor.map
        ((f.app (.mk (op T))).toFunctor.map b.hom) =
      (Nf ((p'.app (.mk (op T))).toFunctor.obj y₁)).inv ≫
        (f.app (.mk (op T0))).toFunctor.map
          ((X'.toSchPseudofunctor.map j.op.toLoc).toFunctor.map b.hom) ≫
          (Nf ((p'.app (.mk (op T))).toFunctor.obj y₂)).hom :=
    (NatIso.naturality_1 (Cat.Hom.toNatIso (f.naturality j.op.toLoc)) b.hom).symm
  have hpa : (X.toSchPseudofunctor.map j.op.toLoc).toFunctor.map
        ((p.app (.mk (op T))).toFunctor.map a.hom) =
      (Np ((g.app (.mk (op T))).toFunctor.obj y₁)).inv ≫
        (p.app (.mk (op T0))).toFunctor.map
          ((Y.toSchPseudofunctor.map j.op.toLoc).toFunctor.map a.hom) ≫
          (Np ((g.app (.mk (op T))).toFunctor.obj y₂)).hom :=
    (NatIso.naturality_1 (Cat.Hom.toNatIso (p.naturality j.op.toLoc)) a.hom).symm
  have hnat : (p.app (.mk (op T0))).toFunctor.map
        ((g.app (.mk (op T0))).toFunctor.map κ.hom) ≫ (cl₀ _).hom =
      (cl₀ _).hom ≫ (f.app (.mk (op T0))).toFunctor.map
        ((p'.app (.mk (op T0))).toFunctor.map κ.hom) := by
    simp only [cl₀, isoApp_component_hom]
    exact (cell.hom.as.app (.mk (op T0))).toNatTrans.naturality κ.hom
  have hcompat₀ : (X.toSchPseudofunctor.map j.op.toLoc).toFunctor.map
        ((cl y₁).hom ≫ (f.app (.mk (op T))).toFunctor.map b.hom) =
      (X.toSchPseudofunctor.map j.op.toLoc).toFunctor.map
        ((p.app (.mk (op T))).toFunctor.map a.hom ≫ (cl y₂).hom) := by
    refine ((X.toSchPseudofunctor.map j.op.toLoc).toFunctor.map_comp _ _).trans
      (Eq.trans ?_ ((X.toSchPseudofunctor.map j.op.toLoc).toFunctor.map_comp _ _).symm)
    erw [hcl, hcl, hfb, hpa, ha, hb]
    simp only [CategoryTheory.Functor.map_comp]
    exact cancel_conjugations _ _ _ ((f.app (.mk (op T0))).toFunctor.mapIso (Np' y₁)) (Nf _) _ _
      ((p.app (.mk (op T0))).toFunctor.mapIso (Ng y₂)) (Np _) _ _ _ hnat
  let γ := cl y₁ ≪≫ (f.app (.mk (op T))).toFunctor.mapIso b ≪≫ (cl y₂).symm ≪≫
    ((p.app (.mk (op T))).toFunctor.mapIso a).symm
  have e' : γ.hom = ((cl y₁).hom ≫ (f.app (.mk (op T))).toFunctor.map b.hom) ≫
      ((cl y₂).inv ≫ (p.app (.mk (op T))).toFunctor.map a.inv) :=
    (Category.assoc _ _ _).symm
  have hCB : ((p.app (.mk (op T))).toFunctor.map a.hom ≫ (cl y₂).hom) ≫
      ((cl y₂).inv ≫ (p.app (.mk (op T))).toFunctor.map a.inv) = 𝟙 _ :=
    ((p.app (.mk (op T))).toFunctor.mapIso a ≪≫ cl y₂).hom_inv_id
  have hBC : ((cl y₂).inv ≫ (p.app (.mk (op T))).toFunctor.map a.inv) ≫
      ((p.app (.mk (op T))).toFunctor.map a.hom ≫ (cl y₂).hom) = 𝟙 _ :=
    ((p.app (.mk (op T))).toFunctor.mapIso a ≪≫ cl y₂).inv_hom_id
  have hγ : (X.toSchPseudofunctor.map j.op.toLoc).toFunctor.map γ.hom = 𝟙 _ := by
    refine (congrArg (X.toSchPseudofunctor.map j.op.toLoc).toFunctor.map e').trans ?_
    refine ((X.toSchPseudofunctor.map j.op.toLoc).toFunctor.map_comp _ _).trans ?_
    refine (congrArg (fun m => m ≫ _) hcompat₀).trans ?_
    refine ((X.toSchPseudofunctor.map j.op.toLoc).toFunctor.map_comp _ _).symm.trans ?_
    exact (congrArg (X.toSchPseudofunctor.map j.op.toLoc).toFunctor.map hCB).trans
      ((X.toSchPseudofunctor.map j.op.toLoc).toFunctor.map_id _)
  have hγ1 := dmStackAut_eq_id_of_surjective hX j γ hγ
  have hcompat : (p.app (.mk (op T))).toFunctor.map a.hom ≫ (cl y₂).hom =
      (cl y₁).hom ≫ (f.app (.mk (op T))).toFunctor.map b.hom := by
    have h := congrArg (fun m => m ≫ ((p.app (.mk (op T))).toFunctor.map a.hom ≫ (cl y₂).hom))
      (e'.symm.trans hγ1)
    exact (Category.id_comp _).symm.trans (h.symm.trans ((Category.assoc _ _ _).trans
      ((congrArg (fun m => _ ≫ m) hBC).trans (Category.comp_id _))))
  -- so they are isomorphic points of the fibre product
  let L := fun S : Scheme.{u}ᵒᵖ =>
    ((TauCeti.Stack.twoFiberProduct.lift.{u + 1, u} p f g p' cell).app ⟨S⟩).toFunctor
  have hL : ∀ S, (L S).IsEquivalence := hcell
  let m : (L (op T)).obj y₁ ⟶ (L (op T)).obj y₂ :=
    { fst := a.hom
      snd := b.hom
      w := by
        change (p.app (.mk (op T))).toFunctor.map a.hom ≫
            (cell.hom.as.app (.mk (op T))).toNatTrans.app y₂ =
          (cell.hom.as.app (.mk (op T))).toNatTrans.app y₁ ≫
            (f.app (.mk (op T))).toFunctor.map b.hom
        rw [← isoApp_component_hom cell, ← isoApp_component_hom cell]
        exact hcompat }
  have := hL (op T)
  have := hL (op T0)
  have := Y'.isGroupoid T
  let η : y₁ ⟶ y₂ := (L (op T)).preimage m
  have hηm : (L (op T)).map η = m := (L (op T)).map_preimage m
  have hηg : (g.app (.mk (op T))).toFunctor.map η = a.hom :=
    congrArg CategoricalPullback.Hom.fst hηm
  have hηp : (p'.app (.mk (op T))).toFunctor.map η = b.hom :=
    congrArg CategoricalPullback.Hom.snd hηm
  have hηj : (Y'.toSchPseudofunctor.map j.op.toLoc).toFunctor.map η = κ.hom := by
    apply (L (op T0)).map_injective
    apply CategoricalPullback.hom_ext
    · change (g.app (.mk (op T0))).toFunctor.map
          ((Y'.toSchPseudofunctor.map j.op.toLoc).toFunctor.map η) =
        (g.app (.mk (op T0))).toFunctor.map κ.hom
      have h : (g.app (.mk (op T0))).toFunctor.map
            ((Y'.toSchPseudofunctor.map j.op.toLoc).toFunctor.map η) =
          (Ng y₁).hom ≫ (Y.toSchPseudofunctor.map j.op.toLoc).toFunctor.map
            ((g.app (.mk (op T))).toFunctor.map η) ≫ (Ng y₂).inv :=
        (NatIso.naturality_2 (Cat.Hom.toNatIso (g.naturality j.op.toLoc)) η).symm
      rw [h, hηg, ha]
      simp only [Category.assoc, Iso.hom_inv_id_assoc, Iso.hom_inv_id, Category.comp_id]
    · change (p'.app (.mk (op T0))).toFunctor.map
          ((Y'.toSchPseudofunctor.map j.op.toLoc).toFunctor.map η) =
        (p'.app (.mk (op T0))).toFunctor.map κ.hom
      have h : (p'.app (.mk (op T0))).toFunctor.map
            ((Y'.toSchPseudofunctor.map j.op.toLoc).toFunctor.map η) =
          (Np' y₁).hom ≫ (X'.toSchPseudofunctor.map j.op.toLoc).toFunctor.map
            ((p'.app (.mk (op T))).toFunctor.map η) ≫ (Np' y₂).inv :=
        (NatIso.naturality_2 (Cat.Hom.toNatIso (p'.naturality j.op.toLoc)) η).symm
      rw [h, hηp, hb]
      simp only [Category.assoc, Iso.hom_inv_id_assoc, Iso.hom_inv_id, Category.comp_id]
  obtain ⟨h, _⟩ := etaleStackPoints_eq_of_surjective w hw j u₁ u₂ hu (asIso η) hF hηj
  exact (Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj A) (op T)).symm.injective h

end HodgeAtoms.Stack
