module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Bicategory.Modification.Pseudo
public import HodgeAtoms.Nodes.«def».stack_layer.deligne_mumford_stack
public import HodgeAtoms.Nodes.«def».stack_layer.discrete_pseudofunctor_hom
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.etale_site_category

/-!
# The section-pair presheaf on the small étale site

New-layer restatement (stacks over all schemes of a universe `u`, no base) of the old
`sectionPairPresheaf` and its four restriction laws (stated there over `Spec ℂ` at universe 0;
nothing in them uses the complex numbers).

For Deligne--Mumford stacks `X` and `X'`, a morphism `g : X' ⟶ X` and an object `V = (V, v)` of
`X_et`, the section-pair presheaf on `X'_et` sends `W = (W, w)` to the type of pairs of a morphism
of algebraic spaces `φ : W → V` and an invertible modification `v ∘ h_φ ⇒ g ∘ w`. Restriction along
`f = (f_φ, f_α)` precomposes `φ` and, at `(T, x)`, composes `η` at `f_φ(x)` with `g(f_α(x)⁻¹)`.
-/

@[expose] public section
noncomputable section
open CategoryTheory Opposite AlgebraicGeometry
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

attribute [local instance] CategoryTheory.uliftCategory

variable {X X' : StackInGroupoids.{u}} (g : StackInGroupoids.Hom X' X)
  (V : AlgebraicSpaceEtaleObject X.toSchPseudofunctor)

/-- The displayed restriction components are natural on each existing discrete fibre. -/
@[blueprint "def.stack_layer.users.relative_duality.section_pair_presheaf_restriction.restriction_fibre_naturality"]
theorem sectionPairRestriction_fibreNaturality
    (_hX : IsDeligneMumford X) (_hX' : IsDeligneMumford X')
    {W' W : AlgebraicSpaceEtaleObject X'.toSchPseudofunctor} (f : W' ⟶ W)
    (φ : W.V ⟶ V.V)
    (η : @Iso ((ofAlgSpace W.V).toSchPseudofunctor ⟶ X.toSchPseudofunctor)
      (Pseudofunctor.StrongTrans.homCategory (F := (ofAlgSpace W.V).toSchPseudofunctor) (G := X.toSchPseudofunctor))
      (Pseudofunctor.StrongTrans.vcomp (HodgeAtoms.Stack.ofPresheafHom φ.hom) V.v)
      (Pseudofunctor.StrongTrans.vcomp W.v g)) (T : Scheme.{u}ᵒᵖ) :
    let e := fun x : W'.V.obj.obj T => (Cat.Hom.toNatIso
      { hom := η.hom.as.app ⟨T⟩
        inv := η.inv.as.app ⟨T⟩
        hom_inv_id := congrArg (fun m => m.as.app ⟨T⟩) η.hom_inv_id
        inv_hom_id := congrArg (fun m => m.as.app ⟨T⟩) η.inv_hom_id }).app
          (ULift.up (Discrete.mk (f.φ.hom.app T x))) ≪≫
      (g.app ⟨T⟩).toFunctor.mapIso (f.α T x).symm
    ∀ {a b : ULift.{u + 1} (Discrete (W'.V.obj.obj T))} (k : a ⟶ b),
      ((Pseudofunctor.StrongTrans.vcomp (HodgeAtoms.Stack.ofPresheafHom (f.φ ≫ φ).hom) V.v).app ⟨T⟩).toFunctor.map k ≫ (e b.down.as).hom =
        (e a.down.as).hom ≫ ((Pseudofunctor.StrongTrans.vcomp W'.v g).app ⟨T⟩).toFunctor.map k := by
  intro e a b k
  rcases a with ⟨⟨a⟩⟩
  rcases b with ⟨⟨b⟩⟩
  obtain rfl : a = b := Discrete.eq_of_hom k
  obtain rfl : k = 𝟙 _ := Subsingleton.elim (α := (Discrete.mk a ⟶ Discrete.mk a)) _ _
  erw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id, Category.id_comp,
    Category.comp_id]

/-- The specified fibre isomorphisms respect the strong naturality constraints
along every base-scheme morphism, hence constitute an invertible modification. -/
@[blueprint "def.stack_layer.users.relative_duality.section_pair_presheaf_restriction.restriction_modification_naturality"]
theorem sectionPairRestriction_modificationNaturality
    (_hX : IsDeligneMumford X) (_hX' : IsDeligneMumford X')
    {W' W : AlgebraicSpaceEtaleObject X'.toSchPseudofunctor} (f : W' ⟶ W)
    (φ : W.V ⟶ V.V)
    (η : @Iso ((ofAlgSpace W.V).toSchPseudofunctor ⟶ X.toSchPseudofunctor)
      (Pseudofunctor.StrongTrans.homCategory (F := (ofAlgSpace W.V).toSchPseudofunctor) (G := X.toSchPseudofunctor))
      (Pseudofunctor.StrongTrans.vcomp (HodgeAtoms.Stack.ofPresheafHom φ.hom) V.v)
      (Pseudofunctor.StrongTrans.vcomp W.v g)) :
    let e : ∀ T : LocallyDiscrete Scheme.{u}ᵒᵖ, (Pseudofunctor.StrongTrans.vcomp (HodgeAtoms.Stack.ofPresheafHom (f.φ ≫ φ).hom) V.v).app T ≅ (Pseudofunctor.StrongTrans.vcomp W'.v g).app T :=
      fun T => Cat.Hom.isoMk (NatIso.ofComponents
      (fun x : (ULift.{u + 1} (Discrete (W'.V.obj.obj T.as))) => (Cat.Hom.toNatIso
      { hom := η.hom.as.app ⟨T.as⟩
        inv := η.inv.as.app ⟨T.as⟩
        hom_inv_id := congrArg (fun m => m.as.app ⟨T.as⟩) η.hom_inv_id
        inv_hom_id := congrArg (fun m => m.as.app ⟨T.as⟩) η.inv_hom_id }).app
          (ULift.up (Discrete.mk (f.φ.hom.app T.as x.down.as))) ≪≫
      (g.app ⟨T.as⟩).toFunctor.mapIso (f.α T.as x.down.as).symm)
      (sectionPairRestriction_fibreNaturality g V _hX _hX' f φ η T.as))
    ∀ {a b : LocallyDiscrete Scheme.{u}ᵒᵖ} (u : a ⟶ b),
      ((ofAlgSpace W'.V).toSchPseudofunctor).map u ◁ (e b).hom ≫
          ((Pseudofunctor.StrongTrans.vcomp W'.v g).naturality u).hom =
        ((Pseudofunctor.StrongTrans.vcomp (HodgeAtoms.Stack.ofPresheafHom (f.φ ≫ φ).hom) V.v).naturality u).hom ≫ (e a).hom ▷ X.toSchPseudofunctor.map u := by
  intro e a b u
  cases a with | mk a =>
  cases b with | mk b =>
  apply Cat.Hom₂.ext
  ext x
  cases x with | up x =>
  cases x with | mk x =>
  let x' : W'.V.obj.obj b := W'.V.obj.map u.as x
  let y : W.V.obj.obj a := f.φ.hom.app a x
  let y₁ : W.V.obj.obj b := f.φ.hom.app b x'
  let y₂ : W.V.obj.obj b := W.V.obj.map u.as y
  have hy : y₁ = y₂ := NatTrans.naturality_apply f.φ.hom u.as x
  let kW : (ULift.up (Discrete.mk y₁) : ULift.{u + 1} (Discrete (W.V.obj.obj b))) ⟶
      ULift.up (Discrete.mk y₂) := ⟨hy⟩
  have hη_nat :
      (η.hom.as.app ⟨b⟩).toNatTrans.app (ULift.up (Discrete.mk y₂)) ≫
        ((Pseudofunctor.StrongTrans.vcomp W.v g).naturality u).hom.toNatTrans.app
          (ULift.up (Discrete.mk y)) =
      ((Pseudofunctor.StrongTrans.vcomp
          (HodgeAtoms.Stack.ofPresheafHom φ.hom) V.v).naturality u).hom.toNatTrans.app
          (ULift.up (Discrete.mk y)) ≫
        (X.toSchPseudofunctor.map u).toFunctor.map
          ((η.hom.as.app ⟨a⟩).toNatTrans.app (ULift.up (Discrete.mk y))) :=
    congrArg (fun m => m.toNatTrans.app (ULift.up (Discrete.mk y))) (η.hom.as.naturality u)
  have hη_kW :
      ((V.v.app ⟨b⟩).toFunctor.map
          (⟨congrArg (φ.hom.app b) hy⟩ :
            (ULift.up (Discrete.mk (φ.hom.app b y₁)) : ULift.{u + 1} (Discrete (V.V.obj.obj b))) ⟶
              ULift.up (Discrete.mk (φ.hom.app b y₂)))) ≫
        (η.hom.as.app ⟨b⟩).toNatTrans.app (ULift.up (Discrete.mk y₂)) =
      (η.hom.as.app ⟨b⟩).toNatTrans.app (ULift.up (Discrete.mk y₁)) ≫
        (g.app ⟨b⟩).toFunctor.map ((W.v.app ⟨b⟩).toFunctor.map kW) :=
    (η.hom.as.app ⟨b⟩).toNatTrans.naturality kW
  have hα := f.α_naturality u.as x
  have hα_inv :
      (f.α b x').inv ≫ (W'.v.naturality u).hom.toNatTrans.app (ULift.up (Discrete.mk x)) =
        (W.v.app ⟨b⟩).toFunctor.map kW ≫
          (W.v.naturality u).hom.toNatTrans.app (ULift.up (Discrete.mk y)) ≫
          (X'.toSchPseudofunctor.map u).toFunctor.map (f.α a x).inv := by
    have h1 : (f.α b x').inv ≫
        ((W'.v.naturality u).hom.toNatTrans.app (ULift.up (Discrete.mk x)) ≫
          (X'.toSchPseudofunctor.map u).toFunctor.map (f.α a x).hom) =
        (W.v.app ⟨b⟩).toFunctor.map kW ≫
          (W.v.naturality u).hom.toNatTrans.app (ULift.up (Discrete.mk y)) := by
      calc (f.α b x').inv ≫
            ((W'.v.naturality u).hom.toNatTrans.app (ULift.up (Discrete.mk x)) ≫
              (X'.toSchPseudofunctor.map u).toFunctor.map (f.α a x).hom)
          = (f.α b x').inv ≫ ((f.α b x').hom ≫
              (W.v.app ⟨b⟩).toFunctor.map kW ≫
              (W.v.naturality u).hom.toNatTrans.app (ULift.up (Discrete.mk y))) :=
            congrArg ((f.α b x').inv ≫ ·) hα
        _ = _ := Iso.inv_hom_id_assoc (f.α b x') _
    have hhom_inv : (X'.toSchPseudofunctor.map u).toFunctor.map (f.α a x).hom ≫
        (X'.toSchPseudofunctor.map u).toFunctor.map (f.α a x).inv = 𝟙 _ := by
      rw [← CategoryTheory.Functor.map_comp, Iso.hom_inv_id, CategoryTheory.Functor.map_id]
    calc (f.α b x').inv ≫ (W'.v.naturality u).hom.toNatTrans.app (ULift.up (Discrete.mk x))
        = ((f.α b x').inv ≫ (W'.v.naturality u).hom.toNatTrans.app (ULift.up (Discrete.mk x))) ≫ 𝟙 _ :=
          (Category.comp_id _).symm
      _ = ((f.α b x').inv ≫ (W'.v.naturality u).hom.toNatTrans.app (ULift.up (Discrete.mk x))) ≫
            ((X'.toSchPseudofunctor.map u).toFunctor.map (f.α a x).hom ≫
              (X'.toSchPseudofunctor.map u).toFunctor.map (f.α a x).inv) :=
          congrArg (_ ≫ ·) hhom_inv.symm
      _ = ((f.α b x').inv ≫
            ((W'.v.naturality u).hom.toNatTrans.app (ULift.up (Discrete.mk x)) ≫
              (X'.toSchPseudofunctor.map u).toFunctor.map (f.α a x).hom)) ≫
            (X'.toSchPseudofunctor.map u).toFunctor.map (f.α a x).inv :=
          (Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) (Category.assoc _ _ _))
      _ = ((W.v.app ⟨b⟩).toFunctor.map kW ≫
            (W.v.naturality u).hom.toNatTrans.app (ULift.up (Discrete.mk y))) ≫
            (X'.toSchPseudofunctor.map u).toFunctor.map (f.α a x).inv :=
          congrArg (· ≫ _) h1
      _ = _ := Category.assoc _ _ _
  have hg_nat :
      (g.app ⟨b⟩).toFunctor.map ((X'.toSchPseudofunctor.map u).toFunctor.map (f.α a x).inv) ≫
        (g.naturality u).hom.toNatTrans.app ((W'.v.app ⟨a⟩).toFunctor.obj (ULift.up (Discrete.mk x))) =
      (g.naturality u).hom.toNatTrans.app ((W.v.app ⟨a⟩).toFunctor.obj (ULift.up (Discrete.mk y))) ≫
        (X.toSchPseudofunctor.map u).toFunctor.map ((g.app ⟨a⟩).toFunctor.map (f.α a x).inv) :=
    (g.naturality u).hom.toNatTrans.naturality (f.α a x).inv
  have hW'_vcomp :
      ((Pseudofunctor.StrongTrans.vcomp W'.v g).naturality u).hom.toNatTrans.app
        (ULift.up (Discrete.mk x)) =
      (g.app ⟨b⟩).toFunctor.map ((W'.v.naturality u).hom.toNatTrans.app (ULift.up (Discrete.mk x))) ≫
        (g.naturality u).hom.toNatTrans.app ((W'.v.app ⟨a⟩).toFunctor.obj (ULift.up (Discrete.mk x))) := by
    erw [Cat.Hom₂.comp_app, Cat.Hom₂.comp_app, Cat.Hom₂.comp_app, Cat.Hom₂.comp_app]
    erw [Category.id_comp, Category.id_comp, Category.comp_id]
    rfl
  have hLHS :
      (((ofAlgSpace W'.V).toSchPseudofunctor).map u ◁ (e ⟨b⟩).hom ≫
        ((Pseudofunctor.StrongTrans.vcomp W'.v g).naturality u).hom).toNatTrans.app
        (ULift.up (Discrete.mk x)) =
      (η.hom.as.app ⟨b⟩).toNatTrans.app (ULift.up (Discrete.mk y₁)) ≫
        (g.app ⟨b⟩).toFunctor.map (f.α b x').inv ≫
        (g.app ⟨b⟩).toFunctor.map ((W'.v.naturality u).hom.toNatTrans.app (ULift.up (Discrete.mk x))) ≫
        (g.naturality u).hom.toNatTrans.app ((W'.v.app ⟨a⟩).toFunctor.obj (ULift.up (Discrete.mk x))) := by
    erw [Cat.Hom₂.comp_app, hW'_vcomp]
    exact Category.assoc _ _ _
  have hW_vcomp :
      ((Pseudofunctor.StrongTrans.vcomp W.v g).naturality u).hom.toNatTrans.app
        (ULift.up (Discrete.mk y)) =
      (g.app ⟨b⟩).toFunctor.map ((W.v.naturality u).hom.toNatTrans.app (ULift.up (Discrete.mk y))) ≫
        (g.naturality u).hom.toNatTrans.app ((W.v.app ⟨a⟩).toFunctor.obj (ULift.up (Discrete.mk y))) := by
    erw [Cat.Hom₂.comp_app, Cat.Hom₂.comp_app, Cat.Hom₂.comp_app, Cat.Hom₂.comp_app]
    erw [Category.id_comp, Category.id_comp, Category.comp_id]
    rfl
  have hV_nat :
      ((Pseudofunctor.StrongTrans.vcomp
          (HodgeAtoms.Stack.ofPresheafHom (f.φ ≫ φ).hom) V.v).naturality u).hom.toNatTrans.app
          (ULift.up (Discrete.mk x)) =
      ((V.v.app ⟨b⟩).toFunctor.map
          (⟨congrArg (φ.hom.app b) hy⟩ :
            (ULift.up (Discrete.mk (φ.hom.app b y₁)) : ULift.{u + 1} (Discrete (V.V.obj.obj b))) ⟶
              ULift.up (Discrete.mk (φ.hom.app b y₂)))) ≫
        ((Pseudofunctor.StrongTrans.vcomp
          (HodgeAtoms.Stack.ofPresheafHom φ.hom) V.v).naturality u).hom.toNatTrans.app
          (ULift.up (Discrete.mk y)) := by
    have h1 :
        ((Pseudofunctor.StrongTrans.vcomp
            (HodgeAtoms.Stack.ofPresheafHom (f.φ ≫ φ).hom) V.v).naturality u).hom.toNatTrans.app
            (ULift.up (Discrete.mk x)) =
        (V.v.app ⟨b⟩).toFunctor.map
            (⟨NatTrans.naturality_apply (f.φ ≫ φ).hom u.as x⟩ :
              (ULift.up (Discrete.mk (φ.hom.app b y₁)) : ULift.{u + 1} (Discrete (V.V.obj.obj b))) ⟶
                ULift.up (Discrete.mk (V.V.obj.map u.as (φ.hom.app a y)))) ≫
          (V.v.naturality u).hom.toNatTrans.app (ULift.up (Discrete.mk (φ.hom.app a y))) := by
      erw [Cat.Hom₂.comp_app, Cat.Hom₂.comp_app, Cat.Hom₂.comp_app, Cat.Hom₂.comp_app]
      erw [Category.id_comp, Category.id_comp, Category.comp_id]
      rfl
    have h2 :
        ((Pseudofunctor.StrongTrans.vcomp
            (HodgeAtoms.Stack.ofPresheafHom φ.hom) V.v).naturality u).hom.toNatTrans.app
            (ULift.up (Discrete.mk y)) =
        (V.v.app ⟨b⟩).toFunctor.map
            (⟨NatTrans.naturality_apply φ.hom u.as y⟩ :
              (ULift.up (Discrete.mk (φ.hom.app b y₂)) : ULift.{u + 1} (Discrete (V.V.obj.obj b))) ⟶
                ULift.up (Discrete.mk (V.V.obj.map u.as (φ.hom.app a y)))) ≫
          (V.v.naturality u).hom.toNatTrans.app (ULift.up (Discrete.mk (φ.hom.app a y))) := by
      erw [Cat.Hom₂.comp_app, Cat.Hom₂.comp_app, Cat.Hom₂.comp_app, Cat.Hom₂.comp_app]
      erw [Category.id_comp, Category.id_comp, Category.comp_id]
      rfl
    exact h1.trans
      ((congrArg (· ≫ _)
          (CategoryTheory.Functor.map_comp (V.v.app ⟨b⟩).toFunctor
            (⟨congrArg (φ.hom.app b) hy⟩ :
              (ULift.up (Discrete.mk (φ.hom.app b y₁)) : ULift.{u + 1} (Discrete (V.V.obj.obj b))) ⟶
                ULift.up (Discrete.mk (φ.hom.app b y₂)))
            (⟨NatTrans.naturality_apply φ.hom u.as y⟩ :
              (ULift.up (Discrete.mk (φ.hom.app b y₂)) : ULift.{u + 1} (Discrete (V.V.obj.obj b))) ⟶
                ULift.up (Discrete.mk (V.V.obj.map u.as (φ.hom.app a y)))))).trans
        ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) h2.symm)))
  have hRHS :
      (((Pseudofunctor.StrongTrans.vcomp
          (HodgeAtoms.Stack.ofPresheafHom (f.φ ≫ φ).hom) V.v).naturality u).hom ≫
        (e ⟨a⟩).hom ▷ X.toSchPseudofunctor.map u).toNatTrans.app (ULift.up (Discrete.mk x)) =
      ((V.v.app ⟨b⟩).toFunctor.map
          (⟨congrArg (φ.hom.app b) hy⟩ :
            (ULift.up (Discrete.mk (φ.hom.app b y₁)) : ULift.{u + 1} (Discrete (V.V.obj.obj b))) ⟶
              ULift.up (Discrete.mk (φ.hom.app b y₂)))) ≫
        ((Pseudofunctor.StrongTrans.vcomp
          (HodgeAtoms.Stack.ofPresheafHom φ.hom) V.v).naturality u).hom.toNatTrans.app
          (ULift.up (Discrete.mk y)) ≫
        (X.toSchPseudofunctor.map u).toFunctor.map
          ((η.hom.as.app ⟨a⟩).toNatTrans.app (ULift.up (Discrete.mk y))) ≫
        (X.toSchPseudofunctor.map u).toFunctor.map ((g.app ⟨a⟩).toFunctor.map (f.α a x).inv) := by
    have hmap :
        ((e ⟨a⟩).hom ▷ X.toSchPseudofunctor.map u).toNatTrans.app (ULift.up (Discrete.mk x)) =
        (X.toSchPseudofunctor.map u).toFunctor.map
          ((η.hom.as.app ⟨a⟩).toNatTrans.app (ULift.up (Discrete.mk y))) ≫
        (X.toSchPseudofunctor.map u).toFunctor.map ((g.app ⟨a⟩).toFunctor.map (f.α a x).inv) :=
      CategoryTheory.Functor.map_comp (X.toSchPseudofunctor.map u).toFunctor _ _
    erw [Cat.Hom₂.comp_app]
    exact (congrArg₂ (· ≫ ·) hV_nat hmap).trans (Category.assoc _ _ _)
  rw [hLHS, hRHS]
  have hstep1 :
      (g.app ⟨b⟩).toFunctor.map (f.α b x').inv ≫
        (g.app ⟨b⟩).toFunctor.map ((W'.v.naturality u).hom.toNatTrans.app (ULift.up (Discrete.mk x))) =
      (g.app ⟨b⟩).toFunctor.map ((W.v.app ⟨b⟩).toFunctor.map kW) ≫
        (g.app ⟨b⟩).toFunctor.map ((W.v.naturality u).hom.toNatTrans.app (ULift.up (Discrete.mk y))) ≫
        (g.app ⟨b⟩).toFunctor.map ((X'.toSchPseudofunctor.map u).toFunctor.map (f.α a x).inv) :=
    (CategoryTheory.Functor.map_comp (g.app ⟨b⟩).toFunctor _ _).symm.trans
      ((congrArg (g.app ⟨b⟩).toFunctor.map hα_inv).trans
        ((CategoryTheory.Functor.map_comp (g.app ⟨b⟩).toFunctor _ _).trans
          (congrArg (_ ≫ ·) (CategoryTheory.Functor.map_comp (g.app ⟨b⟩).toFunctor _ _))))
  have h12 :
      (η.hom.as.app ⟨b⟩).toNatTrans.app (ULift.up (Discrete.mk y₁)) ≫
        (g.app ⟨b⟩).toFunctor.map (f.α b x').inv ≫
        (g.app ⟨b⟩).toFunctor.map ((W'.v.naturality u).hom.toNatTrans.app (ULift.up (Discrete.mk x))) ≫
        (g.naturality u).hom.toNatTrans.app ((W'.v.app ⟨a⟩).toFunctor.obj (ULift.up (Discrete.mk x))) =
      ((η.hom.as.app ⟨b⟩).toNatTrans.app (ULift.up (Discrete.mk y₁)) ≫
          (g.app ⟨b⟩).toFunctor.map ((W.v.app ⟨b⟩).toFunctor.map kW)) ≫
        (g.app ⟨b⟩).toFunctor.map ((W.v.naturality u).hom.toNatTrans.app (ULift.up (Discrete.mk y))) ≫
        ((g.app ⟨b⟩).toFunctor.map ((X'.toSchPseudofunctor.map u).toFunctor.map (f.α a x).inv) ≫
          (g.naturality u).hom.toNatTrans.app ((W'.v.app ⟨a⟩).toFunctor.obj (ULift.up (Discrete.mk x)))) := by
    calc (η.hom.as.app ⟨b⟩).toNatTrans.app (ULift.up (Discrete.mk y₁)) ≫
          (g.app ⟨b⟩).toFunctor.map (f.α b x').inv ≫
          (g.app ⟨b⟩).toFunctor.map ((W'.v.naturality u).hom.toNatTrans.app (ULift.up (Discrete.mk x))) ≫
          (g.naturality u).hom.toNatTrans.app ((W'.v.app ⟨a⟩).toFunctor.obj (ULift.up (Discrete.mk x)))
        = (η.hom.as.app ⟨b⟩).toNatTrans.app (ULift.up (Discrete.mk y₁)) ≫
          ((g.app ⟨b⟩).toFunctor.map (f.α b x').inv ≫
            (g.app ⟨b⟩).toFunctor.map ((W'.v.naturality u).hom.toNatTrans.app (ULift.up (Discrete.mk x)))) ≫
          (g.naturality u).hom.toNatTrans.app ((W'.v.app ⟨a⟩).toFunctor.obj (ULift.up (Discrete.mk x))) :=
          congrArg (_ ≫ ·) (Category.assoc _ _ _).symm
      _ = (η.hom.as.app ⟨b⟩).toNatTrans.app (ULift.up (Discrete.mk y₁)) ≫
          ((g.app ⟨b⟩).toFunctor.map ((W.v.app ⟨b⟩).toFunctor.map kW) ≫
            (g.app ⟨b⟩).toFunctor.map ((W.v.naturality u).hom.toNatTrans.app (ULift.up (Discrete.mk y))) ≫
            (g.app ⟨b⟩).toFunctor.map ((X'.toSchPseudofunctor.map u).toFunctor.map (f.α a x).inv)) ≫
          (g.naturality u).hom.toNatTrans.app ((W'.v.app ⟨a⟩).toFunctor.obj (ULift.up (Discrete.mk x))) :=
          congrArg (_ ≫ ·) (congrArg (· ≫ _) hstep1)
      _ = ((η.hom.as.app ⟨b⟩).toNatTrans.app (ULift.up (Discrete.mk y₁)) ≫
            (g.app ⟨b⟩).toFunctor.map ((W.v.app ⟨b⟩).toFunctor.map kW)) ≫
          (g.app ⟨b⟩).toFunctor.map ((W.v.naturality u).hom.toNatTrans.app (ULift.up (Discrete.mk y))) ≫
          ((g.app ⟨b⟩).toFunctor.map ((X'.toSchPseudofunctor.map u).toFunctor.map (f.α a x).inv) ≫
            (g.naturality u).hom.toNatTrans.app ((W'.v.app ⟨a⟩).toFunctor.obj (ULift.up (Discrete.mk x)))) :=
          (congrArg (_ ≫ ·) ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (Category.assoc _ _ _)))).trans
            (Category.assoc _ _ _).symm
  have h23 :
      ((η.hom.as.app ⟨b⟩).toNatTrans.app (ULift.up (Discrete.mk y₁)) ≫
          (g.app ⟨b⟩).toFunctor.map ((W.v.app ⟨b⟩).toFunctor.map kW)) ≫
        (g.app ⟨b⟩).toFunctor.map ((W.v.naturality u).hom.toNatTrans.app (ULift.up (Discrete.mk y))) ≫
        ((g.app ⟨b⟩).toFunctor.map ((X'.toSchPseudofunctor.map u).toFunctor.map (f.α a x).inv) ≫
          (g.naturality u).hom.toNatTrans.app ((W'.v.app ⟨a⟩).toFunctor.obj (ULift.up (Discrete.mk x)))) =
      (((V.v.app ⟨b⟩).toFunctor.map
          (⟨congrArg (φ.hom.app b) hy⟩ :
            (ULift.up (Discrete.mk (φ.hom.app b y₁)) : ULift.{u + 1} (Discrete (V.V.obj.obj b))) ⟶
              ULift.up (Discrete.mk (φ.hom.app b y₂)))) ≫
          (η.hom.as.app ⟨b⟩).toNatTrans.app (ULift.up (Discrete.mk y₂))) ≫
        (g.app ⟨b⟩).toFunctor.map ((W.v.naturality u).hom.toNatTrans.app (ULift.up (Discrete.mk y))) ≫
        ((g.naturality u).hom.toNatTrans.app ((W.v.app ⟨a⟩).toFunctor.obj (ULift.up (Discrete.mk y))) ≫
          (X.toSchPseudofunctor.map u).toFunctor.map ((g.app ⟨a⟩).toFunctor.map (f.α a x).inv)) :=
    congrArg₂ (· ≫ ·) hη_kW.symm (congrArg (_ ≫ ·) hg_nat)
  have h34 :
      (((V.v.app ⟨b⟩).toFunctor.map
          (⟨congrArg (φ.hom.app b) hy⟩ :
            (ULift.up (Discrete.mk (φ.hom.app b y₁)) : ULift.{u + 1} (Discrete (V.V.obj.obj b))) ⟶
              ULift.up (Discrete.mk (φ.hom.app b y₂)))) ≫
          (η.hom.as.app ⟨b⟩).toNatTrans.app (ULift.up (Discrete.mk y₂))) ≫
        (g.app ⟨b⟩).toFunctor.map ((W.v.naturality u).hom.toNatTrans.app (ULift.up (Discrete.mk y))) ≫
        ((g.naturality u).hom.toNatTrans.app ((W.v.app ⟨a⟩).toFunctor.obj (ULift.up (Discrete.mk y))) ≫
          (X.toSchPseudofunctor.map u).toFunctor.map ((g.app ⟨a⟩).toFunctor.map (f.α a x).inv)) =
      ((V.v.app ⟨b⟩).toFunctor.map
          (⟨congrArg (φ.hom.app b) hy⟩ :
            (ULift.up (Discrete.mk (φ.hom.app b y₁)) : ULift.{u + 1} (Discrete (V.V.obj.obj b))) ⟶
              ULift.up (Discrete.mk (φ.hom.app b y₂)))) ≫
        ((Pseudofunctor.StrongTrans.vcomp
          (HodgeAtoms.Stack.ofPresheafHom φ.hom) V.v).naturality u).hom.toNatTrans.app
          (ULift.up (Discrete.mk y)) ≫
        (X.toSchPseudofunctor.map u).toFunctor.map
          ((η.hom.as.app ⟨a⟩).toNatTrans.app (ULift.up (Discrete.mk y))) ≫
        (X.toSchPseudofunctor.map u).toFunctor.map ((g.app ⟨a⟩).toFunctor.map (f.α a x).inv) := by
    calc (((V.v.app ⟨b⟩).toFunctor.map
            (⟨congrArg (φ.hom.app b) hy⟩ :
              (ULift.up (Discrete.mk (φ.hom.app b y₁)) : ULift.{u + 1} (Discrete (V.V.obj.obj b))) ⟶
                ULift.up (Discrete.mk (φ.hom.app b y₂)))) ≫
            (η.hom.as.app ⟨b⟩).toNatTrans.app (ULift.up (Discrete.mk y₂))) ≫
          (g.app ⟨b⟩).toFunctor.map ((W.v.naturality u).hom.toNatTrans.app (ULift.up (Discrete.mk y))) ≫
          ((g.naturality u).hom.toNatTrans.app ((W.v.app ⟨a⟩).toFunctor.obj (ULift.up (Discrete.mk y))) ≫
            (X.toSchPseudofunctor.map u).toFunctor.map ((g.app ⟨a⟩).toFunctor.map (f.α a x).inv))
        = ((V.v.app ⟨b⟩).toFunctor.map
            (⟨congrArg (φ.hom.app b) hy⟩ :
              (ULift.up (Discrete.mk (φ.hom.app b y₁)) : ULift.{u + 1} (Discrete (V.V.obj.obj b))) ⟶
                ULift.up (Discrete.mk (φ.hom.app b y₂)))) ≫
          ((η.hom.as.app ⟨b⟩).toNatTrans.app (ULift.up (Discrete.mk y₂)) ≫
            ((g.app ⟨b⟩).toFunctor.map ((W.v.naturality u).hom.toNatTrans.app (ULift.up (Discrete.mk y))) ≫
              (g.naturality u).hom.toNatTrans.app ((W.v.app ⟨a⟩).toFunctor.obj (ULift.up (Discrete.mk y))))) ≫
          (X.toSchPseudofunctor.map u).toFunctor.map ((g.app ⟨a⟩).toFunctor.map (f.α a x).inv) :=
          (Category.assoc _ _ _).trans
            (congrArg (_ ≫ ·) ((congrArg (_ ≫ ·) (Category.assoc _ _ _).symm).trans (Category.assoc _ _ _).symm))
      _ = ((V.v.app ⟨b⟩).toFunctor.map
            (⟨congrArg (φ.hom.app b) hy⟩ :
              (ULift.up (Discrete.mk (φ.hom.app b y₁)) : ULift.{u + 1} (Discrete (V.V.obj.obj b))) ⟶
                ULift.up (Discrete.mk (φ.hom.app b y₂)))) ≫
          ((η.hom.as.app ⟨b⟩).toNatTrans.app (ULift.up (Discrete.mk y₂)) ≫
            ((Pseudofunctor.StrongTrans.vcomp W.v g).naturality u).hom.toNatTrans.app (ULift.up (Discrete.mk y))) ≫
          (X.toSchPseudofunctor.map u).toFunctor.map ((g.app ⟨a⟩).toFunctor.map (f.α a x).inv) :=
          congrArg (_ ≫ ·) (congrArg (· ≫ _) (congrArg (_ ≫ ·) hW_vcomp.symm))
      _ = ((V.v.app ⟨b⟩).toFunctor.map
            (⟨congrArg (φ.hom.app b) hy⟩ :
              (ULift.up (Discrete.mk (φ.hom.app b y₁)) : ULift.{u + 1} (Discrete (V.V.obj.obj b))) ⟶
                ULift.up (Discrete.mk (φ.hom.app b y₂)))) ≫
          (((Pseudofunctor.StrongTrans.vcomp
            (HodgeAtoms.Stack.ofPresheafHom φ.hom) V.v).naturality u).hom.toNatTrans.app
            (ULift.up (Discrete.mk y)) ≫
            (X.toSchPseudofunctor.map u).toFunctor.map
              ((η.hom.as.app ⟨a⟩).toNatTrans.app (ULift.up (Discrete.mk y)))) ≫
          (X.toSchPseudofunctor.map u).toFunctor.map ((g.app ⟨a⟩).toFunctor.map (f.α a x).inv) :=
          congrArg (_ ≫ ·) (congrArg (· ≫ _) hη_nat)
      _ = ((V.v.app ⟨b⟩).toFunctor.map
            (⟨congrArg (φ.hom.app b) hy⟩ :
              (ULift.up (Discrete.mk (φ.hom.app b y₁)) : ULift.{u + 1} (Discrete (V.V.obj.obj b))) ⟶
                ULift.up (Discrete.mk (φ.hom.app b y₂)))) ≫
          ((Pseudofunctor.StrongTrans.vcomp
            (HodgeAtoms.Stack.ofPresheafHom φ.hom) V.v).naturality u).hom.toNatTrans.app
            (ULift.up (Discrete.mk y)) ≫
          (X.toSchPseudofunctor.map u).toFunctor.map
            ((η.hom.as.app ⟨a⟩).toNatTrans.app (ULift.up (Discrete.mk y))) ≫
          (X.toSchPseudofunctor.map u).toFunctor.map ((g.app ⟨a⟩).toFunctor.map (f.α a x).inv) :=
          congrArg (_ ≫ ·) (Category.assoc _ _ _)
  exact h12.trans (h23.trans h34)

/-- The explicit section-pair restriction along the identity site arrow is the identity. -/
@[blueprint "def.stack_layer.users.relative_duality.section_pair_presheaf_restriction.restriction_id"]
theorem sectionPairRestriction_id
    (_hX : IsDeligneMumford X) (_hX' : IsDeligneMumford X') :
    let restrict : ∀ {W' W : AlgebraicSpaceEtaleObject X'.toSchPseudofunctor},
      (W' ⟶ W) → (Σ φ : W.V ⟶ V.V,
    @Iso ((ofAlgSpace W.V).toSchPseudofunctor ⟶ X.toSchPseudofunctor)
      (Pseudofunctor.StrongTrans.homCategory (F := (ofAlgSpace W.V).toSchPseudofunctor) (G := X.toSchPseudofunctor))
      (Pseudofunctor.StrongTrans.vcomp (HodgeAtoms.Stack.ofPresheafHom φ.hom) V.v)
      (Pseudofunctor.StrongTrans.vcomp W.v g)) → (Σ φ : W'.V ⟶ V.V,
    @Iso ((ofAlgSpace W'.V).toSchPseudofunctor ⟶ X.toSchPseudofunctor)
      (Pseudofunctor.StrongTrans.homCategory (F := (ofAlgSpace W'.V).toSchPseudofunctor) (G := X.toSchPseudofunctor))
      (Pseudofunctor.StrongTrans.vcomp (HodgeAtoms.Stack.ofPresheafHom φ.hom) V.v)
      (Pseudofunctor.StrongTrans.vcomp W'.v g)) :=
    fun {W' _W} f s =>
      ⟨f.φ ≫ s.1,
        Pseudofunctor.StrongTrans.isoMk
          (fun T => Cat.Hom.isoMk (NatIso.ofComponents
      (fun x : (ULift.{u + 1} (Discrete (W'.V.obj.obj T.as))) => (Cat.Hom.toNatIso
      { hom := s.2.hom.as.app ⟨T.as⟩
        inv := s.2.inv.as.app ⟨T.as⟩
        hom_inv_id := congrArg (fun m => m.as.app ⟨T.as⟩) s.2.hom_inv_id
        inv_hom_id := congrArg (fun m => m.as.app ⟨T.as⟩) s.2.inv_hom_id }).app
          (ULift.up (Discrete.mk (f.φ.hom.app T.as x.down.as))) ≪≫
      (g.app ⟨T.as⟩).toFunctor.mapIso (f.α T.as x.down.as).symm)
      (sectionPairRestriction_fibreNaturality g V _hX _hX' f s.1 s.2 T.as)))
          (sectionPairRestriction_modificationNaturality g V _hX _hX' f s.1 s.2)⟩
    ∀ W : AlgebraicSpaceEtaleObject X'.toSchPseudofunctor, restrict (𝟙 W) = id := by
  intro restrict W
  funext s
  rcases s with ⟨φ, η⟩
  have hφ : (𝟙 W : W ⟶ W).φ ≫ φ = φ := Category.id_comp φ
  have iso_heq :
      ∀ {φ₁ φ₂ : W.V ⟶ V.V} (h : φ₁ = φ₂)
        (e₁ : @Iso ((ofAlgSpace W.V).toSchPseudofunctor ⟶ X.toSchPseudofunctor)
          (Pseudofunctor.StrongTrans.homCategory (F := (ofAlgSpace W.V).toSchPseudofunctor) (G := X.toSchPseudofunctor))
          (Pseudofunctor.StrongTrans.vcomp (HodgeAtoms.Stack.ofPresheafHom φ₁.hom) V.v)
          (Pseudofunctor.StrongTrans.vcomp W.v g))
        (e₂ : @Iso ((ofAlgSpace W.V).toSchPseudofunctor ⟶ X.toSchPseudofunctor)
          (Pseudofunctor.StrongTrans.homCategory (F := (ofAlgSpace W.V).toSchPseudofunctor) (G := X.toSchPseudofunctor))
          (Pseudofunctor.StrongTrans.vcomp (HodgeAtoms.Stack.ofPresheafHom φ₂.hom) V.v)
          (Pseudofunctor.StrongTrans.vcomp W.v g)),
        (∀ (T : Scheme.{u}ᵒᵖ) (x : W.V.obj.obj T),
          (e₁.hom.as.app ⟨T⟩).toNatTrans.app (ULift.up (Discrete.mk x)) ≍
          (e₂.hom.as.app ⟨T⟩).toNatTrans.app (ULift.up (Discrete.mk x))) →
        e₁ ≍ e₂ := by
    rintro φ₁ φ₂ rfl e₁ e₂ hcomp
    refine heq_of_eq ?_
    apply Iso.ext
    apply Pseudofunctor.StrongTrans.homCategory.ext
    intro T
    apply Cat.Hom₂.ext
    ext x
    rcases x with ⟨⟨x⟩⟩
    exact eq_of_heq (hcomp T.as x)
  refine Sigma.ext hφ (iso_heq hφ _ _ fun T x => ?_)
  have hα : ((𝟙 W : W ⟶ W).α T x).inv = 𝟙 _ := by
    have h1 : (𝟙 W : W ⟶ W).α T x = Iso.refl _ := by
      apply Iso.ext
      change (Cat.Hom.toNatIso
        (Pseudofunctor.StrongTrans.isoApp (𝟙 W : W ⟶ W).iso ⟨T⟩)).hom.app
          (ULift.up (Discrete.mk x)) = 𝟙 _
      rw [Cat.Hom.toNatIso_hom, Pseudofunctor.StrongTrans.isoApp_hom]
      rfl
    rw [h1]
    rfl
  refine heq_of_eq ?_
  change ((η.hom.as.app ⟨T⟩).toNatTrans.app (ULift.up (Discrete.mk x)) ≫
      (g.app ⟨T⟩).toFunctor.map ((𝟙 W : W ⟶ W).α T x).inv) =
    (η.hom.as.app ⟨T⟩).toNatTrans.app (ULift.up (Discrete.mk x))
  exact (congrArg (_ ≫ ·)
      ((congrArg (g.app ⟨T⟩).toFunctor.map hα).trans (CategoryTheory.Functor.map_id _ _))).trans
    (Category.comp_id _)

/-- Restriction along a composite of actual site arrows equals successive restriction. -/
@[blueprint "def.stack_layer.users.relative_duality.section_pair_presheaf_restriction.restriction_comp"]
theorem sectionPairRestriction_comp
    (_hX : IsDeligneMumford X) (_hX' : IsDeligneMumford X') :
    let restrict : ∀ {W' W : AlgebraicSpaceEtaleObject X'.toSchPseudofunctor},
      (W' ⟶ W) → (Σ φ : W.V ⟶ V.V,
    @Iso ((ofAlgSpace W.V).toSchPseudofunctor ⟶ X.toSchPseudofunctor)
      (Pseudofunctor.StrongTrans.homCategory (F := (ofAlgSpace W.V).toSchPseudofunctor) (G := X.toSchPseudofunctor))
      (Pseudofunctor.StrongTrans.vcomp (HodgeAtoms.Stack.ofPresheafHom φ.hom) V.v)
      (Pseudofunctor.StrongTrans.vcomp W.v g)) → (Σ φ : W'.V ⟶ V.V,
    @Iso ((ofAlgSpace W'.V).toSchPseudofunctor ⟶ X.toSchPseudofunctor)
      (Pseudofunctor.StrongTrans.homCategory (F := (ofAlgSpace W'.V).toSchPseudofunctor) (G := X.toSchPseudofunctor))
      (Pseudofunctor.StrongTrans.vcomp (HodgeAtoms.Stack.ofPresheafHom φ.hom) V.v)
      (Pseudofunctor.StrongTrans.vcomp W'.v g)) :=
    fun {W' _W} f s =>
      ⟨f.φ ≫ s.1,
        Pseudofunctor.StrongTrans.isoMk
          (fun T => Cat.Hom.isoMk (NatIso.ofComponents
      (fun x : (ULift.{u + 1} (Discrete (W'.V.obj.obj T.as))) => (Cat.Hom.toNatIso
      { hom := s.2.hom.as.app ⟨T.as⟩
        inv := s.2.inv.as.app ⟨T.as⟩
        hom_inv_id := congrArg (fun m => m.as.app ⟨T.as⟩) s.2.hom_inv_id
        inv_hom_id := congrArg (fun m => m.as.app ⟨T.as⟩) s.2.inv_hom_id }).app
          (ULift.up (Discrete.mk (f.φ.hom.app T.as x.down.as))) ≪≫
      (g.app ⟨T.as⟩).toFunctor.mapIso (f.α T.as x.down.as).symm)
      (sectionPairRestriction_fibreNaturality g V _hX _hX' f s.1 s.2 T.as)))
          (sectionPairRestriction_modificationNaturality g V _hX _hX' f s.1 s.2)⟩
    ∀ {W₀ W₁ W₂ : AlgebraicSpaceEtaleObject X'.toSchPseudofunctor} (f : W₀ ⟶ W₁) (k : W₁ ⟶ W₂),
      restrict (f ≫ k) = (restrict f) ∘ (restrict k) := by
  intro restrict W₀ W₁ W₂ f k
  funext s
  rcases s with ⟨φ, η⟩
  have hφ : (f ≫ k).φ ≫ φ = f.φ ≫ (k.φ ≫ φ) := Category.assoc f.φ k.φ φ
  have iso_heq :
      ∀ {φ₁ φ₂ : W₀.V ⟶ V.V} (h : φ₁ = φ₂)
        (e₁ : @Iso ((ofAlgSpace W₀.V).toSchPseudofunctor ⟶ X.toSchPseudofunctor)
          (Pseudofunctor.StrongTrans.homCategory (F := (ofAlgSpace W₀.V).toSchPseudofunctor) (G := X.toSchPseudofunctor))
          (Pseudofunctor.StrongTrans.vcomp (HodgeAtoms.Stack.ofPresheafHom φ₁.hom) V.v)
          (Pseudofunctor.StrongTrans.vcomp W₀.v g))
        (e₂ : @Iso ((ofAlgSpace W₀.V).toSchPseudofunctor ⟶ X.toSchPseudofunctor)
          (Pseudofunctor.StrongTrans.homCategory (F := (ofAlgSpace W₀.V).toSchPseudofunctor) (G := X.toSchPseudofunctor))
          (Pseudofunctor.StrongTrans.vcomp (HodgeAtoms.Stack.ofPresheafHom φ₂.hom) V.v)
          (Pseudofunctor.StrongTrans.vcomp W₀.v g)),
        (∀ (T : Scheme.{u}ᵒᵖ) (x : W₀.V.obj.obj T),
          (e₁.hom.as.app ⟨T⟩).toNatTrans.app (ULift.up (Discrete.mk x)) ≍
          (e₂.hom.as.app ⟨T⟩).toNatTrans.app (ULift.up (Discrete.mk x))) →
        e₁ ≍ e₂ := by
    rintro φ₁ φ₂ rfl e₁ e₂ hcomp
    refine heq_of_eq ?_
    apply Iso.ext
    apply Pseudofunctor.StrongTrans.homCategory.ext
    intro T
    apply Cat.Hom₂.ext
    ext x
    rcases x with ⟨⟨x⟩⟩
    exact eq_of_heq (hcomp T.as x)
  refine Sigma.ext hφ (iso_heq hφ _ _ fun T x => ?_)
  have hα : ((f ≫ k).α T x).inv = (k.α T (f.φ.hom.app T x)).inv ≫ (f.α T x).inv := by
    have h1 : (f ≫ k).α T x = f.α T x ≪≫ k.α T (f.φ.hom.app T x) := by
      apply Iso.ext
      change (Cat.Hom.toNatIso
        (Pseudofunctor.StrongTrans.isoApp (f ≫ k).iso ⟨T⟩)).hom.app
          (ULift.up (Discrete.mk x)) = (f.α T x).hom ≫ (k.α T (f.φ.hom.app T x)).hom
      rw [Cat.Hom.toNatIso_hom, Pseudofunctor.StrongTrans.isoApp_hom]
      rfl
    rw [h1]
    rfl
  refine heq_of_eq ?_
  change ((η.hom.as.app ⟨T⟩).toNatTrans.app (ULift.up (Discrete.mk (k.φ.hom.app T (f.φ.hom.app T x)))) ≫
      (g.app ⟨T⟩).toFunctor.map ((f ≫ k).α T x).inv) =
    (((η.hom.as.app ⟨T⟩).toNatTrans.app (ULift.up (Discrete.mk (k.φ.hom.app T (f.φ.hom.app T x)))) ≫
      (g.app ⟨T⟩).toFunctor.map (k.α T (f.φ.hom.app T x)).inv) ≫
      (g.app ⟨T⟩).toFunctor.map (f.α T x).inv)
  calc (η.hom.as.app ⟨T⟩).toNatTrans.app (ULift.up (Discrete.mk (k.φ.hom.app T (f.φ.hom.app T x)))) ≫
        (g.app ⟨T⟩).toFunctor.map ((f ≫ k).α T x).inv
      = (η.hom.as.app ⟨T⟩).toNatTrans.app (ULift.up (Discrete.mk (k.φ.hom.app T (f.φ.hom.app T x)))) ≫
        (g.app ⟨T⟩).toFunctor.map ((k.α T (f.φ.hom.app T x)).inv ≫ (f.α T x).inv) :=
        congrArg (_ ≫ ·) (congrArg _ hα)
    _ = (η.hom.as.app ⟨T⟩).toNatTrans.app (ULift.up (Discrete.mk (k.φ.hom.app T (f.φ.hom.app T x)))) ≫
        ((g.app ⟨T⟩).toFunctor.map (k.α T (f.φ.hom.app T x)).inv ≫
          (g.app ⟨T⟩).toFunctor.map (f.α T x).inv) :=
        congrArg (_ ≫ ·) (CategoryTheory.Functor.map_comp _ _ _)
    _ = _ := (Category.assoc _ _ _).symm

/-- The exact section-pair presheaf on X′_et, using native space maps and
invertible modifications: `W ↦ Σ (φ : W → V), (v ∘ h_φ ≅ g ∘ w)`, with restriction along
`f = (f_φ, f_α)` given by precomposition with `f_φ` and, at `(T, x)`, the component of `η` at
`f_φ(x)` followed by `g(f_α(x)⁻¹)`. -/
@[blueprint "def.stack_layer.users.relative_duality.section_pair_presheaf_restriction"]
def sectionPairPresheaf (_hX : IsDeligneMumford X)
    (_hX' : IsDeligneMumford X') :
    (AlgebraicSpaceEtaleObject X'.toSchPseudofunctor)ᵒᵖ ⥤ Type (u + 1) :=
  let restrict : ∀ {W' W : AlgebraicSpaceEtaleObject X'.toSchPseudofunctor},
      (W' ⟶ W) → (Σ φ : W.V ⟶ V.V,
    @Iso ((ofAlgSpace W.V).toSchPseudofunctor ⟶ X.toSchPseudofunctor)
      (Pseudofunctor.StrongTrans.homCategory (F := (ofAlgSpace W.V).toSchPseudofunctor) (G := X.toSchPseudofunctor))
      (Pseudofunctor.StrongTrans.vcomp (HodgeAtoms.Stack.ofPresheafHom φ.hom) V.v)
      (Pseudofunctor.StrongTrans.vcomp W.v g)) → (Σ φ : W'.V ⟶ V.V,
    @Iso ((ofAlgSpace W'.V).toSchPseudofunctor ⟶ X.toSchPseudofunctor)
      (Pseudofunctor.StrongTrans.homCategory (F := (ofAlgSpace W'.V).toSchPseudofunctor) (G := X.toSchPseudofunctor))
      (Pseudofunctor.StrongTrans.vcomp (HodgeAtoms.Stack.ofPresheafHom φ.hom) V.v)
      (Pseudofunctor.StrongTrans.vcomp W'.v g)) :=
    fun {W' _W} f s =>
      ⟨f.φ ≫ s.1,
        Pseudofunctor.StrongTrans.isoMk
          (fun T => Cat.Hom.isoMk (NatIso.ofComponents
      (fun x : (ULift.{u + 1} (Discrete (W'.V.obj.obj T.as))) => (Cat.Hom.toNatIso
      { hom := s.2.hom.as.app ⟨T.as⟩
        inv := s.2.inv.as.app ⟨T.as⟩
        hom_inv_id := congrArg (fun m => m.as.app ⟨T.as⟩) s.2.hom_inv_id
        inv_hom_id := congrArg (fun m => m.as.app ⟨T.as⟩) s.2.inv_hom_id }).app
          (ULift.up (Discrete.mk (f.φ.hom.app T.as x.down.as))) ≪≫
      (g.app ⟨T.as⟩).toFunctor.mapIso (f.α T.as x.down.as).symm)
      (sectionPairRestriction_fibreNaturality g V _hX _hX' f s.1 s.2 T.as)))
          (sectionPairRestriction_modificationNaturality g V _hX _hX' f s.1 s.2)⟩
  { obj W := (Σ φ : W.unop.V ⟶ V.V,
    @Iso ((ofAlgSpace W.unop.V).toSchPseudofunctor ⟶ X.toSchPseudofunctor)
      (Pseudofunctor.StrongTrans.homCategory (F := (ofAlgSpace W.unop.V).toSchPseudofunctor) (G := X.toSchPseudofunctor))
      (Pseudofunctor.StrongTrans.vcomp (HodgeAtoms.Stack.ofPresheafHom φ.hom) V.v)
      (Pseudofunctor.StrongTrans.vcomp W.unop.v g))
    map f := TypeCat.ofHom (restrict f.unop)
    map_id W := congrArg TypeCat.ofHom (sectionPairRestriction_id g V _hX _hX' W.unop)
    map_comp f k := congrArg TypeCat.ofHom (sectionPairRestriction_comp g V _hX _hX' k.unop f.unop) }

end HodgeAtoms.Stack
