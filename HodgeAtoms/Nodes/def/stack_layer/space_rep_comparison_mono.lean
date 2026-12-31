module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.isom_space
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points_public.objOf
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points_public.pointOf
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points_public.pointOf_restrict
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points_public.pointOf_eq_iff
import HodgeAtoms.Nodes.«def».stack_layer.representation_projection.toBase_app
import HodgeAtoms.Nodes.«def».stack_layer.representation_source_projection.toSource_app
import HodgeAtoms.Nodes.«def».stack_layer.representation_projection
import HodgeAtoms.Nodes.«def».stack_layer.representation_source_projection
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.api

/-!
# Comparison of representations sharing a middle transformation

Given representations `A` of `π ×_X a`, `B` of `π ×_X b` and `R` of `a ×_X b`, the
composite `π ⟶ a ⟶ b` at a point gives a morphism of `B`'s fibre product object, hence a
comparison from `Isom(a,b) ×_{h_T} A.space` to `B.space ×_{h_T} A.space` over `A.space`.
-/

public noncomputable section

open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

attribute [local instance] CategoryTheory.uliftCategory

variable {X : SchPseudofunctor.{u}} {U T : Scheme.{u}}
  {π : (schemeStack U).toSchPseudofunctor.StrongTrans X}
  {a b : (schemeStack T).toSchPseudofunctor.StrongTrans X}

/-- The object of `h_T` over `d` named by a morphism `w : d.unop ⟶ T`. -/
def schemePt {T : Scheme.{u}} {d : Scheme.{u}ᵒᵖ} (w : d.unop ⟶ T) :
    (schemeStack T).toSchPseudofunctor.obj ⟨d⟩ :=
  ⟨⟨w⟩⟩

theorem schemePt_ext {T : Scheme.{u}} {d : Scheme.{u}ᵒᵖ} {w₁ w₂ : d.unop ⟶ T}
    (h : w₁ = w₂) : schemePt w₁ = schemePt w₂ :=
  congrArg schemePt h

/-- The second leg of `S.objOf x` is the point named by `S.toBase x`. -/
theorem SpaceRep.objOf_snd {F : SchPseudofunctor.{u}} {f : F.StrongTrans X} {T' : Scheme.{u}}
    {t : (schemeStack T').toSchPseudofunctor.StrongTrans X} (S : SpaceRep f t)
    {d : Scheme.{u}ᵒᵖ} (x : S.space.obj d) :
    (S.objOf x).snd = schemePt (S.toBase.app d x) := by
  have h := S.toBase_app d x
  rw [h]
  rfl

/-- The first leg of `S.objOf x` (for `S` over a scheme stack) is the point named by
`S.toSource x`. -/
theorem SpaceRep.objOf_fst {T' : Scheme.{u}}
    {a' : (schemeStack U).toSchPseudofunctor.StrongTrans X}
    {t : (schemeStack T').toSchPseudofunctor.StrongTrans X} (S : SpaceRep a' t)
    {d : Scheme.{u}ᵒᵖ} (x : S.space.obj d) :
    (S.objOf x).fst = schemePt (S.toSource.app d x) := by
  have h := S.toSource_app d x
  rw [h]
  rfl

theorem schemePt_inj {T : Scheme.{u}} {d : Scheme.{u}ᵒᵖ} {w₁ w₂ : d.unop ⟶ T}
    (h : schemePt w₁ = schemePt w₂) : w₁ = w₂ :=
  congrArg (fun o => o.down.as) h

theorem schemePt_map {T : Scheme.{u}} {d d' : Scheme.{u}ᵒᵖ} (u : d ⟶ d')
    (w : d.unop ⟶ T) :
    ((schemeStack T).toSchPseudofunctor.map u.toLoc).toFunctor.obj (schemePt w) =
      schemePt (u.unop ≫ w) := by
  rfl

theorem eq_of_hom_schemePt {T : Scheme.{u}} {d : Scheme.{u}ᵒᵖ} {w₁ w₂ : d.unop ⟶ T}
    (m : schemePt w₁ ⟶ schemePt w₂) : w₁ = w₂ :=
  Discrete.eq_of_hom m

/-- The composite object of the `π ×_X b` fibre product at a point `x` of `A.space` and a
point `r` of `Isom(a, b)` lying over the same point of `h_T`: first `π`-leg from `A`, second
`b`-leg from `R`, structure isomorphism the composite of the two. -/
def spaceRepCompObj (A : SpaceRep π a) (_B : SpaceRep π b) (R : SpaceRep a b)
    {d : Scheme.{u}ᵒᵖ} (r : R.isomSpace.obj d) (x : A.space.obj d)
    (hp : R.isomToBase.app d r = A.toBase.app d x) :
    CategoricalPullback (π.app ⟨d⟩).toFunctor (b.app ⟨d⟩).toFunctor := by
  let ρ : R.space.obj d := (equalizer.ι R.toSource R.toBase).app d r
  have hρ : R.toSource.app d ρ = R.isomToBase.app d r := by
    have hcond := congrArg (fun m : R.isomSpace ⟶ yoneda.obj T => m.app d r)
      (equalizer.condition R.toSource R.toBase)
    exact hcond
  have hmid : (A.objOf x).snd = (R.objOf ρ).fst := by
    rw [A.objOf_snd, R.objOf_fst, hρ, hp]
  exact ⟨(A.objOf x).fst, (R.objOf ρ).snd,
    (A.objOf x).iso ≪≫ (a.app ⟨d⟩).toFunctor.mapIso (eqToIso hmid) ≪≫ (R.objOf ρ).iso⟩

theorem spaceRepCompObj_fst (A : SpaceRep π a) (B : SpaceRep π b) (R : SpaceRep a b)
    {d : Scheme.{u}ᵒᵖ} (r : R.isomSpace.obj d) (x : A.space.obj d)
    (hp : R.isomToBase.app d r = A.toBase.app d x) :
    (spaceRepCompObj A B R r x hp).fst = (A.objOf x).fst := by
  rfl

theorem spaceRepCompObj_snd (A : SpaceRep π a) (B : SpaceRep π b) (R : SpaceRep a b)
    {d : Scheme.{u}ᵒᵖ} (r : R.isomSpace.obj d) (x : A.space.obj d)
    (hp : R.isomToBase.app d r = A.toBase.app d x) :
    (spaceRepCompObj A B R r x hp).snd =
      (R.objOf ((equalizer.ι R.toSource R.toBase).app d r)).snd := by
  rfl

theorem eq_of_hom_schemeFibre {T : Scheme.{u}} {d : Scheme.{u}ᵒᵖ}
    {p q : (schemeStack T).toSchPseudofunctor.obj ⟨d⟩} (m : p ⟶ q) : p = q := by
  apply ULift.ext
  apply Discrete.ext
  exact Discrete.eq_of_hom m

theorem objEquiv_schemePt {T : Scheme.{u}} {d : Scheme.{u}ᵒᵖ} (w : d.unop ⟶ T) :
    Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj T) d (schemePt w) = w := by
  rfl

/-- The base leg of the point attached to a fibre object is the second component. -/
theorem SpaceRep.toBase_pointOf {F : SchPseudofunctor.{u}} {f : F.StrongTrans X}
    {T' : Scheme.{u}} {t : (schemeStack T').toSchPseudofunctor.StrongTrans X}
    (S : SpaceRep f t) {d : Scheme.{u}ᵒᵖ}
    (c : CategoricalPullback (f.app ⟨d⟩).toFunctor (t.app ⟨d⟩).toFunctor) :
    S.toBase.app d (S.pointOf c) =
      Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj T') d c.snd := by
  rw [S.toBase_app]
  obtain ⟨e⟩ := (S.pointOf_eq_iff (c := S.objOf (S.pointOf c)) (d := c)).1
    (by rw [S.pointOf_objOf])
  have hsnd : (S.objOf (S.pointOf c)).snd = c.snd := eq_of_hom_schemeFibre e.hom.snd
  rw [hsnd]

/-- The source leg of the point attached to a fibre object is the first component. -/
theorem SpaceRep.toSource_pointOf {T' : Scheme.{u}}
    {a' : (schemeStack U).toSchPseudofunctor.StrongTrans X}
    {t : (schemeStack T').toSchPseudofunctor.StrongTrans X} (S : SpaceRep a' t)
    {d : Scheme.{u}ᵒᵖ}
    (c : CategoricalPullback (a'.app ⟨d⟩).toFunctor (t.app ⟨d⟩).toFunctor) :
    S.toSource.app d (S.pointOf c) =
      Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj U) d c.fst := by
  obtain ⟨e⟩ := (S.pointOf_eq_iff (c := S.objOf (S.pointOf c)) (d := c)).1
    (by rw [S.pointOf_objOf])
  have hfst : (S.objOf (S.pointOf c)).fst = c.fst := eq_of_hom_schemeFibre e.hom.fst
  have h1 : S.toSource.app d (S.pointOf c) =
      Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj U) d
        (S.objOf (S.pointOf c)).fst :=
    S.toSource_app d _
  rw [h1, hfst]

theorem spaceRepCompObj_fst_eq (A : SpaceRep π a) (B : SpaceRep π b) (R : SpaceRep a b)
    {d : Scheme.{u}ᵒᵖ} (r : R.isomSpace.obj d) (x : A.space.obj d)
    (hp : R.isomToBase.app d r = A.toBase.app d x) :
    (spaceRepCompObj A B R r x hp).fst = schemePt (A.toSource.app d x) := by
  rw [spaceRepCompObj_fst, A.objOf_fst]

theorem spaceRepCompObj_snd_eq (A : SpaceRep π a) (B : SpaceRep π b) (R : SpaceRep a b)
    {d : Scheme.{u}ᵒᵖ} (r : R.isomSpace.obj d) (x : A.space.obj d)
    (hp : R.isomToBase.app d r = A.toBase.app d x) :
    (spaceRepCompObj A B R r x hp).snd = schemePt (A.toBase.app d x) := by
  rw [spaceRepCompObj_snd, R.objOf_snd]
  apply schemePt_ext
  exact hp

theorem hom_schemeFibre_eq {T : Scheme.{u}} {d : Scheme.{u}ᵒᵖ}
    {p q : (schemeStack T).toSchPseudofunctor.obj ⟨d⟩} (m n : p ⟶ q) : m = n := by
  cases m; cases n; rfl

theorem spaceRepCompObj_congr (A : SpaceRep π a) (B : SpaceRep π b) (R : SpaceRep a b)
    {d : Scheme.{u}ᵒᵖ} {r₁ r₂ : R.isomSpace.obj d} {x₁ x₂ : A.space.obj d}
    (hr : r₁ = r₂) (hx : x₁ = x₂)
    (hp₁ : R.isomToBase.app d r₁ = A.toBase.app d x₁)
    (hp₂ : R.isomToBase.app d r₂ = A.toBase.app d x₂) :
    spaceRepCompObj A B R r₁ x₁ hp₁ = spaceRepCompObj A B R r₂ x₂ hp₂ := by
  subst hr; subst hx; rfl

/-- Restriction of the composite object is isomorphic to the composite of the restrictions. -/
theorem spaceRepCompObj_restrict_iso (A : SpaceRep π a) (B : SpaceRep π b) (R : SpaceRep a b)
    {d d' : Scheme.{u}ᵒᵖ} (u : d ⟶ d') (r : R.isomSpace.obj d) (x : A.space.obj d)
    (hp : R.isomToBase.app d r = A.toBase.app d x)
    (hp' : R.isomToBase.app d' (R.isomSpace.map u r) =
      A.toBase.app d' (A.space.map u x)) :
    Nonempty ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} π b u).obj
        (spaceRepCompObj A B R r x hp) ≅
      spaceRepCompObj A B R (R.isomSpace.map u r) (A.space.map u x) hp') := by
  -- The two naturality isomorphisms of `A` and `R` at `u`.
  have φA : A.objOf (A.space.map u x) ≅
      (TauCeti.Stack.twoFiberProduct.map.{u + 1, u} π a u).obj (A.objOf x) :=
    (A.naturality u).app ⟨⟨x⟩⟩
  have hρeq : ((equalizer.ι R.toSource R.toBase).app d' (R.isomSpace.map u r)) = R.space.map u ((equalizer.ι R.toSource R.toBase).app d r) :=
    (equalizer.ι R.toSource R.toBase).naturality_apply u r
  have φR : R.objOf ((equalizer.ι R.toSource R.toBase).app d' (R.isomSpace.map u r)) ≅
      (TauCeti.Stack.twoFiberProduct.map.{u + 1, u} a b u).obj
        (R.objOf ((equalizer.ι R.toSource R.toBase).app d r)) :=
    eqToIso (congrArg R.objOf hρeq) ≪≫ (R.naturality u).app ⟨⟨_⟩⟩
  -- Middle leg equalities for the two composite objects.
  have hmid : (A.objOf x).snd =
      (R.objOf ((equalizer.ι R.toSource R.toBase).app d r)).fst := by
    rw [A.objOf_snd, R.objOf_fst]
    apply schemePt_ext
    have hcond := congrArg (fun m : R.isomSpace ⟶ yoneda.obj T => m.app d r)
      (equalizer.condition R.toSource R.toBase)
    exact (hcond.trans hp).symm
  have hmidι : (A.objOf (A.space.map u x)).snd =
      (R.objOf ((equalizer.ι R.toSource R.toBase).app d' (R.isomSpace.map u r))).fst := by
    rw [A.objOf_snd, R.objOf_fst]
    apply schemePt_ext
    have hcond := congrArg (fun m : R.isomSpace ⟶ yoneda.obj T => m.app d' (R.isomSpace.map u r))
      (equalizer.condition R.toSource R.toBase)
    exact (hcond.trans hp').symm
  -- The `fst` and `snd` legs of the two composite objects agree after restriction.
  have hl : ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} π b u).obj
        (spaceRepCompObj A B R r x hp)).fst =
      (spaceRepCompObj A B R (R.isomSpace.map u r) (A.space.map u x) hp').fst := by
    rw [TauCeti.Stack.twoFiberProduct.map_obj_fst, spaceRepCompObj_fst_eq, schemePt_map,
      spaceRepCompObj_fst_eq]
    apply schemePt_ext
    rw [A.toSource.naturality_apply]
    rfl
  have hr : ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} π b u).obj
        (spaceRepCompObj A B R r x hp)).snd =
      (spaceRepCompObj A B R (R.isomSpace.map u r) (A.space.map u x) hp').snd := by
    rw [TauCeti.Stack.twoFiberProduct.map_obj_snd, spaceRepCompObj_snd_eq, schemePt_map,
      spaceRepCompObj_snd_eq]
    apply schemePt_ext
    rw [A.toBase.naturality_apply]
    rfl
  -- Expansions of the structure isomorphisms.
  have hB'iso : (spaceRepCompObj A B R (R.isomSpace.map u r) (A.space.map u x) hp').iso.hom =
      (A.objOf (A.space.map u x)).iso.hom ≫
        (a.app ⟨d'⟩).toFunctor.map (eqToHom hmidι) ≫
        (R.objOf ((equalizer.ι R.toSource R.toBase).app d' (R.isomSpace.map u r))).iso.hom :=
    rfl
  have hBiso : (spaceRepCompObj A B R r x hp).iso.hom =
      (A.objOf x).iso.hom ≫ (a.app ⟨d⟩).toFunctor.map (eqToHom hmid) ≫
        (R.objOf ((equalizer.ι R.toSource R.toBase).app d r)).iso.hom :=
    rfl
  have hRest : ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} π b u).obj
        (spaceRepCompObj A B R r x hp)).iso.hom =
      (π.naturality u.toLoc).hom.toNatTrans.app (A.objOf x).fst ≫
        (X.map u.toLoc).toFunctor.map ((A.objOf x).iso.hom ≫
          (a.app ⟨d⟩).toFunctor.map (eqToHom hmid) ≫
          (R.objOf ((equalizer.ι R.toSource R.toBase).app d r)).iso.hom) ≫
        (b.naturality u.toLoc).inv.toNatTrans.app
          (R.objOf ((equalizer.ι R.toSource R.toBase).app d r)).snd :=
    rfl
  -- The `w`-equations of `φA` and `φR`, expanded by `mapIso_hom`.
  have hAw : (π.app ⟨d'⟩).toFunctor.map φA.hom.fst ≫
        ((π.naturality u.toLoc).hom.toNatTrans.app (A.objOf x).fst ≫
          (X.map u.toLoc).toFunctor.map (A.objOf x).iso.hom ≫
          (a.naturality u.toLoc).inv.toNatTrans.app (A.objOf x).snd) =
      (A.objOf (A.space.map u x)).iso.hom ≫ (a.app ⟨d'⟩).toFunctor.map φA.hom.snd := by
    have h := φA.hom.w
    rwa [TauCeti.Stack.twoFiberProduct.map_obj_iso, TauCeti.Stack.twoFiberProduct.mapIso_hom]
      at h
  have hRw : (a.app ⟨d'⟩).toFunctor.map φR.hom.fst ≫
        ((a.naturality u.toLoc).hom.toNatTrans.app
            (R.objOf ((equalizer.ι R.toSource R.toBase).app d r)).fst ≫
          (X.map u.toLoc).toFunctor.map
            (R.objOf ((equalizer.ι R.toSource R.toBase).app d r)).iso.hom ≫
          (b.naturality u.toLoc).inv.toNatTrans.app
            (R.objOf ((equalizer.ι R.toSource R.toBase).app d r)).snd) =
      (R.objOf ((equalizer.ι R.toSource R.toBase).app d' (R.isomSpace.map u r))).iso.hom ≫
        (b.app ⟨d'⟩).toFunctor.map φR.hom.snd := by
    have h := φR.hom.w
    rwa [TauCeti.Stack.twoFiberProduct.map_obj_iso, TauCeti.Stack.twoFiberProduct.mapIso_hom]
      at h
  -- The middle bracket: `φA.snd` followed by `a`-naturality at `hmid`.
  have hnat : (a.app ⟨d'⟩).toFunctor.map
        (((schemeStack T).toSchPseudofunctor.map u.toLoc).toFunctor.map (eqToHom hmid)) ≫
        (a.naturality u.toLoc).hom.toNatTrans.app
          (R.objOf ((equalizer.ι R.toSource R.toBase).app d r)).fst =
      (a.naturality u.toLoc).hom.toNatTrans.app (A.objOf x).snd ≫
        (X.map u.toLoc).toFunctor.map ((a.app ⟨d⟩).toFunctor.map (eqToHom hmid)) := by
    have h := (a.naturality u.toLoc).hom.toNatTrans.naturality (eqToHom hmid)
    simpa only [Cat.Hom.comp_toFunctor, Functor.comp_map, Functor.comp_obj] using h
  haveI : IsIso ((a.naturality u.toLoc).hom.toNatTrans.app
      (R.objOf ((equalizer.ι R.toSource R.toBase).app d r)).fst) :=
    ⟨⟨(a.naturality u.toLoc).inv.toNatTrans.app
        (R.objOf ((equalizer.ι R.toSource R.toBase).app d r)).fst,
      Cat.Hom.hom_inv_id_toNatTrans_app _ _, Cat.Hom.inv_hom_id_toNatTrans_app _ _⟩⟩
  have hsub : (a.naturality u.toLoc).hom.toNatTrans.app (A.objOf x).snd ≫
        (X.map u.toLoc).toFunctor.map ((a.app ⟨d⟩).toFunctor.map (eqToHom hmid)) ≫
        (a.naturality u.toLoc).inv.toNatTrans.app
          (R.objOf ((equalizer.ι R.toSource R.toBase).app d r)).fst =
      (a.app ⟨d'⟩).toFunctor.map
        (((schemeStack T).toSchPseudofunctor.map u.toLoc).toFunctor.map (eqToHom hmid)) := by
    apply (cancel_mono ((a.naturality u.toLoc).hom.toNatTrans.app
      (R.objOf ((equalizer.ι R.toSource R.toBase).app d r)).fst)).mp
    simp only [Category.assoc, Cat.Hom.comp_toFunctor, Functor.comp_obj,
      Cat.Hom.inv_hom_id_toNatTrans_app, Category.comp_id]
    exact hnat.symm
  have hbracket : (a.app ⟨d'⟩).toFunctor.map φA.hom.snd ≫
        (a.naturality u.toLoc).hom.toNatTrans.app (A.objOf x).snd ≫
        (X.map u.toLoc).toFunctor.map ((a.app ⟨d⟩).toFunctor.map (eqToHom hmid)) ≫
        (X.map u.toLoc).toFunctor.map
          (R.objOf ((equalizer.ι R.toSource R.toBase).app d r)).iso.hom ≫
        (b.naturality u.toLoc).inv.toNatTrans.app
          (R.objOf ((equalizer.ι R.toSource R.toBase).app d r)).snd ≫
        (b.app ⟨d'⟩).toFunctor.map (eqToHom hr) =
      (a.app ⟨d'⟩).toFunctor.map (eqToHom hmidι) ≫
        (a.app ⟨d'⟩).toFunctor.map φR.hom.fst ≫
        ((a.naturality u.toLoc).hom.toNatTrans.app
            (R.objOf ((equalizer.ι R.toSource R.toBase).app d r)).fst ≫
          (X.map u.toLoc).toFunctor.map
            (R.objOf ((equalizer.ι R.toSource R.toBase).app d r)).iso.hom ≫
          (b.naturality u.toLoc).inv.toNatTrans.app
            (R.objOf ((equalizer.ι R.toSource R.toBase).app d r)).snd) ≫
        (b.app ⟨d'⟩).toFunctor.map (eqToHom hr) := by
    have hins : (X.map u.toLoc).toFunctor.map ((a.app ⟨d⟩).toFunctor.map (eqToHom hmid)) =
        (X.map u.toLoc).toFunctor.map ((a.app ⟨d⟩).toFunctor.map (eqToHom hmid)) ≫
          (a.naturality u.toLoc).inv.toNatTrans.app
            (R.objOf ((equalizer.ι R.toSource R.toBase).app d r)).fst ≫
          (a.naturality u.toLoc).hom.toNatTrans.app
            (R.objOf ((equalizer.ι R.toSource R.toBase).app d r)).fst := by
      simp only [Category.assoc, Cat.Hom.comp_toFunctor, Functor.comp_obj,
        Cat.Hom.inv_hom_id_toNatTrans_app, Category.comp_id]
    have hmideq : φA.hom.snd ≫
          (((schemeStack T).toSchPseudofunctor.map u.toLoc).toFunctor.map (eqToHom hmid)) =
        eqToHom hmidι ≫ φR.hom.fst :=
      hom_schemeFibre_eq _ _
    calc (a.app ⟨d'⟩).toFunctor.map φA.hom.snd ≫
          (a.naturality u.toLoc).hom.toNatTrans.app (A.objOf x).snd ≫
          (X.map u.toLoc).toFunctor.map ((a.app ⟨d⟩).toFunctor.map (eqToHom hmid)) ≫
          (X.map u.toLoc).toFunctor.map
            (R.objOf ((equalizer.ι R.toSource R.toBase).app d r)).iso.hom ≫
          (b.naturality u.toLoc).inv.toNatTrans.app
            (R.objOf ((equalizer.ι R.toSource R.toBase).app d r)).snd ≫
          (b.app ⟨d'⟩).toFunctor.map (eqToHom hr)
        = (a.app ⟨d'⟩).toFunctor.map φA.hom.snd ≫
          ((a.naturality u.toLoc).hom.toNatTrans.app (A.objOf x).snd ≫
            (X.map u.toLoc).toFunctor.map ((a.app ⟨d⟩).toFunctor.map (eqToHom hmid)) ≫
            (a.naturality u.toLoc).inv.toNatTrans.app
              (R.objOf ((equalizer.ι R.toSource R.toBase).app d r)).fst ≫
            (a.naturality u.toLoc).hom.toNatTrans.app
              (R.objOf ((equalizer.ι R.toSource R.toBase).app d r)).fst ≫
            (X.map u.toLoc).toFunctor.map
              (R.objOf ((equalizer.ι R.toSource R.toBase).app d r)).iso.hom ≫
            (b.naturality u.toLoc).inv.toNatTrans.app
              (R.objOf ((equalizer.ι R.toSource R.toBase).app d r)).snd ≫
            (b.app ⟨d'⟩).toFunctor.map (eqToHom hr)) := by
          nth_rewrite 1 [hins]
          simp only [Category.assoc]
      _ = (a.app ⟨d'⟩).toFunctor.map φA.hom.snd ≫
          ((a.app ⟨d'⟩).toFunctor.map
              (((schemeStack T).toSchPseudofunctor.map u.toLoc).toFunctor.map (eqToHom hmid)) ≫
            (a.naturality u.toLoc).hom.toNatTrans.app
              (R.objOf ((equalizer.ι R.toSource R.toBase).app d r)).fst ≫
            (X.map u.toLoc).toFunctor.map
              (R.objOf ((equalizer.ι R.toSource R.toBase).app d r)).iso.hom ≫
            (b.naturality u.toLoc).inv.toNatTrans.app
              (R.objOf ((equalizer.ι R.toSource R.toBase).app d r)).snd ≫
            (b.app ⟨d'⟩).toFunctor.map (eqToHom hr)) := by
          congr 1
          erw [reassoc_of% hsub]
          simp only [Category.assoc]
          try rfl
      _ = (a.app ⟨d'⟩).toFunctor.map (eqToHom hmidι ≫ φR.hom.fst) ≫
          (a.naturality u.toLoc).hom.toNatTrans.app
            (R.objOf ((equalizer.ι R.toSource R.toBase).app d r)).fst ≫
          (X.map u.toLoc).toFunctor.map
            (R.objOf ((equalizer.ι R.toSource R.toBase).app d r)).iso.hom ≫
          (b.naturality u.toLoc).inv.toNatTrans.app
            (R.objOf ((equalizer.ι R.toSource R.toBase).app d r)).snd ≫
          (b.app ⟨d'⟩).toFunctor.map (eqToHom hr) := by
          erw [← Category.assoc, ← Functor.map_comp, hmideq]
          simp only [Category.assoc]
          try rfl
      _ = (a.app ⟨d'⟩).toFunctor.map (eqToHom hmidι) ≫
          (a.app ⟨d'⟩).toFunctor.map φR.hom.fst ≫
          ((a.naturality u.toLoc).hom.toNatTrans.app
              (R.objOf ((equalizer.ι R.toSource R.toBase).app d r)).fst ≫
            (X.map u.toLoc).toFunctor.map
              (R.objOf ((equalizer.ι R.toSource R.toBase).app d r)).iso.hom ≫
            (b.naturality u.toLoc).inv.toNatTrans.app
              (R.objOf ((equalizer.ι R.toSource R.toBase).app d r)).snd) ≫
          (b.app ⟨d'⟩).toFunctor.map (eqToHom hr) := by
          rw [Functor.map_comp]
          repeat erw [Category.assoc]
  -- Assemble by `mkIso`, cancelling `π.map φA.hom.fst` on the left.
  haveI : IsIso φA.hom.fst :=
    ⟨⟨φA.inv.fst, congrArg CategoricalPullback.Hom.fst φA.hom_inv_id,
      congrArg CategoricalPullback.Hom.fst φA.inv_hom_id⟩⟩
  refine ⟨CategoricalPullback.mkIso (eqToIso hl) (eqToIso hr) ?_⟩
  show (π.app ⟨d'⟩).toFunctor.map (eqToHom hl) ≫ _ = _ ≫
    (b.app ⟨d'⟩).toFunctor.map (eqToHom hr)
  apply (cancel_epi ((π.app ⟨d'⟩).toFunctor.map φA.hom.fst)).mp
  have hφel : φA.hom.fst ≫ eqToHom hl = 𝟙 _ := hom_schemeFibre_eq _ _
  have step1 : (π.app ⟨d'⟩).toFunctor.map φA.hom.fst ≫
        ((π.app ⟨d'⟩).toFunctor.map (eqToHom hl) ≫
          (spaceRepCompObj A B R (R.isomSpace.map u r) (A.space.map u x) hp').iso.hom) =
      (A.objOf (A.space.map u x)).iso.hom ≫
        (a.app ⟨d'⟩).toFunctor.map (eqToHom hmidι) ≫
        (R.objOf ((equalizer.ι R.toSource R.toBase).app d' (R.isomSpace.map u r))).iso.hom := by
    rw [← Category.assoc, ← Functor.map_comp, hφel]
    erw [CategoryTheory.Functor.map_id, Category.id_comp]
    rw [hB'iso]
  have hAw3 : ∀ {W : X.obj ⟨d'⟩}
      (t : (a.app ⟨d'⟩).toFunctor.obj
        (((schemeStack T).toSchPseudofunctor.map u.toLoc).toFunctor.obj
          (A.objOf x).snd) ⟶ W),
      (π.app ⟨d'⟩).toFunctor.map φA.hom.fst ≫
          (π.naturality u.toLoc).hom.toNatTrans.app (A.objOf x).fst ≫
          (X.map u.toLoc).toFunctor.map (A.objOf x).iso.hom ≫
          (a.naturality u.toLoc).inv.toNatTrans.app (A.objOf x).snd ≫ t =
        (A.objOf (A.space.map u x)).iso.hom ≫
          (a.app ⟨d'⟩).toFunctor.map φA.hom.snd ≫ t := by
    intro W t
    exact (congrArg (fun s => (π.app ⟨d'⟩).toFunctor.map φA.hom.fst ≫
        (π.naturality u.toLoc).hom.toNatTrans.app (A.objOf x).fst ≫ s)
        (Category.assoc _ _ _).symm).trans
      ((congrArg (fun s => (π.app ⟨d'⟩).toFunctor.map φA.hom.fst ≫ s)
        (Category.assoc _ _ _).symm).trans
      ((Category.assoc _ _ _).symm.trans
      ((congrArg (fun s => s ≫ t) hAw).trans (Category.assoc _ _ _))))
  have hRw3 : ∀ {W : X.obj ⟨d'⟩}
      (t : (b.app ⟨d'⟩).toFunctor.obj
        (((schemeStack T).toSchPseudofunctor.map u.toLoc).toFunctor.obj
          (R.objOf ((equalizer.ι R.toSource R.toBase).app d r)).snd) ⟶ W),
      (a.app ⟨d'⟩).toFunctor.map φR.hom.fst ≫
          (a.naturality u.toLoc).hom.toNatTrans.app
            (R.objOf ((equalizer.ι R.toSource R.toBase).app d r)).fst ≫
          (X.map u.toLoc).toFunctor.map
            (R.objOf ((equalizer.ι R.toSource R.toBase).app d r)).iso.hom ≫
          (b.naturality u.toLoc).inv.toNatTrans.app
            (R.objOf ((equalizer.ι R.toSource R.toBase).app d r)).snd ≫ t =
        (R.objOf ((equalizer.ι R.toSource R.toBase).app d'
          (R.isomSpace.map u r))).iso.hom ≫
          (b.app ⟨d'⟩).toFunctor.map φR.hom.snd ≫ t := by
    intro W t
    exact (congrArg (fun s => (a.app ⟨d'⟩).toFunctor.map φR.hom.fst ≫
        (a.naturality u.toLoc).hom.toNatTrans.app
          (R.objOf ((equalizer.ι R.toSource R.toBase).app d r)).fst ≫ s)
        (Category.assoc _ _ _).symm).trans
      ((congrArg (fun s => (a.app ⟨d'⟩).toFunctor.map φR.hom.fst ≫ s)
        (Category.assoc _ _ _).symm).trans
      ((Category.assoc _ _ _).symm.trans
      ((congrArg (fun s => s ≫ t) hRw).trans (Category.assoc _ _ _))))
  have step2 : (A.objOf (A.space.map u x)).iso.hom ≫
        (a.app ⟨d'⟩).toFunctor.map (eqToHom hmidι) ≫
        (R.objOf ((equalizer.ι R.toSource R.toBase).app d' (R.isomSpace.map u r))).iso.hom =
      (π.app ⟨d'⟩).toFunctor.map φA.hom.fst ≫
        (((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} π b u).obj
          (spaceRepCompObj A B R r x hp)).iso.hom ≫
          (b.app ⟨d'⟩).toFunctor.map (eqToHom hr)) := by
    rw [hRest]
    have hinsA : (X.map u.toLoc).toFunctor.map (A.objOf x).iso.hom =
        (X.map u.toLoc).toFunctor.map (A.objOf x).iso.hom ≫
          (a.naturality u.toLoc).inv.toNatTrans.app (A.objOf x).snd ≫
          (a.naturality u.toLoc).hom.toNatTrans.app (A.objOf x).snd := by
      simp only [Category.assoc, Cat.Hom.comp_toFunctor, Functor.comp_obj,
        Cat.Hom.inv_hom_id_toNatTrans_app, Category.comp_id]
    simp only [Category.assoc, CategoryTheory.Functor.map_comp]
    rw [hinsA]
    have hend : φR.hom.snd ≫ eqToHom hr = 𝟙 _ := hom_schemeFibre_eq _ _
    repeat erw [Category.assoc]
    erw [hAw3, hbracket]
    repeat erw [Category.assoc]
    erw [hRw3, ← CategoryTheory.Functor.map_comp, hend,
      CategoryTheory.Functor.map_id, Category.comp_id]
    rfl
  exact step1.trans step2

/-- The first component of the comparison: `Isom(a,b) ×_{h_T} A.space ⟶ B.space`. -/
def spaceRepComparisonFst (A : SpaceRep π a) (B : SpaceRep π b) (R : SpaceRep a b) :
    pullback R.isomToBase A.toBase ⟶ B.space where
  app d := TypeCat.ofHom fun p =>
    B.pointOf (spaceRepCompObj A B R ((pullback.fst R.isomToBase A.toBase).app d p)
      ((pullback.snd R.isomToBase A.toBase).app d p)
      (congrArg (fun m : pullback R.isomToBase A.toBase ⟶ yoneda.obj T => m.app d p)
        (pullback.condition (f := R.isomToBase) (g := A.toBase))))
  naturality d d' u := by
    ext p
    have hp0 : R.isomToBase.app d ((pullback.fst R.isomToBase A.toBase).app d p) =
        A.toBase.app d ((pullback.snd R.isomToBase A.toBase).app d p) :=
      congrArg (fun m : pullback R.isomToBase A.toBase ⟶ yoneda.obj T => m.app d p)
        (pullback.condition (f := R.isomToBase) (g := A.toBase))
    have hp' : R.isomToBase.app d'
        (R.isomSpace.map u ((pullback.fst R.isomToBase A.toBase).app d p)) =
        A.toBase.app d' (A.space.map u ((pullback.snd R.isomToBase A.toBase).app d p)) := by
      rw [R.isomToBase.naturality_apply, A.toBase.naturality_apply]
      exact congrArg (fun w => u.unop ≫ w) hp0
    have hfst : (pullback.fst R.isomToBase A.toBase).app d'
        ((pullback R.isomToBase A.toBase).map u p) =
        R.isomSpace.map u ((pullback.fst R.isomToBase A.toBase).app d p) :=
      (pullback.fst R.isomToBase A.toBase).naturality_apply u p
    have hsnd : (pullback.snd R.isomToBase A.toBase).app d'
        ((pullback R.isomToBase A.toBase).map u p) =
        A.space.map u ((pullback.snd R.isomToBase A.toBase).app d p) :=
      (pullback.snd R.isomToBase A.toBase).naturality_apply u p
    show B.pointOf (spaceRepCompObj A B R
        ((pullback.fst R.isomToBase A.toBase).app d' ((pullback R.isomToBase A.toBase).map u p))
        ((pullback.snd R.isomToBase A.toBase).app d' ((pullback R.isomToBase A.toBase).map u p)) _) =
      B.space.map u (B.pointOf (spaceRepCompObj A B R _ _ _))
    rw [spaceRepCompObj_congr A B R hfst hsnd _ hp', ← B.pointOf_restrict]
    obtain ⟨e⟩ := spaceRepCompObj_restrict_iso A B R u _ _ hp0 hp'
    exact (B.pointOf_eq_iff).2 ⟨e.symm⟩

theorem spaceRepComparisonFst_app (A : SpaceRep π a) (B : SpaceRep π b) (R : SpaceRep a b)
    {d : Scheme.{u}ᵒᵖ} (p : (pullback R.isomToBase A.toBase).obj d)
    (hp : R.isomToBase.app d ((pullback.fst R.isomToBase A.toBase).app d p) =
      A.toBase.app d ((pullback.snd R.isomToBase A.toBase).app d p)) :
    (spaceRepComparisonFst A B R).app d p =
      B.pointOf (spaceRepCompObj A B R ((pullback.fst R.isomToBase A.toBase).app d p)
        ((pullback.snd R.isomToBase A.toBase).app d p) hp) := by
  rfl

theorem spaceRepComparisonFst_toBase_apply (A : SpaceRep π a) (B : SpaceRep π b)
    (R : SpaceRep a b) {d : Scheme.{u}ᵒᵖ} (p : (pullback R.isomToBase A.toBase).obj d) :
    B.toBase.app d ((spaceRepComparisonFst A B R).app d p) =
      A.toBase.app d ((pullback.snd R.isomToBase A.toBase).app d p) := by
  have hp0 : R.isomToBase.app d ((pullback.fst R.isomToBase A.toBase).app d p) =
      A.toBase.app d ((pullback.snd R.isomToBase A.toBase).app d p) :=
    congrArg (fun m : pullback R.isomToBase A.toBase ⟶ yoneda.obj T => m.app d p)
      (pullback.condition (f := R.isomToBase) (g := A.toBase))
  rw [spaceRepComparisonFst_app A B R p hp0, B.toBase_pointOf, spaceRepCompObj_snd_eq,
    objEquiv_schemePt]

theorem spaceRepComparisonFst_toSource_apply (A : SpaceRep π a) (B : SpaceRep π b)
    (R : SpaceRep a b) {d : Scheme.{u}ᵒᵖ} (p : (pullback R.isomToBase A.toBase).obj d) :
    B.toSource.app d ((spaceRepComparisonFst A B R).app d p) =
      A.toSource.app d ((pullback.snd R.isomToBase A.toBase).app d p) := by
  have hp0 : R.isomToBase.app d ((pullback.fst R.isomToBase A.toBase).app d p) =
      A.toBase.app d ((pullback.snd R.isomToBase A.toBase).app d p) :=
    congrArg (fun m : pullback R.isomToBase A.toBase ⟶ yoneda.obj T => m.app d p)
      (pullback.condition (f := R.isomToBase) (g := A.toBase))
  rw [spaceRepComparisonFst_app A B R p hp0, B.toSource_pointOf, spaceRepCompObj_fst_eq,
    objEquiv_schemePt]

theorem spaceRepComparisonFst_toBase (A : SpaceRep π a) (B : SpaceRep π b) (R : SpaceRep a b) :
    spaceRepComparisonFst A B R ≫ B.toBase =
      pullback.snd R.isomToBase A.toBase ≫ A.toBase := by
  ext d p
  simp only [NatTrans.comp_app]
  exact spaceRepComparisonFst_toBase_apply A B R p

theorem spaceRepComparisonFst_toSource (A : SpaceRep π a) (B : SpaceRep π b) (R : SpaceRep a b) :
    spaceRepComparisonFst A B R ≫ B.toSource =
      pullback.snd R.isomToBase A.toBase ≫ A.toSource := by
  ext d p
  simp only [NatTrans.comp_app]
  exact spaceRepComparisonFst_toSource_apply A B R p

/-- The comparison morphism `Isom(a,b) ×_{h_T} A.space ⟶ B.space ×_{h_T} A.space` over
`A.space`, sending `(i, j)` to `(j ≪≫ i, j)` on points. -/
def spaceRepComparison (A : SpaceRep π a) (B : SpaceRep π b) (R : SpaceRep a b) :
    pullback R.isomToBase A.toBase ⟶ pullback B.toBase A.toBase :=
  pullback.lift (spaceRepComparisonFst A B R) (pullback.snd R.isomToBase A.toBase)
    (spaceRepComparisonFst_toBase A B R)

theorem spaceRepComparison_snd (A : SpaceRep π a) (B : SpaceRep π b) (R : SpaceRep a b) :
    spaceRepComparison A B R ≫ pullback.snd B.toBase A.toBase =
      pullback.snd R.isomToBase A.toBase :=
  pullback.lift_snd _ _ _

theorem spaceRepComparison_fst_toBase (A : SpaceRep π a) (B : SpaceRep π b) (R : SpaceRep a b) :
    spaceRepComparison A B R ≫ pullback.fst B.toBase A.toBase ≫ B.toBase =
      pullback.snd R.isomToBase A.toBase ≫ A.toBase := by
  have h : spaceRepComparison A B R ≫ pullback.fst B.toBase A.toBase =
      spaceRepComparisonFst A B R :=
    pullback.lift_fst _ _ _
  rw [← Category.assoc, h]
  exact spaceRepComparisonFst_toBase A B R

theorem spaceRepComparison_fst_toSource (A : SpaceRep π a) (B : SpaceRep π b)
    (R : SpaceRep a b) :
    spaceRepComparison A B R ≫ pullback.fst B.toBase A.toBase ≫ B.toSource =
      pullback.snd R.isomToBase A.toBase ≫ A.toSource := by
  have h : spaceRepComparison A B R ≫ pullback.fst B.toBase A.toBase =
      spaceRepComparisonFst A B R :=
    pullback.lift_fst _ _ _
  rw [← Category.assoc, h]
  exact spaceRepComparisonFst_toSource A B R

/-- The comparison morphism is a monomorphism. -/
@[blueprint "space_rep_comparison_mono"]
theorem spaceRepComparison_mono (A : SpaceRep π a) (B : SpaceRep π b) (R : SpaceRep a b) :
    Mono (spaceRepComparison A B R) := by
  refine ⟨?_⟩
  intro Z f g hfg
  have key : ∀ (d : Scheme.{u}ᵒᵖ) (p : Z.obj d),
      (pullback.fst R.isomToBase A.toBase).app d (f.app d p) =
        (pullback.fst R.isomToBase A.toBase).app d (g.app d p) ∧
      (pullback.snd R.isomToBase A.toBase).app d (f.app d p) =
        (pullback.snd R.isomToBase A.toBase).app d (g.app d p) := by
    intro d p
    generalize hr1 : (pullback.fst R.isomToBase A.toBase).app d (f.app d p) = r1
    generalize hx1 : (pullback.snd R.isomToBase A.toBase).app d (f.app d p) = x1
    generalize hr2 : (pullback.fst R.isomToBase A.toBase).app d (g.app d p) = r2
    generalize hx2 : (pullback.snd R.isomToBase A.toBase).app d (g.app d p) = x2
    have hp1raw : R.isomToBase.app d
        ((pullback.fst R.isomToBase A.toBase).app d (f.app d p)) =
        A.toBase.app d ((pullback.snd R.isomToBase A.toBase).app d (f.app d p)) :=
      congrArg (fun m : pullback R.isomToBase A.toBase ⟶ yoneda.obj T => m.app d (f.app d p))
        (pullback.condition (f := R.isomToBase) (g := A.toBase))
    have hp2raw : R.isomToBase.app d
        ((pullback.fst R.isomToBase A.toBase).app d (g.app d p)) =
        A.toBase.app d ((pullback.snd R.isomToBase A.toBase).app d (g.app d p)) :=
      congrArg (fun m : pullback R.isomToBase A.toBase ⟶ yoneda.obj T => m.app d (g.app d p))
        (pullback.condition (f := R.isomToBase) (g := A.toBase))
    have hp1 : R.isomToBase.app d r1 = A.toBase.app d x1 := by
      rw [← hr1, ← hx1]; exact hp1raw
    have hp2 : R.isomToBase.app d r2 = A.toBase.app d x2 := by
      rw [← hr2, ← hx2]; exact hp2raw
    have hcomp : (spaceRepComparison A B R).app d (f.app d p) =
        (spaceRepComparison A B R).app d (g.app d p) :=
      congrArg (fun m : Z ⟶ pullback B.toBase A.toBase => m.app d p) hfg
    have hsnd_apply : ∀ q : (pullback R.isomToBase A.toBase).obj d,
        (pullback.snd B.toBase A.toBase).app d ((spaceRepComparison A B R).app d q) =
          (pullback.snd R.isomToBase A.toBase).app d q := by
      intro q
      simp only [← CategoryTheory.ConcreteCategory.comp_apply, ← NatTrans.comp_app,
        spaceRepComparison_snd]
    have hfst_apply : ∀ q : (pullback R.isomToBase A.toBase).obj d,
        (pullback.fst B.toBase A.toBase).app d ((spaceRepComparison A B R).app d q) =
          (spaceRepComparisonFst A B R).app d q := fun q =>
      congrArg (fun m : pullback R.isomToBase A.toBase ⟶ B.space => m.app d q)
        (pullback.lift_fst (spaceRepComparisonFst A B R) (pullback.snd R.isomToBase A.toBase)
          (spaceRepComparisonFst_toBase A B R))
    have hx : x1 = x2 :=
      hx1.symm.trans (((hsnd_apply (f.app d p)).symm.trans
        ((congrArg (fun q => (pullback.snd B.toBase A.toBase).app d q) hcomp).trans
          (hsnd_apply (g.app d p)))).trans hx2)
    have hB : (spaceRepComparisonFst A B R).app d (f.app d p) =
        (spaceRepComparisonFst A B R).app d (g.app d p) :=
      (hfst_apply (f.app d p)).symm.trans
        ((congrArg (fun q => (pullback.fst B.toBase A.toBase).app d q) hcomp).trans
          (hfst_apply (g.app d p)))
    have hB' : B.pointOf (spaceRepCompObj A B R r1 x1 hp1) =
        B.pointOf (spaceRepCompObj A B R r2 x2 hp2) :=
      (congrArg B.pointOf (spaceRepCompObj_congr A B R hr1.symm hx1.symm hp1 hp1raw)).trans
        ((spaceRepComparisonFst_app A B R (f.app d p) hp1raw).symm.trans
          (hB.trans
            ((spaceRepComparisonFst_app A B R (g.app d p) hp2raw).trans
              (congrArg B.pointOf (spaceRepCompObj_congr A B R hr2 hx2 hp2raw hp2)))))
    obtain ⟨e⟩ := (B.pointOf_eq_iff).1 hB'
    subst hx
    have hmid1 : (A.objOf x1).snd =
        (R.objOf ((equalizer.ι R.toSource R.toBase).app d r1)).fst := by
      rw [A.objOf_snd, R.objOf_fst]
      apply schemePt_ext
      have hcond := congrArg (fun m : R.isomSpace ⟶ yoneda.obj T => m.app d r1)
        (equalizer.condition R.toSource R.toBase)
      exact (hcond.trans hp1).symm
    have hmid2 : (A.objOf x1).snd =
        (R.objOf ((equalizer.ι R.toSource R.toBase).app d r2)).fst := by
      rw [A.objOf_snd, R.objOf_fst]
      apply schemePt_ext
      have hcond := congrArg (fun m : R.isomSpace ⟶ yoneda.obj T => m.app d r2)
        (equalizer.condition R.toSource R.toBase)
      exact (hcond.trans hp2).symm
    have hρ1base : R.toBase.app d ((equalizer.ι R.toSource R.toBase).app d r1) =
        R.isomToBase.app d r1 := by
      rw [R.isomToBase_eq]
      simp only [NatTrans.comp_app]
      exact (CategoryTheory.ConcreteCategory.comp_apply _ _ _).symm
    have hρ2base : R.toBase.app d ((equalizer.ι R.toSource R.toBase).app d r2) =
        R.isomToBase.app d r2 := by
      rw [R.isomToBase_eq]
      simp only [NatTrans.comp_app]
      exact (CategoryTheory.ConcreteCategory.comp_apply _ _ _).symm
    have hsndEq : (R.objOf ((equalizer.ι R.toSource R.toBase).app d r1)).snd =
        (R.objOf ((equalizer.ι R.toSource R.toBase).app d r2)).snd := by
      rw [R.objOf_snd, R.objOf_snd]
      apply schemePt_ext
      rw [hρ1base, hρ2base, hp1, hp2]
    have fstEq : (R.objOf ((equalizer.ι R.toSource R.toBase).app d r1)).fst =
        (R.objOf ((equalizer.ι R.toSource R.toBase).app d r2)).fst :=
      hmid1.symm.trans hmid2
    have hef : e.hom.fst = 𝟙 (A.objOf x1).fst := hom_schemeFibre_eq _ _
    have hes : e.hom.snd = eqToHom hsndEq := hom_schemeFibre_eq _ _
    have hBiso1 : (spaceRepCompObj A B R r1 x1 hp1).iso.hom =
        (A.objOf x1).iso.hom ≫ (a.app ⟨d⟩).toFunctor.map (eqToHom hmid1) ≫
          (R.objOf ((equalizer.ι R.toSource R.toBase).app d r1)).iso.hom :=
      rfl
    have hBiso2 : (spaceRepCompObj A B R r2 x1 hp2).iso.hom =
        (A.objOf x1).iso.hom ≫ (a.app ⟨d⟩).toFunctor.map (eqToHom hmid2) ≫
          (R.objOf ((equalizer.ι R.toSource R.toBase).app d r2)).iso.hom :=
      rfl
    have hw := e.hom.w
    rw [hBiso1, hBiso2, hef, hes] at hw
    erw [CategoryTheory.Functor.map_id, Category.id_comp] at hw
    repeat erw [Category.assoc] at hw
    have hw2 : (a.app ⟨d⟩).toFunctor.map (eqToHom hmid2) ≫
          (R.objOf ((equalizer.ι R.toSource R.toBase).app d r2)).iso.hom =
        (a.app ⟨d⟩).toFunctor.map (eqToHom hmid1) ≫
          (R.objOf ((equalizer.ι R.toSource R.toBase).app d r1)).iso.hom ≫
          (b.app ⟨d⟩).toFunctor.map (eqToHom hsndEq) :=
      (cancel_epi (A.objOf x1).iso.hom).mp hw
    have key := congrArg
      (fun t => (a.app ⟨d⟩).toFunctor.map (eqToHom hmid1.symm) ≫ t) hw2
    have hpEq2 : eqToHom (hmid1.symm.trans hmid1) = 𝟙 _ := hom_schemeFibre_eq _ _
    repeat erw [← Category.assoc] at key
    repeat erw [← CategoryTheory.Functor.map_comp] at key
    repeat erw [eqToHom_trans] at key
    erw [hpEq2, CategoryTheory.Functor.map_id, Category.id_comp] at key
    have eR : R.objOf ((equalizer.ι R.toSource R.toBase).app d r1) ≅
        R.objOf ((equalizer.ι R.toSource R.toBase).app d r2) :=
      CategoricalPullback.mkIso (eqToIso fstEq) (eqToIso hsndEq) key
    have hρ : (equalizer.ι R.toSource R.toBase).app d r1 =
        (equalizer.ι R.toSource R.toBase).app d r2 := by
      have hpt := (R.pointOf_eq_iff).2 ⟨eR⟩
      rwa [R.pointOf_objOf, R.pointOf_objOf] at hpt
    have hr_eq : r1 = r2 :=
      CategoryTheory.injective_of_mono ((equalizer.ι R.toSource R.toBase).app d) hρ
    exact ⟨hr_eq, rfl⟩
  ext d p
  · show (pullback.fst R.isomToBase A.toBase).app d (f.app d p) =
      (pullback.fst R.isomToBase A.toBase).app d (g.app d p)
    exact (key d p).1
  · show (pullback.snd R.isomToBase A.toBase).app d (f.app d p) =
      (pullback.snd R.isomToBase A.toBase).app d (g.app d p)
    exact (key d p).2

end HodgeAtoms.Stack
