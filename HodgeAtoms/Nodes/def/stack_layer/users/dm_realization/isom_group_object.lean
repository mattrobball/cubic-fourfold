module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.isom_space
public import Mathlib.AlgebraicGeometry.Pullbacks
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Grp
import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.separated_descent_cover_isom_pointwise

/-!
# A scheme representing a self-isomorphism presheaf is a group object

For an object `c : h_S ⟶ X` of a stack and a representation `R₀` of `h_S ×_{c, X, c} h_S`,
if a scheme `G ⟶ S` represents `Isom_S(c, c)` over `h_S`, then `G` is a group object of
the category of schemes over `S`.
-/

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry Limits
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

attribute [local instance] CategoryTheory.uliftCategory

open StacksBridge

section Fibre

variable {F : SchPseudofunctor.{u}} {T : Scheme.{u}}
  {a b : (schemeStack T).toSchPseudofunctor.StrongTrans F}

/-- Given an identification `iso` of `Isom_T(a, b)` with the pointwise presheaf of fibre
isomorphisms, compatible with the maps to `h_T`, the fibre of `Isom_T(a, b) ⟶ h_T` over
`t : V ⟶ T` is in bijection with the isomorphisms `a(t) ≅ b(t)`. -/
private noncomputable def isomFibreEquiv (R : SpaceRep a b)
    (iso : R.isomSpace ≅ isomPointwise a b)
    (hfst : ∀ (X : Scheme.{u}ᵒᵖ) (s : R.isomSpace.obj X),
      ∃ i, iso.hom.app X s = (⟨R.isomToBase.app X s, i⟩ : (isomPointwise a b).obj X))
    (hbase : ∀ (X : Scheme.{u}ᵒᵖ) (p : X.unop ⟶ T)
      (i : (a.app ⟨X⟩).toFunctor.obj (mapObj p) ≅ (b.app ⟨X⟩).toFunctor.obj (mapObj p)),
      R.isomToBase.app X (iso.inv.app X (⟨p, i⟩ : (isomPointwise a b).obj X)) = p)
    {V : Scheme.{u}} (t : V ⟶ T) :
    ((a.app ⟨op V⟩).toFunctor.obj (mapObj t) ≅ (b.app ⟨op V⟩).toFunctor.obj (mapObj t)) ≃
      {y : R.isomSpace.obj (op V) // R.isomToBase.app (op V) y = t} :=
  Equiv.ofBijective
    (fun i => ⟨iso.inv.app (op V) (⟨t, i⟩ : (isomPointwise a b).obj (op V)),
      hbase (op V) t i⟩) (by
    constructor
    · intro i j hij
      have h := congrArg (fun y => iso.hom.app (op V) y.1) hij
      simp only [Iso.inv_hom_id_app_apply] at h
      exact eq_of_heq (Sigma.mk.inj h).2
    · rintro ⟨y, hy⟩
      obtain ⟨i, hi⟩ := hfst (op V) y
      subst hy
      refine ⟨i, Subtype.ext ?_⟩
      change iso.inv.app (op V) _ = y
      rw [← hi, Iso.hom_inv_id_app_apply])

/-- The fibre element attached to `i : a(t) ≅ b(t)` is `iso⁻¹(t, i)`. -/
private theorem isomFibreEquiv_coe (R : SpaceRep a b)
    (iso : R.isomSpace ≅ isomPointwise a b)
    (hfst : ∀ (X : Scheme.{u}ᵒᵖ) (s : R.isomSpace.obj X),
      ∃ i, iso.hom.app X s = (⟨R.isomToBase.app X s, i⟩ : (isomPointwise a b).obj X))
    (hbase : ∀ (X : Scheme.{u}ᵒᵖ) (p : X.unop ⟶ T)
      (i : (a.app ⟨X⟩).toFunctor.obj (mapObj p) ≅ (b.app ⟨X⟩).toFunctor.obj (mapObj p)),
      R.isomToBase.app X (iso.inv.app X (⟨p, i⟩ : (isomPointwise a b).obj X)) = p)
    {V : Scheme.{u}} (t : V ⟶ T)
    (i : (a.app ⟨op V⟩).toFunctor.obj (mapObj t) ≅ (b.app ⟨op V⟩).toFunctor.obj (mapObj t)) :
    (isomFibreEquiv R iso hfst hbase t i).1 =
      iso.inv.app (op V) (⟨t, i⟩ : (isomPointwise a b).obj (op V)) :=
  rfl

/-- The bijection `isomFibreEquiv` is natural: restricting the fibre element of `i` along
`u : W ⟶ V` gives the fibre element of the restriction `transpIso u i`. -/
private theorem isomFibreEquiv_restrict (R : SpaceRep a b)
    (iso : R.isomSpace ≅ isomPointwise a b)
    (hfst : ∀ (X : Scheme.{u}ᵒᵖ) (s : R.isomSpace.obj X),
      ∃ i, iso.hom.app X s = (⟨R.isomToBase.app X s, i⟩ : (isomPointwise a b).obj X))
    (hbase : ∀ (X : Scheme.{u}ᵒᵖ) (p : X.unop ⟶ T)
      (i : (a.app ⟨X⟩).toFunctor.obj (mapObj p) ≅ (b.app ⟨X⟩).toFunctor.obj (mapObj p)),
      R.isomToBase.app X (iso.inv.app X (⟨p, i⟩ : (isomPointwise a b).obj X)) = p)
    {V W : Scheme.{u}} (u : W ⟶ V) (t : V ⟶ T)
    (i : (a.app ⟨op V⟩).toFunctor.obj (mapObj t) ≅ (b.app ⟨op V⟩).toFunctor.obj (mapObj t)) :
    (isomFibreEquiv R iso hfst hbase (u ≫ t) (transpIso u i)).1 =
      R.isomSpace.map u.op (isomFibreEquiv R iso hfst hbase t i).1 := by
  rw [isomFibreEquiv_coe, isomFibreEquiv_coe]
  have hmap := isomPointwise_map_apply (a := a) (b := b) u.op
    (⟨t, i⟩ : (isomPointwise a b).obj (op V))
  rw [← NatTrans.naturality_apply iso.inv u.op]
  exact congrArg (iso.inv.app (op W)) hmap.symm

end Fibre

section Group

variable {F : SchPseudofunctor.{u}} {T : Scheme.{u}}
  {c : (schemeStack T).toSchPseudofunctor.StrongTrans F}

variable (c) in
/-- Restriction of automorphisms of `c(t)` along `u : W ⟶ V` to automorphisms of `c(t')`, where
`u ≫ t = t'`: pull back along `u`, then conjugate by the naturality isomorphism of `c` and by
the equality `u ≫ t = t'`. A group homomorphism. -/
private noncomputable def autRestrict {V W : Scheme.{u}} (u : W ⟶ V) (t : V ⟶ T) (t' : W ⟶ T)
    (h : u ≫ t = t') :
    Aut ((c.app ⟨op V⟩).toFunctor.obj (mapObj t)) →*
      Aut ((c.app ⟨op W⟩).toFunctor.obj (mapObj t')) :=
  (Aut.autMulEquivOfIso
      (eqToIso (congrArg (fun q => (c.app ⟨op W⟩).toFunctor.obj (mapObj q)) h))).toMonoidHom.comp
    ((Aut.autMulEquivOfIso (appCompIso c u t).symm).toMonoidHom.comp
      ((F.map u.op.toLoc).toFunctor.mapAut _))

/-- For `t' = u ≫ t` the restriction of automorphisms is `transpIso u`. -/
private theorem autRestrict_rfl_asIso {V W : Scheme.{u}} (u : W ⟶ V) (t : V ⟶ T)
    (x : Aut ((c.app ⟨op V⟩).toFunctor.obj (mapObj t))) :
    (autRestrict c u t (u ≫ t) rfl x).asIso = transpIso u x.asIso := by
  apply Iso.ext
  rw [transpIso_hom]
  simp [autRestrict]

/-- Naturality of the fibre bijection for automorphisms: the fibre element of a restricted
automorphism is the restriction of the fibre element. -/
private theorem isomFibreEquiv_autRestrict (R : SpaceRep c c) (iso : R.isomSpace ≅ isomPointwise c c)
    (hfst : ∀ (X : Scheme.{u}ᵒᵖ) (s : R.isomSpace.obj X),
      ∃ i, iso.hom.app X s = (⟨R.isomToBase.app X s, i⟩ : (isomPointwise c c).obj X))
    (hbase : ∀ (X : Scheme.{u}ᵒᵖ) (p : X.unop ⟶ T)
      (i : (c.app ⟨X⟩).toFunctor.obj (mapObj p) ≅ (c.app ⟨X⟩).toFunctor.obj (mapObj p)),
      R.isomToBase.app X (iso.inv.app X (⟨p, i⟩ : (isomPointwise c c).obj X)) = p)
    {V W : Scheme.{u}} (u : W ⟶ V) (t : V ⟶ T)
    (t' : W ⟶ T) (h : u ≫ t = t') (x : Aut ((c.app ⟨op V⟩).toFunctor.obj (mapObj t))) :
    (isomFibreEquiv R iso hfst hbase t' (autRestrict c u t t' h x).asIso).1 =
      R.isomSpace.map u.op (isomFibreEquiv R iso hfst hbase t x.asIso).1 := by
  subst h
  rw [autRestrict_rfl_asIso]
  exact isomFibreEquiv_restrict R iso hfst hbase u t x.asIso

/-- Automorphisms of `c(t)` are determined by their fibre elements. -/
private theorem aut_ext_fibre (R : SpaceRep c c) (iso : R.isomSpace ≅ isomPointwise c c)
    (hfst : ∀ (X : Scheme.{u}ᵒᵖ) (s : R.isomSpace.obj X),
      ∃ i, iso.hom.app X s = (⟨R.isomToBase.app X s, i⟩ : (isomPointwise c c).obj X))
    (hbase : ∀ (X : Scheme.{u}ᵒᵖ) (p : X.unop ⟶ T)
      (i : (c.app ⟨X⟩).toFunctor.obj (mapObj p) ≅ (c.app ⟨X⟩).toFunctor.obj (mapObj p)),
      R.isomToBase.app X (iso.inv.app X (⟨p, i⟩ : (isomPointwise c c).obj X)) = p)
    {V : Scheme.{u}} (t : V ⟶ T)
    {x y : Aut ((c.app ⟨op V⟩).toFunctor.obj (mapObj t))}
    (h : (isomFibreEquiv R iso hfst hbase t x.asIso).1 =
      (isomFibreEquiv R iso hfst hbase t y.asIso).1) : x = y :=
  Aut.ext ((isomFibreEquiv R iso hfst hbase t).injective (Subtype.ext h))

/-- The presheaf of groups on schemes over `T` sending `Y ⟶ T` to the automorphism group of
`c(Y ⟶ T)`, with restriction `autRestrict`. -/
private noncomputable def autPresheaf (R : SpaceRep c c) (iso : R.isomSpace ≅ isomPointwise c c)
    (hfst : ∀ (X : Scheme.{u}ᵒᵖ) (s : R.isomSpace.obj X),
      ∃ i, iso.hom.app X s = (⟨R.isomToBase.app X s, i⟩ : (isomPointwise c c).obj X))
    (hbase : ∀ (X : Scheme.{u}ᵒᵖ) (p : X.unop ⟶ T)
      (i : (c.app ⟨X⟩).toFunctor.obj (mapObj p) ≅ (c.app ⟨X⟩).toFunctor.obj (mapObj p)),
      R.isomToBase.app X (iso.inv.app X (⟨p, i⟩ : (isomPointwise c c).obj X)) = p) :
    (Over T)ᵒᵖ ⥤ GrpCat.{u} where
  obj Y := GrpCat.of (Aut ((c.app ⟨op Y.unop.left⟩).toFunctor.obj (mapObj Y.unop.hom)))
  map {Y Z} u := GrpCat.ofHom (autRestrict c u.unop.left Y.unop.hom Z.unop.hom (Over.w u.unop))
  map_id Y := by
    refine GrpCat.ext fun x => aut_ext_fibre R iso hfst hbase _ ?_
    simp only [GrpCat.hom_id, GrpCat.hom_ofHom, MonoidHom.id_apply]
    rw [isomFibreEquiv_autRestrict R iso hfst hbase]
    simp
  map_comp {X Y Z} u v := by
    refine GrpCat.ext fun x => aut_ext_fibre R iso hfst hbase _ ?_
    simp only [GrpCat.hom_comp, GrpCat.hom_ofHom, MonoidHom.coe_comp, Function.comp_apply]
    rw [isomFibreEquiv_autRestrict R iso hfst hbase, isomFibreEquiv_autRestrict R iso hfst hbase,
      isomFibreEquiv_autRestrict R iso hfst hbase]
    simp

/-- The image under `e` of `g : V ⟶ G` lies over `g ≫ f`. -/
private theorem isomToBase_e_hom (R : SpaceRep c c) {G : Scheme.{u}} (f : G ⟶ T) (e : yoneda.obj G ≅ R.isomSpace)
    (he : e.hom ≫ R.isomToBase = yoneda.map f)
    {V : Scheme.{u}} (g : V ⟶ G) :
    R.isomToBase.app (op V) (e.hom.app (op V) g) = g ≫ f := by
  have h := congrArg (fun φ => φ.app (op V) g) he
  simpa using h

/-- Morphisms `Y ⟶ (G ⟶ T)` over `T` are in bijection with the automorphisms of `c(Y ⟶ T)`. -/
private noncomputable def overHomEquiv (R : SpaceRep c c) (iso : R.isomSpace ≅ isomPointwise c c)
    (hfst : ∀ (X : Scheme.{u}ᵒᵖ) (s : R.isomSpace.obj X),
      ∃ i, iso.hom.app X s = (⟨R.isomToBase.app X s, i⟩ : (isomPointwise c c).obj X))
    (hbase : ∀ (X : Scheme.{u}ᵒᵖ) (p : X.unop ⟶ T)
      (i : (c.app ⟨X⟩).toFunctor.obj (mapObj p) ≅ (c.app ⟨X⟩).toFunctor.obj (mapObj p)),
      R.isomToBase.app X (iso.inv.app X (⟨p, i⟩ : (isomPointwise c c).obj X)) = p)
    {G : Scheme.{u}} (f : G ⟶ T) (e : yoneda.obj G ≅ R.isomSpace)
    (he : e.hom ≫ R.isomToBase = yoneda.map f) (Y : Over T) :
    (Y ⟶ Over.mk f) ≃ Aut ((c.app ⟨op Y.left⟩).toFunctor.obj (mapObj Y.hom)) :=
  ((({ toFun := fun g => ⟨g.left, Over.w g⟩,
        invFun := fun g => Over.homMk g.1 g.2,
        left_inv := fun g => by ext; simp,
        right_inv := fun g => rfl } :
        (Y ⟶ Over.mk f) ≃ {g : Y.left ⟶ G // g ≫ f = Y.hom}).trans
    (Equiv.subtypeEquiv (e.app (op Y.left)).toEquiv (fun g => by
      rw [Iso.toEquiv_fun, Iso.app_hom, isomToBase_e_hom R f e he]))).trans
    (isomFibreEquiv R iso hfst hbase Y.hom).symm).trans Aut.isoEquiv.symm

/-- The fibre element of the automorphism attached to `g` is `e g`. -/
private theorem overHomEquiv_fibre (R : SpaceRep c c) (iso : R.isomSpace ≅ isomPointwise c c)
    (hfst : ∀ (X : Scheme.{u}ᵒᵖ) (s : R.isomSpace.obj X),
      ∃ i, iso.hom.app X s = (⟨R.isomToBase.app X s, i⟩ : (isomPointwise c c).obj X))
    (hbase : ∀ (X : Scheme.{u}ᵒᵖ) (p : X.unop ⟶ T)
      (i : (c.app ⟨X⟩).toFunctor.obj (mapObj p) ≅ (c.app ⟨X⟩).toFunctor.obj (mapObj p)),
      R.isomToBase.app X (iso.inv.app X (⟨p, i⟩ : (isomPointwise c c).obj X)) = p)
    {G : Scheme.{u}} (f : G ⟶ T) (e : yoneda.obj G ≅ R.isomSpace)
    (he : e.hom ≫ R.isomToBase = yoneda.map f) (Y : Over T) (g : Y ⟶ Over.mk f) :
    (isomFibreEquiv R iso hfst hbase Y.hom (overHomEquiv R iso hfst hbase f e he Y g).asIso).1 =
      e.hom.app (op Y.left) g.left := by
  simp [overHomEquiv]

/-- `overHomEquiv` turns precomposition into restriction of automorphisms. -/
private theorem overHomEquiv_comp (R : SpaceRep c c) (iso : R.isomSpace ≅ isomPointwise c c)
    (hfst : ∀ (X : Scheme.{u}ᵒᵖ) (s : R.isomSpace.obj X),
      ∃ i, iso.hom.app X s = (⟨R.isomToBase.app X s, i⟩ : (isomPointwise c c).obj X))
    (hbase : ∀ (X : Scheme.{u}ᵒᵖ) (p : X.unop ⟶ T)
      (i : (c.app ⟨X⟩).toFunctor.obj (mapObj p) ≅ (c.app ⟨X⟩).toFunctor.obj (mapObj p)),
      R.isomToBase.app X (iso.inv.app X (⟨p, i⟩ : (isomPointwise c c).obj X)) = p)
    {G : Scheme.{u}} (f : G ⟶ T) (e : yoneda.obj G ≅ R.isomSpace)
    (he : e.hom ≫ R.isomToBase = yoneda.map f) {Y Z : Over T} (u : Y ⟶ Z) (g : Z ⟶ Over.mk f) :
    overHomEquiv R iso hfst hbase f e he Y (u ≫ g) =
      autRestrict c u.left Z.hom Y.hom (Over.w u) (overHomEquiv R iso hfst hbase f e he Z g) := by
  apply aut_ext_fibre R iso hfst hbase
  rw [overHomEquiv_fibre, isomFibreEquiv_autRestrict R iso hfst hbase, overHomEquiv_fibre,
    ← NatTrans.naturality_apply e.hom u.left.op]
  simp

/-- `G ⟶ T` represents the presheaf of automorphism groups `autPresheaf`. -/
private noncomputable def autRepresentableBy (R : SpaceRep c c) (iso : R.isomSpace ≅ isomPointwise c c)
    (hfst : ∀ (X : Scheme.{u}ᵒᵖ) (s : R.isomSpace.obj X),
      ∃ i, iso.hom.app X s = (⟨R.isomToBase.app X s, i⟩ : (isomPointwise c c).obj X))
    (hbase : ∀ (X : Scheme.{u}ᵒᵖ) (p : X.unop ⟶ T)
      (i : (c.app ⟨X⟩).toFunctor.obj (mapObj p) ≅ (c.app ⟨X⟩).toFunctor.obj (mapObj p)),
      R.isomToBase.app X (iso.inv.app X (⟨p, i⟩ : (isomPointwise c c).obj X)) = p)
    {G : Scheme.{u}} (f : G ⟶ T) (e : yoneda.obj G ≅ R.isomSpace)
    (he : e.hom ≫ R.isomToBase = yoneda.map f) :
    (autPresheaf R iso hfst hbase ⋙ forget _).RepresentableBy (Over.mk f) where
  homEquiv {Y} := overHomEquiv R iso hfst hbase f e he Y
  homEquiv_comp u g := overHomEquiv_comp R iso hfst hbase f e he u g

end Group

/-- Let `c : h_S ⟶ X` be an object of a stack `X` on schemes and `R₀` a representation of
`h_S ×_{c, X, c} h_S` by an algebraic space. If a scheme `G` with `f : G ⟶ S` represents the
isomorphism presheaf `Isom_S(c, c)` over `h_S` (an isomorphism `e : h_G ≅ Isom_S(c, c)` whose
composite with `Isom_S(c, c) ⟶ h_S` is `h_f`), then `G ⟶ S` is a group object of the category
of schemes over `S`. -/
@[blueprint "def.stack_layer.users.dm_realization.isom_group_object"]
theorem nonempty_grpObj_of_isomSpace_iso {F : SchPseudofunctor.{u}} {S : Scheme.{u}}
    {c : (schemeStack S).toSchPseudofunctor.StrongTrans F} (R₀ : SpaceRep c c)
    {G : Scheme.{u}} (f : G ⟶ S) (e : yoneda.obj G ≅ R₀.isomSpace)
    (he : e.hom ≫ R₀.isomToBase = yoneda.map f) :
    Nonempty (GrpObj (Over.mk f)) := by
  obtain ⟨iso, hfst, hbase⟩ := isomSpace_iso_isomPointwise R₀
  exact ⟨GrpObj.ofRepresentableBy (Over.mk f) (autPresheaf R₀ iso hfst hbase)
    (autRepresentableBy R₀ iso hfst hbase f e he)⟩

/-- If the automorphism group of `c(t)` is finite, then the fibre of
`Isom_S(c, c) ⟶ h_S` over `t : V ⟶ S` is finite. -/
theorem isomToBase_fibre_finite_of_finite_aut {F : SchPseudofunctor.{u}} {S : Scheme.{u}}
    {c : (schemeStack S).toSchPseudofunctor.StrongTrans F} (R₀ : SpaceRep c c)
    {V : Scheme.{u}} (t : V ⟶ S)
    (hfin : Finite (Aut ((c.app ⟨op V⟩).toFunctor.obj ⟨⟨t⟩⟩))) :
    Finite {y : R₀.isomSpace.obj (op V) // R₀.isomToBase.app (op V) y = t} := by
  obtain ⟨iso, hfst, hbase⟩ := isomSpace_iso_isomPointwise R₀
  have hfin' : Finite (Aut ((c.app ⟨op V⟩).toFunctor.obj (mapObj t))) := by
    rw [mapObj_eq]
    exact hfin
  haveI := hfin'
  exact Finite.of_equiv _ (Aut.isoEquiv.trans (isomFibreEquiv R₀ iso hfst hbase t))

end HodgeAtoms.Stack
