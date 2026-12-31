module

public meta import HodgeAtoms.Blueprint.Attr

public import Mathlib.CategoryTheory.Sites.Descent.IsStack
public import Mathlib.CategoryTheory.Bicategory.NaturalTransformation.Pseudo
public import Mathlib.CategoryTheory.Monoidal.Braided.Basic
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.abelian_quotient_stack_pseudofunctor_public.abelianQuotientStack
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.trivialization
import Mathlib.CategoryTheory.Monoidal.Cartesian.FunctorCategory
import Mathlib.CategoryTheory.Monoidal.Subcategory

/-!
# `[B/A]` is a strictly commutative Picard stack

For a site `(C, J)` and a morphism `d : A ⟶ B` of sheaves of abelian groups, the quotient stack
`abelianQuotientStack J A B d` (objects: TauCeti torsors `P` under `A` with an equivariant map
`f : P → B`) is a stack for `J`; its fibres are strictly commutative Picard groupoids whose tensor
product is the contracted product of torsors (the sheaf quotient of `P × P'` by the antidiagonal
`A`-action), and the restriction functors are monoidal; its restriction to a slice site is the
quotient stack of the restricted sheaves; and the trivial objects `τ_b` satisfy
`τ_b ≅ τ_{b'} ↔ b - b' ∈ d(A(U))`, `Aut τ_b ≅ ker d`, and every object is locally trivial.

This restates, on TauCeti's `Sheaf.Torsor` and for sheaves of abelian groups in any universe `w`,
the project's old `abelian_quotient_stack_picard` (there on the project's own `SheafTorsor`, with
sheaves in universe `max u v`).
-/

@[expose] public section

universe w v u

open CategoryTheory Opposite MonoidalCategory

namespace HodgeAtoms.Stack

variable {C : Type u} [Category.{v} C]
    (J : GrothendieckTopology C) (A B : Sheaf J AddCommGrpCat.{w}) (d : A ⟶ B)







section SliceRestriction

variable {D : Type*} [Category D] {D' : Type*} [Category D']
  {K : GrothendieckTopology D} {K' : GrothendieckTopology D'}

/-- The transport of a torsor along a continuous and cocontinuous functor `F` of sites, given an
identification `e` of the groups `G(W) ≃* G'(F W)` compatible with restriction: the sheaf is the
pushforward of the underlying sheaf along `F`, `g` acting as `e g`. -/
private def transportTorsor (F : D ⥤ D') [F.IsContinuous K K'] [F.IsCocontinuous K K']
    {G : Sheaf K GrpCat.{w}} {G' : Sheaf K' GrpCat.{w}}
    (e : ∀ W : Dᵒᵖ, G.obj.obj W ≃* G'.obj.obj (op (F.obj W.unop)))
    (he : ∀ {W W' : Dᵒᵖ} (f : W ⟶ W') (g : G.obj.obj W),
      e W' (G.obj.map f g) = G'.obj.map (F.map f.unop).op (e W g))
    (P : Sheaf.Torsor G') : Sheaf.Torsor G where
  sheaf := (F.sheafPushforwardContinuous (Type w) K K').obj P.sheaf
  mulAction W := letI := P.mulAction (op (F.obj W.unop))
    MulAction.compHom (P.sheaf.obj.obj (op (F.obj W.unop))) (e W).toMonoidHom
  map_smul W W' f g p := by
    change P.sheaf.obj.map (F.map f.unop).op
        (@HSMul.hSMul _ (P.sheaf.obj.obj (op (F.obj W.unop))) _ instHSMul (e W g) p) =
      @HSMul.hSMul _ (P.sheaf.obj.obj (op (F.obj W'.unop))) _ instHSMul (e W' (G.obj.map f g))
        (P.sheaf.obj.map (F.map f.unop).op p)
    rw [he]
    exact P.map_smul _ _ _
  coversTop W := by
    refine K.superset_covering ?_ (Functor.cover_lift F K K' (P.coversTop (F.obj W)))
    rintro Z f ⟨⟨Y, hY⟩, ⟨h⟩⟩
    exact ⟨⟨Z, ⟨P.sheaf.obj.map h.op hY.some⟩⟩, ⟨𝟙 Z⟩⟩
  bijective W := (P.bijective (op (F.obj W.unop))).comp
    ((e W).bijective.prodMap Function.bijective_id)

private theorem transportTorsor_smul (F : D ⥤ D') [F.IsContinuous K K'] [F.IsCocontinuous K K']
    {G : Sheaf K GrpCat.{w}} {G' : Sheaf K' GrpCat.{w}}
    (e : ∀ W : Dᵒᵖ, G.obj.obj W ≃* G'.obj.obj (op (F.obj W.unop)))
    (he : ∀ {W W' : Dᵒᵖ} (f : W ⟶ W') (g : G.obj.obj W),
      e W' (G.obj.map f g) = G'.obj.map (F.map f.unop).op (e W g))
    (P : Sheaf.Torsor G') (W : Dᵒᵖ) (g : G.obj.obj W) (p : P.sheaf.obj.obj (op (F.obj W.unop))) :
    @HSMul.hSMul _ ((transportTorsor F e he P).sheaf.obj.obj W) _ instHSMul g p =
      @HSMul.hSMul _ (P.sheaf.obj.obj (op (F.obj W.unop))) _ instHSMul (e W g) p :=
  rfl

/-- The transport of a morphism of torsors. -/
private def transportHom (F : D ⥤ D') [F.IsContinuous K K'] [F.IsCocontinuous K K']
    {G : Sheaf K GrpCat.{w}} {G' : Sheaf K' GrpCat.{w}}
    (e : ∀ W : Dᵒᵖ, G.obj.obj W ≃* G'.obj.obj (op (F.obj W.unop)))
    (he : ∀ {W W' : Dᵒᵖ} (f : W ⟶ W') (g : G.obj.obj W),
      e W' (G.obj.map f g) = G'.obj.map (F.map f.unop).op (e W g))
    {P Q : Sheaf.Torsor G'} (φ : P ⟶ Q) : transportTorsor F e he P ⟶ transportTorsor F e he Q :=
  ⟨(F.sheafPushforwardContinuous (Type w) K K').map φ.hom, fun W g p =>
    φ.map_smul (op (F.obj W.unop)) (e W g) p⟩

/-- The transport of an isomorphism of torsors. -/
private def transportIso (F : D ⥤ D') [F.IsContinuous K K'] [F.IsCocontinuous K K']
    {G : Sheaf K GrpCat.{w}} {G' : Sheaf K' GrpCat.{w}}
    (e : ∀ W : Dᵒᵖ, G.obj.obj W ≃* G'.obj.obj (op (F.obj W.unop)))
    (he : ∀ {W W' : Dᵒᵖ} (f : W ⟶ W') (g : G.obj.obj W),
      e W' (G.obj.map f g) = G'.obj.map (F.map f.unop).op (e W g))
    {P Q : Sheaf.Torsor G'} (φ : P ≅ Q) : transportTorsor F e he P ≅ transportTorsor F e he Q where
  hom := transportHom F e he φ.hom
  inv := transportHom F e he φ.inv
  hom_inv_id := Sheaf.Torsor.hom_ext (by
    change (F.sheafPushforwardContinuous (Type w) K K').map φ.hom.hom ≫
      (F.sheafPushforwardContinuous (Type w) K K').map φ.inv.hom = 𝟙 _
    rw [← Functor.map_comp]
    exact (congrArg (fun k => (F.sheafPushforwardContinuous (Type w) K K').map
      (Sheaf.Torsor.Hom.hom k)) φ.hom_inv_id).trans (CategoryTheory.Functor.map_id _ _))
  inv_hom_id := Sheaf.Torsor.hom_ext (by
    change (F.sheafPushforwardContinuous (Type w) K K').map φ.inv.hom ≫
      (F.sheafPushforwardContinuous (Type w) K K').map φ.hom.hom = 𝟙 _
    rw [← Functor.map_comp]
    exact (congrArg (fun k => (F.sheafPushforwardContinuous (Type w) K K').map
      (Sheaf.Torsor.Hom.hom k)) φ.inv_hom_id).trans (CategoryTheory.Functor.map_id _ _))

variable {C : Type u} [Category.{v} C]
    (J : GrothendieckTopology C) (A B : Sheaf J AddCommGrpCat.{w}) (d : A ⟶ B)

/-- The groups of `A_U` restricted to `C/U/V` are those of `A_{V.left}` on `C/V.left`. -/
private def fwdEquiv (U : C) (V : Over U) (W : (Over V)ᵒᵖ) :
    ((abelianSheafToGrpSheaf ((J.over U).over V)).obj ((A.over U).over V)).obj.obj W ≃*
      ((abelianSheafToGrpSheaf (J.over V.left)).obj (A.over V.left)).obj.obj
        (op (V.iteratedSliceForward.obj W.unop)) :=
  (abelianSheafToGrpSheafObjEquiv ((A.over U).over V) W).symm.trans
    (abelianSheafToGrpSheafObjEquiv (A.over V.left) (op (V.iteratedSliceForward.obj W.unop)))

private theorem fwdEquiv_apply (U : C) (V : Over U) (W : (Over V)ᵒᵖ)
    (a : Multiplicative (((A.over U).over V).obj.obj W)) :
    fwdEquiv J A U V W (abelianSheafToGrpSheafObjEquiv ((A.over U).over V) W a) =
      abelianSheafToGrpSheafObjEquiv (A.over V.left) (op (V.iteratedSliceForward.obj W.unop)) a := by
  change abelianSheafToGrpSheafObjEquiv (A.over V.left) (op (V.iteratedSliceForward.obj W.unop))
    ((abelianSheafToGrpSheafObjEquiv ((A.over U).over V) W).symm
      (abelianSheafToGrpSheafObjEquiv ((A.over U).over V) W a)) = _
  rw [MulEquiv.symm_apply_apply]

private theorem fwdEquiv_natural (U : C) (V : Over U) {W W' : (Over V)ᵒᵖ} (f : W ⟶ W')
    (g : ((abelianSheafToGrpSheaf ((J.over U).over V)).obj ((A.over U).over V)).obj.obj W) :
    fwdEquiv J A U V W' (((abelianSheafToGrpSheaf ((J.over U).over V)).obj
        ((A.over U).over V)).obj.map f g) =
      ((abelianSheafToGrpSheaf (J.over V.left)).obj (A.over V.left)).obj.map
        (V.iteratedSliceForward.map f.unop).op (fwdEquiv J A U V W g) := by
  obtain ⟨a, rfl⟩ := (abelianSheafToGrpSheafObjEquiv ((A.over U).over V) W).surjective g
  rw [abelianSheafToGrpSheaf_map_abelianSheafToGrpSheafObjEquiv, fwdEquiv_apply, fwdEquiv_apply]
  exact (abelianSheafToGrpSheaf_map_abelianSheafToGrpSheafObjEquiv (A.over V.left)
    (V.iteratedSliceForward.map f.unop).op a).symm

/-- The groups of `A_{V.left}` on `C/V.left` are those of `A_U` restricted to `C/U/V`. -/
private def bwdEquiv (U : C) (V : Over U) (W : (Over V.left)ᵒᵖ) :
    ((abelianSheafToGrpSheaf (J.over V.left)).obj (A.over V.left)).obj.obj W ≃*
      ((abelianSheafToGrpSheaf ((J.over U).over V)).obj ((A.over U).over V)).obj.obj
        (op (V.iteratedSliceBackward.obj W.unop)) :=
  (abelianSheafToGrpSheafObjEquiv (A.over V.left) W).symm.trans
    (abelianSheafToGrpSheafObjEquiv ((A.over U).over V) (op (V.iteratedSliceBackward.obj W.unop)))

/-- For a section `a` of `A` on `C/V.left`, the backward equivalence sends the multiplicative
element representing `a` to the element representing the same underlying section after restriction
to the iterated slice `(C/U)/V`. -/
private theorem bwdEquiv_apply (U : C) (V : Over U) (W : (Over V.left)ᵒᵖ)
    (a : Multiplicative ((A.over V.left).obj.obj W)) :
    bwdEquiv J A U V W (abelianSheafToGrpSheafObjEquiv (A.over V.left) W a) =
      abelianSheafToGrpSheafObjEquiv ((A.over U).over V)
        (op (V.iteratedSliceBackward.obj W.unop)) a := by
  change abelianSheafToGrpSheafObjEquiv ((A.over U).over V)
      (op (V.iteratedSliceBackward.obj W.unop))
    ((abelianSheafToGrpSheafObjEquiv (A.over V.left) W).symm
      (abelianSheafToGrpSheafObjEquiv (A.over V.left) W a)) = _
  rw [MulEquiv.symm_apply_apply]

private theorem bwdEquiv_natural (U : C) (V : Over U) {W W' : (Over V.left)ᵒᵖ} (f : W ⟶ W')
    (g : ((abelianSheafToGrpSheaf (J.over V.left)).obj (A.over V.left)).obj.obj W) :
    bwdEquiv J A U V W' (((abelianSheafToGrpSheaf (J.over V.left)).obj
        (A.over V.left)).obj.map f g) =
      ((abelianSheafToGrpSheaf ((J.over U).over V)).obj ((A.over U).over V)).obj.map
        (V.iteratedSliceBackward.map f.unop).op (bwdEquiv J A U V W g) := by
  obtain ⟨a, rfl⟩ := (abelianSheafToGrpSheafObjEquiv (A.over V.left) W).surjective g
  rw [abelianSheafToGrpSheaf_map_abelianSheafToGrpSheafObjEquiv, bwdEquiv_apply, bwdEquiv_apply]
  exact (abelianSheafToGrpSheaf_map_abelianSheafToGrpSheafObjEquiv ((A.over U).over V)
    (V.iteratedSliceBackward.map f.unop).op a).symm

/-- The functor `[B/A](V.left) ⥤ [B_U/A_U](V)` for `V` over `U`: transport along
`V.iteratedSliceForward`. -/
@[no_expose, blueprint "_private.HodgeAtoms.Nodes.def.stack_layer.users.normal_cone.abelian_quotient_stack_picard.0.HodgeAtoms.Stack.fwdFunctor"]
def fwdFunctor (U : C) (V : Over U) :
    sliceQuotientObjects J A B d V.left ⥤
      sliceQuotientObjects (J.over U) (A.over U) (B.over U)
        ((J.overPullback AddCommGrpCat U).map d) V where
  obj x :=
    { torsor := transportTorsor V.iteratedSliceForward (fwdEquiv J A U V)
        (fwdEquiv_natural J A U V) x.torsor
      toB W p := x.toB (V.iteratedSliceForward.obj W) p
      toB_natural f p := x.toB_natural (V.iteratedSliceForward.map f) p
      equivariant W a p := by
        refine (congrArg (x.toB (V.iteratedSliceForward.obj W)) ?_).trans
          (x.equivariant (V.iteratedSliceForward.obj W) a p)
        exact (transportTorsor_smul _ _ _ x.torsor (op W) _ p).trans
          (congrArg (fun g => @HSMul.hSMul _
            (x.torsor.sheaf.obj.obj (op (V.iteratedSliceForward.obj W))) _ instHSMul g p)
            (fwdEquiv_apply J A U V (op W) _)) }
  map f :=
    { toIso := transportIso V.iteratedSliceForward (fwdEquiv J A U V)
        (fwdEquiv_natural J A U V) f.toIso
      compatible W p := f.compatible (V.iteratedSliceForward.obj W) p }
  map_id x := QuotientIso.ext (Iso.ext (Sheaf.Torsor.hom_ext
    ((V.iteratedSliceForward.sheafPushforwardContinuous (Type w) ((J.over U).over V)
      (J.over V.left)).map_id x.torsor.sheaf)))
  map_comp f g := QuotientIso.ext (Iso.ext (Sheaf.Torsor.hom_ext
    ((V.iteratedSliceForward.sheafPushforwardContinuous (Type w) ((J.over U).over V)
      (J.over V.left)).map_comp f.toIso.hom.hom g.toIso.hom.hom)))

/-- A section of a forward-transported torsor over `W` is the same section of the source torsor
over the iterated slice. -/
@[no_expose]
def fwdSection (U : C) (V : Over U) (x : sliceQuotientObjects J A B d V.left) (W : Over V)
    (p : ((fwdFunctor J A B d U V).obj x).torsor.sheaf.obj.obj (op W)) :
    x.torsor.sheaf.obj.obj (op (V.iteratedSliceForward.obj W)) :=
  p

/-- A section of the source torsor over the iterated slice is a section of the forward
transport over `W`. -/
@[no_expose]
def fwdOfSection (U : C) (V : Over U) (x : sliceQuotientObjects J A B d V.left) (W : Over V)
    (p : x.torsor.sheaf.obj.obj (op (V.iteratedSliceForward.obj W))) :
    ((fwdFunctor J A B d U V).obj x).torsor.sheaf.obj.obj (op W) :=
  p

theorem fwdSection_fwdOfSection (U : C) (V : Over U) (x : sliceQuotientObjects J A B d V.left)
    (W : Over V) (p : x.torsor.sheaf.obj.obj (op (V.iteratedSliceForward.obj W))) :
    fwdSection J A B d U V x W (fwdOfSection J A B d U V x W p) = p := by
  rfl

theorem fwdOfSection_fwdSection (U : C) (V : Over U) (x : sliceQuotientObjects J A B d V.left)
    (W : Over V) (p : ((fwdFunctor J A B d U V).obj x).torsor.sheaf.obj.obj (op W)) :
    fwdOfSection J A B d U V x W (fwdSection J A B d U V x W p) = p := by
  rfl

theorem fwdOfSection_map (U : C) (V : Over U) (x : sliceQuotientObjects J A B d V.left)
    {W W' : Over V} (f : W' ⟶ W)
    (p : x.torsor.sheaf.obj.obj (op (V.iteratedSliceForward.obj W))) :
    ((fwdFunctor J A B d U V).obj x).torsor.sheaf.obj.map f.op
        (fwdOfSection J A B d U V x W p) =
      fwdOfSection J A B d U V x W'
        (x.torsor.sheaf.obj.map (V.iteratedSliceForward.map f).op p) := by
  rfl

theorem fwdSection_map (U : C) (V : Over U) (x : sliceQuotientObjects J A B d V.left)
    {W W' : Over V} (f : W' ⟶ W)
    (p : ((fwdFunctor J A B d U V).obj x).torsor.sheaf.obj.obj (op W)) :
    fwdSection J A B d U V x W'
        (((fwdFunctor J A B d U V).obj x).torsor.sheaf.obj.map f.op p) =
      x.torsor.sheaf.obj.map (V.iteratedSliceForward.map f).op
        (fwdSection J A B d U V x W p) := by
  rfl

theorem fwdOfSection_smul (U : C) (V : Over U) (x : sliceQuotientObjects J A B d V.left)
    (W : Over V) (a : ((A.over U).over V).obj.obj (op W))
    (p : x.torsor.sheaf.obj.obj (op (V.iteratedSliceForward.obj W))) :
    abelianSheafToGrpSheafObjEquiv ((A.over U).over V) (op W) (Multiplicative.ofAdd a) •
        fwdOfSection J A B d U V x W p =
      fwdOfSection J A B d U V x W
        (abelianSheafToGrpSheafObjEquiv (A.over V.left)
            (op (V.iteratedSliceForward.obj W)) (Multiplicative.ofAdd a) • p) := by
  rfl

theorem fwdSection_smul (U : C) (V : Over U) (x : sliceQuotientObjects J A B d V.left)
    (W : Over V) (a : ((A.over U).over V).obj.obj (op W))
    (p : ((fwdFunctor J A B d U V).obj x).torsor.sheaf.obj.obj (op W)) :
    fwdSection J A B d U V x W
        (abelianSheafToGrpSheafObjEquiv ((A.over U).over V) (op W) (Multiplicative.ofAdd a) • p) =
      abelianSheafToGrpSheafObjEquiv (A.over V.left)
          (op (V.iteratedSliceForward.obj W)) (Multiplicative.ofAdd a) •
        fwdSection J A B d U V x W p := by
  rfl

theorem fwdFunctor_toB (U : C) (V : Over U) (x : sliceQuotientObjects J A B d V.left)
    (W : Over V) (p : x.torsor.sheaf.obj.obj (op (V.iteratedSliceForward.obj W))) :
    ((fwdFunctor J A B d U V).obj x).toB W (fwdOfSection J A B d U V x W p) =
      x.toB (V.iteratedSliceForward.obj W) p := by
  rfl

theorem fwdFunctor_map_app (U : C) (V : Over U) {x y : sliceQuotientObjects J A B d V.left}
    (f : x ⟶ y) (W : Over V)
    (p : x.torsor.sheaf.obj.obj (op (V.iteratedSliceForward.obj W))) :
    ((fwdFunctor J A B d U V).map f).toIso.hom.hom.hom.app (op W)
        (fwdOfSection J A B d U V x W p) =
      fwdOfSection J A B d U V y W
        (f.toIso.hom.hom.hom.app (op (V.iteratedSliceForward.obj W)) p) := by
  rfl

private theorem transportIso_hom_app {D : Type*} [Category D] {D' : Type*} [Category D']
    {K : GrothendieckTopology D} {K' : GrothendieckTopology D'}
    (F : D ⥤ D') [F.IsContinuous K K'] [F.IsCocontinuous K K']
    {G : Sheaf K GrpCat.{w}} {G' : Sheaf K' GrpCat.{w}}
    (e : ∀ W : Dᵒᵖ, G.obj.obj W ≃* G'.obj.obj (op (F.obj W.unop)))
    (he : ∀ {W W' : Dᵒᵖ} (f : W ⟶ W') (g : G.obj.obj W),
      e W' (G.obj.map f g) = G'.obj.map (F.map f.unop).op (e W g))
    {P Q : Sheaf.Torsor G'} (φ : P ≅ Q) (W : Dᵒᵖ)
    (p : P.sheaf.obj.obj (op (F.obj W.unop))) :
    (transportIso F e he φ).hom.hom.hom.app W p =
      φ.hom.hom.hom.app (op (F.obj W.unop)) p := rfl

private noncomputable def trivialTransportIso (U : C) (V : Over U) :
    Sheaf.Torsor.trivial ((abelianSheafToGrpSheaf ((J.over U).over V)).obj ((A.over U).over V)) ≅
      transportTorsor V.iteratedSliceForward (fwdEquiv J A U V) (fwdEquiv_natural J A U V)
        (Sheaf.Torsor.trivial ((abelianSheafToGrpSheaf (J.over V.left)).obj (A.over V.left))) := by
  let Gs : Sheaf (J.over V.left) GrpCat.{w} :=
    (abelianSheafToGrpSheaf (J.over V.left)).obj (A.over V.left)
  let Gt : Sheaf ((J.over U).over V) GrpCat.{w} :=
    (abelianSheafToGrpSheaf ((J.over U).over V)).obj ((A.over U).over V)
  let F := V.iteratedSliceForward
  let trivSrc : Sheaf.Torsor Gs := Sheaf.Torsor.trivial Gs
  let trivMoved : Sheaf.Torsor Gt :=
    transportTorsor F (fwdEquiv J A U V) (fwdEquiv_natural J A U V) trivSrc
  let s : trivMoved.sheaf.obj.sections :=
    ⟨fun W => (1 : Gs.obj.obj (op (F.obj W.unop))),
      fun {W W'} a => map_one (Gs.obj.map (F.map a.unop).op).hom⟩
  exact asIso ((Sheaf.Torsor.trivialHomEquiv trivMoved).symm s)

set_option backward.isDefEq.respectTransparency false in
private theorem trivialTransportIso_hom_app (U : C) (V : Over U) (W : (Over V)ᵒᵖ)
    (g : ((abelianSheafToGrpSheaf ((J.over U).over V)).obj ((A.over U).over V)).obj.obj W) :
    (trivialTransportIso (J := J) (A := A) U V).hom.hom.hom.app W g =
      fwdEquiv J A U V W g := by
  let Gs : Sheaf (J.over V.left) GrpCat.{w} :=
    (abelianSheafToGrpSheaf (J.over V.left)).obj (A.over V.left)
  let Gt : Sheaf ((J.over U).over V) GrpCat.{w} :=
    (abelianSheafToGrpSheaf ((J.over U).over V)).obj ((A.over U).over V)
  let F := V.iteratedSliceForward
  let trivSrc : Sheaf.Torsor Gs := Sheaf.Torsor.trivial Gs
  let trivMoved : Sheaf.Torsor Gt :=
    transportTorsor F (fwdEquiv J A U V) (fwdEquiv_natural J A U V) trivSrc
  let s : trivMoved.sheaf.obj.sections :=
    ⟨fun W => (1 : Gs.obj.obj (op (F.obj W.unop))),
      fun {W W'} a => map_one (Gs.obj.map (F.map a.unop).op).hom⟩
  change ((Sheaf.Torsor.trivialHomEquiv trivMoved).symm s).hom.hom.app W g = _
  rw [Sheaf.Torsor.trivialHomEquiv_symm_apply_hom_app]
  refine (transportTorsor_smul F (fwdEquiv J A U V) (fwdEquiv_natural J A U V)
    trivSrc W g (s.val W)).trans ?_
  rw [Sheaf.Torsor.trivial_smul]
  exact mul_one (fwdEquiv J A U V W g)

private noncomputable def fwdTrivialTorsorIso (U : C) (V : Over U)
    (x : sliceQuotientObjects J A B d V.left)
    (e : QuotientObject.Trivialization J A B d V.left x 0) :
    transportTorsor V.iteratedSliceForward (fwdEquiv J A U V) (fwdEquiv_natural J A U V)
        (Sheaf.Torsor.trivial ((abelianSheafToGrpSheaf (J.over V.left)).obj (A.over V.left))) ≅
      ((fwdFunctor J A B d U V).obj x).torsor :=
  transportIso V.iteratedSliceForward (fwdEquiv J A U V) (fwdEquiv_natural J A U V) e.iso

private theorem fwdTrivialTorsorIso_hom_app (U : C) (V : Over U)
    (x : sliceQuotientObjects J A B d V.left)
    (e : QuotientObject.Trivialization J A B d V.left x 0)
    (W : Over V)
    (p : (Sheaf.Torsor.trivial ((abelianSheafToGrpSheaf (J.over V.left)).obj
      (A.over V.left))).sheaf.obj.obj (op (V.iteratedSliceForward.obj W))) :
    (fwdTrivialTorsorIso J A B d U V x e).hom.hom.hom.app (op W) p =
      e.iso.hom.hom.hom.app (op (V.iteratedSliceForward.obj W)) p := by
  exact transportIso_hom_app V.iteratedSliceForward (fwdEquiv J A U V)
    (fwdEquiv_natural J A U V) e.iso (op W) p

private noncomputable def fwdTrivializationIso (U : C) (V : Over U)
    (x : sliceQuotientObjects J A B d V.left)
    (e : QuotientObject.Trivialization J A B d V.left x 0) :
    Sheaf.Torsor.trivial ((abelianSheafToGrpSheaf ((J.over U).over V)).obj ((A.over U).over V)) ≅
      ((fwdFunctor J A B d U V).obj x).torsor :=
  trivialTransportIso (J := J) (A := A) U V ≪≫ fwdTrivialTorsorIso J A B d U V x e

set_option backward.isDefEq.respectTransparency false in
private theorem fwdTrivializationIso_hom_apply (U : C) (V : Over U)
    (x : sliceQuotientObjects J A B d V.left)
    (e : QuotientObject.Trivialization J A B d V.left x 0)
    (W : Over V) (c : ((A.over U).over V).obj.obj (op W)) :
    (fwdTrivializationIso J A B d U V x e).hom.hom.hom.app (op W)
        (abelianSheafToGrpSheafObjEquiv ((A.over U).over V) (op W)
          (Multiplicative.ofAdd c)) =
      fwdOfSection J A B d U V x W
        (e.iso.hom.hom.hom.app (op (V.iteratedSliceForward.obj W))
          (abelianSheafToGrpSheafObjEquiv (A.over V.left)
            (op (V.iteratedSliceForward.obj W)) (Multiplicative.ofAdd c))) := by
  change (fwdTrivialTorsorIso J A B d U V x e).hom.hom.hom.app (op W)
      ((trivialTransportIso (J := J) (A := A) U V).hom.hom.hom.app (op W)
        (abelianSheafToGrpSheafObjEquiv ((A.over U).over V) (op W)
          (Multiplicative.ofAdd c))) = _
  rw [trivialTransportIso_hom_app, fwdEquiv_apply, fwdTrivialTorsorIso_hom_app]
  rfl

-- Transport a trivialization of an object over `V.left` along the forward slice
-- functor to a trivialization over `V`.
set_option backward.isDefEq.respectTransparency false in
@[no_expose]
noncomputable def fwdTrivialization (U : C) (V : Over U)
    (x : sliceQuotientObjects J A B d V.left)
    (e : QuotientObject.Trivialization J A B d V.left x 0) :
    QuotientObject.Trivialization (J.over U) (A.over U) (B.over U)
      ((J.overPullback AddCommGrpCat U).map d) V ((fwdFunctor J A B d U V).obj x) 0 :=
  ⟨fwdTrivializationIso J A B d U V x e, by
    intro W c
    change x.toB (V.iteratedSliceForward.obj W)
        ((fwdTrivializationIso J A B d U V x e).hom.hom.hom.app (op W)
          (abelianSheafToGrpSheafObjEquiv ((A.over U).over V) (op W)
            (Multiplicative.ofAdd c))) = _
    rw [fwdTrivializationIso_hom_apply]
    simp only [fwdOfSection]
    rw [e.toB_eq]
    simp only [map_zero]
    rfl⟩

/-- The transported trivialization acts on the identity section by applying the
transported trivialization iso to the corresponding section over the iterated slice. -/
theorem fwdTrivialization_iso_hom_apply (U : C) (V : Over U)
    (x : sliceQuotientObjects J A B d V.left)
    (e : QuotientObject.Trivialization J A B d V.left x 0)
    (W : Over V) (c : ((A.over U).over V).obj.obj (op W)) :
    (fwdTrivialization J A B d U V x e).iso.hom.hom.hom.app (op W)
        (abelianSheafToGrpSheafObjEquiv ((A.over U).over V) (op W)
          (Multiplicative.ofAdd c)) =
      fwdOfSection J A B d U V x W
        (e.iso.hom.hom.hom.app (op (V.iteratedSliceForward.obj W))
          (abelianSheafToGrpSheafObjEquiv (A.over V.left)
            (op (V.iteratedSliceForward.obj W)) (Multiplicative.ofAdd c))) := by
  exact fwdTrivializationIso_hom_apply J A B d U V x e W c

/-- The functor `[B_U/A_U](V) ⥤ [B/A](V.left)` for `V` over `U`: transport along
`V.iteratedSliceBackward`. -/
private def bwdFunctor (U : C) (V : Over U) :
    sliceQuotientObjects (J.over U) (A.over U) (B.over U)
        ((J.overPullback AddCommGrpCat U).map d) V ⥤
      sliceQuotientObjects J A B d V.left where
  obj x :=
    { torsor := transportTorsor V.iteratedSliceBackward (bwdEquiv J A U V)
        (bwdEquiv_natural J A U V) x.torsor
      toB W p := x.toB (V.iteratedSliceBackward.obj W) p
      toB_natural f p := x.toB_natural (V.iteratedSliceBackward.map f) p
      equivariant W a p := by
        refine (congrArg (x.toB (V.iteratedSliceBackward.obj W)) ?_).trans
          (x.equivariant (V.iteratedSliceBackward.obj W) a p)
        exact (transportTorsor_smul _ _ _ x.torsor (op W) _ p).trans
          (congrArg (fun g => @HSMul.hSMul _
            (x.torsor.sheaf.obj.obj (op (V.iteratedSliceBackward.obj W))) _ instHSMul g p)
            (bwdEquiv_apply J A U V (op W) _)) }
  map f :=
    { toIso := transportIso V.iteratedSliceBackward (bwdEquiv J A U V)
        (bwdEquiv_natural J A U V) f.toIso
      compatible W p := f.compatible (V.iteratedSliceBackward.obj W) p }
  map_id x := QuotientIso.ext (Iso.ext (Sheaf.Torsor.hom_ext
    ((V.iteratedSliceBackward.sheafPushforwardContinuous (Type w) (J.over V.left)
      ((J.over U).over V)).map_id x.torsor.sheaf)))
  map_comp f g := QuotientIso.ext (Iso.ext (Sheaf.Torsor.hom_ext
    ((V.iteratedSliceBackward.sheafPushforwardContinuous (Type w) (J.over V.left)
      ((J.over U).over V)).map_comp f.toIso.hom.hom g.toIso.hom.hom)))

/-- `bwd ∘ fwd ≅ 𝟭` on `[B/A](V.left)`, from the counit of `V.iteratedSliceEquiv`. -/
private noncomputable def fwdBwdIso (U : C) (V : Over U) :
    fwdFunctor J A B d U V ⋙ bwdFunctor J A B d U V ≅ 𝟭 _ :=
  NatIso.ofComponents
    (fun x => asIso (X := (fwdFunctor J A B d U V ⋙ bwdFunctor J A B d U V).obj x) (Y := x)
      { toIso := asIso (X := ((fwdFunctor J A B d U V ⋙ bwdFunctor J A B d U V).obj x).torsor)
          (Y := x.torsor)
          ⟨((Functor.sheafPushforwardContinuousComp' V.iteratedSliceEquiv.counitIso
            (Type w) (J.over V.left) ((J.over U).over V) (J.over V.left)).app
              x.torsor.sheaf).hom, fun W g p => by
            obtain ⟨a, rfl⟩ := (abelianSheafToGrpSheafObjEquiv (A.over V.left) W).surjective g
            change x.torsor.sheaf.obj.map (V.iteratedSliceEquiv.counitIso.inv.app W.unop).op
              (@HSMul.hSMul _ (x.torsor.sheaf.obj.obj
                (op (V.iteratedSliceForward.obj (V.iteratedSliceBackward.obj W.unop)))) _ instHSMul
                (fwdEquiv J A U V (op (V.iteratedSliceBackward.obj W.unop))
                  (bwdEquiv J A U V W (abelianSheafToGrpSheafObjEquiv (A.over V.left) W a))) p) = _
            rw [bwdEquiv_apply]
            erw [fwdEquiv_apply]
            refine (x.torsor.map_smul _ _ _).trans ?_
            erw [abelianSheafToGrpSheaf_map_abelianSheafToGrpSheafObjEquiv]
            congr 2
            change (A.over V.left).obj.map (𝟙 _).op a.toAdd = a.toAdd
            rw [op_id, (A.over V.left).obj.map_id]
            rfl⟩
        compatible := fun W p => by
          refine (x.toB_natural (V.iteratedSliceEquiv.counitIso.inv.app W) p).symm.trans ?_
          change (B.over V.left).obj.map (𝟙 _).op _ = _
          rw [op_id, (B.over V.left).obj.map_id]
          rfl })
    (fun f => QuotientIso.ext (Iso.ext (Sheaf.Torsor.hom_ext (by
      ext W p
      exact (f.toIso.hom.hom.hom.naturality_apply
        (V.iteratedSliceEquiv.counitIso.inv.app W.unop).op p).symm))))

/-- `fwd ∘ bwd ≅ 𝟭` on `[B_U/A_U](V)`, from the unit of `V.iteratedSliceEquiv`. -/
private noncomputable def bwdFwdIso (U : C) (V : Over U) :
    bwdFunctor J A B d U V ⋙ fwdFunctor J A B d U V ≅ 𝟭 _ :=
  NatIso.ofComponents
    (fun x => asIso (X := (bwdFunctor J A B d U V ⋙ fwdFunctor J A B d U V).obj x) (Y := x)
      { toIso := asIso (X := ((bwdFunctor J A B d U V ⋙ fwdFunctor J A B d U V).obj x).torsor)
          (Y := x.torsor)
          ⟨((Functor.sheafPushforwardContinuousComp' V.iteratedSliceEquiv.unitIso.symm
            (Type w) ((J.over U).over V) (J.over V.left) ((J.over U).over V)).app
              x.torsor.sheaf).hom, fun W g p => by
            obtain ⟨a, rfl⟩ :=
              (abelianSheafToGrpSheafObjEquiv ((A.over U).over V) W).surjective g
            change x.torsor.sheaf.obj.map (V.iteratedSliceEquiv.unitIso.symm.inv.app W.unop).op
              (@HSMul.hSMul _ (x.torsor.sheaf.obj.obj
                (op (V.iteratedSliceBackward.obj (V.iteratedSliceForward.obj W.unop)))) _ instHSMul
                (bwdEquiv J A U V (op (V.iteratedSliceForward.obj W.unop))
                  (fwdEquiv J A U V W
                    (abelianSheafToGrpSheafObjEquiv ((A.over U).over V) W a))) p) = _
            rw [fwdEquiv_apply]
            erw [bwdEquiv_apply]
            refine (x.torsor.map_smul _ _ _).trans ?_
            erw [abelianSheafToGrpSheaf_map_abelianSheafToGrpSheafObjEquiv]
            congr 2
            change ((A.over U).over V).obj.map (𝟙 _).op a.toAdd = a.toAdd
            rw [op_id, ((A.over U).over V).obj.map_id]
            rfl⟩
        compatible := fun W p => by
          refine (x.toB_natural (V.iteratedSliceEquiv.unitIso.symm.inv.app W) p).symm.trans ?_
          change ((B.over U).over V).obj.map (𝟙 _).op _ = _
          rw [op_id, ((B.over U).over V).obj.map_id]
          rfl })
    (fun f => QuotientIso.ext (Iso.ext (Sheaf.Torsor.hom_ext (by
      ext W p
      exact (f.toIso.hom.hom.hom.naturality_apply
        (V.iteratedSliceEquiv.unitIso.hom.app W.unop).op p).symm))))

/-- The naturality isomorphism of the slice comparison: restricting along `g : V' ⟶ V` over `U`
and then transporting is transporting and then restricting; the underlying sheaves agree. -/
private noncomputable def fwdNatIso (U : C) {V V' : Over U} (g : V' ⟶ V) :
    QuotientObject.pullbackFunctor J A B d g.left ⋙ fwdFunctor J A B d U V' ≅
      fwdFunctor J A B d U V ⋙ QuotientObject.pullbackFunctor (J.over U) (A.over U) (B.over U)
        ((J.overPullback AddCommGrpCat U).map d) g :=
  NatIso.ofComponents
    (fun x => asIso
      (X := (QuotientObject.pullbackFunctor J A B d g.left ⋙ fwdFunctor J A B d U V').obj x)
      (Y := (fwdFunctor J A B d U V ⋙ QuotientObject.pullbackFunctor (J.over U) (A.over U)
        (B.over U) ((J.overPullback AddCommGrpCat U).map d) g).obj x)
      { toIso := asIso
          (X := ((QuotientObject.pullbackFunctor J A B d g.left ⋙
            fwdFunctor J A B d U V').obj x).torsor)
          (Y := ((fwdFunctor J A B d U V ⋙ QuotientObject.pullbackFunctor (J.over U) (A.over U)
            (B.over U) ((J.overPullback AddCommGrpCat U).map d) g).obj x).torsor)
          ⟨𝟙 _, fun W c p => by
            obtain ⟨a, rfl⟩ :=
              (abelianSheafToGrpSheafObjEquiv ((A.over U).over V') W).surjective c
            change @HSMul.hSMul _ (x.torsor.sheaf.obj.obj
                (op ((Over.map g.left).obj (V'.iteratedSliceForward.obj W.unop)))) _ instHSMul
                (Torsor.pullbackGroupEquiv J A g.left (op (V'.iteratedSliceForward.obj W.unop))
                  (fwdEquiv J A U V' W
                    (abelianSheafToGrpSheafObjEquiv ((A.over U).over V') W a))) p =
              @HSMul.hSMul _ (x.torsor.sheaf.obj.obj
                (op (V.iteratedSliceForward.obj ((Over.map g).obj W.unop)))) _ instHSMul
                (fwdEquiv J A U V (op ((Over.map g).obj W.unop))
                  (Torsor.pullbackGroupEquiv (J.over U) (A.over U) g W
                    (abelianSheafToGrpSheafObjEquiv ((A.over U).over V') W a))) p
            rw [fwdEquiv_apply]
            erw [Torsor.pullbackGroupEquiv_apply J A g.left,
              Torsor.pullbackGroupEquiv_apply (J.over U) (A.over U) g]
            erw [fwdEquiv_apply J A U V]
            rfl⟩
        compatible := fun W p => rfl })
    (fun φ => QuotientIso.ext (Iso.ext (Sheaf.Torsor.hom_ext (by
      ext W p
      rfl))))

end SliceRestriction

/-- Transport a quotient torsor to the iterated slice by the forward slice
equivalence on its sheaf, action, and map to the quotient target. -/
@[no_expose]
noncomputable def abelianQuotientStackSliceRestriction (U : C) :
    Pseudofunctor.StrongTrans
      ((Over.forget U).op.toPseudofunctor.comp (abelianQuotientStack J A B d))
      (abelianQuotientStack (J.over U) (A.over U) (B.over U)
        ((J.overPullback AddCommGrpCat U).map d)) :=
  { app := fun V => (fwdFunctor J A B d U V.as.unop).toCatHom
    naturality := fun f => Cat.Hom.isoMk (fwdNatIso J A B d U f.as.unop)
    naturality_naturality := by
      intro a b f g h
      have he : f = g := by
        cases f
        cases g
        cases h
        congr
      subst g
      have hh : h = 𝟙 f := Subsingleton.elim _ _
      subst h
      ext x
      apply QuotientIso.ext
      apply Iso.ext
      ext W p
      rfl
    naturality_id := by
      intro V
      ext x
      apply QuotientIso.ext
      apply Iso.ext
      ext W p
      rfl
    naturality_comp := by
      intro a b c f g
      ext x
      apply QuotientIso.ext
      apply Iso.ext
      ext W p
      rfl }

theorem abelianQuotientStackSliceRestriction_app_toFunctor (U : C) (V : Over U) :
    ((abelianQuotientStackSliceRestriction J A B d U).app ⟨op V⟩).toFunctor =
      fwdFunctor J A B d U V := by
  rfl

/-- Part (c): the restriction of `[B/A]` to the slice site `(C/U, J_U)` is equivalent to the
quotient stack `[B_U/A_U]` of the restricted sheaves. -/
@[blueprint "def.stack_layer.users.normal_cone.abelian_quotient_stack_picard.slice_restriction"]
theorem abelianQuotientStack_sliceRestriction (U : C) :
    ∃ η : Pseudofunctor.StrongTrans
        ((Over.forget U).op.toPseudofunctor.comp (abelianQuotientStack J A B d))
        (abelianQuotientStack (J.over U) (A.over U) (B.over U)
          ((J.overPullback AddCommGrpCat U).map d)),
      ∀ V, (η.app V).toFunctor.IsEquivalence := by
  refine ⟨abelianQuotientStackSliceRestriction J A B d U, fun V => ?_⟩
  exact Functor.IsEquivalence.mk' (bwdFunctor J A B d U V.as.unop)
    (fwdBwdIso J A B d U V.as.unop).symm (bwdFwdIso J A B d U V.as.unop)

/-- Each component functor of `abelianQuotientStackSliceRestriction` is an equivalence,
with quasi-inverse `bwdFunctor`. -/
theorem abelianQuotientStackSliceRestriction_app_isEquivalence (U : C) (V : Over U) :
    ((abelianQuotientStackSliceRestriction J A B d U).app ⟨op V⟩).toFunctor.IsEquivalence :=
  Functor.IsEquivalence.mk' (bwdFunctor J A B d U V)
    (fwdBwdIso J A B d U V).symm (bwdFwdIso J A B d U V)

end HodgeAtoms.Stack

end

public section

universe w v u

open CategoryTheory Opposite MonoidalCategory

namespace HodgeAtoms.Stack

variable {C : Type u} [Category.{v} C]
    (J : GrothendieckTopology C) (A B : Sheaf J AddCommGrpCat.{w}) (d : A ⟶ B)

section OverMapRestriction

variable {U V : C} (f : V ⟶ U) (A' B' : Sheaf (J.over U) AddCommGrpCat.{w}) (d' : A' ⟶ B')

/-- The composite slice functor `(C/V)/T ⥤ (C/U)/⟨T.hom ≫ f⟩` for `T` over `V`,
defined directly so that the left side of an image object is definitionally
the image under `Over.map f` of the left side: forward along `⟨T.hom⟩` to
`C/T.left`, then backward along `⟨T.hom ≫ f⟩`. -/
abbrev overMapSliceForward (T : Over V) :
    Over (Over.mk T.hom) ⥤ Over (Over.mk (T.hom ≫ f)) where
  obj Z := Over.mk (Over.homMk Z.hom.left (by
    have hw : Z.hom.left ≫ T.hom = Z.left.hom := Z.hom.w
    simp only [Over.mk_hom]
    rw [← Category.assoc, hw]) :
      Over.mk (Z.left.hom ≫ f) ⟶ Over.mk (T.hom ≫ f))
  map {Z' Z} φ := Over.homMk (Over.homMk φ.left.left (by
      simp only [Over.mk_hom]
      rw [← Category.assoc, φ.left.w]) :
        Over.mk (Z'.left.hom ≫ f) ⟶ Over.mk (Z.left.hom ≫ f)) (by
    have hw : φ.left.left ≫ Z.hom.left = Z'.hom.left :=
      congrArg CategoryTheory.CommaMorphism.left φ.w
    ext
    exact hw)
  map_id Z := by
    apply CategoryTheory.Over.OverMorphism.ext
    rfl
  map_comp φ ψ := by
    apply CategoryTheory.Over.OverMorphism.ext
    apply CategoryTheory.Over.OverMorphism.ext
    rfl

/-- The inverse composite slice functor `(C/U)/⟨T.hom ≫ f⟩ ⥤ (C/V)/T`, defined
directly. -/
@[no_expose]
def overMapSliceBackward (T : Over V) :
    Over (Over.mk (T.hom ≫ f)) ⥤ Over (Over.mk T.hom) where
  obj W := Over.mk (Over.homMk W.hom.left rfl :
    Over.mk (W.hom.left ≫ T.hom) ⟶ Over.mk T.hom)
  map {W' W} φ := Over.homMk (Over.homMk φ.left.left (by
      have hw : φ.left.left ≫ W.hom.left = W'.hom.left :=
        congrArg CategoryTheory.CommaMorphism.left φ.w
      simp only [Over.mk_hom]
      rw [← Category.assoc, hw]) :
        Over.mk (W'.hom.left ≫ T.hom) ⟶ Over.mk (W.hom.left ≫ T.hom)) (by
    have hw : φ.left.left ≫ W.hom.left = W'.hom.left :=
      congrArg CategoryTheory.CommaMorphism.left φ.w
    ext
    exact hw)
  map_id W := by
    apply CategoryTheory.Over.OverMorphism.ext
    rfl
  map_comp φ ψ := by
    apply CategoryTheory.Over.OverMorphism.ext
    apply CategoryTheory.Over.OverMorphism.ext
    rfl

/-- The equivalence of double-slice categories `(C/V)/T ≌ (C/U)/⟨T.hom ≫ f⟩`
for `T` over `V`, through `C/T.left`, with the direct composite functors. -/
@[no_expose]
def overMapSliceEquiv (T : Over V) :
    Over (Over.mk T.hom) ≌ Over (Over.mk (T.hom ≫ f)) where
  functor := overMapSliceForward f T
  inverse := overMapSliceBackward f T
  unitIso := NatIso.ofComponents (fun Z => Over.isoMk (Over.isoMk (Iso.refl _) (by
      show (Iso.refl _).hom ≫ (Z.hom.left ≫ T.hom) = Z.left.hom
      simp only [Iso.refl_hom, Category.id_comp]
      exact Z.hom.w)) (by
      apply CategoryTheory.Over.OverMorphism.ext
      show (𝟙 _) ≫ Z.hom.left = Z.hom.left
      rw [Category.id_comp])) (by
    intro X Y φ
    apply CategoryTheory.Over.OverMorphism.ext
    apply CategoryTheory.Over.OverMorphism.ext
    show φ.left.left ≫ 𝟙 _ = 𝟙 _ ≫ φ.left.left
    rw [Category.comp_id, Category.id_comp])
  counitIso := NatIso.ofComponents (fun W => Over.isoMk (Over.isoMk (Iso.refl _) (by
      have hw2 : (W.hom.left ≫ T.hom) ≫ f = W.left.hom := by
        rw [Category.assoc]
        exact W.hom.w
      show (Iso.refl _).hom ≫ W.left.hom = (W.hom.left ≫ T.hom) ≫ f
      simp only [Iso.refl_hom, Category.id_comp]
      exact hw2.symm)) (by
      apply CategoryTheory.Over.OverMorphism.ext
      show (𝟙 _) ≫ W.hom.left = W.hom.left
      rw [Category.id_comp])) (by
    intro X Y φ
    apply CategoryTheory.Over.OverMorphism.ext
    apply CategoryTheory.Over.OverMorphism.ext
    show φ.left.left ≫ 𝟙 _ = 𝟙 _ ≫ φ.left.left
    rw [Category.comp_id, Category.id_comp])
  functor_unitIso_comp X := by
    apply CategoryTheory.Over.OverMorphism.ext
    apply CategoryTheory.Over.OverMorphism.ext
    show (𝟙 X.left.left) ≫ (𝟙 X.left.left) = 𝟙 X.left.left
    rw [Category.id_comp]

theorem overMapSliceForward_eq (T : Over V) :
    overMapSliceForward f T =
      T.iteratedSliceForward ⋙ (Over.mk (T.hom ≫ f)).iteratedSliceBackward := by
  have eqToHom_self : ∀ {Y : C} (h : Y = Y), eqToHom h = 𝟙 Y := fun h => by cases h; rfl
  have eqToHom_left_left : ∀ {Z Z' : Over (Over.mk (T.hom ≫ f))} (h : Z = Z'),
      (eqToHom h).left.left = eqToHom (congrArg (fun Z => Z.left.left) h) := by
      intro Z Z' h; cases h; rfl
  apply CategoryTheory.Functor.ext
  case h_obj =>
    intro Z
    have hw : Z.hom.left ≫ T.hom = Z.left.hom := Z.hom.w
    have hdom : Z.left.hom ≫ f = Z.hom.left ≫ (T.hom ≫ f) := by
      rw [← Category.assoc, hw]
    simp only [overMapSliceForward, CategoryTheory.Functor.comp_obj,
      Over.iteratedSliceForward_obj, Over.iteratedSliceBackward_obj, Over.mk_hom]
    congr 1
    · exact congrArg Over.mk hdom
    · congr
      apply Subsingleton.helim
      simp only [Over.mk_hom]
      exact propext ⟨fun _ => trivial, fun _ => hdom.symm⟩
  case h_map =>
    intro Z Z' φ
    obtain ⟨⟨Y, -, hY⟩, -, hW⟩ := Z
    obtain ⟨⟨Y', -, hY'⟩, -, hW'⟩ := Z'
    apply CategoryTheory.Over.OverMorphism.ext
    apply CategoryTheory.Over.OverMorphism.ext
    simp [eqToHom_left_left, eqToHom_self, overMapSliceForward,
      CategoryTheory.Over.iteratedSliceForward, CategoryTheory.Over.iteratedSliceBackward]
    erw [eqToHom_left_left, eqToHom_left_left, eqToHom_refl, eqToHom_refl, Category.id_comp,
      Category.comp_id]

theorem overMapSliceBackward_eq (T : Over V) :
    overMapSliceBackward f T =
      (Over.mk (T.hom ≫ f)).iteratedSliceForward ⋙ T.iteratedSliceBackward := by
  have eqToHom_self : ∀ {Y : C} (h : Y = Y), eqToHom h = 𝟙 Y := fun h => by cases h; rfl
  have eqToHom_left_left : ∀ {Z Z' : Over (Over.mk T.hom)} (h : Z = Z'),
      (eqToHom h).left.left = eqToHom (congrArg (fun Z => Z.left.left) h) := by
      intro Z Z' h; cases h; rfl
  apply CategoryTheory.Functor.ext
  case h_obj =>
    intro W
    obtain ⟨⟨Y, gW⟩, hW⟩ := W
    simp [overMapSliceBackward]
  case h_map =>
    intro W W' φ
    obtain ⟨⟨Y, gW⟩, hW⟩ := W
    obtain ⟨⟨Y', gW'⟩, hW'⟩ := W'
    apply CategoryTheory.Over.OverMorphism.ext
    apply CategoryTheory.Over.OverMorphism.ext
    exact (Category.id_comp _).symm.trans
      ((congrArg₂ (· ≫ ·) rfl (Category.comp_id _).symm).trans
        (congrArg₂ (· ≫ ·) ((eqToHom_left_left _).trans (eqToHom_self _)).symm
          (congrArg₂ (· ≫ ·) rfl ((eqToHom_left_left _).trans (eqToHom_self _)).symm)))

@[no_expose]
instance (T : Over V) : (overMapSliceForward f T).IsContinuous ((J.over V).over T)
    ((J.over U).over (Over.mk (T.hom ≫ f))) := by
  rw [overMapSliceForward_eq f T]
  haveI : T.iteratedSliceForward.IsContinuous ((J.over V).over T) (J.over (Over.mk (T.hom ≫ f)).left) :=
    inferInstanceAs (T.iteratedSliceEquiv.functor.IsContinuous ((J.over V).over T) (J.over T.left))
  haveI : (Over.mk (T.hom ≫ f)).iteratedSliceBackward.IsContinuous (J.over (Over.mk (T.hom ≫ f)).left) ((J.over U).over (Over.mk (T.hom ≫ f))) :=
    inferInstance
  exact CategoryTheory.Functor.isContinuous_comp _ _ ((J.over V).over T) (J.over (Over.mk (T.hom ≫ f)).left)
    ((J.over U).over (Over.mk (T.hom ≫ f)))

@[no_expose]
instance (T : Over V) : (overMapSliceForward f T).IsCocontinuous ((J.over V).over T)
    ((J.over U).over (Over.mk (T.hom ≫ f))) := by
  rw [overMapSliceForward_eq f T]
  haveI : T.iteratedSliceForward.IsCocontinuous ((J.over V).over T) (J.over (Over.mk (T.hom ≫ f)).left) :=
    inferInstanceAs (T.iteratedSliceEquiv.functor.IsCocontinuous ((J.over V).over T) (J.over T.left))
  haveI : (Over.mk (T.hom ≫ f)).iteratedSliceBackward.IsCocontinuous (J.over (Over.mk (T.hom ≫ f)).left) ((J.over U).over (Over.mk (T.hom ≫ f))) :=
    inferInstance
  exact CategoryTheory.isCocontinuous_comp (G := T.iteratedSliceForward)
    (G' := (Over.mk (T.hom ≫ f)).iteratedSliceBackward) (J := ((J.over V).over T))
    (K := (J.over (Over.mk (T.hom ≫ f)).left)) (L := ((J.over U).over (Over.mk (T.hom ≫ f))))

@[no_expose]
instance (T : Over V) : (overMapSliceBackward f T).IsContinuous
    ((J.over U).over (Over.mk (T.hom ≫ f))) ((J.over V).over T) := by
  rw [overMapSliceBackward_eq f T]
  haveI : (Over.mk (T.hom ≫ f)).iteratedSliceForward.IsContinuous ((J.over U).over (Over.mk (T.hom ≫ f))) (J.over (Over.mk (T.hom ≫ f)).left) :=
    inferInstance
  haveI : T.iteratedSliceBackward.IsContinuous (J.over (Over.mk (T.hom ≫ f)).left) ((J.over V).over T) :=
    inferInstanceAs (T.iteratedSliceEquiv.inverse.IsContinuous (J.over T.left) ((J.over V).over T))
  exact CategoryTheory.Functor.isContinuous_comp _ _ ((J.over U).over (Over.mk (T.hom ≫ f))) (J.over (Over.mk (T.hom ≫ f)).left)
    ((J.over V).over T)

@[no_expose]
instance (T : Over V) : (overMapSliceBackward f T).IsCocontinuous
    ((J.over U).over (Over.mk (T.hom ≫ f))) ((J.over V).over T) := by
  rw [overMapSliceBackward_eq f T]
  haveI : (Over.mk (T.hom ≫ f)).iteratedSliceForward.IsCocontinuous ((J.over U).over (Over.mk (T.hom ≫ f))) (J.over (Over.mk (T.hom ≫ f)).left) :=
    inferInstance
  haveI : T.iteratedSliceBackward.IsCocontinuous (J.over (Over.mk (T.hom ≫ f)).left) ((J.over V).over T) :=
    inferInstanceAs (T.iteratedSliceEquiv.inverse.IsCocontinuous (J.over T.left) ((J.over V).over T))
  exact CategoryTheory.isCocontinuous_comp (G := (Over.mk (T.hom ≫ f)).iteratedSliceForward)
    (G' := T.iteratedSliceBackward) (J := ((J.over U).over (Over.mk (T.hom ≫ f))))
    (K := (J.over (Over.mk (T.hom ≫ f)).left)) (L := ((J.over V).over T))


/-- The groups of `(S A')` restricted to `C/V/T` are those of `A'` restricted to
the slice over `⟨T.hom ≫ f⟩`, transported along `overMapSliceForward`. -/
private def overmapEquiv (T : Over V) (Z : (Over (Over.mk T.hom))ᵒᵖ) :
    ((abelianSheafToGrpSheaf ((J.over V).over T)).obj
      (((J.overMapPullback AddCommGrpCat.{w} f).obj A').over T)).obj.obj Z ≃*
        ((abelianSheafToGrpSheaf ((J.over U).over (Over.mk (T.hom ≫ f)))).obj
          (A'.over (Over.mk (T.hom ≫ f)))).obj.obj
            (op ((overMapSliceForward f T).obj Z.unop)) :=
  (abelianSheafToGrpSheafObjEquiv (((J.overMapPullback AddCommGrpCat.{w} f).obj A').over T)
    Z).symm.trans
    (abelianSheafToGrpSheafObjEquiv (A'.over (Over.mk (T.hom ≫ f)))
      (op ((overMapSliceForward f T).obj Z.unop)))

private theorem overmapEquiv_apply (T : Over V) (Z : (Over (Over.mk T.hom))ᵒᵖ)
    (a : Multiplicative ((((J.overMapPullback AddCommGrpCat.{w} f).obj A').over T).obj.obj Z)) :
    overmapEquiv J f A' T Z
        (abelianSheafToGrpSheafObjEquiv (((J.overMapPullback AddCommGrpCat.{w} f).obj A').over T)
          Z a) =
      abelianSheafToGrpSheafObjEquiv (A'.over (Over.mk (T.hom ≫ f)))
        (op ((overMapSliceForward f T).obj Z.unop)) a := by
  change abelianSheafToGrpSheafObjEquiv (A'.over (Over.mk (T.hom ≫ f)))
      (op ((overMapSliceForward f T).obj Z.unop))
    ((abelianSheafToGrpSheafObjEquiv (((J.overMapPullback AddCommGrpCat.{w} f).obj A').over T)
      Z).symm
      (abelianSheafToGrpSheafObjEquiv (((J.overMapPullback AddCommGrpCat.{w} f).obj A').over T)
        Z a)) = _
  rw [MulEquiv.symm_apply_apply]

private theorem overmapEquiv_natural (T : Over V) {Z Z' : (Over (Over.mk T.hom))ᵒᵖ}
    (φ : Z ⟶ Z')
    (g : ((abelianSheafToGrpSheaf ((J.over V).over T)).obj
      (((J.overMapPullback AddCommGrpCat.{w} f).obj A').over T)).obj.obj Z) :
    overmapEquiv J f A' T Z'
        (((abelianSheafToGrpSheaf ((J.over V).over T)).obj
          (((J.overMapPullback AddCommGrpCat.{w} f).obj A').over T)).obj.map φ g) =
      ((abelianSheafToGrpSheaf ((J.over U).over (Over.mk (T.hom ≫ f)))).obj
        (A'.over (Over.mk (T.hom ≫ f)))).obj.map
          ((overMapSliceForward f T).map φ.unop).op (overmapEquiv J f A' T Z g) := by
  obtain ⟨a, rfl⟩ :=
    (abelianSheafToGrpSheafObjEquiv (((J.overMapPullback AddCommGrpCat.{w} f).obj A').over T)
      Z).surjective g
  rw [abelianSheafToGrpSheaf_map_abelianSheafToGrpSheafObjEquiv, overmapEquiv_apply,
    overmapEquiv_apply]
  exact (abelianSheafToGrpSheaf_map_abelianSheafToGrpSheafObjEquiv
    (A'.over (Over.mk (T.hom ≫ f))) ((overMapSliceForward f T).map φ.unop).op a).symm

/-- For `W` in `(C/U)/⟨T.hom ≫ f⟩`, the left side of its backward transport,
mapped along `f`, is its own left side. -/
private theorem bwdObjEq (T : Over V) (W : Over (Over.mk (T.hom ≫ f))) :
    (Over.map f).obj ((overMapSliceBackward f T).obj W).left = W.left := by
  show (Over.mk ((W.hom.left ≫ T.hom) ≫ f) : Over U) = Over.mk W.left.hom
  congr 1
  rw [Category.assoc]
  exact W.hom.w

/-- The groups of `A'` restricted to the slice over `⟨T.hom ≫ f⟩` are those of
`(S A')` restricted to `C/V/T`, transported along `overMapSliceBackward`, by
casting along `bwdObjEq`. -/
private def bwdEquivOverMap (T : Over V) (W : (Over (Over.mk (T.hom ≫ f)))ᵒᵖ) :
    ((abelianSheafToGrpSheaf ((J.over U).over (Over.mk (T.hom ≫ f)))).obj
      (A'.over (Over.mk (T.hom ≫ f)))).obj.obj W ≃*
        ((abelianSheafToGrpSheaf ((J.over V).over T)).obj
          (((J.overMapPullback AddCommGrpCat.{w} f).obj A').over T)).obj.obj
            (op ((overMapSliceBackward f T).obj W.unop)) :=
  (abelianSheafToGrpSheafObjEquiv (A'.over (Over.mk (T.hom ≫ f))) W).symm.trans
    ((@MulEquiv.cast (Over U) (fun Z : Over U => Multiplicative (A'.obj.obj (op Z))) _
      W.unop.left ((Over.map f).obj ((overMapSliceBackward f T).obj W.unop).left)
      (bwdObjEq f T W.unop).symm).trans
      (abelianSheafToGrpSheafObjEquiv (((J.overMapPullback AddCommGrpCat.{w} f).obj A').over T)
        (op ((overMapSliceBackward f T).obj W.unop))))

private theorem bwdEquivOverMap_apply (T : Over V) (W : (Over (Over.mk (T.hom ≫ f)))ᵒᵖ)
    (a : Multiplicative ((A'.over (Over.mk (T.hom ≫ f))).obj.obj W)) :
    bwdEquivOverMap J f A' T W
        (abelianSheafToGrpSheafObjEquiv (A'.over (Over.mk (T.hom ≫ f))) W a) =
      abelianSheafToGrpSheafObjEquiv (((J.overMapPullback AddCommGrpCat.{w} f).obj A').over T)
        (op ((overMapSliceBackward f T).obj W.unop))
        (cast (congrArg (fun Z : Over U => (A'.obj.obj (op Z) : Type w))
          (bwdObjEq f T W.unop).symm) a) := by
  show (abelianSheafToGrpSheafObjEquiv (((J.overMapPullback AddCommGrpCat.{w} f).obj A').over T)
      (op ((overMapSliceBackward f T).obj W.unop)))
    (cast (congrArg (fun Z : Over U => (A'.obj.obj (op Z) : Type w))
      (bwdObjEq f T W.unop).symm) a) =
    (abelianSheafToGrpSheafObjEquiv (((J.overMapPullback AddCommGrpCat.{w} f).obj A').over T)
      (op ((overMapSliceBackward f T).obj W.unop)))
    (cast (congrArg (fun Z : Over U => (A'.obj.obj (op Z) : Type w))
      (bwdObjEq f T W.unop).symm) a)
  rfl

private theorem bwdEquivOverMap_natural (T : Over V)
    {W W' : (Over (Over.mk (T.hom ≫ f)))ᵒᵖ} (φ : W ⟶ W')
    (g : ((abelianSheafToGrpSheaf ((J.over U).over (Over.mk (T.hom ≫ f)))).obj
      (A'.over (Over.mk (T.hom ≫ f)))).obj.obj W) :
    bwdEquivOverMap J f A' T W'
        (((abelianSheafToGrpSheaf ((J.over U).over (Over.mk (T.hom ≫ f)))).obj
          (A'.over (Over.mk (T.hom ≫ f)))).obj.map φ g) =
      ((abelianSheafToGrpSheaf ((J.over V).over T)).obj
        (((J.overMapPullback AddCommGrpCat.{w} f).obj A').over T)).obj.map
          ((overMapSliceBackward f T).map φ.unop).op (bwdEquivOverMap J f A' T W g) := by
  have hcast_map : ∀ {Z1 Z2 Y1 Y2 : Over U} (h : Z1 = Z2) (hY : Y1 = Y2)
      (θ : Y1 ⟶ Z1) (θ' : Y2 ⟶ Z2), θ ≫ eqToHom h = eqToHom hY ≫ θ' →
      ∀ s : A'.obj.obj (op Z1),
        A'.obj.map θ'.op (cast (congrArg (fun Z : Over U => (A'.obj.obj (op Z) : Type w)) h) s) =
          cast (congrArg (fun Z : Over U => (A'.obj.obj (op Z) : Type w)) hY)
            (A'.obj.map θ.op s) := by
    intro Z1 Z2 Y1 Y2 h hY θ θ' hθ s
    cases h; cases hY
    show A'.obj.map θ'.op s = A'.obj.map θ.op s
    congr 1
    simp at hθ
    exact congrArg (fun θ => ConcreteCategory.hom (A'.obj.map θ.op)) hθ.symm
  have eqToHom_self : ∀ {Y : C} (h : Y = Y), eqToHom h = 𝟙 Y := fun h => by cases h; rfl
  have eqToHom_left : ∀ {Z Z' : Over U} (h : Z = Z'),
      (eqToHom h).left = eqToHom (congrArg (fun Z => Z.left) h) := by
        intro Z Z' h; cases h; rfl
  obtain ⟨a, rfl⟩ :=
    (abelianSheafToGrpSheafObjEquiv (A'.over (Over.mk (T.hom ≫ f))) W).surjective g
  rw [abelianSheafToGrpSheaf_map_abelianSheafToGrpSheafObjEquiv, bwdEquivOverMap_apply,
    bwdEquivOverMap_apply, abelianSheafToGrpSheaf_map_abelianSheafToGrpSheafObjEquiv]
  congr 1
  show cast (congrArg (fun Z : Over U => (A'.obj.obj (op Z) : Type w)) (bwdObjEq f T W'.unop).symm)
        (A'.obj.map φ.unop.left.op a.toAdd) =
      A'.obj.map ((Over.map f).map ((overMapSliceBackward f T).map φ.unop).left).op
        (cast (congrArg (fun Z : Over U => (A'.obj.obj (op Z) : Type w)) (bwdObjEq f T W.unop).symm)
          a.toAdd)
  rw [hcast_map (bwdObjEq f T W.unop).symm (bwdObjEq f T W'.unop).symm φ.unop.left
    ((Over.map f).map ((overMapSliceBackward f T).map φ.unop).left) ?_ a.toAdd]
  apply CategoryTheory.Over.OverMorphism.ext
  simp only [CategoryTheory.Over.comp_left, eqToHom_left]
  rw [show eqToHom (congrArg (fun Z : Over U => Z.left) ((bwdObjEq f T W.unop).symm)) = 𝟙 _ from
      eqToHom_self _,
    show eqToHom (congrArg (fun Z : Over U => Z.left) ((bwdObjEq f T W'.unop).symm)) = 𝟙 _ from
      eqToHom_self _]
  simp [overMapSliceBackward]

/-- The fibre functor of the quotient stack overmap restriction at `T`:
`[B'/A'](⟨T.hom ≫ f⟩) ⥤ [S B'/S A'](T)`, transport along `overMapSliceForward`. -/
@[no_expose]
def overmapFunctor (T : Over V) :
    sliceQuotientObjects (J.over U) A' B' d' (Over.mk (T.hom ≫ f)) ⥤
      sliceQuotientObjects (J.over V) ((J.overMapPullback AddCommGrpCat.{w} f).obj A')
        ((J.overMapPullback AddCommGrpCat.{w} f).obj B')
        ((J.overMapPullback AddCommGrpCat.{w} f).map d') T where
  obj x :=
    { torsor := transportTorsor (overMapSliceForward f T) (overmapEquiv J f A' T)
        (overmapEquiv_natural J f A' T) x.torsor
      toB W p := x.toB ((overMapSliceForward f T).obj W) p
      toB_natural φ p := x.toB_natural ((overMapSliceForward f T).map φ) p
      equivariant W a p := by
        refine (congrArg (x.toB ((overMapSliceForward f T).obj W)) ?_).trans
          (x.equivariant ((overMapSliceForward f T).obj W) a p)
        exact (transportTorsor_smul (overMapSliceForward f T) (overmapEquiv J f A' T)
            (overmapEquiv_natural J f A' T) x.torsor (op W) _ p).trans
          (congrArg (fun g => @HSMul.hSMul _
            (x.torsor.sheaf.obj.obj (op ((overMapSliceForward f T).obj W))) _ instHSMul g p)
            (overmapEquiv_apply J f A' T (op W) _)) }
  map φ :=
    { toIso := transportIso (overMapSliceForward f T) (overmapEquiv J f A' T)
        (overmapEquiv_natural J f A' T) φ.toIso
      compatible W p := φ.compatible ((overMapSliceForward f T).obj W) p }
  map_id x := QuotientIso.ext (Iso.ext (Sheaf.Torsor.hom_ext
    (((overMapSliceForward f T).sheafPushforwardContinuous (Type w) ((J.over V).over T)
      ((J.over U).over (Over.mk (T.hom ≫ f)))).map_id x.torsor.sheaf)))
  map_comp φ ψ := QuotientIso.ext (Iso.ext (Sheaf.Torsor.hom_ext
    (((overMapSliceForward f T).sheafPushforwardContinuous (Type w) ((J.over V).over T)
      ((J.over U).over (Over.mk (T.hom ≫ f)))).map_comp φ.toIso.hom.hom ψ.toIso.hom.hom)))

/-- A section of an overmap-transported torsor over `W` is the same section of
the source torsor over the double slice. -/
@[no_expose]
def overmapSection (T : Over V)
    (x : sliceQuotientObjects (J.over U) A' B' d' (Over.mk (T.hom ≫ f)))
    (W : Over (Over.mk T.hom))
    (p : ((overmapFunctor J f A' B' d' T).obj x).torsor.sheaf.obj.obj (op W)) :
    x.torsor.sheaf.obj.obj (op ((overMapSliceForward f T).obj W)) :=
  p

/-- A section of the source torsor over the double slice is a section of the
overmap transport over `W`. -/
@[no_expose]
def overmapOfSection (T : Over V)
    (x : sliceQuotientObjects (J.over U) A' B' d' (Over.mk (T.hom ≫ f)))
    (W : Over (Over.mk T.hom))
    (p : x.torsor.sheaf.obj.obj (op ((overMapSliceForward f T).obj W))) :
    ((overmapFunctor J f A' B' d' T).obj x).torsor.sheaf.obj.obj (op W) :=
  p

theorem overmapSection_overmapOfSection (T : Over V)
    (x : sliceQuotientObjects (J.over U) A' B' d' (Over.mk (T.hom ≫ f)))
    (W : Over (Over.mk T.hom))
    (p : x.torsor.sheaf.obj.obj (op ((overMapSliceForward f T).obj W))) :
    overmapSection J f A' B' d' T x W (overmapOfSection J f A' B' d' T x W p) = p := by
  rfl

theorem overmapOfSection_overmapSection (T : Over V)
    (x : sliceQuotientObjects (J.over U) A' B' d' (Over.mk (T.hom ≫ f)))
    (W : Over (Over.mk T.hom))
    (p : ((overmapFunctor J f A' B' d' T).obj x).torsor.sheaf.obj.obj (op W)) :
    overmapOfSection J f A' B' d' T x W (overmapSection J f A' B' d' T x W p) = p := by
  rfl

theorem overmapOfSection_map (T : Over V)
    (x : sliceQuotientObjects (J.over U) A' B' d' (Over.mk (T.hom ≫ f)))
    {W W' : Over (Over.mk T.hom)} (φ : W' ⟶ W)
    (p : x.torsor.sheaf.obj.obj (op ((overMapSliceForward f T).obj W))) :
    ((overmapFunctor J f A' B' d' T).obj x).torsor.sheaf.obj.map φ.op
        (overmapOfSection J f A' B' d' T x W p) =
      overmapOfSection J f A' B' d' T x W'
        (x.torsor.sheaf.obj.map ((overMapSliceForward f T).map φ).op p) := by
  rfl

theorem overmapSection_map (T : Over V)
    (x : sliceQuotientObjects (J.over U) A' B' d' (Over.mk (T.hom ≫ f)))
    {W W' : Over (Over.mk T.hom)} (φ : W' ⟶ W)
    (p : ((overmapFunctor J f A' B' d' T).obj x).torsor.sheaf.obj.obj (op W)) :
    overmapSection J f A' B' d' T x W'
        (((overmapFunctor J f A' B' d' T).obj x).torsor.sheaf.obj.map φ.op p) =
      x.torsor.sheaf.obj.map ((overMapSliceForward f T).map φ).op
        (overmapSection J f A' B' d' T x W p) := by
  rfl

theorem overmapFunctor_map_app (T : Over V)
    {x y : sliceQuotientObjects (J.over U) A' B' d' (Over.mk (T.hom ≫ f))}
    (φ : x ⟶ y) (W : Over (Over.mk T.hom))
    (p : x.torsor.sheaf.obj.obj (op ((overMapSliceForward f T).obj W))) :
    ((overmapFunctor J f A' B' d' T).map φ).toIso.hom.hom.hom.app (op W)
        (overmapOfSection J f A' B' d' T x W p) =
      overmapOfSection J f A' B' d' T y W
        (φ.toIso.hom.hom.hom.app (op ((overMapSliceForward f T).obj W)) p) := by
  rfl

private noncomputable def trivialTransportIsoOverMap (T : Over V) :
    Sheaf.Torsor.trivial ((abelianSheafToGrpSheaf ((J.over V).over T)).obj
      (((J.overMapPullback AddCommGrpCat.{w} f).obj A').over T)) ≅
      transportTorsor (overMapSliceForward f T) (overmapEquiv J f A' T)
        (overmapEquiv_natural J f A' T)
        (Sheaf.Torsor.trivial ((abelianSheafToGrpSheaf ((J.over U).over (Over.mk (T.hom ≫ f)))).obj
          (A'.over (Over.mk (T.hom ≫ f))))) := by
  let Gs : Sheaf ((J.over U).over (Over.mk (T.hom ≫ f))) GrpCat.{w} :=
    (abelianSheafToGrpSheaf ((J.over U).over (Over.mk (T.hom ≫ f)))).obj
      (A'.over (Over.mk (T.hom ≫ f)))
  let Gt : Sheaf ((J.over V).over T) GrpCat.{w} :=
    (abelianSheafToGrpSheaf ((J.over V).over T)).obj
      (((J.overMapPullback AddCommGrpCat.{w} f).obj A').over T)
  let F := overMapSliceForward f T
  let trivSrc : Sheaf.Torsor Gs := Sheaf.Torsor.trivial Gs
  let trivMoved : Sheaf.Torsor Gt :=
    transportTorsor F (overmapEquiv J f A' T) (overmapEquiv_natural J f A' T) trivSrc
  let s : trivMoved.sheaf.obj.sections :=
    ⟨fun W => (1 : Gs.obj.obj (op (F.obj W.unop))),
      fun {W W'} a => map_one (Gs.obj.map (F.map a.unop).op).hom⟩
  exact asIso ((Sheaf.Torsor.trivialHomEquiv trivMoved).symm s)

set_option backward.isDefEq.respectTransparency false in
private theorem trivialTransportIsoOverMap_hom_app (T : Over V)
    (W : (Over (Over.mk T.hom))ᵒᵖ)
    (g : ((abelianSheafToGrpSheaf ((J.over V).over T)).obj
      (((J.overMapPullback AddCommGrpCat.{w} f).obj A').over T)).obj.obj W) :
    (trivialTransportIsoOverMap J f A' T).hom.hom.hom.app W g =
      overmapEquiv J f A' T W g := by
  let Gs : Sheaf ((J.over U).over (Over.mk (T.hom ≫ f))) GrpCat.{w} :=
    (abelianSheafToGrpSheaf ((J.over U).over (Over.mk (T.hom ≫ f)))).obj
      (A'.over (Over.mk (T.hom ≫ f)))
  let Gt : Sheaf ((J.over V).over T) GrpCat.{w} :=
    (abelianSheafToGrpSheaf ((J.over V).over T)).obj
      (((J.overMapPullback AddCommGrpCat.{w} f).obj A').over T)
  let F := overMapSliceForward f T
  let trivSrc : Sheaf.Torsor Gs := Sheaf.Torsor.trivial Gs
  let trivMoved : Sheaf.Torsor Gt :=
    transportTorsor F (overmapEquiv J f A' T) (overmapEquiv_natural J f A' T) trivSrc
  let s : trivMoved.sheaf.obj.sections :=
    ⟨fun W => (1 : Gs.obj.obj (op (F.obj W.unop))),
      fun {W W'} a => map_one (Gs.obj.map (F.map a.unop).op).hom⟩
  change ((Sheaf.Torsor.trivialHomEquiv trivMoved).symm s).hom.hom.app W g = _
  rw [Sheaf.Torsor.trivialHomEquiv_symm_apply_hom_app]
  refine (transportTorsor_smul F (overmapEquiv J f A' T) (overmapEquiv_natural J f A' T)
    trivSrc W g (s.val W)).trans ?_
  rw [Sheaf.Torsor.trivial_smul]
  exact mul_one (overmapEquiv J f A' T W g)

private noncomputable def overmapTrivialTorsorIso (T : Over V)
    (x : sliceQuotientObjects (J.over U) A' B' d' (Over.mk (T.hom ≫ f)))
    (e : QuotientObject.Trivialization (J.over U) A' B' d' (Over.mk (T.hom ≫ f)) x 0) :
    transportTorsor (overMapSliceForward f T) (overmapEquiv J f A' T)
        (overmapEquiv_natural J f A' T)
        (Sheaf.Torsor.trivial ((abelianSheafToGrpSheaf ((J.over U).over (Over.mk (T.hom ≫ f)))).obj
          (A'.over (Over.mk (T.hom ≫ f))))) ≅
      ((overmapFunctor J f A' B' d' T).obj x).torsor :=
  transportIso (overMapSliceForward f T) (overmapEquiv J f A' T)
    (overmapEquiv_natural J f A' T) e.iso

private theorem overmapTrivialTorsorIso_hom_app (T : Over V)
    (x : sliceQuotientObjects (J.over U) A' B' d' (Over.mk (T.hom ≫ f)))
    (e : QuotientObject.Trivialization (J.over U) A' B' d' (Over.mk (T.hom ≫ f)) x 0)
    (W : Over (Over.mk T.hom))
    (p : (Sheaf.Torsor.trivial ((abelianSheafToGrpSheaf ((J.over U).over (Over.mk (T.hom ≫ f)))).obj
      (A'.over (Over.mk (T.hom ≫ f))))).sheaf.obj.obj
        (op ((overMapSliceForward f T).obj W))) :
    (overmapTrivialTorsorIso J f A' B' d' T x e).hom.hom.hom.app (op W) p =
      e.iso.hom.hom.hom.app (op ((overMapSliceForward f T).obj W)) p := by
  exact transportIso_hom_app (overMapSliceForward f T) (overmapEquiv J f A' T)
    (overmapEquiv_natural J f A' T) e.iso (op W) p

private noncomputable def overmapTrivializationIso (T : Over V)
    (x : sliceQuotientObjects (J.over U) A' B' d' (Over.mk (T.hom ≫ f)))
    (e : QuotientObject.Trivialization (J.over U) A' B' d' (Over.mk (T.hom ≫ f)) x 0) :
    Sheaf.Torsor.trivial ((abelianSheafToGrpSheaf ((J.over V).over T)).obj
      (((J.overMapPullback AddCommGrpCat.{w} f).obj A').over T)) ≅
      ((overmapFunctor J f A' B' d' T).obj x).torsor :=
  trivialTransportIsoOverMap J f A' T ≪≫ overmapTrivialTorsorIso J f A' B' d' T x e

set_option backward.isDefEq.respectTransparency false in
private theorem overmapTrivializationIso_hom_apply (T : Over V)
    (x : sliceQuotientObjects (J.over U) A' B' d' (Over.mk (T.hom ≫ f)))
    (e : QuotientObject.Trivialization (J.over U) A' B' d' (Over.mk (T.hom ≫ f)) x 0)
    (W : Over (Over.mk T.hom))
    (c : (((J.overMapPullback AddCommGrpCat.{w} f).obj A').over T).obj.obj (op W)) :
    (overmapTrivializationIso J f A' B' d' T x e).hom.hom.hom.app (op W)
        (abelianSheafToGrpSheafObjEquiv (((J.overMapPullback AddCommGrpCat.{w} f).obj A').over T)
          (op W) (Multiplicative.ofAdd c)) =
      overmapOfSection J f A' B' d' T x W
        (e.iso.hom.hom.hom.app (op ((overMapSliceForward f T).obj W))
          (abelianSheafToGrpSheafObjEquiv (A'.over (Over.mk (T.hom ≫ f)))
            (op ((overMapSliceForward f T).obj W)) (Multiplicative.ofAdd c))) := by
  change (overmapTrivialTorsorIso J f A' B' d' T x e).hom.hom.hom.app (op W)
      ((trivialTransportIsoOverMap J f A' T).hom.hom.hom.app (op W)
        (abelianSheafToGrpSheafObjEquiv (((J.overMapPullback AddCommGrpCat.{w} f).obj A').over T)
          (op W) (Multiplicative.ofAdd c))) = _
  rw [trivialTransportIsoOverMap_hom_app, overmapEquiv_apply, overmapTrivialTorsorIso_hom_app]
  rfl

set_option backward.isDefEq.respectTransparency false in
@[no_expose]
noncomputable def overmapTrivialization (T : Over V)
    (x : sliceQuotientObjects (J.over U) A' B' d' (Over.mk (T.hom ≫ f)))
    (e : QuotientObject.Trivialization (J.over U) A' B' d' (Over.mk (T.hom ≫ f)) x 0) :
    QuotientObject.Trivialization (J.over V) ((J.overMapPullback AddCommGrpCat.{w} f).obj A')
      ((J.overMapPullback AddCommGrpCat.{w} f).obj B')
      ((J.overMapPullback AddCommGrpCat.{w} f).map d') T
      ((overmapFunctor J f A' B' d' T).obj x) 0 :=
  ⟨overmapTrivializationIso J f A' B' d' T x e, by
    intro W c
    change x.toB ((overMapSliceForward f T).obj W)
        ((overmapTrivializationIso J f A' B' d' T x e).hom.hom.hom.app (op W)
          (abelianSheafToGrpSheafObjEquiv (((J.overMapPullback AddCommGrpCat.{w} f).obj A').over T)
            (op W) (Multiplicative.ofAdd c))) = _
    rw [overmapTrivializationIso_hom_apply]
    simp only [overmapOfSection]
    rw [e.toB_eq]
    simp only [map_zero]
    rfl⟩

private def bwdFunctorOverMap (T : Over V) :
    sliceQuotientObjects (J.over V) ((J.overMapPullback AddCommGrpCat.{w} f).obj A')
        ((J.overMapPullback AddCommGrpCat.{w} f).obj B')
        ((J.overMapPullback AddCommGrpCat.{w} f).map d') T ⥤
      sliceQuotientObjects (J.over U) A' B' d' (Over.mk (T.hom ≫ f)) where
  obj x :=
    { torsor := transportTorsor (overMapSliceBackward f T) (bwdEquivOverMap J f A' T)
        (bwdEquivOverMap_natural J f A' T) x.torsor
      toB W p := cast (congrArg (fun Z : Over U => (B'.obj.obj (op Z) : Type w)) (bwdObjEq f T W))
        (x.toB ((overMapSliceBackward f T).obj W) p)
      toB_natural φ p := by
        have hcast_map : ∀ {Z1 Z2 Y1 Y2 : Over U} (h : Z1 = Z2) (hY : Y1 = Y2)
            (θ : Y1 ⟶ Z1) (θ' : Y2 ⟶ Z2), θ ≫ eqToHom h = eqToHom hY ≫ θ' →
            ∀ s : B'.obj.obj (op Z1),
              B'.obj.map θ'.op (cast (congrArg (fun Z : Over U => (B'.obj.obj (op Z) : Type w)) h) s) =
                cast (congrArg (fun Z : Over U => (B'.obj.obj (op Z) : Type w)) hY)
                  (B'.obj.map θ.op s) := by
          intro Z1 Z2 Y1 Y2 h hY θ θ' hθ s
          cases h; cases hY
          show B'.obj.map θ'.op s = B'.obj.map θ.op s
          congr 1
          simp at hθ
          exact congrArg (fun θ => ConcreteCategory.hom (B'.obj.map θ.op)) hθ.symm
        have eqToHom_self : ∀ {Y : C} (h : Y = Y), eqToHom h = 𝟙 Y := fun h => by cases h; rfl
        have eqToHom_left : ∀ {Z Z' : Over U} (h : Z = Z'),
            (eqToHom h).left = eqToHom (congrArg (fun Z => Z.left) h) := by
              intro Z Z' h; cases h; rfl
        show B'.obj.map φ.left.op
            (cast (congrArg (fun Z : Over U => (B'.obj.obj (op Z) : Type w)) (bwdObjEq f T _))
              (x.toB ((overMapSliceBackward f T).obj _) p)) =
          cast (congrArg (fun Z : Over U => (B'.obj.obj (op Z) : Type w)) (bwdObjEq f T _))
            (x.toB ((overMapSliceBackward f T).obj _)
              (x.torsor.sheaf.obj.map ((overMapSliceBackward f T).map φ).op p))
        have hθ : ((Over.map f).map ((overMapSliceBackward f T).map φ).left) ≫
            eqToHom (bwdObjEq f T _) = eqToHom (bwdObjEq f T _) ≫ φ.left := by
          apply CategoryTheory.Over.OverMorphism.ext
          simp only [CategoryTheory.Over.comp_left, eqToHom_left]
          rw [show eqToHom (congrArg (fun Z : Over U => Z.left) (bwdObjEq f T _)) = 𝟙 _ from
              eqToHom_self _,
            show eqToHom (congrArg (fun Z : Over U => Z.left) (bwdObjEq f T _)) = 𝟙 _ from
            eqToHom_self _]
          erw [Category.comp_id, Category.id_comp]
          rfl
        exact (hcast_map (bwdObjEq f T _) (bwdObjEq f T _)
          ((Over.map f).map ((overMapSliceBackward f T).map φ).left) φ.left hθ
          (x.toB ((overMapSliceBackward f T).obj _) p)).trans
          (congrArg _ (x.toB_natural ((overMapSliceBackward f T).map φ) p))
      equivariant W a p := by
        have hcast_add : ∀ {Z Z' : Over U} (h : Z = Z') (s t : B'.obj.obj (op Z)),
            cast (congrArg (fun Z : Over U => (B'.obj.obj (op Z) : Type w)) h) (s + t) =
              cast (congrArg (fun Z : Over U => (B'.obj.obj (op Z) : Type w)) h) s +
                cast (congrArg (fun Z : Over U => (B'.obj.obj (op Z) : Type w)) h) t := by
          intro Z Z' h s t; cases h; rfl
        have hcast_id : ∀ {α : Type*} (h : α = α) (s : α), cast h s = s :=
          fun h s => by cases h; rfl
        have hcast_trans : ∀ {α β γ : Type w} (h1 : α = β) (h2 : β = γ) (s : α),
            cast h2 (cast h1 s) = cast (h1.trans h2) s := by
          intro α β γ h1 h2 s
          cases h1; cases h2; rfl
        have hcast_natural : ∀ {Z Z' : Over U} (h : Z = Z') (s : A'.obj.obj (op Z)),
            d'.hom.app (op Z') (cast (congrArg (fun Z : Over U => (A'.obj.obj (op Z) : Type w)) h) s) =
              cast (congrArg (fun Z : Over U => (B'.obj.obj (op Z) : Type w)) h)
                (d'.hom.app (op Z) s) := by
          intro Z Z' h s; cases h; rfl
        have hsmul : (abelianSheafToGrpSheafObjEquiv (A'.over (Over.mk (T.hom ≫ f))) (op W)
              (Multiplicative.ofAdd a) • p) =
            @HSMul.hSMul _ (x.torsor.sheaf.obj.obj (op ((overMapSliceBackward f T).obj W)))
              _ instHSMul
              (abelianSheafToGrpSheafObjEquiv (((J.overMapPullback AddCommGrpCat.{w} f).obj A').over T)
              (op ((overMapSliceBackward f T).obj W))
              (cast (congrArg (fun Z : Over U => (A'.obj.obj (op Z) : Type w))
                (bwdObjEq f T W).symm) (Multiplicative.ofAdd a))) p :=
          (transportTorsor_smul (overMapSliceBackward f T) (bwdEquivOverMap J f A' T)
            (bwdEquivOverMap_natural J f A' T) x.torsor (op W) _ p).trans
            (congrArg (fun g => @HSMul.hSMul _
              (x.torsor.sheaf.obj.obj (op ((overMapSliceBackward f T).obj W))) _ instHSMul g p)
              (bwdEquivOverMap_apply J f A' T (op W) (Multiplicative.ofAdd a)))
        show cast (congrArg (fun Z : Over U => (B'.obj.obj (op Z) : Type w)) (bwdObjEq f T W))
            (x.toB ((overMapSliceBackward f T).obj W)
              (abelianSheafToGrpSheafObjEquiv (A'.over (Over.mk (T.hom ≫ f))) (op W)
                (Multiplicative.ofAdd a) • p)) = _
        refine (congrArg (fun s => cast (congrArg (fun Z : Over U => (B'.obj.obj (op Z) : Type w))
          (bwdObjEq f T W)) (x.toB ((overMapSliceBackward f T).obj W) s)) hsmul).trans ?_
        refine (congrArg (cast (congrArg (fun Z : Over U => (B'.obj.obj (op Z) : Type w))
          (bwdObjEq f T W))) (x.equivariant ((overMapSliceBackward f T).obj W)
            (cast (congrArg (fun Z : Over U => (A'.obj.obj (op Z) : Type w))
              (bwdObjEq f T W).symm) a) p)).trans ?_
        refine (hcast_add (bwdObjEq f T W)
          (d'.hom.app (op ((Over.map f).obj ((overMapSliceBackward f T).obj W).left))
            (cast (congrArg (fun Z : Over U => (A'.obj.obj (op Z) : Type w))
              (bwdObjEq f T W).symm) a))
          (x.toB ((overMapSliceBackward f T).obj W) p)).trans ?_
        simp [hcast_natural (bwdObjEq f T W).symm a, hcast_trans, hcast_id]
        rfl }
  map {x y} φ :=
    { toIso := transportIso (overMapSliceBackward f T) (bwdEquivOverMap J f A' T)
        (bwdEquivOverMap_natural J f A' T) φ.toIso
      compatible W p := by
        show cast (congrArg (fun Z : Over U => (B'.obj.obj (op Z) : Type w)) (bwdObjEq f T W))
            (y.toB ((overMapSliceBackward f T).obj W)
              ((transportIso (overMapSliceBackward f T) (bwdEquivOverMap J f A' T)
                (bwdEquivOverMap_natural J f A' T) φ.toIso).hom.hom.hom.app (op W) p)) =
          cast (congrArg (fun Z : Over U => (B'.obj.obj (op Z) : Type w)) (bwdObjEq f T W))
            (x.toB ((overMapSliceBackward f T).obj W) p)
        exact (congrArg (fun s => cast (congrArg (fun Z : Over U => (B'.obj.obj (op Z) : Type w))
            (bwdObjEq f T W)) (y.toB ((overMapSliceBackward f T).obj W) s))
          (transportIso_hom_app (overMapSliceBackward f T) (bwdEquivOverMap J f A' T)
            (bwdEquivOverMap_natural J f A' T) φ.toIso (op W) p)).trans
          (congrArg _ (φ.compatible ((overMapSliceBackward f T).obj W) p)) }
  map_id x := QuotientIso.ext (Iso.ext (Sheaf.Torsor.hom_ext
    (((overMapSliceBackward f T).sheafPushforwardContinuous (Type w)
      ((J.over U).over (Over.mk (T.hom ≫ f))) ((J.over V).over T)).map_id x.torsor.sheaf)))
  map_comp φ ψ := QuotientIso.ext (Iso.ext (Sheaf.Torsor.hom_ext
    (((overMapSliceBackward f T).sheafPushforwardContinuous (Type w)
      ((J.over U).over (Over.mk (T.hom ≫ f))) ((J.over V).over T)).map_comp
        φ.toIso.hom.hom ψ.toIso.hom.hom)))

/-- The counit iso `overMapSliceBackward ⋙ overMapSliceForward ≅ 𝟭` on
`(C/U)/⟨T.hom ≫ f⟩`, from `overMapSliceEquiv`. -/
private noncomputable def overmapCounitIso (T : Over V) :
    overMapSliceBackward f T ⋙ overMapSliceForward f T ≅ 𝟭 _ :=
  (overMapSliceEquiv f T).counitIso

/-- The unit iso `overMapSliceForward ⋙ overMapSliceBackward ≅ 𝟭` on `(C/V)/T`,
from `overMapSliceEquiv`. -/
private noncomputable def overmapUnitIso (T : Over V) :
    overMapSliceForward f T ⋙ overMapSliceBackward f T ≅ 𝟭 _ :=
  (overMapSliceEquiv f T).unitIso.symm

/-- `bwd ∘ fwd ≅ 𝟭` for the overmap transport at `T`, from the counit of
`overMapSliceEquiv`. -/
private noncomputable def fwdBwdIsoOverMap (T : Over V) :
    overmapFunctor J f A' B' d' T ⋙ bwdFunctorOverMap.{w, v, u, w} J f A' B' d' T ≅ 𝟭 _ :=
  NatIso.ofComponents
    (fun x => asIso (X := (overmapFunctor J f A' B' d' T ⋙ bwdFunctorOverMap.{w, v, u, w} J f A' B' d' T).obj x)
        (Y := x)
      { toIso := asIso (X := ((overmapFunctor J f A' B' d' T ⋙
            bwdFunctorOverMap.{w, v, u, w} J f A' B' d' T).obj x).torsor)
          (Y := x.torsor)
          ⟨((Functor.sheafPushforwardContinuousComp' (overmapCounitIso f T)
            (Type w) ((J.over U).over (Over.mk (T.hom ≫ f))) ((J.over V).over T)
              ((J.over U).over (Over.mk (T.hom ≫ f)))).app
              x.torsor.sheaf).hom, fun W g p => by
            have hcast_map : ∀ {Z Z' : Over U} (h : Z = Z') (s : A'.obj.obj (op Z)) {Y : Over U}
                (θ : Y ⟶ Z'),
                A'.obj.map θ.op (cast (congrArg (fun Z : Over U => (A'.obj.obj (op Z) : Type w)) h) s) =
                  A'.obj.map (θ ≫ eqToHom h.symm).op s := by
              intro Z Z' h s Y θ
              cases h
              simp
            have eqToHom_left : ∀ {Z Z' : Over U} (h : Z = Z'),
                (eqToHom h).left = eqToHom (congrArg (fun Z => Z.left) h) := by
                  intro Z Z' h; cases h; rfl
            have eqToHom_self : ∀ {Y : C} (h : Y = Y), eqToHom h = 𝟙 Y := fun h => by cases h; rfl
            obtain ⟨a, rfl⟩ :=
              (abelianSheafToGrpSheafObjEquiv (A'.over (Over.mk (T.hom ≫ f))) W).surjective g
            change x.torsor.sheaf.obj.map ((overmapCounitIso f T).inv.app W.unop).op
              (@HSMul.hSMul _ (x.torsor.sheaf.obj.obj
                (op ((overMapSliceForward f T).obj ((overMapSliceBackward f T).obj W.unop))))
                _ instHSMul
                (overmapEquiv J f A' T (op ((overMapSliceBackward f T).obj W.unop))
                (bwdEquivOverMap J f A' T W
                  (abelianSheafToGrpSheafObjEquiv (A'.over (Over.mk (T.hom ≫ f))) W a))) p) = _
            refine (x.torsor.map_smul ((overmapCounitIso f T).inv.app W.unop).op _ p).trans ?_
            have hw : overmapEquiv J f A' T (op ((overMapSliceBackward f T).obj W.unop))
                  (bwdEquivOverMap J f A' T W (abelianSheafToGrpSheafObjEquiv (A'.over (Over.mk (T.hom ≫ f))) W a)) =
                abelianSheafToGrpSheafObjEquiv (A'.over (Over.mk (T.hom ≫ f)))
                  (op ((overMapSliceForward f T).obj ((overMapSliceBackward f T).obj W.unop)))
                  (cast (congrArg (fun Z : Over U => (A'.obj.obj (op Z) : Type w))
                    (bwdObjEq f T W.unop).symm) a) :=
              (congrArg (overmapEquiv J f A' T (op ((overMapSliceBackward f T).obj W.unop)))
                (bwdEquivOverMap_apply J f A' T W a)).trans
                (overmapEquiv_apply J f A' T (op ((overMapSliceBackward f T).obj W.unop))
                  (cast (congrArg (fun Z : Over U => (A'.obj.obj (op Z) : Type w))
                    (bwdObjEq f T W.unop).symm) a))
            rw [hw]
            refine (congrArg (fun g => g • (x.torsor.sheaf.obj.map
              ((overmapCounitIso f T).inv.app W.unop).op p))
              (abelianSheafToGrpSheaf_map_abelianSheafToGrpSheafObjEquiv _ _ _)).trans ?_
            congr 2
            change A'.obj.map ((overmapCounitIso f T).inv.app W.unop).left.op
              (cast (congrArg (fun Z : Over U => (A'.obj.obj (op Z) : Type w))
                (bwdObjEq f T W.unop).symm) a.toAdd) = a.toAdd
            have hmorph : ((overmapCounitIso f T).inv.app W.unop).left ≫
                eqToHom ((bwdObjEq f T W.unop).symm).symm = 𝟙 _ := by
              apply CategoryTheory.Over.OverMorphism.ext
              calc Over.Hom.left (((overmapCounitIso f T).inv.app W.unop).left ≫
                    eqToHom ((bwdObjEq f T W.unop).symm).symm)
                  = 𝟙 _ ≫ 𝟙 _ := congrArg₂ (· ≫ ·) rfl ((eqToHom_left _).trans (eqToHom_self _))
                _ = 𝟙 _ := Category.comp_id _
            refine (hcast_map (bwdObjEq f T W.unop).symm a.toAdd
              ((overmapCounitIso f T).inv.app W.unop).left).trans ?_
            refine (congrArg (fun φ => (ConcreteCategory.hom (A'.obj.map φ.op)) a.toAdd)
              hmorph).trans ?_
            simp
            exact rfl⟩
        compatible := fun W p => by
          have hcast : ∀ {Z Z' : Over U} (h : Z = Z') (s : B'.obj.obj (op Z)),
              cast (congrArg (fun Z : Over U => (B'.obj.obj (op Z) : Type w)) h) s =
                B'.obj.map (eqToHom h.symm).op s := by
            intro Z Z' h s; cases h; simp
          have eqToHom_self : ∀ {Y : C} (h : Y = Y), eqToHom h = 𝟙 Y := fun h => by cases h; rfl
          have eqToHom_left : ∀ {Z Z' : Over U} (h : Z = Z'),
              (eqToHom h).left = eqToHom (congrArg (fun Z => Z.left) h) := by
                intro Z Z' h; cases h; rfl
          show x.toB W (x.torsor.sheaf.obj.map ((overmapCounitIso f T).inv.app W).op p) =
            cast (congrArg (fun Z : Over U => (B'.obj.obj (op Z) : Type w)) (bwdObjEq f T W))
              (x.toB ((overMapSliceForward f T).obj ((overMapSliceBackward f T).obj W)) p)
          refine (x.toB_natural ((overmapCounitIso f T).inv.app W) p).symm.trans ?_
          erw [hcast]
          change B'.obj.map ((overmapCounitIso f T).inv.app W).left.op
            (x.toB ((overMapSliceForward f T).obj ((overMapSliceBackward f T).obj W)) p) = _
          congr 1
          congr 1
          congr 1
          congr 1
          apply CategoryTheory.Over.OverMorphism.ext
          convert (eqToHom_refl ((overMapSliceBackward f T).obj W).left.left
            ((congrArg (fun Z : Over U => Z.left) (bwdObjEq f T W) :
              CategoryTheory.Comma.left ((Over.map f).obj ((overMapSliceBackward f T).obj W).left) =
                W.left.left))).symm.trans
            (eqToHom_left (bwdObjEq f T W)).symm using 1
          have hθ : ((overmapCounitIso f T).inv.app W).left.left =
              𝟙 (CategoryTheory.Comma.left
                ((Over.map f).obj ((overMapSliceBackward f T).obj W).left)) := rfl
          constructor
          · intro h
            rw [hθ] at h
            convert h using 2
            constructor
            · intro h'
              exact (show (𝟙 ((overMapSliceBackward f T).obj W).left.left) = (𝟙 (CategoryTheory.Comma.left ((Over.map f).obj ((overMapSliceBackward f T).obj W).left))) from rfl).symm.trans (h'.trans (by rw [eqToHom_left, eqToHom_left]; exact rfl))
            · intro h'
              exact (show (𝟙 ((overMapSliceBackward f T).obj W).left.left) = (𝟙 (CategoryTheory.Comma.left ((Over.map f).obj ((overMapSliceBackward f T).obj W).left))) from rfl).trans (h'.trans (by rw [eqToHom_left, eqToHom_left]; exact rfl))
          · intro h
            rw [hθ]
            convert h using 2
            constructor
            · intro h'
              exact (show (𝟙 ((overMapSliceBackward f T).obj W).left.left) = (𝟙 (CategoryTheory.Comma.left ((Over.map f).obj ((overMapSliceBackward f T).obj W).left))) from rfl).symm.trans (h'.trans (by rw [eqToHom_left, eqToHom_left]; exact rfl))
            · intro h'
              exact (show (𝟙 ((overMapSliceBackward f T).obj W).left.left) = (𝟙 (CategoryTheory.Comma.left ((Over.map f).obj ((overMapSliceBackward f T).obj W).left))) from rfl).trans (h'.trans (by rw [eqToHom_left, eqToHom_left]; exact rfl))
          show (Over.mk ((W.hom.left ≫ T.hom) ≫ f) : Over U) = Over.mk W.left.hom
          congr 1
          rw [Category.assoc]
          exact W.hom.w })
    (fun φ => QuotientIso.ext (Iso.ext (Sheaf.Torsor.hom_ext (by
      ext W p
      exact (φ.toIso.hom.hom.hom.naturality_apply
        ((overmapCounitIso f T).inv.app W.unop).op p).symm))))

/-- `fwd ∘ bwd ≅ 𝟭` for the overmap transport at `T`, from the unit of
`overMapSliceEquiv`. -/
private noncomputable def bwdFwdIsoOverMap (T : Over V) :
    bwdFunctorOverMap.{w, v, u, w} J f A' B' d' T ⋙ overmapFunctor J f A' B' d' T ≅ 𝟭 _ :=
  NatIso.ofComponents
    (fun x => asIso (X := (bwdFunctorOverMap.{w, v, u, w} J f A' B' d' T ⋙ overmapFunctor J f A' B' d' T).obj x)
        (Y := x)
      { toIso := asIso (X := ((bwdFunctorOverMap.{w, v, u, w} J f A' B' d' T ⋙
            overmapFunctor J f A' B' d' T).obj x).torsor)
          (Y := x.torsor)
          ⟨((Functor.sheafPushforwardContinuousComp' (overmapUnitIso f T)
            (Type w) ((J.over V).over T) ((J.over U).over (Over.mk (T.hom ≫ f)))
              ((J.over V).over T)).app
              x.torsor.sheaf).hom, fun W g p => by
            have hcast : ∀ {Z Z' : Over U} (h : Z = Z') (s : A'.obj.obj (op Z)),
                cast (congrArg (fun Z : Over U => (A'.obj.obj (op Z) : Type w)) h) s =
                  A'.obj.map (eqToHom h.symm).op s := by
              intro Z Z' h s; cases h; simp
            have hcast_id : ∀ {α : Type*} (h : α = α) (s : α), cast h s = s :=
              fun h s => by cases h; rfl
            have hcast_trans : ∀ {α β γ : Type w} (h1 : α = β) (h2 : β = γ) (s : α),
                cast h2 (cast h1 s) = cast (h1.trans h2) s := by
              intro α β γ h1 h2 s
              cases h1; cases h2; rfl
            have hcast_map : ∀ {Z1 Z2 Y1 Y2 : Over U} (h : Z1 = Z2) (hY : Y1 = Y2)
                (θ : Y1 ⟶ Z1) (θ' : Y2 ⟶ Z2), θ ≫ eqToHom h = eqToHom hY ≫ θ' →
                ∀ s : A'.obj.obj (op Z1),
                  A'.obj.map θ'.op (cast (congrArg (fun Z : Over U => (A'.obj.obj (op Z) : Type w)) h) s) =
                    cast (congrArg (fun Z : Over U => (A'.obj.obj (op Z) : Type w)) hY)
                      (A'.obj.map θ.op s) := by
              intro Z1 Z2 Y1 Y2 h hY θ θ' hθ s
              cases h; cases hY
              show A'.obj.map θ'.op s = A'.obj.map θ.op s
              congr 1
              simp at hθ
              exact congrArg (fun θ => ConcreteCategory.hom (A'.obj.map θ.op)) hθ.symm
            have eqToHom_self : ∀ {Y : C} (h : Y = Y), eqToHom h = 𝟙 Y := fun h => by cases h; rfl
            have eqToHom_left : ∀ {Z Z' : Over U} (h : Z = Z'),
                (eqToHom h).left = eqToHom (congrArg (fun Z => Z.left) h) := by
                  intro Z Z' h; cases h; rfl
            obtain ⟨a, rfl⟩ :=
              (abelianSheafToGrpSheafObjEquiv
                (((J.overMapPullback AddCommGrpCat.{w} f).obj A').over T) W).surjective g
            change x.torsor.sheaf.obj.map ((overmapUnitIso f T).inv.app W.unop).op
              (@HSMul.hSMul _ (x.torsor.sheaf.obj.obj
                (op ((overMapSliceBackward f T).obj ((overMapSliceForward f T).obj W.unop))))
                _ instHSMul
                (bwdEquivOverMap J f A' T (op ((overMapSliceForward f T).obj W.unop))
                (overmapEquiv J f A' T W
                  (abelianSheafToGrpSheafObjEquiv
                    (((J.overMapPullback AddCommGrpCat.{w} f).obj A').over T) W a))) p) = _
            refine (x.torsor.map_smul ((overmapUnitIso f T).inv.app W.unop).op _ p).trans ?_
            have hw : bwdEquivOverMap J f A' T (op ((overMapSliceForward f T).obj W.unop))
                  (overmapEquiv J f A' T W (abelianSheafToGrpSheafObjEquiv
                    (((J.overMapPullback AddCommGrpCat.{w} f).obj A').over T) W a)) =
                abelianSheafToGrpSheafObjEquiv (((J.overMapPullback AddCommGrpCat.{w} f).obj A').over T)
                  (op ((overMapSliceBackward f T).obj ((overMapSliceForward f T).obj W.unop)))
                  (cast (congrArg (fun Z : Over U => (A'.obj.obj (op Z) : Type w))
                    (bwdObjEq f T ((overMapSliceForward f T).obj W.unop)).symm) a) :=
              (congrArg (bwdEquivOverMap J f A' T (op ((overMapSliceForward f T).obj W.unop)))
                (overmapEquiv_apply J f A' T W a)).trans
                (bwdEquivOverMap_apply J f A' T (op ((overMapSliceForward f T).obj W.unop)) a)
            rw [hw]
            erw [abelianSheafToGrpSheaf_map_abelianSheafToGrpSheafObjEquiv]
            congr 2
            change A'.obj.map ((Over.map f).map ((overmapUnitIso f T).inv.app W.unop).left).op
              (cast (congrArg (fun Z : Over U => (A'.obj.obj (op Z) : Type w))
                (bwdObjEq f T ((overMapSliceForward f T).obj W.unop)).symm) a.toAdd) = a.toAdd
            have hΨK : ((overMapSliceBackward f T).obj ((overMapSliceForward f T).obj W.unop)).left =
                W.unop.left := by
              show (Over.mk (W.unop.hom.left ≫ T.hom) : Over V) = Over.mk W.unop.left.hom
              congr 1
              exact W.unop.hom.w
            have hθ : eqToHom (bwdObjEq f T ((overMapSliceForward f T).obj W.unop)) ≫
                eqToHom ((bwdObjEq f T ((overMapSliceForward f T).obj W.unop)).symm) =
              eqToHom (bwdObjEq f T ((overMapSliceForward f T).obj W.unop)) ≫
                ((Over.map f).map ((overmapUnitIso f T).inv.app W.unop).left) := by
              congr 1
              try apply heq_of_eq
              apply CategoryTheory.Over.OverMorphism.ext
              exact (eqToHom_left _).trans (eqToHom_self _)
            refine (hcast_map (bwdObjEq f T ((overMapSliceForward f T).obj W.unop)).symm (bwdObjEq f T ((overMapSliceForward f T).obj W.unop)) (eqToHom (bwdObjEq f T ((overMapSliceForward f T).obj W.unop)))
              ((Over.map f).map ((overmapUnitIso f T).inv.app W.unop).left) hθ a.toAdd).trans ?_
            rw [hcast (bwdObjEq f T ((overMapSliceForward f T).obj W.unop))]
            have hcomp : ∀ {Z1 Z2 : Over U} (h : Z1 = Z2) (s : A'.obj.obj (op Z2)),
                A'.obj.map (eqToHom h.symm).op (A'.obj.map (eqToHom h).op s) = s := by
              intro Z1 Z2 h s
              cases h
              simp
            exact hcomp (bwdObjEq f T ((overMapSliceForward f T).obj W.unop)) a.toAdd⟩
        compatible := fun W p => by
          have hcast : ∀ {Z Z' : Over U} (h : Z = Z') (s : B'.obj.obj (op Z)),
              cast (congrArg (fun Z : Over U => (B'.obj.obj (op Z) : Type w)) h) s =
                B'.obj.map (eqToHom h.symm).op s := by
            intro Z Z' h s; cases h; simp
          have eqToHom_self : ∀ {Y : C} (h : Y = Y), eqToHom h = 𝟙 Y := fun h => by cases h; rfl
          have eqToHom_left : ∀ {Z Z' : Over U} (h : Z = Z'),
              (eqToHom h).left = eqToHom (congrArg (fun Z => Z.left) h) := by
                intro Z Z' h; cases h; rfl
          show x.toB W (x.torsor.sheaf.obj.map ((overmapUnitIso f T).inv.app W).op p) =
            cast (congrArg (fun Z : Over U => (B'.obj.obj (op Z) : Type w))
              (bwdObjEq f T ((overMapSliceForward f T).obj W)))
              (x.toB ((overMapSliceBackward f T).obj ((overMapSliceForward f T).obj W)) p)
          refine (x.toB_natural ((overmapUnitIso f T).inv.app W) p).symm.trans ?_
          erw [hcast]
          change B'.obj.map ((Over.map f).map ((overmapUnitIso f T).inv.app W).left).op
            (x.toB ((overMapSliceBackward f T).obj ((overMapSliceForward f T).obj W)) p) = _
          congr 1
          congr 1
          congr 1
          congr 1
          apply CategoryTheory.Over.OverMorphism.ext
          convert (eqToHom_refl
            ((overMapSliceBackward f T).obj ((overMapSliceForward f T).obj W)).left.left
            ((congrArg (fun Z : Over U => Z.left)
              (bwdObjEq f T ((overMapSliceForward f T).obj W)) :
              CategoryTheory.Comma.left ((Over.map f).obj
                ((overMapSliceBackward f T).obj ((overMapSliceForward f T).obj W)).left) =
                ((overMapSliceForward f T).obj W).left.left))).symm.trans
            (eqToHom_left (bwdObjEq f T ((overMapSliceForward f T).obj W))).symm using 1
          have hθ : ((Over.map f).map ((overmapUnitIso f T).inv.app W).left).left =
              𝟙 (CategoryTheory.Comma.left ((Over.map f).obj
                ((overMapSliceBackward f T).obj ((overMapSliceForward f T).obj W)).left)) := rfl
          constructor
          · intro h
            rw [hθ] at h
            convert h using 2
            constructor
            · intro h'
              exact (show (𝟙 ((overMapSliceBackward f T).obj ((overMapSliceForward f T).obj W)).left.left) = (𝟙 (CategoryTheory.Comma.left ((Over.map f).obj ((overMapSliceBackward f T).obj ((overMapSliceForward f T).obj W)).left))) from rfl).symm.trans (h'.trans (by rw [eqToHom_left, eqToHom_left]; exact rfl))
            · intro h'
              exact (show (𝟙 ((overMapSliceBackward f T).obj ((overMapSliceForward f T).obj W)).left.left) = (𝟙 (CategoryTheory.Comma.left ((Over.map f).obj ((overMapSliceBackward f T).obj ((overMapSliceForward f T).obj W)).left))) from rfl).trans (h'.trans (by rw [eqToHom_left, eqToHom_left]; exact rfl))
          · intro h
            rw [hθ]
            convert h using 2
            constructor
            · intro h'
              exact (show (𝟙 ((overMapSliceBackward f T).obj ((overMapSliceForward f T).obj W)).left.left) = (𝟙 (CategoryTheory.Comma.left ((Over.map f).obj ((overMapSliceBackward f T).obj ((overMapSliceForward f T).obj W)).left))) from rfl).symm.trans (h'.trans (by rw [eqToHom_left, eqToHom_left]; exact rfl))
            · intro h'
              exact (show (𝟙 ((overMapSliceBackward f T).obj ((overMapSliceForward f T).obj W)).left.left) = (𝟙 (CategoryTheory.Comma.left ((Over.map f).obj ((overMapSliceBackward f T).obj ((overMapSliceForward f T).obj W)).left))) from rfl).trans (h'.trans (by rw [eqToHom_left, eqToHom_left]; exact rfl))
          show (Over.mk ((W.hom.left ≫ T.hom) ≫ f) : Over U) = Over.mk (W.left.hom ≫ f)
          congr 1
          exact congrArg (· ≫ f) W.hom.w })
    (fun φ => QuotientIso.ext (Iso.ext (Sheaf.Torsor.hom_ext (by
      ext W p
      exact (φ.toIso.hom.hom.hom.naturality_apply
        ((overmapUnitIso f T).inv.app W.unop).op p).symm))))


private noncomputable def overmapNatIso {T' T : Over V} (ψ : T' ⟶ T) :
    QuotientObject.pullbackFunctor (J.over U) A' B' d' ((Over.map f).map ψ) ⋙
        overmapFunctor J f A' B' d' T' ≅
      overmapFunctor J f A' B' d' T ⋙
        QuotientObject.pullbackFunctor (J.over V) ((J.overMapPullback AddCommGrpCat.{w} f).obj A')
          ((J.overMapPullback AddCommGrpCat.{w} f).obj B')
          ((J.overMapPullback AddCommGrpCat.{w} f).map d') ψ :=
  NatIso.ofComponents
    (fun x => asIso
      (X := (QuotientObject.pullbackFunctor (J.over U) A' B' d' ((Over.map f).map ψ) ⋙
        overmapFunctor J f A' B' d' T').obj x)
      (Y := (overmapFunctor J f A' B' d' T ⋙
        QuotientObject.pullbackFunctor (J.over V) ((J.overMapPullback AddCommGrpCat.{w} f).obj A')
          ((J.overMapPullback AddCommGrpCat.{w} f).obj B')
          ((J.overMapPullback AddCommGrpCat.{w} f).map d') ψ).obj x)
      { toIso := asIso
          (X := ((QuotientObject.pullbackFunctor (J.over U) A' B' d' ((Over.map f).map ψ) ⋙
            overmapFunctor J f A' B' d' T').obj x).torsor)
          (Y := ((overmapFunctor J f A' B' d' T ⋙
            QuotientObject.pullbackFunctor (J.over V)
              ((J.overMapPullback AddCommGrpCat.{w} f).obj A')
              ((J.overMapPullback AddCommGrpCat.{w} f).obj B')
              ((J.overMapPullback AddCommGrpCat.{w} f).map d') ψ).obj x).torsor)
          ⟨𝟙 _, fun W c p => by
            obtain ⟨a, rfl⟩ :=
              (abelianSheafToGrpSheafObjEquiv
                (((J.overMapPullback AddCommGrpCat.{w} f).obj A').over T') W).surjective c
            change @HSMul.hSMul _ (x.torsor.sheaf.obj.obj
                (op ((Over.map ((Over.map f).map ψ)).obj
                  ((overMapSliceForward f T').obj W.unop)))) _ instHSMul
                (Torsor.pullbackGroupEquiv (J.over U) A' ((Over.map f).map ψ)
                  (op ((overMapSliceForward f T').obj W.unop))
                  (overmapEquiv J f A' T' W
                    (abelianSheafToGrpSheafObjEquiv
                      (((J.overMapPullback AddCommGrpCat.{w} f).obj A').over T') W a))) p =
              @HSMul.hSMul _ (x.torsor.sheaf.obj.obj
                (op ((overMapSliceForward f T).obj ((Over.map ψ).obj W.unop)))) _ instHSMul
                (overmapEquiv J f A' T (op ((Over.map ψ).obj W.unop))
                  (Torsor.pullbackGroupEquiv (J.over V)
                    ((J.overMapPullback AddCommGrpCat.{w} f).obj A') ψ W
                    (abelianSheafToGrpSheafObjEquiv
                      (((J.overMapPullback AddCommGrpCat.{w} f).obj A').over T') W a))) p
            rw [overmapEquiv_apply]
            erw [Torsor.pullbackGroupEquiv_apply (J.over U) A' ((Over.map f).map ψ),
              Torsor.pullbackGroupEquiv_apply (J.over V)
                ((J.overMapPullback AddCommGrpCat.{w} f).obj A') ψ]
            ⟩
        compatible := fun W p => rfl })
    (fun φ => QuotientIso.ext (Iso.ext (Sheaf.Torsor.hom_ext (by
      ext W p
      rfl))))

/-- This definition constructs a strong (pseudo-natural) transformation from the restriction
of `[B'/A']` along `Over.map f` to the quotient stack `[S B'/S A']` of the overmap
pullbacks. -/
@[no_expose]
noncomputable def abelianQuotientStackOverMapRestriction :
    Pseudofunctor.StrongTrans
      ((Over.map f).op.toPseudofunctor.comp (abelianQuotientStack (J.over U) A' B' d'))
      (abelianQuotientStack (J.over V) ((J.overMapPullback AddCommGrpCat.{w} f).obj A')
        ((J.overMapPullback AddCommGrpCat.{w} f).obj B')
        ((J.overMapPullback AddCommGrpCat.{w} f).map d')) :=
  { app := fun T => (overmapFunctor J f A' B' d' T.as.unop).toCatHom
    naturality := fun φ => Cat.Hom.isoMk (overmapNatIso J f A' B' d' φ.as.unop)
    naturality_naturality := by
      intro a b f g h
      have he : f = g := by
        cases f
        cases g
        cases h
        congr
      subst g
      have hh : h = 𝟙 f := Subsingleton.elim _ _
      subst h
      ext x
      apply QuotientIso.ext
      apply Iso.ext
      ext W p
      rfl
    naturality_id := by
      intro V
      ext x
      apply QuotientIso.ext
      apply Iso.ext
      ext W p
      rfl
    naturality_comp := by
      intro a b c f g
      ext x
      apply QuotientIso.ext
      apply Iso.ext
      ext W p
      rfl }

theorem abelianQuotientStackOverMapRestriction_app_toFunctor (T : Over V) :
    ((abelianQuotientStackOverMapRestriction J f A' B' d').app ⟨op T⟩).toFunctor =
      overmapFunctor J f A' B' d' T := by
  exact rfl

/-- Each component functor of `abelianQuotientStackOverMapRestriction` is an equivalence,
with quasi-inverse `bwdFunctorOverMap`. -/
theorem abelianQuotientStackOverMapRestriction_app_isEquivalence (T : Over V) :
    ((abelianQuotientStackOverMapRestriction J f A' B' d').app ⟨op T⟩).toFunctor.IsEquivalence := by
  rw [abelianQuotientStackOverMapRestriction_app_toFunctor]
  exact Functor.IsEquivalence.mk' (bwdFunctorOverMap.{w, v, u, w} J f A' B' d' T)
    (fwdBwdIsoOverMap J f A' B' d' T).symm
      (bwdFwdIsoOverMap.{w, v, u, w} J f A' B' d' T)

theorem overmapOfSection_smul (T : Over V)
    (x : sliceQuotientObjects (J.over U) A' B' d' (Over.mk (T.hom ≫ f)))
    (W : Over (Over.mk T.hom))
    (a : (((J.overMapPullback AddCommGrpCat.{w} f).obj A').over T).obj.obj (op W))
    (p : x.torsor.sheaf.obj.obj (op ((overMapSliceForward f T).obj W))) :
    abelianSheafToGrpSheafObjEquiv (((J.overMapPullback AddCommGrpCat.{w} f).obj A').over T)
        (op W) (Multiplicative.ofAdd a) •
        overmapOfSection J f A' B' d' T x W p =
      overmapOfSection J f A' B' d' T x W
        (abelianSheafToGrpSheafObjEquiv (A'.over (Over.mk (T.hom ≫ f)))
            (op ((overMapSliceForward f T).obj W)) (Multiplicative.ofAdd a) • p) := by
  rfl

theorem overmapSection_smul (T : Over V)
    (x : sliceQuotientObjects (J.over U) A' B' d' (Over.mk (T.hom ≫ f)))
    (W : Over (Over.mk T.hom))
    (a : (((J.overMapPullback AddCommGrpCat.{w} f).obj A').over T).obj.obj (op W))
    (p : ((overmapFunctor J f A' B' d' T).obj x).torsor.sheaf.obj.obj (op W)) :
    overmapSection J f A' B' d' T x W
        (abelianSheafToGrpSheafObjEquiv (((J.overMapPullback AddCommGrpCat.{w} f).obj A').over T)
          (op W) (Multiplicative.ofAdd a) • p) =
      abelianSheafToGrpSheafObjEquiv (A'.over (Over.mk (T.hom ≫ f)))
          (op ((overMapSliceForward f T).obj W)) (Multiplicative.ofAdd a) •
        overmapSection J f A' B' d' T x W p := by
  rfl

theorem overmapFunctor_toB (T : Over V)
    (x : sliceQuotientObjects (J.over U) A' B' d' (Over.mk (T.hom ≫ f)))
    (W : Over (Over.mk T.hom))
    (p : x.torsor.sheaf.obj.obj (op ((overMapSliceForward f T).obj W))) :
    ((overmapFunctor J f A' B' d' T).obj x).toB W (overmapOfSection J f A' B' d' T x W p) =
      x.toB ((overMapSliceForward f T).obj W) p := by
  rfl

theorem overmapTrivialization_iso_hom_apply (T : Over V)
    (x : sliceQuotientObjects (J.over U) A' B' d' (Over.mk (T.hom ≫ f)))
    (e : QuotientObject.Trivialization (J.over U) A' B' d' (Over.mk (T.hom ≫ f)) x 0)
    (W : Over (Over.mk T.hom))
    (c : (((J.overMapPullback AddCommGrpCat.{w} f).obj A').over T).obj.obj (op W)) :
    (overmapTrivialization J f A' B' d' T x e).iso.hom.hom.hom.app (op W)
        (abelianSheafToGrpSheafObjEquiv (((J.overMapPullback AddCommGrpCat.{w} f).obj A').over T)
          (op W) (Multiplicative.ofAdd c)) =
      overmapOfSection J f A' B' d' T x W
        (e.iso.hom.hom.hom.app (op ((overMapSliceForward f T).obj W))
          (abelianSheafToGrpSheafObjEquiv (A'.over (Over.mk (T.hom ≫ f)))
            (op ((overMapSliceForward f T).obj W)) (Multiplicative.ofAdd c))) := by
  exact overmapTrivializationIso_hom_apply J f A' B' d' T x e W c

theorem overMapSliceEquiv_functor (T : Over V) :
    (overMapSliceEquiv f T).functor = overMapSliceForward f T := by rfl

theorem overMapSliceEquiv_inverse (T : Over V) :
    (overMapSliceEquiv f T).inverse = overMapSliceBackward f T := by rfl

/-- The double-slice objects for the two composites in `overmapNatIso` agree. -/
theorem overmapNatIsoObj {T' T : Over V} (ψ : T' ⟶ T) (W : Over (Over.mk T'.hom)) :
    ((Over.map ((Over.map f).map ψ)).obj ((overMapSliceForward f T').obj W)) =
      ((overMapSliceForward f T).obj ((Over.map ψ).obj W)) := by rfl



end OverMapRestriction

end HodgeAtoms.Stack
