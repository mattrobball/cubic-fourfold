module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.pushforward_functor
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.pushforward_toB.api
import TauCeti.CategoryTheory.Sites.NonabelianCohomology.Torsor.Basic

/-!
# Maps out of a pushforward of quotient objects

A family of maps on sections, equivariant along the first component of a chain map and compatible
with the second one, induces an isomorphism from the pushforward.
-/

public section

open CategoryTheory Opposite

namespace HodgeAtoms.Stack

universe u v w

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  [HasWeakSheafify J (Type w)] [J.WEqualsLocallyBijective (Type w)]
  {A B A' B' : Sheaf J AddCommGrpCat.{w}}

/-- The map to the target sheaf of a pushforward, on the class of a section. -/
theorem QuotientObject.pushforward_toB_toMap {d : A ⟶ B} {d' : A' ⟶ B'}
    (φ₀ : A ⟶ A') (φ₁ : B ⟶ B') (comm : d ≫ φ₁ = φ₀ ≫ d') (x : QuotientObject J A B d)
    (X : C) (p : x.torsor.sheaf.obj.obj (op X)) :
    ((QuotientObject.pushforward φ₀ φ₁ comm).obj x).toB X
        ((x.torsor.toMap ((abelianSheafToGrpSheaf J).map φ₀)).hom.app (op X) p) =
      φ₁.hom.app (op X) (x.toB X p) := by
  have h1 := (Classical.choose_spec (x.exists_unique_pushforward_toB φ₀ φ₁ comm X
    ((x.torsor.toMap ((abelianSheafToGrpSheaf J).map φ₀)).hom.app (op X) p))).1 (𝟙 _) p 0
      (by simp)
  simp only [op_id, CategoryTheory.Functor.map_id, map_zero, add_zero] at h1
  exact (QuotientObject.pushforwardToB_def φ₀ φ₁ comm x X _).trans h1

/-- A family of maps on sections, equivariant along the first component of a chain map and
compatible with the second one, natural in the object, is induced by an isomorphism from the
pushforward. -/
@[blueprint "pushforward_iso_of_sections"]
theorem QuotientObject.exists_pushforward_iso_of_sections {D : Type*} [Category* D]
    {d : A ⟶ B} {d' : A' ⟶ B'} (φ₀ : A ⟶ A') (φ₁ : B ⟶ B') (comm : d ≫ φ₁ = φ₀ ≫ d')
    (S : D ⥤ QuotientObject J A B d) (T : D ⥤ QuotientObject J A' B' d')
    (t : ∀ (x : D) (X : C), (S.obj x).torsor.sheaf.obj.obj (op X) →
      (T.obj x).torsor.sheaf.obj.obj (op X))
    (t_res : ∀ (x : D) {X Y : C} (g : Y ⟶ X) (p : (S.obj x).torsor.sheaf.obj.obj (op X)),
      (T.obj x).torsor.sheaf.obj.map g.op (t x X p) =
        t x Y ((S.obj x).torsor.sheaf.obj.map g.op p))
    (t_smul : ∀ (x : D) (X : C) (a : A.obj.obj (op X)) (p : (S.obj x).torsor.sheaf.obj.obj (op X)),
      t x X (abelianSheafToGrpSheafObjEquiv A (op X) (Multiplicative.ofAdd a) • p) =
        abelianSheafToGrpSheafObjEquiv A' (op X)
          (Multiplicative.ofAdd (φ₀.hom.app (op X) a)) • t x X p)
    (t_toB : ∀ (x : D) (X : C) (p : (S.obj x).torsor.sheaf.obj.obj (op X)),
      (T.obj x).toB X (t x X p) = φ₁.hom.app (op X) ((S.obj x).toB X p))
    (t_map : ∀ {x y : D} (f : x ⟶ y) (X : C) (p : (S.obj x).torsor.sheaf.obj.obj (op X)),
      (T.map f).toIso.hom.hom.hom.app (op X) (t x X p) =
        t y X ((S.map f).toIso.hom.hom.hom.app (op X) p)) :
    ∃ ρ : S ⋙ QuotientObject.pushforward φ₀ φ₁ comm ≅ T,
      ∀ (x : D) (X : C) (p : (S.obj x).torsor.sheaf.obj.obj (op X)),
        (ρ.hom.app x).toIso.hom.hom.hom.app (op X)
          (((S.obj x).torsor.toMap ((abelianSheafToGrpSheaf J).map φ₀)).hom.app (op X) p) =
          t x X p := by
  let φ := (abelianSheafToGrpSheaf J).map φ₀
  let u (x : D) : (S.obj x).torsor.sheaf ⟶ (T.obj x).torsor.sheaf :=
    ObjectProperty.homMk
      { app := fun X => TypeCat.ofHom (t x X.unop)
        naturality := fun X Y g => by
          ext p
          exact (t_res x g.unop p).symm }
  have hu (x : D) (X : Cᵒᵖ) (g : ((abelianSheafToGrpSheaf J).obj A).obj.obj X)
      (p : (S.obj x).torsor.sheaf.obj.obj X) :
      (u x).hom.app X (g • p) = φ.hom.app X g • (u x).hom.app X p := by
    obtain ⟨a, rfl⟩ := (abelianSheafToGrpSheafObjEquiv A X).surjective g
    refine (t_smul x X.unop a.toAdd p).trans (congrArg (· • t x X.unop p) ?_)
    exact (abelianSheafToGrpSheaf_map_hom_app_abelianSheafToGrpSheafObjEquiv φ₀ X a).symm
  let L (x : D) : (S.obj x).torsor.map φ ⟶ (T.obj x).torsor :=
    Sheaf.Torsor.mapLift (u x) (hu x)
  have hL (x : D) (X : C) (p : (S.obj x).torsor.sheaf.obj.obj (op X)) :
      (L x).hom.hom.app (op X) (((S.obj x).torsor.toMap φ).hom.app (op X) p) = t x X p :=
    congrArg (fun k => k.hom.app (op X) p) (Sheaf.Torsor.toMap_mapLift (u x) (hu x))
  have hB (x : D) (X : C) (q : ((S.obj x).torsor.map φ).sheaf.obj.obj (op X)) :
      (T.obj x).toB X ((L x).hom.hom.app (op X) q) =
        ((QuotientObject.pushforward φ₀ φ₁ comm).obj (S.obj x)).toB X q := by
    refine Eq.trans ?_ (QuotientObject.pushforwardToB_def φ₀ φ₁ comm (S.obj x) X q).symm
    refine (Classical.choose_spec
      ((S.obj x).exists_unique_pushforward_toB φ₀ φ₁ comm X q)).2 _ fun Y g p ν hq => ?_
    have hn : (T.obj x).torsor.sheaf.obj.map g.op ((L x).hom.hom.app (op X) q) =
        (L x).hom.hom.app (op Y) (((S.obj x).torsor.map φ).sheaf.obj.map g.op q) :=
      (NatTrans.naturality_apply (L x).hom.hom g.op q).symm
    refine ((T.obj x).toB_natural g _).trans ((congrArg ((T.obj x).toB Y) (hn.trans
      ((congrArg _ hq).trans (((L x).map_smul (op Y) _ _).trans
        (congrArg _ (hL x Y p)))))).trans ?_)
    refine ((T.obj x).equivariant Y ν _).trans ?_
    rw [t_toB, add_comm]
  have hI (x : D) : IsIso (L x) := IsGroupoid.all_isIso (L x)
  let c (x : D) : (S ⋙ QuotientObject.pushforward φ₀ φ₁ comm).obj x ⟶ T.obj x :=
    { toIso := @asIso _ _ _ _ (L x) (hI x)
      compatible := fun X q => hB x X q }
  have hc (x : D) (X : C) (p : (S.obj x).torsor.sheaf.obj.obj (op X)) :
      (c x).toIso.hom.hom.hom.app (op X) (((S.obj x).torsor.toMap φ).hom.app (op X) p) =
        t x X p := hL x X p
  have hP {x y : D} (f : x ⟶ y) (X : C) (p : (S.obj x).torsor.sheaf.obj.obj (op X)) :
      ((QuotientObject.pushforward φ₀ φ₁ comm).map (S.map f)).toIso.hom.hom.hom.app (op X)
          (((S.obj x).torsor.toMap φ).hom.app (op X) p) =
        ((S.obj y).torsor.toMap φ).hom.app (op X)
          ((S.map f).toIso.hom.hom.hom.app (op X) p) :=
    congrArg (fun k => k.hom.app (op X) p) (Sheaf.Torsor.toMap_mapLift _ _ :
      (S.obj x).torsor.toMap φ ≫
        ((QuotientObject.pushforward φ₀ φ₁ comm).map (S.map f)).toIso.hom.hom = _)
  refine ⟨NatIso.ofComponents (fun x => asIso (c x)) fun {x y} f => ?_, fun x X p => hc x X p⟩
  apply QuotientIso.ext
  apply Iso.ext
  apply Sheaf.Torsor.map_hom_ext
  ext X p
  change (c y).toIso.hom.hom.hom.app X
      (((QuotientObject.pushforward φ₀ φ₁ comm).map (S.map f)).toIso.hom.hom.hom.app X
        (((S.obj x).torsor.toMap φ).hom.app X p)) =
    (T.map f).toIso.hom.hom.hom.app X
      ((c x).toIso.hom.hom.hom.app X (((S.obj x).torsor.toMap φ).hom.app X p))
  exact (congrArg _ (hP f X.unop p)).trans ((hc y X.unop _).trans
    ((t_map f X.unop p).symm.trans (congrArg _ (hc x X.unop p)).symm))

end HodgeAtoms.Stack
