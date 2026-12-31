module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.representable_with
public import TauCeti.CategoryTheory.Sites.Descent.Discrete
public import Mathlib.AlgebraicGeometry.Morphisms.Finite
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Mathlib.AlgebraicGeometry.Morphisms.FinitePresentation
public import Mathlib.CategoryTheory.ObjectProperty.Basic
public import Mathlib.CategoryTheory.Comma.Over.Basic
public import Mathlib.CategoryTheory.MorphismProperty.Comma
public import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.LocallyDiscrete
import TauCeti.CategoryTheory.Sites.Descent.Yoneda
import HodgeAtoms.Nodes.«def».stack_layer.representation_projection.toBase_app

/-! # Lifting an object of `W` through a scheme-representable atlas

For `v : h_V ⟶ W` representable by schemes with property `P` of scheme morphisms (each
base-changed projection admits a scheme representative satisfying `P`), every object `x` of
`W` over a scheme `T` lifts to an object `z` of `h_V` after base change along a `p : Z ⟶ T`
satisfying `P` (the 2-fibre product representation of `hv` at the point `x`); for any
strong transformation `η` from `W` to the discrete pseudofunctor of a presheaf of sets `Y`,
naturality of `η` then identifies the `Y`-point of `v ≫ η` at `z` with the restriction along
`p` of the `Y`-point of `η` at `x`.
-/

/-! The equivalence between a scheme representative and `ObjectProperty.map` is not part of the
exposed interface. -/
public noncomputable section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- A presheaf map `g : X ⟶ h_T` admits a scheme representative `p` satisfying `P` if and only if
`Over.mk g` lies in the essential image of that property of the slice over `T` under
postcomposition with the Yoneda embedding. -/
theorem schemeRep_objectProperty_map_iff
    (P : MorphismProperty Scheme.{u})
    {X : SchemePresheaf.{u}} {T : Scheme.{u}} (g : X ⟶ yoneda.obj T) :
    (∃ (Z : Scheme.{u}) (e : yoneda.obj Z ≅ X) (p : Z ⟶ T),
        e.hom ≫ g = yoneda.map p ∧ P p) ↔
      ObjectProperty.map (P.overObj (X := T)) (Over.post yoneda) (Over.mk g) := by
  rw [ObjectProperty.prop_map_iff]
  constructor
  · rintro ⟨Z, e, p, htri, hP⟩
    exact ⟨Over.mk p, hP, ⟨Over.isoMk e htri⟩⟩
  · rintro ⟨A, hP, ⟨φ⟩⟩
    exact ⟨A.left,
      { hom := φ.hom.left
        inv := φ.inv.left
        hom_inv_id := Over.hom_left_inv_left φ
        inv_hom_id := Over.inv_left_hom_left φ },
      A.hom, Over.w φ.hom, hP⟩

end HodgeAtoms.Stack

end

@[expose] public noncomputable section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

attribute [local instance] CategoryTheory.uliftCategory

/-- The lift of an object of `W` through a scheme-representable atlas with property `P`,
with the restriction formula for `Y`-points of maps out of `W`. The well-nigh affine case
is recovered by taking `P` to be finite, flat, locally of finite presentation and surjective. -/
@[blueprint "well_nigh_affine_cover_transport"]
theorem wellNighAffine_cover_transport (W : StackInGroupoids.{u})
    (V : Scheme.{u}) (v : StackInGroupoids.Hom (schemeStack V) W)
    (P : MorphismProperty Scheme.{u})
    (hv : IsRepresentableWith
      (fun X T (g : X ⟶ yoneda.obj T) =>
        ObjectProperty.map (P.overObj (X := T)) (Over.post yoneda) (Over.mk g)) v)
    {Y : SchemePresheaf.{u}}
    (T : Scheme.{u}) (x : W.toSchPseudofunctor.obj ⟨Opposite.op T⟩) :
    ∃ (Z : Scheme.{u}) (p : Z ⟶ T),
      P p ∧
        ∃ (z : (schemeStack V).toSchPseudofunctor.obj ⟨Opposite.op Z⟩),
          ∀ (η : W.toSchPseudofunctor ⟶ Pseudofunctor.ofPresheaf.{u + 1} Y),
            Pseudofunctor.ofPresheaf.objEquiv.{u + 1} (P := Y) (Opposite.op Z)
                (((v.vcomp η).app ⟨Opposite.op Z⟩).toFunctor.obj z) =
              Y.map (Opposite.op p)
                (Pseudofunctor.ofPresheaf.objEquiv.{u + 1} (P := Y) (Opposite.op T)
                  ((η.app ⟨Opposite.op T⟩).toFunctor.obj x)) := by
  -- the point map `t : h_T ⟶ W` of `x`: the 2-Yoneda pullback of `x`
  set t : (schemeStack T).toSchPseudofunctor.StrongTrans W.toSchPseudofunctor :=
    Pseudofunctor.yonedaPullbackObj W.toSchPseudofunctor T x with ht
  -- representability of `v` at the point map of `x`
  obtain ⟨R, hP⟩ := hv.2.2 T t
  -- a scheme representative `p : Z ⟶ T` of the projection of the representing space
  obtain ⟨Z, e, p, he, hp⟩ := (schemeRep_objectProperty_map_iff P R.toBase).mpr hP
  refine ⟨Z, p, hp, ?_⟩
  -- the point of the representing space over `Z` cut out by the identity of `Z`;
  -- its projection to `h_T` is `p`
  have hbase : R.toBase.app (op Z) (e.hom.app (op Z) (𝟙 Z)) = p := by
    have h := congrArg (fun α : yoneda.obj Z ⟶ yoneda.obj T => α.app (op Z) (𝟙 Z)) he
    simpa using h
  have hsndEq : Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj T) (op Z)
      (R.objOf (e.hom.app (op Z) (𝟙 Z))).snd = p :=
    (SpaceRep.toBase_app R (op Z) (e.hom.app (op Z) (𝟙 Z))).trans hbase
  set c₀ := (R.objOf (e.hom.app (op Z) (𝟙 Z))).snd with hc₀
  -- the object of the 2-fibre product over `Z`, i.e. the desired object of `h_V` over `Z`
  refine ⟨(R.objOf (e.hom.app (op Z) (𝟙 Z))).fst, fun η => ?_⟩
  -- the component of the point map at `⟨op Z⟩` is the 2-Yoneda pullback component
  have htap : t.app ⟨op Z⟩ = Pseudofunctor.yonedaPullbackApp W.toSchPseudofunctor T x ⟨op Z⟩ :=
    Pseudofunctor.yonedaPullbackObj_app W.toSchPseudofunctor T x ⟨op Z⟩
  -- step 1: `η` transports the fibre-product isomorphism, and its target is discrete
  have h1 : Pseudofunctor.ofPresheaf.objEquiv (P := Y) (op Z)
      (((v.vcomp η).app ⟨op Z⟩).toFunctor.obj (R.objOf (e.hom.app (op Z) (𝟙 Z))).fst) =
      Pseudofunctor.ofPresheaf.objEquiv (P := Y) (op Z)
        ((η.app ⟨op Z⟩).toFunctor.obj ((t.app ⟨op Z⟩).toFunctor.obj c₀)) := by
    refine Pseudofunctor.ofPresheaf.eq_of_hom (P := Y) (X := op Z) ?_
    exact (η.app ⟨op Z⟩).toFunctor.map (R.objOf (e.hom.app (op Z) (𝟙 Z))).iso.hom
  -- step 2: the point map sends `p : Z ⟶ T` to the restriction of `x` along `p`
  have h2 : (t.app ⟨op Z⟩).toFunctor.obj c₀ =
      (W.toSchPseudofunctor.map p.op.toLoc).toFunctor.obj x := by
    rw [htap]
    exact (Pseudofunctor.yonedaPullbackApp_toFunctor_obj (F := W.toSchPseudofunctor) (X := T)
      x ⟨op Z⟩ c₀).trans
      (congrArg (fun q : (yoneda.obj T).obj (op Z) =>
          (W.toSchPseudofunctor.map q.op.toLoc).toFunctor.obj x) hsndEq)
  -- step 3: naturality of `η` along `p`, in the discrete fibre over `Z`
  rw [h1, h2]
  exact (Pseudofunctor.ofPresheaf.eq_of_hom (P := Y) (X := op Z)
      ((η.naturality p.op.toLoc).hom.toNatTrans.app x)).trans
    (Pseudofunctor.ofPresheaf.objEquiv_map_toFunctor_obj (P := Y) p.op.toLoc _)

end HodgeAtoms.Stack

end
