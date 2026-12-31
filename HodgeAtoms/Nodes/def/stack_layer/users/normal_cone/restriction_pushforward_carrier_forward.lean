module

public import Mathlib.CategoryTheory.CommSq
public meta import HodgeAtoms.Blueprint.Attr

public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.abelian_quotient_stack_pseudofunctor
public import HodgeAtoms.Nodes.def.stack_layer.users.normal_cone.pushforward_functor

/-!
# Restriction commutes with push-forward: the forward comparison

For a chain map `φ = (φ₀, φ₁)` from `d : A ⟶ B` to `d' : A' ⟶ B'` of sheaves of abelian groups, a
morphism `g : V ⟶ U` of the site and an object `x = (P, f)` of `[B/A](U)`, the forward comparison
is the morphism of sheaves from the torsor of `h(φ)_V (g^* x)`, the contracted product
`g^* P ×^{φ₀} A'_V`, to the torsor of `g^* (h(φ)_U x)`, the restriction `g^* (P ×^{φ₀} A'_U)`,
sending `[p, ν]` to `[p, ν]`: it is TauCeti's `Sheaf.Torsor.mapLift` of the restriction along `g`
of the `φ₀`-equivariant map `p ↦ [p, 0]` (`Sheaf.Torsor.toMap`).

This restates, on TauCeti's torsors, the project's old `restriction_pushforward_carrier_forward`
(there both push-forwards were presheaves of anti-equivariant maps to `A'` and the comparison
carried such maps by the ambient restriction equivalence).
-/

@[expose] public section

universe w v u

open CategoryTheory Opposite

namespace HodgeAtoms.Stack

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  [∀ U : C, HasWeakSheafify (J.over U) (Type w)]
  [∀ U : C, (J.over U).WEqualsLocallyBijective (Type w)]
  {A B A' B' : Sheaf J AddCommGrpCat.{w}} {U V : C}

/-- The forward comparison `h(φ)_V (g^* x) → g^* (h(φ)_U x)` on the underlying sheaves of the
torsors: `[p, ν] ↦ [p, ν]`, the morphism out of the contracted product `g^* P ×^{φ₀} A'_V` induced
by the restriction along `g` of `p ↦ [p, 0]`. -/
@[blueprint "def.stack_layer.users.normal_cone.restriction_pushforward_carrier_forward"]
noncomputable def QuotientObject.carrierRestrictionComparison_forward {d : A ⟶ B} {d' : A' ⟶ B'}
    (φ₀ : A ⟶ A') (φ₁ : B ⟶ B') (comm : d ≫ φ₁ = φ₀ ≫ d')
    (g : V ⟶ U) (x : sliceQuotientObjects J A B d U) :
    (((let restrict := J.overPullback AddCommGrpCat V; HodgeAtoms.Stack.QuotientObject.pushforward (J := J.over V) (restrict.map φ₀) (restrict.map φ₁) (restrict.map_commSq (CommSq.mk comm)).w)).obj
        ((QuotientObject.pullbackFunctor J A B d g).obj x)).torsor.sheaf ⟶
      ((QuotientObject.pullbackFunctor J A' B' d' g).obj
        (((let restrict := J.overPullback AddCommGrpCat U; HodgeAtoms.Stack.QuotientObject.pushforward (J := J.over U) (restrict.map φ₀) (restrict.map φ₁) (restrict.map_commSq (CommSq.mk comm)).w)).obj x)).torsor.sheaf :=
  (Sheaf.Torsor.mapLift
    ((J.overMapPullback (Type w) g).map
      (x.torsor.toMap ((abelianSheafToGrpSheaf (J.over U)).map
        ((J.overPullback AddCommGrpCat U).map φ₀))))
    (fun W a p => by
      obtain ⟨m, rfl⟩ := (abelianSheafToGrpSheafObjEquiv (A.over V) W).surjective a
      change (x.torsor.toMap _).hom.app (op ((Over.map g).obj W.unop))
          (Torsor.pullbackGroupEquiv J A g W (abelianSheafToGrpSheafObjEquiv (A.over V) W m) •
            (show x.torsor.sheaf.obj.obj (op ((Over.map g).obj W.unop)) from p)) =
        Torsor.pullbackGroupEquiv J A' g W
            (((abelianSheafToGrpSheaf (J.over V)).map
              ((J.overPullback AddCommGrpCat V).map φ₀)).hom.app W
              (abelianSheafToGrpSheafObjEquiv (A.over V) W m)) •
          (x.torsor.toMap ((abelianSheafToGrpSheaf (J.over U)).map
            ((J.overPullback AddCommGrpCat U).map φ₀))).hom.app (op ((Over.map g).obj W.unop))
            (show x.torsor.sheaf.obj.obj (op ((Over.map g).obj W.unop)) from p)
      rw [Torsor.pullbackGroupEquiv_apply, Sheaf.Torsor.toMap_smul,
        abelianSheafToGrpSheaf_map_hom_app_abelianSheafToGrpSheafObjEquiv,
        Torsor.pullbackGroupEquiv_apply]
      erw [abelianSheafToGrpSheaf_map_hom_app_abelianSheafToGrpSheafObjEquiv
        ((J.overPullback AddCommGrpCat U).map φ₀) (op ((Over.map g).obj W.unop)) m])).hom

end HodgeAtoms.Stack
