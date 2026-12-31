module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.equivariant_chow_restrict_action
public import HodgeAtoms.Nodes.«def».chow.equivariant_chow_trivial_point
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_atlas_map
public import HodgeAtoms.Nodes.Concepts.cb7e60ecb3a37d9e66566772

public noncomputable section

open AlgebraicGeometry CategoryTheory Opposite TauCeti.AlgebraicGeometry
open scoped Bicategory MonObj Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

variable {k : Type u} [Field k] {r s : ℕ}

local notation "Torus" n:max => TauCeti.SplitTorus.groupScheme k (ULift (Fin n))
set_option quotPrecheck false in
local notation "Act" A:max => (A).action.action
set_option quotPrecheck false in
local notation "Quot" n:max A:max => stackActionQuotient (Torus n) (A).stack (A).action
set_option quotPrecheck false in
local notation "Atlas" n:max A:max => stackActionQuotientAtlasMap (Torus n) (A).stack (A).action
set_option quotPrecheck false in
local notation "Underlying" n:max A:max B:max f:max =>
  (coherentActionUnderlyingMap (Torus n) (A).stack (A).action (B).stack (B).action f).left

/-- Equivariant maps out of an induced action are extensions of the maps
out of the original action, unique up to equivariant isomorphism. -/
def IsTorusInductionUnit (ρ : Torus s ⟶ Torus r)
    (E : AffineEquivariantDMStack k s) (W : AffineEquivariantDMStack k r)
    (i : Act E ⟶ Act (W.restrictGroup ρ)) : Prop :=
  ∀ (Y : AffineEquivariantDMStack k r) (f : Act E ⟶ Act (Y.restrictGroup ρ)),
    ∃ g : Act W ⟶ Act Y,
      Nonempty ((i ≫ AffineEquivariantDMStack.restrictGroupHom ρ g) ≅ f) ∧
      ∀ h : Act W ⟶ Act Y,
        Nonempty ((i ≫ AffineEquivariantDMStack.restrictGroupHom ρ h) ≅ f) →
        Nonempty (g ≅ h)

/-- The induced test of a test times a free representation open. Its quotient
by the target torus identifies with the source mixed space. -/
@[blueprint "equivariant_chow_induced_test"]
def IsEquivariantChowInducedTest (ρ : Torus s ⟶ Torus r)
    {X : AffineEquivariantDMStack k r} (g : EquivariantChowTest (X.restrictGroup ρ))
    {j : ℤ} (a : EdidinGrahamStablePair (K := k) s j g.source.toStackOver.chowDimension)
    (w : EquivariantChowTest X)
    (e : StackOver.Hom (Quot r w.source)
      (a.mixed (stackActionQuotientForget (Torus s) g.source.stack g.source.action))) : Prop :=
  let M := a.mixed (stackActionQuotientForget (Torus s) g.source.stack g.source.action)
  letI := a.pair.action
  letI := a.pair.openTorsor.act
  ∃ (U E : AffineEquivariantDMStack k s),
    U.stack.val = CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj a.pair.openTorsor.E) ∧
    Act U = (schemeActionPoints (Torus s) a.pair.openTorsor.E ⋙
      discreteCat.{u, u + 1}).toPseudofunctor' ∧
    ∃ (f : Act E ⟶ coherentActionTwoFibreProduct.{_, _, u, u + 1} (yonedaGrp.obj (Torus s))
        (equivariantChowToPoint g.source) (equivariantChowToPoint U))
      (i : Act E ⟶ Act (AffineEquivariantDMStack.restrictGroup ρ w.source))
      (q : StackOver.Hom (Quot s E) M),
      let p := coherentActionFibreProjection (yonedaGrp.obj (Torus s))
        (equivariantChowToPoint g.source) (equivariantChowToPoint U) f
      (∀ x, (f.app x).toFunctor.IsEquivalence) ∧
      IsTorusInductionUnit ρ E w.source i ∧
      Nonempty ((i ≫ AffineEquivariantDMStack.restrictGroupHom ρ w.hom) ≅ p ≫ g.hom) ∧
      (∀ x : Scheme.{u}ᵒᵖ, (q.left.app ⟨x⟩).toFunctor.IsEquivalence) ∧
      (∀ x : Scheme.{u}ᵒᵖ, (e.left.app ⟨x⟩).toFunctor.IsEquivalence) ∧
      (∃ c : Pseudofunctor.StrongTrans.Modification
          (q.left.vcomp (a.toQuotient
            (stackActionQuotientForget (Torus s) g.source.stack g.source.action)).left)
          (stackActionQuotientMap (Torus s) E.stack g.source.stack E.action g.source.action p).left,
        ∀ x, IsIso (c.app x)) ∧
      ∃ c : Pseudofunctor.StrongTrans.Modification
          ((Atlas s E).left.vcomp q.left)
          ((Underlying s E (AffineEquivariantDMStack.restrictGroup ρ w.source) i).vcomp
            ((Atlas r w.source).left.vcomp e.left)),
        ∀ x, IsIso (c.app x)

end HodgeAtoms.Stack
