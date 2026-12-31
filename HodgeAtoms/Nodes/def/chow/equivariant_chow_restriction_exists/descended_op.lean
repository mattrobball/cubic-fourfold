module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.equivariant_chow_restriction_exists.torsor_compat
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_restriction_exists.descent
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_chern_class.transport
import HodgeAtoms.Nodes.Concepts.cb7e60ecb3a37d9e66566772.api

public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open scoped Bicategory DirectSum MonObj Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

variable {k : Type u} [Field k] {r : ℕ}
local notation "S" => Spec (CommRingCat.of k)
local notation "Tgrp" => TauCeti.SplitTorus.groupScheme k (ULift (Fin r))
set_option quotPrecheck false in
local notation "Q" W:max => stackActionQuotient Tgrp (W).stack (W).action
local notation "inc[" Z ", " i "]" => DirectSum.lof ℚ ℤ (fun v => EquivariantChowGroup Z v) i

variable {X : AffineEquivariantDMStack k r} {p : ℤ}
    (c : EquivariantOperationalChowClass X p)

/-- The ordinary operation computed using a chosen quotient presentation. -/
def torsorChowOperation
    (W : AffineEquivariantDMStack k r) (g : W.action.action ⟶ X.action.action)
    (M : StackOver S) (hM : IsSeparatedDMFiniteType M)
    (hW : Nonempty (GeometricPoint W.toStackOver.X))
    (e : StackOver.Hom (Q W) M) (he : ∀ U : Scheme.{u}ᵒᵖ, (e.left.app ⟨U⟩).toFunctor.IsEquivalence)
    (n : ℤ) :
    rationalChowGroup M.X n →ₗ[ℚ] rationalChowGroup M.X (n - p) :=
  (existsUnique_torsorChowOperation c ⟨W, g⟩ M hM hW e he n).exists.choose

theorem torsorChowOperation_spec
    (W : AffineEquivariantDMStack k r) (g : W.action.action ⟶ X.action.action)
    (M : StackOver S) (hM : IsSeparatedDMFiniteType M)
    (hW : Nonempty (GeometricPoint W.toStackOver.X))
    (e : StackOver.Hom (Q W) M) (he : ∀ U : Scheme.{u}ᵒᵖ, (e.left.app ⟨U⟩).toFunctor.IsEquivalence)
    (n : ℤ) (x : rationalChowGroup M.X n) :
    c.val ⟨W, g⟩ (inc[W, n + r] (torsorComp W M hM hW e he n x)) =
      inc[W, n - p + r] (torsorComp W M hM hW e he (n - p)
        (torsorChowOperation c W g M hM hW e he n x)) :=
  (existsUnique_torsorChowOperation c ⟨W, g⟩ M hM hW e he n).exists.choose_spec x

theorem torsorComp_cancel_reindex
    (W : AffineEquivariantDMStack k r)
    (M : StackOver S) (hM : IsSeparatedDMFiniteType M)
    (hW : Nonempty (GeometricPoint W.toStackOver.X))
    (e : StackOver.Hom (Q W) M) (he : ∀ U : Scheme.{u}ᵒᵖ, (e.left.app ⟨U⟩).toFunctor.IsEquivalence)
    {n m : ℤ} (hn : m = n)
    (x : rationalChowGroup M.X n) (y : rationalChowGroup M.X m)
    (h : inc[W, n + r] (torsorComp W M hM hW e he n x) =
      inc[W, m + r] (torsorComp W M hM hW e he m y)) :
    x = rationalChowReindex hn y := by
  subst m
  rw [rationalChowReindex_self]
  apply (torsorComp W M hM hW e he n).injective
  have hc := congrArg (DirectSum.component ℚ ℤ (fun v => EquivariantChowGroup W v) (n + r)) h
  rwa [DirectSum.component.lof_self, DirectSum.component.lof_self] at hc


theorem operationalClass_testMap : EquivariantChowTestMap X c.val :=
  (Classical.choose_spec (equivariantNaturalChowOperators_exists X) c.val).mp
    (Submodule.mem_inf.mp c.property).1


theorem torsorChowOperation_properPushforward
    (W' W : AffineEquivariantDMStack k r) (M' M : StackOver S)
    (hM' : IsSeparatedDMFiniteType M') (hM : IsSeparatedDMFiniteType M)
    (hW' : Nonempty (GeometricPoint W'.toStackOver.X))
    (hW : Nonempty (GeometricPoint W.toStackOver.X))
    (e' : StackOver.Hom (Q W') M') (he' : ∀ U : Scheme.{u}ᵒᵖ, (e'.left.app ⟨U⟩).toFunctor.IsEquivalence)
    (e : StackOver.Hom (Q W) M) (he : ∀ U : Scheme.{u}ᵒᵖ, (e.left.app ⟨U⟩).toFunctor.IsEquivalence)
    (f : W'.action.action ⟶ W.action.action) (π : StackOver.Hom M' M)
    (hf : IsProperMorphismDMStacks W'.isDM W.isDM
      (coherentActionUnderlyingMap Tgrp W'.stack W'.action W.stack W.action f))
    (hp : IsProperMorphismDMStacks hM' hM π)
    (hsq : Nonempty (@Iso ((Q W').X.toSchPseudofunctor ⟶ M.X.toSchPseudofunctor)
      Pseudofunctor.StrongTrans.homCategory
      ((stackActionQuotientMap Tgrp W'.stack W.stack W'.action W.action f).left.vcomp e.left)
      (e'.left.vcomp π.left)))
    (n : ℤ) (g : W.action.action ⟶ X.action.action)
    (g' : W'.action.action ⟶ X.action.action) (hg : Nonempty (f ≫ g ≅ g'))
    (x : rationalChowGroup M'.X n) :
    torsorChowOperation c W g M hM hW e he n (chowProperPushforward k n hM' hM π hp x) =
      chowProperPushforward k (n - p) hM' hM π hp
        (torsorChowOperation c W' g' M' hM' hW' e' he' n x) := by
  have h := operationalClass_testMap c
  let F := equivariantChowTotalMap W' W id (equivariantChowPushforward W' W f hf)
  have nat (z : (equivariantChowTotalModule W' : Type _)) :
      c.val ⟨W, g⟩ (F z) = F (c.val ⟨W', g'⟩ z) := by
    rw [← h.1 W' _ _ hg]
    exact h.2.1 W' W f hf g z
  have ht := torsorComp_properPushforward W' W M' M hM' hM hW' hW e' he' e he f π hf hp hsq
  have hn := nat (inc[W', n + r] (torsorComp W' M' hM' hW' e' he' n x))
  unfold F at hn
  erw [equivariantChowTotalMap_lof, ht, torsorChowOperation_spec,
    torsorChowOperation_spec, equivariantChowTotalMap_lof, ht] at hn
  exact (torsorComp_cancel_reindex W M hM hW e he rfl _ _ hn).trans
    (rationalChowReindex_self _ _)

theorem torsorChowOperation_flatPullback
    (W' W : AffineEquivariantDMStack k r) (M' M : StackOver S)
    (hM' : IsSeparatedDMFiniteType M') (hM : IsSeparatedDMFiniteType M)
    (hW' : Nonempty (GeometricPoint W'.toStackOver.X))
    (hW : Nonempty (GeometricPoint W.toStackOver.X))
    (e' : StackOver.Hom (Q W') M') (he' : ∀ U : Scheme.{u}ᵒᵖ, (e'.left.app ⟨U⟩).toFunctor.IsEquivalence)
    (e : StackOver.Hom (Q W) M) (he : ∀ U : Scheme.{u}ᵒᵖ, (e.left.app ⟨U⟩).toFunctor.IsEquivalence)
    (f : W'.action.action ⟶ W.action.action) (π : StackOver.Hom M' M)
    (hf : IsFlatMorphismDMStacks
      (coherentActionUnderlyingMap Tgrp W'.stack W'.action W.stack W.action f).left)
    (d : ℕ) (df : IsPureRelativeDimensionDMStacks
      (coherentActionUnderlyingMap Tgrp W'.stack W'.action W.stack W.action f).left d)
    (hp : IsFlatMorphismDMStacks π.left) (dp : IsPureRelativeDimensionDMStacks π.left d)
    (hsq : Nonempty (@Iso ((Q W').X.toSchPseudofunctor ⟶ M.X.toSchPseudofunctor)
      Pseudofunctor.StrongTrans.homCategory
      ((stackActionQuotientMap Tgrp W'.stack W.stack W'.action W.action f).left.vcomp e.left)
      (e'.left.vcomp π.left)))
    (n : ℤ) (g : W.action.action ⟶ X.action.action)
    (g' : W'.action.action ⟶ X.action.action) (hg : Nonempty (f ≫ g ≅ g'))
    (x : rationalChowGroup M.X n) :
    torsorChowOperation c W' g' M' hM' hW' e' he' (n + d)
        (rationalChowFlatPullback hM' hM π hp d dp n x) =
      rationalChowReindex (by omega : n - p + d = n + d - p)
        (rationalChowFlatPullback hM' hM π hp d dp (n - p)
          (torsorChowOperation c W g M hM hW e he n x)) := by
  have h := operationalClass_testMap c
  let F := equivariantChowTotalFlat W' W f hf d df
  have nat (z : (equivariantChowTotalModule W : Type _)) :
      c.val ⟨W', g'⟩ (F z) = F (c.val ⟨W, g⟩ z) := by
    rw [← h.1 W' _ _ hg]
    exact h.2.2.1 W' W f hf d df g z
  have ht := torsorComp_flatPullback W' W M' M hM' hM hW' hW e' he' e he f π hf d df hp dp hsq
  have hn := nat (inc[W, n + r] (torsorComp W M hM hW e he n x))
  unfold F at hn
  erw [ht, torsorChowOperation_spec, torsorChowOperation_spec, ht] at hn
  exact torsorComp_cancel_reindex W' M' hM' hW' e' he' (by omega) _ _ hn

end HodgeAtoms.Stack
