module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
public import Mathlib.AlgebraicGeometry.Morphisms.Integral
public import Mathlib.AlgebraicGeometry.Morphisms.UnderlyingMap
public import Mathlib.AlgebraicGeometry.Noetherian
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.chart_descent.artin_tate_integral_surjective

public section

open CategoryTheory Opposite AlgebraicGeometry TopologicalSpace

namespace HodgeAtoms.Stack

universe u

-- `hsurj` is part of the recorded statement. The chartwise Artin--Tate step uses
-- the sectionwise injection `hqapp` instead.
set_option linter.unusedVariables false in
/-- Local finite type descends along an integral, surjective morphism over a locally Noetherian
base when the structure sheaf map into the pushforward is injective on sections over every open
subset. The source need not be affine: `IsIntegralHom` already makes the preimage of each affine
open of the target affine, so Artin--Tate (Stacks Project, Lemma 10.51.7, Tag 00IS) applies on
those charts. -/
@[blueprint "lft_of_integral_surjective"]
theorem lft_of_integral_surjective {S U V : Scheme.{u}} (_hS : IsLocallyNoetherian S)
    (u : U ⟶ S) (q : V ⟶ U)
    (hq : IsIntegralHom q) (hsurj : Surjective q)
    (hqapp : ∀ W : U.Opens, Function.Injective (q.app W))
    (hV : LocallyOfFiniteType (q ≫ u)) :
    LocallyOfFiniteType u := by
  constructor
  intro W hW V₀ hV₀ e
  -- `IsIntegralHom` makes `q` affine, so the preimage of the affine chart `V₀` is affine.
  have : IsAffineHom q := hq.toIsAffineHom
  have hpre : IsAffineOpen (q ⁻¹ᵁ V₀) := hV₀.preimage q
  -- Section rings of the chart tower `Γ(W) → Γ(V₀) → Γ(q⁻¹ V₀)`.
  let e₂ : q ⁻¹ᵁ V₀ ≤ q ⁻¹ᵁ V₀ := le_rfl
  let e' : q ⁻¹ᵁ V₀ ≤ (q ≫ u) ⁻¹ᵁ W :=
    e₂.trans ((Opens.map q.base).map (homOfLE e)).le
  have hCft : ((q ≫ u).appLE W (q ⁻¹ᵁ V₀) e').hom.FiniteType :=
    hV.finiteType_appLE hW hpre e'
  let R : Type u := Γ(S, W)
  let A : Type u := Γ(U, V₀)
  let C : Type u := Γ(V, q ⁻¹ᵁ V₀)
  have : IsLocallyNoetherian S := _hS
  have : IsNoetherianRing R :=
    IsLocallyNoetherian.component_noetherian (⟨W, hW⟩ : S.affineOpens)
  let φRA : R →+* A := (u.appLE W V₀ e).hom
  let φAC : A →+* C := (q.appLE V₀ (q ⁻¹ᵁ V₀) e₂).hom
  let φRC : R →+* C := ((q ≫ u).appLE W (q ⁻¹ᵁ V₀) e').hom
  let _ : Algebra R A := φRA.toAlgebra
  let _ : Algebra A C := φAC.toAlgebra
  let _ : Algebra R C := φRC.toAlgebra
  have hcomp :
      u.appLE W V₀ e ≫ q.appLE V₀ (q ⁻¹ᵁ V₀) e₂ =
        (q ≫ u).appLE W (q ⁻¹ᵁ V₀) e' :=
    q.appLE_comp_appLE u W V₀ (q ⁻¹ᵁ V₀) e e₂
  have hring : φRC = φAC.comp φRA := by
    simp only [φRA, φAC, φRC]
    rw [← CommRingCat.hom_comp]
    exact congrArg CommRingCat.Hom.hom hcomp.symm
  have : IsScalarTower R A C :=
    IsScalarTower.of_algebraMap_eq fun r => by
      simp only [RingHom.algebraMap_toAlgebra, hring]
      rfl
  have : Algebra.FiniteType R C := by
    rw [← RingHom.finiteType_algebraMap, RingHom.algebraMap_toAlgebra]
    exact hCft
  have hinj : Function.Injective (algebraMap A C) := by
    rw [RingHom.algebraMap_toAlgebra]
    have happ :
        (q.app V₀).hom = (q.appLE V₀ (q ⁻¹ᵁ V₀) e₂).hom :=
      congrArg CommRingCat.Hom.hom (q.app_eq_appLE (U := V₀))
    simpa [φAC, happ] using hqapp V₀
  have hint : ∀ x : C, IsIntegral A x := by
    intro x
    rw [_root_.IsIntegral, RingHom.algebraMap_toAlgebra]
    have hInt : (q.app V₀).hom.IsIntegral := by
      have : IsIntegralHom q := hq
      exact q.isIntegral_app V₀ hV₀
    have happ :
        (q.app V₀).hom = (q.appLE V₀ (q ⁻¹ᵁ V₀) e₂).hom :=
      congrArg CommRingCat.Hom.hom (q.app_eq_appLE (U := V₀))
    simpa [φAC, happ] using hInt x
  have hA : Algebra.FiniteType R A := artinTate_integral_surjective hint hinj
  simpa [φRA, RingHom.algebraMap_toAlgebra] using
    (RingHom.finiteType_algebraMap).mpr hA

end HodgeAtoms.Stack
