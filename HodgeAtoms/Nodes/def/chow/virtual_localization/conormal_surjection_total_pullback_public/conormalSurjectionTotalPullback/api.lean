module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.conormal_surjection_total_pullback_public.conormalSurjectionTotalPullback
import all HodgeAtoms.Nodes.«def».chow.virtual_localization.conormal_surjection_total_pullback_public.conormalSurjectionTotalPullback

public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open scoped AlgebraicGeometry Bicategory DirectSum Pseudofunctor.StrongTrans MonObj

namespace HodgeAtoms.Stack

universe u

variable {k : Type u} [Field k] {r : ℕ}
local notation "Tgrp" => TauCeti.SplitTorus.groupScheme k (ULift (Fin r))
local notation "CHT" X:max => (equivariantChowTotalModule X : Type _)

/-- Localizing a conormal pullback preserves an equality of the underlying rational-linear maps. -/
@[blueprint "HodgeAtoms.Stack.localizedConormalSurjectionPullback_eq_of_total_eq"]
theorem localizedConormalSurjectionPullback_eq_of_total_eq {F X : AffineEquivariantDMStack k r}
    (i : F.action.action ⟶ X.action.action)
    (hi : IsClosedImmersion
      (coherentActionUnderlyingMap Tgrp F.stack F.action X.stack X.action i).left)
    {N N' : StackFiniteLocallyFreeModule (stackActionQuotient Tgrp F.stack F.action).X}
    (q : StackConormalSurjection (equivariantQuotientMap F X i) N)
    (q' : StackConormalSurjection (equivariantQuotientMap F X i) N')
    (h : conormalSurjectionTotalPullback i hi q = conormalSurjectionTotalPullback i hi q') :
    localizedConormalSurjectionPullback i hi q = localizedConormalSurjectionPullback i hi q' := by
  letI := Module.compHom (CHT X)
    ((equivariantOpCap X).comp (equivariantChowCoefficientMap X)).toRingHom
  letI := Module.compHom (CHT F)
    ((equivariantOpCap F).comp (equivariantChowCoefficientMap F)).toRingHom
  let lift (f : CHT X →ₗ[ℚ] CHT F)
      (hf : ∀ (a : EquivariantChowCoefficients.{u} r) (x : CHT X),
        f (equivariantOpCap X (equivariantChowCoefficientMap X a) x) =
          equivariantOpCap F (equivariantChowCoefficientMap F a) (f x)) :
      CHT X →ₗ[EquivariantChowCoefficients.{u} r] CHT F :=
    { toFun := f
      map_add' := f.map_add
      map_smul' := hf }
  have hLift :
      lift (conormalSurjectionTotalPullback i hi q) (conormalSurjectionTotalPullback_cap i hi q) =
        lift (conormalSurjectionTotalPullback i hi q') (conormalSurjectionTotalPullback_cap i hi q') :=
    LinearMap.ext fun x => DFunLike.congr_fun h x
  exact congrArg (LocalizedEquivariantChow.baseChange X F) hLift

/-- The localized conormal pullback is the scalar extension of its coefficient-linear form. -/
theorem localizedConormalSurjectionPullback_eq_baseChange {F X : AffineEquivariantDMStack k r}
    (i : F.action.action ⟶ X.action.action)
    (hi : IsClosedImmersion
      (coherentActionUnderlyingMap Tgrp F.stack F.action X.stack X.action i).left)
    {N : StackFiniteLocallyFreeModule (stackActionQuotient Tgrp F.stack F.action).X}
    (q : StackConormalSurjection (equivariantQuotientMap F X i) N) :
    letI := Module.compHom (CHT X)
      ((equivariantOpCap X).comp (equivariantChowCoefficientMap X)).toRingHom
    letI := Module.compHom (CHT F)
      ((equivariantOpCap F).comp (equivariantChowCoefficientMap F)).toRingHom
    localizedConormalSurjectionPullback i hi q =
      LocalizedEquivariantChow.baseChange X F
        { toFun := conormalSurjectionTotalPullback i hi q
          map_add' := (conormalSurjectionTotalPullback i hi q).map_add
          map_smul' := fun a x => conormalSurjectionTotalPullback_cap i hi q a x } := by
  rfl

/-- Scalar extension of the conormal pullback on a pure tensor. -/
theorem localizedConormalSurjectionPullback_tmul {F X : AffineEquivariantDMStack k r}
    (i : F.action.action ⟶ X.action.action)
    (hi : IsClosedImmersion
      (coherentActionUnderlyingMap Tgrp F.stack F.action X.stack X.action i).left)
    {N : StackFiniteLocallyFreeModule (stackActionQuotient Tgrp F.stack F.action).X}
    (q : StackConormalSurjection (equivariantQuotientMap F X i) N)
    (b : Localization (equivariantChowDenominators.{u} r)) (x : CHT X) :
    localizedConormalSurjectionPullback i hi q (LocalizedEquivariantChow.tmul X b x) =
      LocalizedEquivariantChow.tmul F b (conormalSurjectionTotalPullback i hi q x) := by
  exact LocalizedEquivariantChow.baseChange_tmul X F _ b x

/-- On an input in degree `v`, the total pullback is the finite sum of the rank-locus maps,
followed by pushforward and inclusion in degree `v - s`. -/
theorem conormalSurjectionTotalPullback_lof {F X : AffineEquivariantDMStack k r}
    (i : F.action.action ⟶ X.action.action)
    (hi : IsClosedImmersion
      (coherentActionUnderlyingMap Tgrp F.stack F.action X.stack X.action i).left)
    {N : StackFiniteLocallyFreeModule (stackActionQuotient Tgrp F.stack F.action).X}
    (q : StackConormalSurjection (equivariantQuotientMap F X i) N)
    (v : ℤ) (x : EquivariantChowGroup X v) :
    conormalSurjectionTotalPullback i hi q
        (DirectSum.lof ℚ ℤ (fun j => EquivariantChowGroup X j) v x) =
      (∑ᶠ s : ℕ, (DirectSum.lof ℚ ℤ (fun j => EquivariantChowGroup F j) (v - (s : ℤ))).comp
        ((equivariantChowPushforward (equivariantRankLocus F N s).locus F
          (equivariantRankLocus F N s).inclusion (equivariantRankLocus F N s).proper
          (v - (s : ℤ))).comp (conormalSurjectionRankPullback i hi q s v))) x := by
  exact DirectSum.toModule_lof ℚ
    (M := fun j => (EquivariantChowGroup X j : Type _))
    (φ := fun v => ∑ᶠ s : ℕ,
      (DirectSum.lof ℚ ℤ (fun j => EquivariantChowGroup F j) (v - (s : ℤ))).comp
        ((equivariantChowPushforward (equivariantRankLocus F N s).locus F
          (equivariantRankLocus F N s).inclusion (equivariantRankLocus F N s).proper
          (v - (s : ℤ))).comp (conormalSurjectionRankPullback i hi q s v))) v x

end HodgeAtoms.Stack
