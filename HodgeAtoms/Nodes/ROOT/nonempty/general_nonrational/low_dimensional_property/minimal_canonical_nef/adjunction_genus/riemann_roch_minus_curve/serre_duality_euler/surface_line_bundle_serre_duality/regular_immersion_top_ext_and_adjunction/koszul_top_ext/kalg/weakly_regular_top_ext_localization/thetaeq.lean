module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Category.ModuleCat.Ext.HasExt
public import Mathlib.CategoryTheory.Abelian.Projective.Ext
public import Mathlib.LinearAlgebra.TensorProduct.Map
public import Mathlib.RingTheory.Ideal.Cotangent
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.low_dimensional_property.minimal_canonical_nef.adjunction_genus.riemann_roch_minus_curve.serre_duality_euler.surface_line_bundle_serre_duality.regular_immersion_top_ext_and_adjunction.koszul_top_ext.kalg.weakly_regular_top_ext_localization.thetag

public section

open CategoryTheory
open scoped TensorProduct

namespace HodgeAtoms

universe u

/-- Variant of `weaklyRegularTopExtLocalizedFamily_thetaGEqual` where the
precomposition map and the middle tensor map are given abstractly subject to
agreeing pointwise with the trivialization `eB`: this matches the form in
which the naturality clauses arrive from the localization spec, with no
instance synthesis against the spec's let-bound structures. -/
theorem weaklyRegularTopExtLocalizedFamily_thetaEqOfSpecNat
    {A : Type u} [CommRing A] {Ig : Ideal A} {c : ℕ}
    (W : Type u) [AddCommGroup W] [Module (A ⧸ Ig) W]
    [Module A (((A ⧸ Ig) →ₗ[A ⧸ Ig] (A ⧸ Ig)) ⊗[A ⧸ Ig] W)]
    [IsScalarTower A (A ⧸ Ig) (((A ⧸ Ig) →ₗ[A ⧸ Ig] (A ⧸ Ig)) ⊗[A ⧸ Ig] W)]
    (Lg : Type u) [AddCommGroup Lg] [Module A Lg]
    (Pg : Type u) [AddCommGroup Pg] [Module (A ⧸ Ig) Pg] [Module A Pg]
      [IsScalarTower A (A ⧸ Ig) Pg]
    [Module A ((Pg →ₗ[A ⧸ Ig] (A ⧸ Ig)) ⊗[A ⧸ Ig] W)]
    [IsScalarTower A (A ⧸ Ig) ((Pg →ₗ[A ⧸ Ig] (A ⧸ Ig)) ⊗[A ⧸ Ig] W)]
    (θquot θquot' : Abelian.Ext (ModuleCat.of A (A ⧸ Ig)) (ModuleCat.of A Lg) c ≃ₗ[A]
      ((((A ⧸ Ig) →ₗ[A ⧸ Ig] (A ⧸ Ig)) ⊗[A ⧸ Ig] W) ⊗[A] Lg))
    (θg θg' : Abelian.Ext (ModuleCat.of A Pg) (ModuleCat.of A Lg) c ≃ₗ[A]
      (((Pg →ₗ[A ⧸ Ig] (A ⧸ Ig)) ⊗[A ⧸ Ig] W) ⊗[A] Lg))
    (eB : Pg ≃ₗ[A ⧸ Ig] (A ⧸ Ig))
    (eAg : Pg →ₗ[A] (A ⧸ Ig))
    (midA : (((A ⧸ Ig) →ₗ[A ⧸ Ig] (A ⧸ Ig)) ⊗[A ⧸ Ig] W) →ₗ[A]
      ((Pg →ₗ[A ⧸ Ig] (A ⧸ Ig)) ⊗[A ⧸ Ig] W))
    (hquot : θquot = θquot')
    (hnat : ∀ y : Abelian.Ext (ModuleCat.of A (A ⧸ Ig)) (ModuleCat.of A Lg) c,
      θg (Abelian.Ext.precompOfLinear
          (Abelian.Ext.mk₀ (ModuleCat.ofHom eAg)) A (ModuleCat.of A Lg) (zero_add c) y) =
        TensorProduct.map midA LinearMap.id (θquot y))
    (hnat' : ∀ y : Abelian.Ext (ModuleCat.of A (A ⧸ Ig)) (ModuleCat.of A Lg) c,
      θg' (Abelian.Ext.precompOfLinear
          (Abelian.Ext.mk₀ (ModuleCat.ofHom eAg)) A (ModuleCat.of A Lg) (zero_add c) y) =
        TensorProduct.map midA LinearMap.id (θquot' y))
    (heAg : ∀ x : Pg, eAg x = eB x) :
    θg = θg' := by
  have heq : eAg = eB.toLinearMap.restrictScalars A :=
    LinearMap.ext fun x => heAg x
  subst heq
  exact weaklyRegularTopExtLocalizedFamily_thetaGEqual _ _ _ _ _ _ _ _ _ _ hquot
    hnat hnat'

end HodgeAtoms
