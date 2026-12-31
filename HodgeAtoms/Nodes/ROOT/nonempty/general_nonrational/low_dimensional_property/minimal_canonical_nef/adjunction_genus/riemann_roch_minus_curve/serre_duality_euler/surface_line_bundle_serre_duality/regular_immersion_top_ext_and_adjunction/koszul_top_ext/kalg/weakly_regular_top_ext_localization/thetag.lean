module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Category.ModuleCat.Ext.HasExt
public import Mathlib.CategoryTheory.Abelian.Projective.Ext
public import Mathlib.LinearAlgebra.ExteriorPower.Basis
public import Mathlib.LinearAlgebra.TensorProduct.Map
public import Mathlib.RingTheory.Ideal.Cotangent
public import Mathlib.RingTheory.PicardGroup
public import Mathlib.RingTheory.Regular.Flat
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.low_dimensional_property.minimal_canonical_nef.adjunction_genus.riemann_roch_minus_curve.serre_duality_euler.surface_line_bundle_serre_duality.regular_immersion_top_ext_and_adjunction.koszul_top_ext.koszul_top_family
import Mathlib.CategoryTheory.Abelian.Projective.Resolution
import TauCeti.Algebra.Homology.Ext.Basic

public section

open CategoryTheory
open scoped TensorProduct

namespace HodgeAtoms

universe u

/-- Two localized top-Ext isomorphisms `θg`, `θg'` are equal if they are both
pinned by the same quotient-case isomorphism through precomposition with a
trivialization `eB` of the localized module: naturality in `P` transports both
to the quotient case, where the quotient isomorphisms agree. -/
theorem weaklyRegularTopExtLocalizedFamily_thetaGEqual
    {A : Type u} [CommRing A] {c : ℕ}
    (Bg : Type u) [CommRing Bg] [Algebra A Bg]
    (W : Type u) [AddCommGroup W] [Module Bg W]
    [Module A ((Bg →ₗ[Bg] Bg) ⊗[Bg] W)] [IsScalarTower A Bg ((Bg →ₗ[Bg] Bg) ⊗[Bg] W)]
    (Lg : Type u) [AddCommGroup Lg] [Module A Lg]
    (Pg : Type u) [AddCommGroup Pg] [Module Bg Pg] [Module A Pg]
      [IsScalarTower A Bg Pg]
    [Module A ((Pg →ₗ[Bg] Bg) ⊗[Bg] W)] [IsScalarTower A Bg ((Pg →ₗ[Bg] Bg) ⊗[Bg] W)]
    (θquot θquot' : Abelian.Ext (ModuleCat.of A Bg) (ModuleCat.of A Lg) c ≃ₗ[A]
      (((Bg →ₗ[Bg] Bg) ⊗[Bg] W) ⊗[A] Lg))
    (θg θg' : Abelian.Ext (ModuleCat.of A Pg) (ModuleCat.of A Lg) c ≃ₗ[A]
      (((Pg →ₗ[Bg] Bg) ⊗[Bg] W) ⊗[A] Lg))
    (eB : Pg ≃ₗ[Bg] Bg)
    (midA : ((Bg →ₗ[Bg] Bg) ⊗[Bg] W) →ₗ[A] ((Pg →ₗ[Bg] Bg) ⊗[Bg] W))
    (hquot : θquot = θquot')
    (hnat : ∀ y : Abelian.Ext (ModuleCat.of A Bg) (ModuleCat.of A Lg) c,
      θg (Abelian.Ext.precompOfLinear
          (Abelian.Ext.mk₀ (ModuleCat.ofHom
            (eB.toLinearMap.restrictScalars A)))
          A (ModuleCat.of A Lg) (zero_add c) y) =
        TensorProduct.map
          midA
          LinearMap.id (θquot y))
    (hnat' : ∀ y : Abelian.Ext (ModuleCat.of A Bg) (ModuleCat.of A Lg) c,
      θg' (Abelian.Ext.precompOfLinear
          (Abelian.Ext.mk₀ (ModuleCat.ofHom
            (eB.toLinearMap.restrictScalars A)))
          A (ModuleCat.of A Lg) (zero_add c) y) =
        TensorProduct.map
          midA
          LinearMap.id (θquot' y)) :
    θg = θg' := by
  let eAg : Pg →ₗ[A] Bg := eB.toLinearMap.restrictScalars A
  let eBsymmAg : Bg →ₗ[A] Pg := eB.symm.toLinearMap.restrictScalars A
  apply LinearEquiv.ext
  intro w
  have hpre : Abelian.Ext.precompOfLinear
        (Abelian.Ext.mk₀ (ModuleCat.ofHom eAg)) A (ModuleCat.of A Lg)
        (zero_add c)
      (Abelian.Ext.precompOfLinear
        (Abelian.Ext.mk₀ (ModuleCat.ofHom eBsymmAg)) A
        (ModuleCat.of A Lg) (zero_add c) w) = w := by
    show (Abelian.Ext.mk₀ (ModuleCat.ofHom eAg)).comp
        ((Abelian.Ext.mk₀ (ModuleCat.ofHom eBsymmAg)).comp w (zero_add c))
        (zero_add c) = w
    rw [← Abelian.Ext.comp_assoc_of_first_deg_zero,
      Abelian.Ext.mk₀_comp_mk₀]
    have hcompid : ModuleCat.ofHom eAg ≫ ModuleCat.ofHom eBsymmAg =
        𝟙 (ModuleCat.of A Pg) := by
      ext x
      simp [eAg, eBsymmAg]
    rw [hcompid]
    simp
  calc θg w
      = θg (Abelian.Ext.precompOfLinear
          (Abelian.Ext.mk₀ (ModuleCat.ofHom eAg)) A
          (ModuleCat.of A Lg) (zero_add c)
          (Abelian.Ext.precompOfLinear
            (Abelian.Ext.mk₀ (ModuleCat.ofHom eBsymmAg)) A
            (ModuleCat.of A Lg) (zero_add c) w)) := by
        rw [hpre]
    _ = TensorProduct.map midA LinearMap.id
        (θquot (Abelian.Ext.precompOfLinear
          (Abelian.Ext.mk₀ (ModuleCat.ofHom eBsymmAg)) A
          (ModuleCat.of A Lg) (zero_add c) w)) :=
        hnat _
    _ = TensorProduct.map midA LinearMap.id
        (θquot' (Abelian.Ext.precompOfLinear
          (Abelian.Ext.mk₀ (ModuleCat.ofHom eBsymmAg)) A
          (ModuleCat.of A Lg) (zero_add c) w)) := by
        rw [hquot]
    _ = θg' (Abelian.Ext.precompOfLinear
          (Abelian.Ext.mk₀ (ModuleCat.ofHom eAg)) A
          (ModuleCat.of A Lg) (zero_add c)
          (Abelian.Ext.precompOfLinear
            (Abelian.Ext.mk₀ (ModuleCat.ofHom eBsymmAg)) A
            (ModuleCat.of A Lg) (zero_add c) w)) :=
        (hnat' _).symm
    _ = θg' w := by rw [hpre]

end HodgeAtoms
