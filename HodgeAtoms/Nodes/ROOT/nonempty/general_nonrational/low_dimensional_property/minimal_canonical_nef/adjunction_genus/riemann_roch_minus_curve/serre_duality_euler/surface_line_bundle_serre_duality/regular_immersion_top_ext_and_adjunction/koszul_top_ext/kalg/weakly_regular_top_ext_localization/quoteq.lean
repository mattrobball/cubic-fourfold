module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Category.ModuleCat.Ext.HasExt
public import Mathlib.CategoryTheory.Abelian.Projective.Ext
public import Mathlib.LinearAlgebra.ExteriorPower.Basis
public import Mathlib.RingTheory.Ideal.Cotangent
public import Mathlib.RingTheory.PicardGroup
public import Mathlib.RingTheory.Regular.RegularSequence
public import Mathlib.LinearAlgebra.Matrix.Dual
public import TauCeti.RingTheory.KoszulComplex.Basic
public import HodgeAtoms.Nodes.def.koszul_complex_public.koszulAugmentationChainMap
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.low_dimensional_property.minimal_canonical_nef.adjunction_genus.riemann_roch_minus_curve.serre_duality_euler.surface_line_bundle_serre_duality.regular_immersion_top_ext_and_adjunction.koszul_top_ext.kalg.weakly_regular_top_ext_localization.theta
import Mathlib.CategoryTheory.Abelian.Projective.Resolution
import TauCeti.Algebra.Homology.Ext.Basic
import TauCeti.LinearAlgebra.ExteriorPower.Basic

public section

open CategoryTheory
open scoped TensorProduct

namespace HodgeAtoms

universe u

/-- Two quotient-case top-Ext equivalences over a localization ring, presented
with explicit localized data (no let-bound ring), agreeing on Koszul cocycle
classes for the same coefficient, are equal: this is
`weaklyRegularTopExtLocalizedFamily_thetaTargetEqual` specialized to the
localized presentation, split out so downstream assembly does not unfold the
spec's let-bound structures. -/
theorem weaklyRegularTopExtLocalizedFamily_quotEqOfSpec
    {A : Type u} [CommRing A] {c : ℕ} (fg : Fin c → A)
    (Lg : Type u) [AddCommGroup Lg] [Module A Lg] [Module.Invertible A Lg] :
    let Ig : Ideal A := Ideal.ofList (List.ofFn fg)
    let Bg := A ⧸ Ig
    let topS : Set.powersetCard (Fin c) c :=
      ⟨Finset.univ, by
        rw [Set.powersetCard.mem_iff]
        simp [Finset.card_univ, Fintype.card_fin]⟩
    let φf : Module.Dual A (Fin c → A) := dotProductEquiv A (Fin c) fg
    let HBq := (Bg →ₗ[Bg] Bg) ⊗[Bg] ((⋀[Bg]^c Ig.Cotangent) →ₗ[Bg] Bg)
    letI : Module A HBq := Module.compHom HBq (Ideal.Quotient.mk Ig)
    ∀ (res res' : ProjectiveResolution
        (ModuleCat.of A (ULift.{u} (A ⧸ Ideal.span (Set.range φf)))))
      (isoK : res.complex ≅ TauCeti.koszulComplex φf)
      (isoK' : res'.complex ≅ TauCeti.koszulComplex φf)
      (eIJ eIJ' : (A ⧸ Ideal.span (Set.range φf)) ≃ₗ[A] Bg)
      (bg bg' : Module.Basis (Fin c) Bg Ig.Cotangent)
      (θquot θquot' : Abelian.Ext (ModuleCat.of A Bg) (ModuleCat.of A Lg) c ≃ₗ[A]
        (HBq ⊗[A] Lg)),
      (∀ a, eIJ (Ideal.Quotient.mk (Ideal.span (Set.range φf)) a) =
          Ideal.Quotient.mk Ig a) →
      (∀ a, eIJ' (Ideal.Quotient.mk (Ideal.span (Set.range φf)) a) =
          Ideal.Quotient.mk Ig a) →
      res.π = isoK.hom ≫ koszulAugmentationChainMap A (Fin c → A) φf →
      res'.π = isoK'.hom ≫ koszulAugmentationChainMap A (Fin c → A) φf →
      (∀ i, bg i = bg' i) →
      (∀ (l : Lg)
        (hf0 : res.complex.d (c + 1) c ≫
            (isoK.hom.f c ≫ ModuleCat.ofHom
              (LinearMap.smulRight
                (exteriorPower.ιMultiDual A c (Pi.basisFun A (Fin c)) topS) l)) = 0),
        θquot
            (Abelian.Ext.precompOfLinear
              (Abelian.Ext.mk₀ (ModuleCat.ofHom
                ((ULift.moduleEquiv (R := A)
                    (M := A ⧸ Ideal.span (Set.range φf))).symm.toLinearMap.comp
                  eIJ.symm.toLinearMap)))
              A (ModuleCat.of A Lg) (zero_add c)
              (res.extMk
                (isoK.hom.f c ≫ ModuleCat.ofHom
                  (LinearMap.smulRight
                    (exteriorPower.ιMultiDual A c (Pi.basisFun A (Fin c)) topS) l))
                (c + 1) rfl hf0)) =
          ((LinearMap.id : Bg →ₗ[Bg] Bg) ⊗ₜ[Bg]
            (exteriorPower.ιMultiDual Bg c bg topS)) ⊗ₜ[A] l) →
      (∀ (l : Lg)
        (hf0 : res'.complex.d (c + 1) c ≫
            (isoK'.hom.f c ≫ ModuleCat.ofHom
              (LinearMap.smulRight
                (exteriorPower.ιMultiDual A c (Pi.basisFun A (Fin c)) topS) l)) = 0),
        θquot'
            (Abelian.Ext.precompOfLinear
              (Abelian.Ext.mk₀ (ModuleCat.ofHom
                ((ULift.moduleEquiv (R := A)
                    (M := A ⧸ Ideal.span (Set.range φf))).symm.toLinearMap.comp
                  eIJ'.symm.toLinearMap)))
              A (ModuleCat.of A Lg) (zero_add c)
              (res'.extMk
                (isoK'.hom.f c ≫ ModuleCat.ofHom
                  (LinearMap.smulRight
                    (exteriorPower.ιMultiDual A c (Pi.basisFun A (Fin c)) topS) l))
                (c + 1) rfl hf0)) =
          ((LinearMap.id : Bg →ₗ[Bg] Bg) ⊗ₜ[Bg]
            (exteriorPower.ιMultiDual Bg c bg' topS)) ⊗ₜ[A] l) →
      θquot = θquot' := by
  intro Ig Bg topS φf HBq res res' isoK isoK' eIJ eIJ' bg bg' θquot θquot'
  exact fun heIJ heIJ' hπ hπ' hbg hform hform' =>
    weaklyRegularTopExtLocalizedFamily_thetaTargetEqual fg Lg res res' isoK isoK'
      eIJ eIJ' bg bg' θquot θquot' heIJ heIJ' hπ hπ' hbg hform hform'

end HodgeAtoms
