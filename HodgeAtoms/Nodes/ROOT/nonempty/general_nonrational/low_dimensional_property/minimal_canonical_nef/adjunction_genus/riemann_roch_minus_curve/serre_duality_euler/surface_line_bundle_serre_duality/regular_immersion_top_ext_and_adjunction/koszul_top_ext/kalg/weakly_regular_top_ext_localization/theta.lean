module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Category.ModuleCat.Ext.HasExt
public import Mathlib.CategoryTheory.Abelian.Projective.Ext
public import Mathlib.LinearAlgebra.ExteriorPower.Basis
public import Mathlib.RingTheory.Ideal.Cotangent
public import Mathlib.RingTheory.PicardGroup
public import Mathlib.RingTheory.Regular.RegularSequence
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.low_dimensional_property.minimal_canonical_nef.adjunction_genus.riemann_roch_minus_curve.serre_duality_euler.surface_line_bundle_serre_duality.regular_immersion_top_ext_and_adjunction.koszul_top_ext.koszul_top_family
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.low_dimensional_property.minimal_canonical_nef.adjunction_genus.riemann_roch_minus_curve.serre_duality_euler.surface_line_bundle_serre_duality.regular_immersion_top_ext_and_adjunction.koszul_top_ext.kalg.weakly_regular_top_ext_localization.spanning
import Mathlib.CategoryTheory.Abelian.Projective.Resolution
import TauCeti.Algebra.Homology.Ext.Basic
import TauCeti.LinearAlgebra.ExteriorPower.Basic

public section

open CategoryTheory
open scoped TensorProduct

namespace HodgeAtoms

universe u

/-- Two top-Ext-to-target equivalences that both evaluate Koszul cocycle classes by the
same formula (identity Hom tensor the top exterior dual of a conormal basis) are equal.
Uses `weaklyRegularExtTopSpanningKoszulClasses` (return 23773) so a single coefficient `l`
serves both presentations. Extracted from muse-1216-8ffi uniqueness. -/
theorem weaklyRegularTopExtLocalizedFamily_thetaTargetEqual
    {A : Type u} [CommRing A] {c : ℕ} (f : Fin c → A)
    (L : Type u) [AddCommGroup L] [Module A L] [Module.Invertible A L] :
    let I : Ideal A := Ideal.ofList (List.ofFn f)
    let B := A ⧸ I
    let topS : Set.powersetCard (Fin c) c :=
      ⟨Finset.univ, by
        rw [Set.powersetCard.mem_iff]
        simp [Finset.card_univ, Fintype.card_fin]⟩
    let φf : Module.Dual A (Fin c → A) := dotProductEquiv A (Fin c) f
    let Z := ModuleCat.of A (ULift.{u} (A ⧸ Ideal.span (Set.range φf)))
    let HBq := (B →ₗ[B] B) ⊗[B] ((⋀[B]^c I.Cotangent) →ₗ[B] B)
    letI : Module A HBq := Module.compHom HBq (Ideal.Quotient.mk I)
    ∀ (res res' : ProjectiveResolution Z)
      (isoK : res.complex ≅ TauCeti.koszulComplex φf)
      (isoK' : res'.complex ≅ TauCeti.koszulComplex φf)
      (eIJ eIJ' : (A ⧸ Ideal.span (Set.range φf)) ≃ₗ[A] B)
      (bg bg' : Module.Basis (Fin c) B I.Cotangent)
      (θquot θquot' : Abelian.Ext (ModuleCat.of A B) (ModuleCat.of A L) c ≃ₗ[A]
        (HBq ⊗[A] L)),
      (∀ a, eIJ (Ideal.Quotient.mk (Ideal.span (Set.range φf)) a) =
          Ideal.Quotient.mk I a) →
      (∀ a, eIJ' (Ideal.Quotient.mk (Ideal.span (Set.range φf)) a) =
          Ideal.Quotient.mk I a) →
      res.π = isoK.hom ≫ koszulAugmentationChainMap A (Fin c → A) φf →
      res'.π = isoK'.hom ≫ koszulAugmentationChainMap A (Fin c → A) φf →
      (∀ i, bg i = bg' i) →
      (∀ (l : L)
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
              A (ModuleCat.of A L) (zero_add c)
              (res.extMk
                (isoK.hom.f c ≫ ModuleCat.ofHom
                  (LinearMap.smulRight
                    (exteriorPower.ιMultiDual A c (Pi.basisFun A (Fin c)) topS) l))
                (c + 1) rfl hf0)) =
          ((LinearMap.id : B →ₗ[B] B) ⊗ₜ[B]
            (exteriorPower.ιMultiDual B c bg topS)) ⊗ₜ[A] l) →
      (∀ (l : L)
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
              A (ModuleCat.of A L) (zero_add c)
              (res'.extMk
                (isoK'.hom.f c ≫ ModuleCat.ofHom
                  (LinearMap.smulRight
                    (exteriorPower.ιMultiDual A c (Pi.basisFun A (Fin c)) topS) l))
                (c + 1) rfl hf0)) =
          ((LinearMap.id : B →ₗ[B] B) ⊗ₜ[B]
            (exteriorPower.ιMultiDual B c bg' topS)) ⊗ₜ[A] l) →
      θquot = θquot' := by
  intro I B topS φf Z HBq res res' isoK isoK' eIJ eIJ' bg bg' θquot θquot'
    heIJ heIJ' hπ hπ' hbg hform hform'
  apply LinearEquiv.ext
  intro y
  obtain ⟨l, h1, h2, hyF, hyG⟩ :=
    weaklyRegularExtTopSpanningKoszulClasses f L res res' isoK isoK' eIJ eIJ'
      heIJ heIJ' hπ hπ' y
  have hbgEq : bg = bg' := DFunLike.coe_injective (funext hbg)
  have hι : exteriorPower.ιMultiDual B c bg topS =
      exteriorPower.ιMultiDual B c bg' topS := by rw [hbgEq]
  have h1' := hform l h1
  have h2' := hform' l h2
  have hθ := (congrArg θquot hyF).trans h1'
  have hθ' := (congrArg θquot' hyG).trans h2'
  exact hθ.trans (by rw [hι]; exact hθ'.symm)

end HodgeAtoms
