module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Category.ModuleCat.Ext.HasExt
public import Mathlib.Algebra.Category.ModuleCat.Localization
public import Mathlib.LinearAlgebra.ExteriorPower.Basis
public import Mathlib.RingTheory.Ideal.Cotangent
public import Mathlib.RingTheory.PicardGroup
public import Mathlib.RingTheory.Regular.RegularSequence
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.low_dimensional_property.minimal_canonical_nef.adjunction_genus.riemann_roch_minus_curve.serre_duality_euler.surface_line_bundle_serre_duality.regular_immersion_top_ext_and_adjunction.koszul_top_ext.koszul_top_family
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.low_dimensional_property.minimal_canonical_nef.adjunction_genus.riemann_roch_minus_curve.serre_duality_euler.surface_line_bundle_serre_duality.regular_immersion_top_ext_and_adjunction.koszul_top_ext.kalg.weakly_regular_top_ext_localization
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.low_dimensional_property.minimal_canonical_nef.adjunction_genus.riemann_roch_minus_curve.serre_duality_euler.surface_line_bundle_serre_duality.regular_immersion_top_ext_and_adjunction.koszul_top_ext.kalg.weakly_regular_top_ext_localization.api
import Mathlib.CategoryTheory.Abelian.Projective.Resolution
import TauCeti.Algebra.Homology.Ext.Basic

public section

open CategoryTheory
open scoped TensorProduct

namespace HodgeAtoms

universe u

/-- The package extracted from `weaklyRegularTopExtLocalizationSpec` at one
localization (`L`, `g`) and one module `P`: the conormal basis, the quotient
comparison, and the localized comparison with its pure-tensor, Ext-class,
from-localized-module and naturality clauses. Downstream uniqueness proofs
unpack the spec through `weaklyRegularTopExtLocalizedFamily_unpack_spec`
instead of unfolding the whole spec in one proof. -/
abbrev weaklyRegularTopExtLocalizedFamily_specPackage
    {A : Type u} [CommRing A] {c : ℕ} (f : Fin c → A)
    (Fam : KoszulTopExtFamily f)
    (L : Type u) [AddCommGroup L] [Module A L] [Module.Invertible A L] (g : A)
    (P : Type u) [AddCommGroup P]
      [Module (A ⧸ Ideal.ofList (List.ofFn f)) P] [Module A P]
      [IsScalarTower A (A ⧸ Ideal.ofList (List.ofFn f)) P]
      [Module.Invertible (A ⧸ Ideal.ofList (List.ofFn f)) P] : Prop :=
  let S := Submonoid.powers g
  let Ag := Localization S
  let fg : Fin c → Ag := fun i => algebraMap A Ag (f i)
  let Ig : Ideal Ag := Ideal.ofList (List.ofFn fg)
  let Bg := Ag ⧸ Ig
  let F := ModuleCat.localizedModuleFunctor S
  let Lg := Shrink.{u} (LocalizedModule S L)
  let Pg := Shrink.{u} (LocalizedModule S P)
  let I : Ideal A := Ideal.ofList (List.ofFn f)
  let B := A ⧸ I
  let topS : Set.powersetCard (Fin c) c :=
    ⟨Finset.univ, by
      rw [Set.powersetCard.mem_iff]
      simp [Finset.card_univ, Fintype.card_fin]⟩
  let hle : I ≤ Ig.comap (algebraMap A Ag) := by
    have hIg : Ig = I.map (algebraMap A Ag) := by
      simp only [Ig, I, fg, Ideal.map_ofList, List.map_ofFn]
      rfl
    rw [hIg]
    exact Ideal.le_comap_map
  let qB : B →+* Bg := Ideal.quotientMap Ig (algebraMap A Ag) hle
  let cot : I.Cotangent →ₗ[A] Ig.Cotangent :=
    Ideal.mapCotangent I Ig (Algebra.ofId A Ag) hle
  let HBq := (Bg →ₗ[Bg] Bg) ⊗[Bg] ((⋀[Bg]^c Ig.Cotangent) →ₗ[Bg] Bg)
  letI : Module Ag HBq := Module.compHom HBq (Ideal.Quotient.mk Ig)
  ∃ (bg : Module.Basis (Fin c) Bg Ig.Cotangent)
    (eIJ : (Ag ⧸ Ideal.span (Set.range ((dotProductEquiv Ag (Fin c)) fg))) ≃ₗ[Ag] Bg)
    (res : ProjectiveResolution
      (ModuleCat.of Ag (ULift.{u} (Ag ⧸ Ideal.span (Set.range ((dotProductEquiv Ag (Fin c)) fg))))))
    (isoK : res.complex ≅ TauCeti.koszulComplex ((dotProductEquiv Ag (Fin c)) fg))
    (θquot : Abelian.Ext (ModuleCat.of Ag Bg) (ModuleCat.of Ag Lg) c ≃ₗ[Ag]
      (HBq ⊗[Ag] Lg))
    (hP : Module.IsTorsionBySet Ag Pg Ig),
    letI : Module Bg Pg := Module.IsTorsionBySet.module hP
    let HBg := (Pg →ₗ[Bg] Bg) ⊗[Bg] ((⋀[Bg]^c Ig.Cotangent) →ₗ[Bg] Bg)
    letI : Module Ag HBg := Module.compHom HBg (Ideal.Quotient.mk Ig)
    let Targetg := HBg ⊗[Ag] Lg
    letI : Module A Targetg := Module.compHom Targetg (algebraMap A Ag)
    let HB := (P →ₗ[B] B) ⊗[B] ((⋀[B]^c I.Cotangent) →ₗ[B] B)
    letI : Module A HB := Module.compHom HB (Ideal.Quotient.mk I)
    let Target := HB ⊗[A] L
    ∃ (θg : Abelian.Ext (F.obj (ModuleCat.of A P)) (F.obj (ModuleCat.of A L)) c ≃ₗ[Ag]
          Targetg)
      (eExt : LocalizedModule S (Abelian.Ext (ModuleCat.of A P) (ModuleCat.of A L) c) ≃ₗ[Ag]
        Abelian.Ext (F.obj (ModuleCat.of A P)) (F.obj (ModuleCat.of A L)) c)
      (targetMap : Target →ₗ[A] Targetg)
      (hTarget : IsLocalizedModule S targetMap),
      Module.Invertible Ag Lg ∧
      (∀ i, bg i = Ig.toCotangent ⟨fg i, by
        apply Ideal.subset_span
        change fg i ∈ List.ofFn fg
        rw [List.mem_ofFn']
        exact ⟨i, rfl⟩⟩) ∧
      (∀ a, eIJ (Ideal.Quotient.mk (Ideal.span (Set.range ((dotProductEquiv Ag (Fin c)) fg))) a) =
          Ideal.Quotient.mk Ig a) ∧
      res.π = isoK.hom ≫ koszulAugmentationChainMap Ag (Fin c → Ag)
        ((dotProductEquiv Ag (Fin c)) fg) ∧
      (∀ (l : Lg)
        (hf0 : res.complex.d (c + 1) c ≫
            (isoK.hom.f c ≫ ModuleCat.ofHom
              (LinearMap.smulRight
                (exteriorPower.ιMultiDual Ag c (Pi.basisFun Ag (Fin c)) topS) l)) = 0),
        θquot
            (Abelian.Ext.precompOfLinear
              (Abelian.Ext.mk₀ (ModuleCat.ofHom
                ((ULift.moduleEquiv (R := Ag)
                    (M := Ag ⧸ Ideal.span (Set.range ((dotProductEquiv Ag (Fin c)) fg)))).symm.toLinearMap.comp
                  eIJ.symm.toLinearMap)))
              Ag (ModuleCat.of Ag Lg) (zero_add c)
              (res.extMk
                (isoK.hom.f c ≫ ModuleCat.ofHom
                  (LinearMap.smulRight
                    (exteriorPower.ιMultiDual Ag c (Pi.basisFun Ag (Fin c)) topS) l))
                (c + 1) rfl hf0)) =
            ((LinearMap.id : Bg →ₗ[Bg] Bg) ⊗ₜ[Bg]
              (exteriorPower.ιMultiDual Bg c bg topS)) ⊗ₜ[Ag] l) ∧
      Module.Invertible Bg Pg ∧
      (∀ (φ : P →ₗ[B] B) (ω : (⋀[B]^c I.Cotangent) →ₗ[B] B) (l : L),
        ∃ (φg : Pg →ₗ[Bg] Bg) (ωg : (⋀[Bg]^c Ig.Cotangent) →ₗ[Bg] Bg),
          (∀ p : P, φg ((Shrink.linearEquiv Ag (LocalizedModule S P)).symm
              (LocalizedModule.mk p (1 : S))) = qB (φ p)) ∧
          (∀ m : Fin c → I.Cotangent,
            ωg (exteriorPower.ιMulti Bg c (fun i => cot (m i))) =
              qB (ω (exteriorPower.ιMulti B c m))) ∧
          targetMap ((φ ⊗ₜ[B] ω) ⊗ₜ[A] l) =
            (φg ⊗ₜ[Bg] ωg) ⊗ₜ[Ag]
              ((Shrink.linearEquiv Ag (LocalizedModule S L)).symm
                (LocalizedModule.mk l (1 : S)))) ∧
      (∀ x, eExt (LocalizedModule.mk x (1 : S)) =
        Abelian.Ext.mapExactFunctor F x) ∧
      (letI : IsLocalizedModule S targetMap := hTarget
       let hbij : Function.Bijective (IsLocalizedModule.fromLocalizedModule S targetMap) :=
         IsLocalizedModule.fromLocalizedModule.bij S targetMap
       Function.Bijective (IsLocalizedModule.fromLocalizedModule S targetMap) ∧
       ∀ x, IsLocalizedModule.fromLocalizedModule S targetMap
           (LocalizedModule.mk ((Fam.toFun L P) x) (1 : S)) =
         θg (eExt (LocalizedModule.mk x (1 : S)))) ∧
      (∀ (eB : Pg ≃ₗ[Bg] Bg)
        (y : Abelian.Ext (ModuleCat.of Ag Bg) (ModuleCat.of Ag Lg) c),
        let homMap : (Bg →ₗ[Bg] Bg) →ₗ[Bg] (Pg →ₗ[Bg] Bg) :=
          LinearMap.lcomp Bg Bg eB.toLinearMap
        let mid : ((Bg →ₗ[Bg] Bg) ⊗[Bg] ((⋀[Bg]^c Ig.Cotangent) →ₗ[Bg] Bg)) →ₗ[Bg]
            HBg :=
          TensorProduct.map homMap
            (LinearMap.id : ((⋀[Bg]^c Ig.Cotangent) →ₗ[Bg] Bg) →ₗ[Bg]
              ((⋀[Bg]^c Ig.Cotangent) →ₗ[Bg] Bg))
        let midA : ((Bg →ₗ[Bg] Bg) ⊗[Bg] ((⋀[Bg]^c Ig.Cotangent) →ₗ[Bg] Bg)) →ₗ[Ag]
            HBg := {
          toFun := mid
          map_add' := mid.map_add
          map_smul' := fun a x => mid.map_smul (Ideal.Quotient.mk Ig a) x }
        let eAg : Pg →ₗ[Ag] Bg := {
          toFun := eB
          map_add' := eB.map_add
          map_smul' := fun a x => eB.map_smul (Ideal.Quotient.mk Ig a) x }
        θg (Abelian.Ext.precompOfLinear
            (Abelian.Ext.mk₀ (ModuleCat.ofHom eAg))
            Ag (ModuleCat.of Ag Lg) (zero_add c) y) =
            TensorProduct.map midA (LinearMap.id : Lg →ₗ[Ag] Lg) (θquot y))

/-- The localization spec at `(L, g, P)` unpacks to
`weaklyRegularTopExtLocalizedFamily_specPackage`: the proof components are
exactly those of the spec, repackaged. -/
theorem weaklyRegularTopExtLocalizedFamily_unpack_spec
    {A : Type u} [CommRing A] [IsNoetherianRing A] {c : ℕ} (f : Fin c → A)
    (Fam : KoszulTopExtFamily f)
    (hFam : weaklyRegularTopExtLocalizationSpec f Fam)
    (L : Type u) [AddCommGroup L] [Module A L] [Module.Invertible A L] (g : A)
    (P : Type u) [AddCommGroup P]
      [Module (A ⧸ Ideal.ofList (List.ofFn f)) P] [Module A P]
      [IsScalarTower A (A ⧸ Ideal.ofList (List.ofFn f)) P]
      [Module.Invertible (A ⧸ Ideal.ofList (List.ofFn f)) P] :
    weaklyRegularTopExtLocalizedFamily_specPackage f Fam L g P := by
  rw [weaklyRegularTopExtLocalizationSpec_def] at hFam
  obtain ⟨_, _, _, hLg, bg, hbg, eIJ, res, isoK, θquot, heIJ, hπ, _, _, _, hform,
    hPall, _⟩ := hFam L g
  obtain ⟨hP, hInv, _, _, θg, eExt, targetMap, hTarget, hpure, heExt, hfrom,
    hnat⟩ := hPall P
  exact ⟨bg, eIJ, res, isoK, θquot, hP, θg, eExt, targetMap, hTarget, hLg, hbg, heIJ,
    hπ, hform, hInv, hpure, heExt, hfrom, hnat⟩

end HodgeAtoms
