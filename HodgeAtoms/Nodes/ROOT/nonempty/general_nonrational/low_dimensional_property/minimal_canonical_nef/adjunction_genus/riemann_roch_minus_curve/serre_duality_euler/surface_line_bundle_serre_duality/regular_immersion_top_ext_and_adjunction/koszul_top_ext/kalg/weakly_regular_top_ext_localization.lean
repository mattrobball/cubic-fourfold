module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Category.ModuleCat.Ext.HasExt
public import Mathlib.Algebra.Category.ModuleCat.Localization
public import Mathlib.Algebra.Homology.DerivedCategory.Ext.Map
public import Mathlib.CategoryTheory.Abelian.Projective.Ext
public import Mathlib.LinearAlgebra.ExteriorPower.Basis
public import Mathlib.RingTheory.Ideal.Cotangent
public import Mathlib.RingTheory.PicardGroup
public import Mathlib.RingTheory.Regular.Flat
public import Mathlib.RingTheory.Regular.RegularSequence
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.low_dimensional_property.minimal_canonical_nef.adjunction_genus.riemann_roch_minus_curve.serre_duality_euler.surface_line_bundle_serre_duality.regular_immersion_top_ext_and_adjunction.koszul_top_ext.koszul_top_family

import Mathlib.Algebra.Module.LocalizedModule.IsLocalization
import Mathlib.RingTheory.Finiteness.Basic
import Mathlib.RingTheory.Localization.Module
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.low_dimensional_property.minimal_canonical_nef.adjunction_genus.riemann_roch_minus_curve.serre_duality_euler.surface_line_bundle_serre_duality.regular_immersion_top_ext_and_adjunction.koszul_top_ext.kalg.weakly_regular_top_ext_family
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.low_dimensional_property.minimal_canonical_nef.adjunction_genus.riemann_roch_minus_curve.serre_duality_euler.surface_line_bundle_serre_duality.regular_immersion_top_ext_and_adjunction.koszul_top_ext.kalg.weakly_regular_top_ext_torsion
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.low_dimensional_property.minimal_canonical_nef.adjunction_genus.riemann_roch_minus_curve.serre_duality_euler.surface_line_bundle_serre_duality.regular_immersion_top_ext_and_adjunction.koszul_top_ext.kalg.localized_quotient_shrink_linear_equiv
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.low_dimensional_property.minimal_canonical_nef.adjunction_genus.riemann_roch_minus_curve.serre_duality_euler.surface_line_bundle_serre_duality.regular_immersion_top_ext_and_adjunction.koszul_top_ext.kalg.localized_invertible_module_shrink_invertible
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.low_dimensional_property.minimal_canonical_nef.adjunction_genus.riemann_roch_minus_curve.serre_duality_euler.surface_line_bundle_serre_duality.regular_immersion_top_ext_and_adjunction.koszul_top_ext.kalg.weakly_regular_top_ext_localization.canonical_family
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.low_dimensional_property.minimal_canonical_nef.adjunction_genus.riemann_roch_minus_curve.serre_duality_euler.surface_line_bundle_serre_duality.regular_immersion_top_ext_and_adjunction.koszul_top_ext.kalg.weakly_regular_top_ext_localization.dual_loc
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.low_dimensional_property.minimal_canonical_nef.adjunction_genus.riemann_roch_minus_curve.serre_duality_euler.surface_line_bundle_serre_duality.regular_immersion_top_ext_and_adjunction.koszul_top_ext.kalg.weakly_regular_top_ext_localization.koszul_loc
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.low_dimensional_property.minimal_canonical_nef.adjunction_genus.riemann_roch_minus_curve.serre_duality_euler.surface_line_bundle_serre_duality.regular_immersion_top_ext_and_adjunction.koszul_top_ext.kalg.weakly_regular_top_ext_localization.ext_loc
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.low_dimensional_property.minimal_canonical_nef.adjunction_genus.riemann_roch_minus_curve.serre_duality_euler.surface_line_bundle_serre_duality.regular_immersion_top_ext_and_adjunction.koszul_top_ext.kalg.weakly_regular_top_ext_localization.inner
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.low_dimensional_property.minimal_canonical_nef.adjunction_genus.riemann_roch_minus_curve.serre_duality_euler.surface_line_bundle_serre_duality.regular_immersion_top_ext_and_adjunction.koszul_top_ext.kalg.weakly_regular_top_ext_localization.hunit
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.low_dimensional_property.minimal_canonical_nef.adjunction_genus.riemann_roch_minus_curve.serre_duality_euler.surface_line_bundle_serre_duality.regular_immersion_top_ext_and_adjunction.koszul_top_ext.kalg.weakly_regular_top_ext_localization.tmulscale
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.low_dimensional_property.minimal_canonical_nef.adjunction_genus.riemann_roch_minus_curve.serre_duality_euler.surface_line_bundle_serre_duality.regular_immersion_top_ext_and_adjunction.koszul_top_ext.kalg.weakly_regular_top_ext_localization.omegaunique
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.low_dimensional_property.minimal_canonical_nef.adjunction_genus.riemann_roch_minus_curve.serre_duality_euler.surface_line_bundle_serre_duality.regular_immersion_top_ext_and_adjunction.koszul_top_ext.kalg.weakly_regular_top_ext_localization.gen

public section

open CategoryTheory
open scoped TensorProduct

namespace HodgeAtoms

universe u

/-- There exists a Koszul top-Ext family (the canonical one) whose isomorphism is compatible
with the canonical localization maps at every element. -/
@[blueprint "ROOT.nonempty.general_nonrational.low_dimensional_property.minimal_canonical_nef.adjunction_genus.riemann_roch_minus_curve.serre_duality_euler.surface_line_bundle_serre_duality.regular_immersion_top_ext_and_adjunction.koszul_top_ext.kalg.weakly_regular_top_ext_localization"]
theorem weaklyRegularTopExtLocalization
    {A : Type u} [CommRing A] [IsNoetherianRing A] {c : ℕ} (f : Fin c → A)
    (hf : RingTheory.Sequence.IsWeaklyRegular A (List.ofFn f)) :
    ∃ F : KoszulTopExtFamily f,
    let I : Ideal A := Ideal.ofList (List.ofFn f)
    let B := A ⧸ I
    let E := Fin c → A
    let topS : Set.powersetCard (Fin c) c :=
      ⟨Finset.univ, by
        rw [Set.powersetCard.mem_iff]
        simp [Finset.card_univ, Fintype.card_fin]⟩
    let θ := F.toFun
    (∀ (L : Type u) [AddCommGroup L] [Module A L] [Module.Invertible A L] (g : A),
      let S := Submonoid.powers g
      let Ag := Localization S
      let fg : Fin c → Ag := fun i => algebraMap A Ag (f i)
      let Ig : Ideal Ag := Ideal.ofList (List.ofFn fg)
      let Bg := Ag ⧸ Ig
      let F := ModuleCat.localizedModuleFunctor S
      let Lg := Shrink.{u} (LocalizedModule S L)
      let hle : I ≤ Ig.comap (algebraMap A Ag) := by
        have hIg : Ig = I.map (algebraMap A Ag) := by
          simp only [Ig, I, fg, Ideal.map_ofList, List.map_ofFn]
          rfl
        rw [hIg]
        exact Ideal.le_comap_map
      let qB : B →+* Bg := Ideal.quotientMap Ig (algebraMap A Ag) hle
      let cot : I.Cotangent →ₗ[A] Ig.Cotangent :=
        Ideal.mapCotangent I Ig (Algebra.ofId A Ag) hle
      Module.Flat A Ag ∧
      Ig = I.map (algebraMap A Ag) ∧
      RingTheory.Sequence.IsWeaklyRegular Ag (List.ofFn fg) ∧
      Module.Invertible Ag Lg ∧
      (∃ bg : Module.Basis (Fin c) Bg Ig.Cotangent,
        (∀ i, bg i = Ig.toCotangent ⟨fg i, by
          apply Ideal.subset_span
          change fg i ∈ List.ofFn fg
          rw [List.mem_ofFn']
          exact ⟨i, rfl⟩⟩) ∧
        (let φg : Module.Dual Ag (Fin c → Ag) := dotProductEquiv Ag (Fin c) fg
         let Zg := ModuleCat.of Ag (ULift.{u} (Ag ⧸ Ideal.span (Set.range φg)))
         let HBq := (Bg →ₗ[Bg] Bg) ⊗[Bg] ((⋀[Bg]^c Ig.Cotangent) →ₗ[Bg] Bg)
         letI : Module Ag HBq := Module.compHom HBq (Ideal.Quotient.mk Ig)
         ∃ (eIJ : (Ag ⧸ Ideal.span (Set.range φg)) ≃ₗ[Ag] Bg)
           (res : ProjectiveResolution Zg) (isoK : res.complex ≅ TauCeti.koszulComplex φg)
           (θquot : Abelian.Ext (ModuleCat.of Ag Bg) (ModuleCat.of Ag Lg) c ≃ₗ[Ag]
             (HBq ⊗[Ag] Lg)),
           (∀ a, eIJ (Ideal.Quotient.mk (Ideal.span (Set.range φg)) a) =
               Ideal.Quotient.mk Ig a) ∧
           res.π = isoK.hom ≫ koszulAugmentationChainMap Ag (Fin c → Ag) φg ∧
           Module.IsTorsionBySet Ag
             (Abelian.Ext (ModuleCat.of Ag Bg) (ModuleCat.of Ag Lg) c) Ig ∧
           Module.IsTorsionBySet Ag (HBq ⊗[Ag] Lg) Ig ∧
           (∀ l : Lg,
             res.complex.d (c + 1) c ≫
               (isoK.hom.f c ≫ ModuleCat.ofHom
                 (LinearMap.smulRight
                   (exteriorPower.ιMultiDual Ag c (Pi.basisFun Ag (Fin c)) topS) l)) = 0) ∧
           (∀ (l : Lg)
             (hf0 : res.complex.d (c + 1) c ≫
                 (isoK.hom.f c ≫ ModuleCat.ofHom
                   (LinearMap.smulRight
                     (exteriorPower.ιMultiDual Ag c (Pi.basisFun Ag (Fin c)) topS) l)) = 0),
             θquot
                 (Abelian.Ext.precompOfLinear
                   (Abelian.Ext.mk₀ (ModuleCat.ofHom
                     ((ULift.moduleEquiv (R := Ag)
                         (M := Ag ⧸ Ideal.span (Set.range φg))).symm.toLinearMap.comp
                       eIJ.symm.toLinearMap)))
                   Ag (ModuleCat.of Ag Lg) (zero_add c)
                   (res.extMk
                     (isoK.hom.f c ≫ ModuleCat.ofHom
                       (LinearMap.smulRight
                         (exteriorPower.ιMultiDual Ag c (Pi.basisFun Ag (Fin c)) topS) l))
                     (c + 1) rfl hf0)) =
               ((LinearMap.id : Bg →ₗ[Bg] Bg) ⊗ₜ[Bg]
                 (exteriorPower.ιMultiDual Bg c bg topS)) ⊗ₜ[Ag] l) ∧
         (∀ (P : Type u) [AddCommGroup P] [Module B P] [Module A P] [IsScalarTower A B P]
             [Module.Invertible B P],
           let Pg := Shrink.{u} (LocalizedModule S P)
           ∃ hP : Module.IsTorsionBySet Ag Pg Ig,
             letI : Module Bg Pg := Module.IsTorsionBySet.module hP
             let HBg := (Pg →ₗ[Bg] Bg) ⊗[Bg] ((⋀[Bg]^c Ig.Cotangent) →ₗ[Bg] Bg)
             letI : Module Ag HBg := Module.compHom HBg (Ideal.Quotient.mk Ig)
             let Targetg := HBg ⊗[Ag] Lg
             letI : Module A Targetg := Module.compHom Targetg (algebraMap A Ag)
             let HB := (P →ₗ[B] B) ⊗[B] ((⋀[B]^c I.Cotangent) →ₗ[B] B)
             letI : Module A HB := Module.compHom HB (Ideal.Quotient.mk I)
             let Target := HB ⊗[A] L
             Module.Invertible Bg Pg ∧
             Module.IsTorsionBySet Ag
               (Abelian.Ext (F.obj (ModuleCat.of A P)) (F.obj (ModuleCat.of A L)) c) Ig ∧
             Module.IsTorsionBySet Ag Targetg Ig ∧
             ∃ (θg : Abelian.Ext (F.obj (ModuleCat.of A P)) (F.obj (ModuleCat.of A L)) c ≃ₗ[Ag]
                   Targetg)
               (eExt : LocalizedModule S
                   (Abelian.Ext (ModuleCat.of A P) (ModuleCat.of A L) c) ≃ₗ[Ag]
                 Abelian.Ext (F.obj (ModuleCat.of A P)) (F.obj (ModuleCat.of A L)) c)
               (targetMap : Target →ₗ[A] Targetg)
               (hTarget : IsLocalizedModule S targetMap),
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
                    (LocalizedModule.mk ((θ L P) x) (1 : S)) =
                  θg (eExt (LocalizedModule.mk x (1 : S)))) ∧
               (∀ (eB : Pg ≃ₗ[Bg] Bg)
                 (y : Abelian.Ext (ModuleCat.of Ag Bg) (ModuleCat.of Ag Lg) c),
                 let homMap : (Bg →ₗ[Bg] Bg) →ₗ[Bg] (Pg →ₗ[Bg] Bg) :=
                   LinearMap.lcomp Bg Bg eB.toLinearMap
                 let mid : HBq →ₗ[Bg] HBg :=
                   TensorProduct.map homMap
                     (LinearMap.id : ((⋀[Bg]^c Ig.Cotangent) →ₗ[Bg] Bg) →ₗ[Bg]
                       ((⋀[Bg]^c Ig.Cotangent) →ₗ[Bg] Bg))
                 let midA : HBq →ₗ[Ag] HBg := {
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
                   TensorProduct.map midA (LinearMap.id : Lg →ₗ[Ag] Lg) (θquot y))) ∧
        (let PgB := Shrink.{u} (LocalizedModule S B)
         ∃ hPB : Module.IsTorsionBySet Ag PgB Ig,
           letI : Module Bg PgB := Module.IsTorsionBySet.module hPB
           ∃ eB : PgB ≃ₗ[Bg] Bg,
             ∀ a, eB ((Shrink.linearEquiv Ag (LocalizedModule S B)).symm
                 (LocalizedModule.mk (Ideal.Quotient.mk I a) (1 : S))) =
               Ideal.Quotient.mk Ig (algebraMap A Ag a))))) := by
  classical
  let I : Ideal A := Ideal.ofList (List.ofFn f)
  let B := A ⧸ I
  let topS : Set.powersetCard (Fin c) c :=
    ⟨Finset.univ, by
      rw [Set.powersetCard.mem_iff]
      simp [Finset.card_univ, Fintype.card_fin]⟩
  obtain ⟨F0⟩ := weaklyRegularTopExtFamily f hf
  obtain ⟨Fam, _, hFam_nat⟩ := weaklyRegularTopExtCanonicalFamily f F0
  refine ⟨Fam, ?_⟩
  intro _ _ _ _ _ L _ _ _ g
  let S := Submonoid.powers g
  let Ag := Localization S
  let fg : Fin c → Ag := fun i => algebraMap A Ag (f i)
  let Ig : Ideal Ag := Ideal.ofList (List.ofFn fg)
  let Bg := Ag ⧸ Ig
  let F := ModuleCat.localizedModuleFunctor.{u} S
  let Lg := Shrink.{u} (LocalizedModule S L)
  have hIg : Ig = I.map (algebraMap A Ag) := by
    simp only [Ig, I, fg, Ideal.map_ofList, List.map_ofFn]
    rfl
  let hle : I ≤ Ig.comap (algebraMap A Ag) := by
    rw [hIg]; exact Ideal.le_comap_map
  let qB : B →+* Bg := Ideal.quotientMap Ig (algebraMap A Ag) hle
  let cot : I.Cotangent →ₗ[A] Ig.Cotangent :=
    Ideal.mapCotangent I Ig (Algebra.ofId A Ag) hle
  have hFlat : Module.Flat A Ag := Localization.flat A S
  have hfg : RingTheory.Sequence.IsWeaklyRegular Ag (List.ofFn fg) := by
    have h1 := hf.of_flat (S := Ag)
    rwa [List.map_ofFn] at h1
  have hLg : Module.Invertible Ag Lg := by
    let eL : LocalizedModule S L ≃ₗ[Ag] Lg := (Shrink.linearEquiv Ag (LocalizedModule S L)).symm
    exact Module.Invertible.congr eL
  obtain ⟨bf, hbf, eIJ, res, isoK, heIJ, hres, hcocyc_f, hkf⟩ :=
    Fam.koszul_formula L f hf rfl
  obtain ⟨Fg0⟩ := weaklyRegularTopExtFamily fg hfg
  obtain ⟨Fg, _, hFg_nat⟩ := weaklyRegularTopExtCanonicalFamily fg Fg0
  obtain ⟨bg, hbg, eIJg, resg, isoKg, heIJg, hresg, hcocyc_fg, hkfg⟩ :=
    Fg.koszul_formula Lg fg hfg rfl
  have hbg_cot (i : Fin c) : bg i = cot (bf i) := by
    rw [hbg i, hbf i]
    exact (Ideal.mapCotangent_toCotangent I Ig (Algebra.ofId A Ag) hle ⟨f i, _⟩).symm
  have htor_quot := weaklyRegularTopExtTorsion fg Fg Lg Bg
  -- Quotient shrink equiv `eB : PgB ≃ₗ[Bg] Bg`.
  have hPB_eB :
      let PgB := Shrink.{u} (LocalizedModule S B)
      ∃ hPB : Module.IsTorsionBySet Ag PgB Ig,
        letI : Module Bg PgB := Module.IsTorsionBySet.module hPB
        ∃ eB : PgB ≃ₗ[Bg] Bg,
          ∀ a, eB ((Shrink.linearEquiv Ag (LocalizedModule S B)).symm
              (LocalizedModule.mk (Ideal.Quotient.mk I a) (1 : S))) =
            Ideal.Quotient.mk Ig (algebraMap A Ag a) := by
    obtain ⟨hPB', eB', heB'⟩ := localizedQuotientShrinkLinearEquiv S I
    have hPB : Module.IsTorsionBySet Ag (Shrink.{u} (LocalizedModule S B)) Ig := by
      rwa [hIg]
    letI : Module Bg (Shrink.{u} (LocalizedModule S B)) := Module.IsTorsionBySet.module hPB
    letI : Module (Ag ⧸ I.map (algebraMap A Ag)) (Shrink.{u} (LocalizedModule S B)) :=
      Module.IsTorsionBySet.module hPB'
    let qEq : (Ag ⧸ I.map (algebraMap A Ag)) ≃+* Bg := Ideal.quotEquivOfEq hIg.symm
    refine ⟨hPB,
      { toFun := fun x => qEq (eB' x)
        invFun := fun y => eB'.symm (qEq.symm y)
        left_inv := fun x => by simp
        right_inv := fun y => by simp
        map_add' := fun x y => by simp
        map_smul' := fun b x => by
          obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective b
          change qEq (eB' (r • x)) = Ideal.Quotient.mk Ig r * qEq (eB' x)
          have hr : eB' (r • x) = Ideal.Quotient.mk (I.map (algebraMap A Ag)) r • eB' x :=
            eB'.map_smul (Ideal.Quotient.mk (I.map (algebraMap A Ag)) r) x
          rw [hr, smul_eq_mul, map_mul]
          rfl },
      fun a => by
        change qEq (eB' ((Shrink.linearEquiv Ag (LocalizedModule S B)).symm
          (LocalizedModule.mk (Ideal.Quotient.mk I a) (1 : S)))) = _
        rw [heB' a]
        rfl⟩
  refine ⟨hFlat, hIg, hfg, hLg, bg, hbg, eIJg, resg, isoKg, Fg.toFun Lg Bg,
    heIJg, hresg, htor_quot.1, htor_quot.2, hcocyc_fg, hkfg, ?_, hPB_eB⟩
  obtain ⟨hPB, eB, heB⟩ := hPB_eB
  letI : Module Bg (Shrink.{u} (LocalizedModule S B)) := Module.IsTorsionBySet.module hPB
  exact weaklyRegularTopExtLocalizationInner f L g Fam Fg hFam_nat hFg_nat bf eIJ res isoK
    heIJ hres hcocyc_f hLg hkf bg eIJg resg isoKg heIJg hresg hcocyc_fg hkfg hPB eB heB hIg
    hle hbg_cot (Fg.toFun Lg Bg) rfl

/-- The canonical Koszul top-Ext family for a weakly regular sequence over a Noetherian
ring, chosen once from `weaklyRegularTopExtLocalization` so other files name this family
instead of choosing the existential themselves. Its localization specification is
`weaklyRegularTopExtLocalizedFamily_spec`. The choice is canonical: any family satisfying
`weaklyRegularTopExtLocalizationSpec` equals this family, by uniqueness
`weaklyRegularTopExtLocalizedFamily_unique` (API
`weaklyRegularTopExtLocalizedFamily_eq_of_spec`). -/
noncomputable def weaklyRegularTopExtLocalizedFamily
    {A : Type u} [CommRing A] [IsNoetherianRing A] {c : ℕ} (f : Fin c → A)
    (hf : RingTheory.Sequence.IsWeaklyRegular A (List.ofFn f)) :
    KoszulTopExtFamily f :=
  (weaklyRegularTopExtLocalization f hf).choose

/-- The named family `weaklyRegularTopExtLocalizedFamily` satisfies the localization
property of `weaklyRegularTopExtLocalization`. -/
theorem weaklyRegularTopExtLocalizedFamily_spec
    {A : Type u} [CommRing A] [IsNoetherianRing A] {c : ℕ} (f : Fin c → A)
    (hf : RingTheory.Sequence.IsWeaklyRegular A (List.ofFn f)) :
    let F : KoszulTopExtFamily f := weaklyRegularTopExtLocalizedFamily f hf
    let I : Ideal A := Ideal.ofList (List.ofFn f)
    let B := A ⧸ I
    let E := Fin c → A
    let topS : Set.powersetCard (Fin c) c :=
      ⟨Finset.univ, by
        rw [Set.powersetCard.mem_iff]
        simp [Finset.card_univ, Fintype.card_fin]⟩
    let θ := F.toFun
    (∀ (L : Type u) [AddCommGroup L] [Module A L] [Module.Invertible A L] (g : A),
      let S := Submonoid.powers g
      let Ag := Localization S
      let fg : Fin c → Ag := fun i => algebraMap A Ag (f i)
      let Ig : Ideal Ag := Ideal.ofList (List.ofFn fg)
      let Bg := Ag ⧸ Ig
      let F := ModuleCat.localizedModuleFunctor S
      let Lg := Shrink.{u} (LocalizedModule S L)
      let hle : I ≤ Ig.comap (algebraMap A Ag) := by
        have hIg : Ig = I.map (algebraMap A Ag) := by
          simp only [Ig, I, fg, Ideal.map_ofList, List.map_ofFn]
          rfl
        rw [hIg]
        exact Ideal.le_comap_map
      let qB : B →+* Bg := Ideal.quotientMap Ig (algebraMap A Ag) hle
      let cot : I.Cotangent →ₗ[A] Ig.Cotangent :=
        Ideal.mapCotangent I Ig (Algebra.ofId A Ag) hle
      Module.Flat A Ag ∧
      Ig = I.map (algebraMap A Ag) ∧
      RingTheory.Sequence.IsWeaklyRegular Ag (List.ofFn fg) ∧
      Module.Invertible Ag Lg ∧
      (∃ bg : Module.Basis (Fin c) Bg Ig.Cotangent,
        (∀ i, bg i = Ig.toCotangent ⟨fg i, by
          apply Ideal.subset_span
          change fg i ∈ List.ofFn fg
          rw [List.mem_ofFn']
          exact ⟨i, rfl⟩⟩) ∧
        (let φg : Module.Dual Ag (Fin c → Ag) := dotProductEquiv Ag (Fin c) fg
         let Zg := ModuleCat.of Ag (ULift.{u} (Ag ⧸ Ideal.span (Set.range φg)))
         let HBq := (Bg →ₗ[Bg] Bg) ⊗[Bg] ((⋀[Bg]^c Ig.Cotangent) →ₗ[Bg] Bg)
         letI : Module Ag HBq := Module.compHom HBq (Ideal.Quotient.mk Ig)
         ∃ (eIJ : (Ag ⧸ Ideal.span (Set.range φg)) ≃ₗ[Ag] Bg)
           (res : ProjectiveResolution Zg) (isoK : res.complex ≅ TauCeti.koszulComplex φg)
           (θquot : Abelian.Ext (ModuleCat.of Ag Bg) (ModuleCat.of Ag Lg) c ≃ₗ[Ag]
             (HBq ⊗[Ag] Lg)),
           (∀ a, eIJ (Ideal.Quotient.mk (Ideal.span (Set.range φg)) a) =
               Ideal.Quotient.mk Ig a) ∧
           res.π = isoK.hom ≫ koszulAugmentationChainMap Ag (Fin c → Ag) φg ∧
           Module.IsTorsionBySet Ag
             (Abelian.Ext (ModuleCat.of Ag Bg) (ModuleCat.of Ag Lg) c) Ig ∧
           Module.IsTorsionBySet Ag (HBq ⊗[Ag] Lg) Ig ∧
           (∀ l : Lg,
             res.complex.d (c + 1) c ≫
               (isoK.hom.f c ≫ ModuleCat.ofHom
                 (LinearMap.smulRight
                   (exteriorPower.ιMultiDual Ag c (Pi.basisFun Ag (Fin c)) topS) l)) = 0) ∧
           (∀ (l : Lg)
             (hf0 : res.complex.d (c + 1) c ≫
                 (isoK.hom.f c ≫ ModuleCat.ofHom
                   (LinearMap.smulRight
                     (exteriorPower.ιMultiDual Ag c (Pi.basisFun Ag (Fin c)) topS) l)) = 0),
             θquot
                 (Abelian.Ext.precompOfLinear
                   (Abelian.Ext.mk₀ (ModuleCat.ofHom
                     ((ULift.moduleEquiv (R := Ag)
                         (M := Ag ⧸ Ideal.span (Set.range φg))).symm.toLinearMap.comp
                       eIJ.symm.toLinearMap)))
                   Ag (ModuleCat.of Ag Lg) (zero_add c)
                   (res.extMk
                     (isoK.hom.f c ≫ ModuleCat.ofHom
                       (LinearMap.smulRight
                         (exteriorPower.ιMultiDual Ag c (Pi.basisFun Ag (Fin c)) topS) l))
                     (c + 1) rfl hf0)) =
               ((LinearMap.id : Bg →ₗ[Bg] Bg) ⊗ₜ[Bg]
                 (exteriorPower.ιMultiDual Bg c bg topS)) ⊗ₜ[Ag] l) ∧
        (∀ (P : Type u) [AddCommGroup P] [Module B P] [Module A P] [IsScalarTower A B P]
            [Module.Invertible B P],
          let Pg := Shrink.{u} (LocalizedModule S P)
          ∃ hP : Module.IsTorsionBySet Ag Pg Ig,
            letI : Module Bg Pg := Module.IsTorsionBySet.module hP
            let HBg := (Pg →ₗ[Bg] Bg) ⊗[Bg] ((⋀[Bg]^c Ig.Cotangent) →ₗ[Bg] Bg)
            letI : Module Ag HBg := Module.compHom HBg (Ideal.Quotient.mk Ig)
            let Targetg := HBg ⊗[Ag] Lg
            letI : Module A Targetg := Module.compHom Targetg (algebraMap A Ag)
            let HB := (P →ₗ[B] B) ⊗[B] ((⋀[B]^c I.Cotangent) →ₗ[B] B)
            letI : Module A HB := Module.compHom HB (Ideal.Quotient.mk I)
            let Target := HB ⊗[A] L
            Module.Invertible Bg Pg ∧
            Module.IsTorsionBySet Ag
              (Abelian.Ext (F.obj (ModuleCat.of A P)) (F.obj (ModuleCat.of A L)) c) Ig ∧
            Module.IsTorsionBySet Ag Targetg Ig ∧
            ∃ (θg : Abelian.Ext (F.obj (ModuleCat.of A P)) (F.obj (ModuleCat.of A L)) c ≃ₗ[Ag]
                  Targetg)
              (eExt : LocalizedModule S
                  (Abelian.Ext (ModuleCat.of A P) (ModuleCat.of A L) c) ≃ₗ[Ag]
                Abelian.Ext (F.obj (ModuleCat.of A P)) (F.obj (ModuleCat.of A L)) c)
              (targetMap : Target →ₗ[A] Targetg)
              (hTarget : IsLocalizedModule S targetMap),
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
                   (LocalizedModule.mk ((θ L P) x) (1 : S)) =
                 θg (eExt (LocalizedModule.mk x (1 : S)))) ∧
              (∀ (eB : Pg ≃ₗ[Bg] Bg)
                (y : Abelian.Ext (ModuleCat.of Ag Bg) (ModuleCat.of Ag Lg) c),
                let homMap : (Bg →ₗ[Bg] Bg) →ₗ[Bg] (Pg →ₗ[Bg] Bg) :=
                  LinearMap.lcomp Bg Bg eB.toLinearMap
                let mid : HBq →ₗ[Bg] HBg :=
                  TensorProduct.map homMap
                    (LinearMap.id : ((⋀[Bg]^c Ig.Cotangent) →ₗ[Bg] Bg) →ₗ[Bg]
                      ((⋀[Bg]^c Ig.Cotangent) →ₗ[Bg] Bg))
                let midA : HBq →ₗ[Ag] HBg := {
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
                  TensorProduct.map midA (LinearMap.id : Lg →ₗ[Ag] Lg) (θquot y))) ∧
        (let PgB := Shrink.{u} (LocalizedModule S B)
         ∃ hPB : Module.IsTorsionBySet Ag PgB Ig,
           letI : Module Bg PgB := Module.IsTorsionBySet.module hPB
           ∃ eB : PgB ≃ₗ[Bg] Bg,
             ∀ a, eB ((Shrink.linearEquiv Ag (LocalizedModule S B)).symm
                 (LocalizedModule.mk (Ideal.Quotient.mk I a) (1 : S))) =
               Ideal.Quotient.mk Ig (algebraMap A Ag a))))) := by
  exact (weaklyRegularTopExtLocalization f hf).choose_spec

/-- Localization property of a Koszul top-Ext family for an arbitrary sequence
`f : Fin c → A` over a Noetherian ring (no weak-regularity hypothesis on `f`).
Body sealed; unfold via the companion API `weaklyRegularTopExtLocalizationSpec_def`. -/
def weaklyRegularTopExtLocalizationSpec
    {A : Type u} [CommRing A] [IsNoetherianRing A] {c : ℕ} (f : Fin c → A)
    (Fam : KoszulTopExtFamily f) : Prop :=
  let I : Ideal A := Ideal.ofList (List.ofFn f)
  let B := A ⧸ I
  let topS : Set.powersetCard (Fin c) c :=
    ⟨Finset.univ, by
      rw [Set.powersetCard.mem_iff]
      simp [Finset.card_univ, Fintype.card_fin]⟩
  (∀ (L : Type u) [AddCommGroup L] [Module A L] [Module.Invertible A L] (g : A),
    let S := Submonoid.powers g
    let Ag := Localization S
    let fg : Fin c → Ag := fun i => algebraMap A Ag (f i)
    let Ig : Ideal Ag := Ideal.ofList (List.ofFn fg)
    let Bg := Ag ⧸ Ig
    let F := ModuleCat.localizedModuleFunctor S
    let Lg := Shrink.{u} (LocalizedModule S L)
    let hle : I ≤ Ig.comap (algebraMap A Ag) := by
      have hIg : Ig = I.map (algebraMap A Ag) := by
        simp only [Ig, I, fg, Ideal.map_ofList, List.map_ofFn]
        rfl
      rw [hIg]
      exact Ideal.le_comap_map
    let qB : B →+* Bg := Ideal.quotientMap Ig (algebraMap A Ag) hle
    let cot : I.Cotangent →ₗ[A] Ig.Cotangent :=
      Ideal.mapCotangent I Ig (Algebra.ofId A Ag) hle
    Module.Flat A Ag ∧
    Ig = I.map (algebraMap A Ag) ∧
    RingTheory.Sequence.IsWeaklyRegular Ag (List.ofFn fg) ∧
    Module.Invertible Ag Lg ∧
    (∃ bg : Module.Basis (Fin c) Bg Ig.Cotangent,
      (∀ i, bg i = Ig.toCotangent ⟨fg i, by
        apply Ideal.subset_span
        change fg i ∈ List.ofFn fg
        rw [List.mem_ofFn']
        exact ⟨i, rfl⟩⟩) ∧
      (let φg : Module.Dual Ag (Fin c → Ag) := dotProductEquiv Ag (Fin c) fg
       let Zg := ModuleCat.of Ag (ULift.{u} (Ag ⧸ Ideal.span (Set.range φg)))
       let HBq := (Bg →ₗ[Bg] Bg) ⊗[Bg] ((⋀[Bg]^c Ig.Cotangent) →ₗ[Bg] Bg)
       letI : Module Ag HBq := Module.compHom HBq (Ideal.Quotient.mk Ig)
       ∃ (eIJ : (Ag ⧸ Ideal.span (Set.range φg)) ≃ₗ[Ag] Bg)
         (res : ProjectiveResolution Zg) (isoK : res.complex ≅ TauCeti.koszulComplex φg)
         (θquot : Abelian.Ext (ModuleCat.of Ag Bg) (ModuleCat.of Ag Lg) c ≃ₗ[Ag]
           (HBq ⊗[Ag] Lg)),
         (∀ a, eIJ (Ideal.Quotient.mk (Ideal.span (Set.range φg)) a) =
             Ideal.Quotient.mk Ig a) ∧
         res.π = isoK.hom ≫ koszulAugmentationChainMap Ag (Fin c → Ag) φg ∧
         Module.IsTorsionBySet Ag
           (Abelian.Ext (ModuleCat.of Ag Bg) (ModuleCat.of Ag Lg) c) Ig ∧
         Module.IsTorsionBySet Ag (HBq ⊗[Ag] Lg) Ig ∧
         (∀ l : Lg,
           res.complex.d (c + 1) c ≫
             (isoK.hom.f c ≫ ModuleCat.ofHom
               (LinearMap.smulRight
                 (exteriorPower.ιMultiDual Ag c (Pi.basisFun Ag (Fin c)) topS) l)) = 0) ∧
         (∀ (l : Lg)
           (hf0 : res.complex.d (c + 1) c ≫
             (isoK.hom.f c ≫ ModuleCat.ofHom
               (LinearMap.smulRight
                 (exteriorPower.ιMultiDual Ag c (Pi.basisFun Ag (Fin c)) topS) l)) = 0),
           θquot
             (Abelian.Ext.precompOfLinear
               (Abelian.Ext.mk₀ (ModuleCat.ofHom
                 ((ULift.moduleEquiv (R := Ag)
                     (M := Ag ⧸ Ideal.span (Set.range φg))).symm.toLinearMap.comp
                   eIJ.symm.toLinearMap)))
               Ag (ModuleCat.of Ag Lg) (zero_add c)
               (res.extMk
                 (isoK.hom.f c ≫ ModuleCat.ofHom
                   (LinearMap.smulRight
                     (exteriorPower.ιMultiDual Ag c (Pi.basisFun Ag (Fin c)) topS) l))
                 (c + 1) rfl hf0)) =
             ((LinearMap.id : Bg →ₗ[Bg] Bg) ⊗ₜ[Bg]
               (exteriorPower.ιMultiDual Bg c bg topS)) ⊗ₜ[Ag] l) ∧
       (∀ (P : Type u) [AddCommGroup P] [Module B P] [Module A P] [IsScalarTower A B P]
           [Module.Invertible B P],
         let Pg := Shrink.{u} (LocalizedModule S P)
         ∃ hP : Module.IsTorsionBySet Ag Pg Ig,
           letI : Module Bg Pg := Module.IsTorsionBySet.module hP
           let HBg := (Pg →ₗ[Bg] Bg) ⊗[Bg] ((⋀[Bg]^c Ig.Cotangent) →ₗ[Bg] Bg)
           letI : Module Ag HBg := Module.compHom HBg (Ideal.Quotient.mk Ig)
           let Targetg := HBg ⊗[Ag] Lg
           letI : Module A Targetg := Module.compHom Targetg (algebraMap A Ag)
           let HB := (P →ₗ[B] B) ⊗[B] ((⋀[B]^c I.Cotangent) →ₗ[B] B)
           letI : Module A HB := Module.compHom HB (Ideal.Quotient.mk I)
           let Target := HB ⊗[A] L
           Module.Invertible Bg Pg ∧
           Module.IsTorsionBySet Ag
             (Abelian.Ext (F.obj (ModuleCat.of A P)) (F.obj (ModuleCat.of A L)) c) Ig ∧
           Module.IsTorsionBySet Ag Targetg Ig ∧
           ∃ (θg : Abelian.Ext (F.obj (ModuleCat.of A P)) (F.obj (ModuleCat.of A L)) c ≃ₗ[Ag]
                 Targetg)
             (eExt : LocalizedModule S
                 (Abelian.Ext (ModuleCat.of A P) (ModuleCat.of A L) c) ≃ₗ[Ag]
               Abelian.Ext (F.obj (ModuleCat.of A P)) (F.obj (ModuleCat.of A L)) c)
             (targetMap : Target →ₗ[A] Targetg)
             (hTarget : IsLocalizedModule S targetMap),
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
               let mid : HBq →ₗ[Bg] HBg :=
                 TensorProduct.map homMap
                   (LinearMap.id : ((⋀[Bg]^c Ig.Cotangent) →ₗ[Bg] Bg) →ₗ[Bg]
                     ((⋀[Bg]^c Ig.Cotangent) →ₗ[Bg] Bg))
               let midA : HBq →ₗ[Ag] HBg := {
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
                 TensorProduct.map midA (LinearMap.id : Lg →ₗ[Ag] Lg) (θquot y))) ∧
      (let PgB := Shrink.{u} (LocalizedModule S B)
       ∃ hPB : Module.IsTorsionBySet Ag PgB Ig,
         letI : Module Bg PgB := Module.IsTorsionBySet.module hPB
         ∃ eB : PgB ≃ₗ[Bg] Bg,
           ∀ a, eB ((Shrink.linearEquiv Ag (LocalizedModule S B)).symm
               (LocalizedModule.mk (Ideal.Quotient.mk I a) (1 : S))) =
             Ideal.Quotient.mk Ig (algebraMap A Ag a)))))

/-- The sealed family satisfies `weaklyRegularTopExtLocalizationSpec`; this is the
API that downstream uniqueness proofs cite instead of projecting `choose_spec`. -/
theorem weaklyRegularTopExtLocalizedFamily_meetsSpec
    {A : Type u} [CommRing A] [IsNoetherianRing A] {c : ℕ} (f : Fin c → A)
    (hf : RingTheory.Sequence.IsWeaklyRegular A (List.ofFn f)) :
    weaklyRegularTopExtLocalizationSpec f (weaklyRegularTopExtLocalizedFamily f hf) :=
  weaklyRegularTopExtLocalizedFamily_spec f hf

end HodgeAtoms
