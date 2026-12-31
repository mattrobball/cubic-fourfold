module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Category.ModuleCat.Ext.HasExt
public import Mathlib.Algebra.Category.ModuleCat.Localization
public import Mathlib.Algebra.Homology.DerivedCategory.Ext.Map
public import Mathlib.CategoryTheory.Abelian.Projective.Ext
public import Mathlib.LinearAlgebra.ExteriorPower.Basis
public import Mathlib.RingTheory.Ideal.Cotangent
public import Mathlib.RingTheory.Localization.Basic
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.low_dimensional_property.minimal_canonical_nef.adjunction_genus.riemann_roch_minus_curve.serre_duality_euler.surface_line_bundle_serre_duality.regular_immersion_top_ext_and_adjunction.koszul_top_ext.koszul_top_family

import Mathlib.Algebra.Module.LocalizedModule.IsLocalization
import Mathlib.RingTheory.Localization.Module
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.low_dimensional_property.minimal_canonical_nef.adjunction_genus.riemann_roch_minus_curve.serre_duality_euler.surface_line_bundle_serre_duality.regular_immersion_top_ext_and_adjunction.koszul_top_ext.kalg.weakly_regular_top_ext_localization.koszul_loc
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.low_dimensional_property.minimal_canonical_nef.adjunction_genus.riemann_roch_minus_curve.serre_duality_euler.surface_line_bundle_serre_duality.regular_immersion_top_ext_and_adjunction.koszul_top_ext.kalg.weakly_regular_top_ext_localization.gen

public section

open CategoryTheory
open scoped TensorProduct

namespace HodgeAtoms

universe u

/-- The pure-tensor comparison at the unit localized Koszul class: for canonical
(natural-under-all-maps) Koszul top-Ext families over `A` and over the localization
`Ag`, the localized family applied to the image of the global class of
`(phi (x) vol) (x) l` is `(phig (x) volg) (x) (l/1)`. -/
@[blueprint "weakly_regular_top_ext_hunit"]
theorem weaklyRegularTopExtLocalizationUnit
    {A : Type u} [CommRing A] {c : ℕ} (f : Fin c → A) (S : Submonoid A)
    (L : Type u) [AddCommGroup L] [Module A L] [Module.Invertible A L] :
    let I : Ideal A := Ideal.ofList (List.ofFn f)
    let B := A ⧸ I
    let Ag := Localization S
    let fg : Fin c → Ag := fun i => algebraMap A Ag (f i)
    let Ig : Ideal Ag := Ideal.ofList (List.ofFn fg)
    let Bg := Ag ⧸ Ig
    let F := ModuleCat.localizedModuleFunctor.{u} S
    let Lg := Shrink.{u} (LocalizedModule S L)
    let PgB := Shrink.{u} (LocalizedModule S B)
    let topS : Set.powersetCard (Fin c) c :=
      ⟨Finset.univ, by
        rw [Set.powersetCard.mem_iff]
        simp [Finset.card_univ, Fintype.card_fin]⟩
    ∀ (Fam : KoszulTopExtFamily f) (Fg : KoszulTopExtFamily fg)
      (hFam_nat : ∀ (L' : Type u) [AddCommGroup L'] [Module A L'] [Module.Invertible A L']
          (P : Type u) [AddCommGroup P] [Module B P] [Module A P] [IsScalarTower A B P]
          [Module.Invertible B P]
          (P' : Type u) [AddCommGroup P'] [Module B P'] [Module A P'] [IsScalarTower A B P']
          [Module.Invertible B P'] (u : P →ₗ[B] P'),
          let HBp := (P →ₗ[B] B) ⊗[B] ((⋀[B]^c I.Cotangent) →ₗ[B] B)
          let HBp' := (P' →ₗ[B] B) ⊗[B] ((⋀[B]^c I.Cotangent) →ₗ[B] B)
          letI : Module A HBp := Module.compHom HBp (Ideal.Quotient.mk I)
          letI : Module A HBp' := Module.compHom HBp' (Ideal.Quotient.mk I)
          let homMap : (P' →ₗ[B] B) →ₗ[B] (P →ₗ[B] B) := LinearMap.lcomp B B u
          let mid : HBp' →ₗ[B] HBp :=
            TensorProduct.map homMap (LinearMap.id : ((⋀[B]^c I.Cotangent) →ₗ[B] B) →ₗ[B]
              ((⋀[B]^c I.Cotangent) →ₗ[B] B))
          let midA : HBp' →ₗ[A] HBp :=
            @LinearMap.restrictScalars A B _ _ _ _ _ _ _ _ _ _
              ⟨fun g a x => g.map_smul (Ideal.Quotient.mk I a) x⟩ mid
          ∀ x : Abelian.Ext (ModuleCat.of A P') (ModuleCat.of A L') c,
            TensorProduct.map midA (LinearMap.id : L' →ₗ[A] L') ((Fam.toFun L' P') x) =
              (Fam.toFun L' P)
                (Abelian.Ext.precompOfLinear
                  (Abelian.Ext.mk₀ (ModuleCat.ofHom (u.restrictScalars A)))
                  A (ModuleCat.of A L') (zero_add c) x))
      (hFg_nat : ∀ (L' : Type u) [AddCommGroup L'] [Module Ag L'] [Module.Invertible Ag L']
          (P : Type u) [AddCommGroup P] [Module Bg P] [Module Ag P] [IsScalarTower Ag Bg P]
          [Module.Invertible Bg P]
          (P' : Type u) [AddCommGroup P'] [Module Bg P'] [Module Ag P'] [IsScalarTower Ag Bg P']
          [Module.Invertible Bg P'] (u : P →ₗ[Bg] P'),
          let HBp := (P →ₗ[Bg] Bg) ⊗[Bg] ((⋀[Bg]^c Ig.Cotangent) →ₗ[Bg] Bg)
          let HBp' := (P' →ₗ[Bg] Bg) ⊗[Bg] ((⋀[Bg]^c Ig.Cotangent) →ₗ[Bg] Bg)
          letI : Module Ag HBp := Module.compHom HBp (Ideal.Quotient.mk Ig)
          letI : Module Ag HBp' := Module.compHom HBp' (Ideal.Quotient.mk Ig)
          let homMap : (P' →ₗ[Bg] Bg) →ₗ[Bg] (P →ₗ[Bg] Bg) := LinearMap.lcomp Bg Bg u
          let mid : HBp' →ₗ[Bg] HBp :=
            TensorProduct.map homMap (LinearMap.id : ((⋀[Bg]^c Ig.Cotangent) →ₗ[Bg] Bg) →ₗ[Bg]
              ((⋀[Bg]^c Ig.Cotangent) →ₗ[Bg] Bg))
          let midA : HBp' →ₗ[Ag] HBp :=
            @LinearMap.restrictScalars Ag Bg _ _ _ _ _ _ _ _ _ _
              ⟨fun g a x => g.map_smul (Ideal.Quotient.mk Ig a) x⟩ mid
          ∀ x : Abelian.Ext (ModuleCat.of Ag P') (ModuleCat.of Ag L') c,
            TensorProduct.map midA (LinearMap.id : L' →ₗ[Ag] L') ((Fg.toFun L' P') x) =
              (Fg.toFun L' P)
                (Abelian.Ext.precompOfLinear
                  (Abelian.Ext.mk₀ (ModuleCat.ofHom (u.restrictScalars Ag)))
                  Ag (ModuleCat.of Ag L') (zero_add c) x))
      (bf : Module.Basis (Fin c) B I.Cotangent)
      (eIJ : (A ⧸ Ideal.span (Set.range (dotProductEquiv A (Fin c) f))) ≃ₗ[A] B)
      (res : ProjectiveResolution
        (ModuleCat.of A (ULift.{u} (A ⧸ Ideal.span (Set.range (dotProductEquiv A (Fin c) f))))))
      (isoK : res.complex ≅ TauCeti.koszulComplex (dotProductEquiv A (Fin c) f))
      (heIJ : ∀ a, eIJ (Ideal.Quotient.mk (Ideal.span (Set.range (dotProductEquiv A (Fin c) f))) a) =
        Ideal.Quotient.mk I a)
      (hres : res.π = isoK.hom ≫
        koszulAugmentationChainMap A (Fin c → A) (dotProductEquiv A (Fin c) f))
      (bg : Module.Basis (Fin c) Bg Ig.Cotangent)
      (eIJg : (Ag ⧸ Ideal.span (Set.range (dotProductEquiv Ag (Fin c) fg))) ≃ₗ[Ag] Bg)
      (resg : ProjectiveResolution
        (ModuleCat.of Ag (ULift.{u} (Ag ⧸ Ideal.span (Set.range (dotProductEquiv Ag (Fin c) fg))))))
      (isoKg : resg.complex ≅ TauCeti.koszulComplex (dotProductEquiv Ag (Fin c) fg))
      (heIJg : ∀ a, eIJg (Ideal.Quotient.mk (Ideal.span (Set.range (dotProductEquiv Ag (Fin c) fg))) a) =
        Ideal.Quotient.mk Ig a)
      (hresg : resg.π = isoKg.hom ≫
        koszulAugmentationChainMap Ag (Fin c → Ag) (dotProductEquiv Ag (Fin c) fg))
      (hPB : Module.IsTorsionBySet Ag PgB Ig)
      (eB : letI : Module Bg PgB := Module.IsTorsionBySet.module hPB; PgB ≃ₗ[Bg] Bg)
      (heB : ∀ a, eB ((Shrink.linearEquiv Ag (LocalizedModule S B)).symm
          (LocalizedModule.mk (Ideal.Quotient.mk I a) (1 : S))) =
        Ideal.Quotient.mk Ig (algebraMap A Ag a))
      (l : L) [Module.Invertible Ag Lg]
      (hf0 : res.complex.d (c + 1) c ≫ (isoK.hom.f c ≫ ModuleCat.ofHom
          (LinearMap.smulRight
            (exteriorPower.ιMultiDual A c (Pi.basisFun A (Fin c)) topS) l)) = 0)
      (hf0g : resg.complex.d (c + 1) c ≫ (isoKg.hom.f c ≫ ModuleCat.ofHom
          (LinearMap.smulRight
            (exteriorPower.ιMultiDual Ag c (Pi.basisFun Ag (Fin c)) topS)
            ((Shrink.linearEquiv Ag (LocalizedModule S L)).symm
              (LocalizedModule.mk l (1 : S))))) = 0)
      (hkf : (Fam.toFun L B)
          (Abelian.Ext.precompOfLinear
            (Abelian.Ext.mk₀ (ModuleCat.ofHom
              ((ULift.moduleEquiv (R := A)
                  (M := A ⧸ Ideal.span (Set.range (dotProductEquiv A (Fin c) f)))).symm.toLinearMap.comp
                eIJ.symm.toLinearMap)))
            A (ModuleCat.of A L) (zero_add c)
            (res.extMk
              (isoK.hom.f c ≫ ModuleCat.ofHom
                (LinearMap.smulRight
                  (exteriorPower.ιMultiDual A c (Pi.basisFun A (Fin c)) topS) l))
              (c + 1) rfl hf0)) =
            ((LinearMap.id : B →ₗ[B] B) ⊗ₜ[B]
              (exteriorPower.ιMultiDual B c bf topS)) ⊗ₜ[A] l)
      (hkfg : (Fg.toFun Lg Bg)
          (Abelian.Ext.precompOfLinear
            (Abelian.Ext.mk₀ (ModuleCat.ofHom
              ((ULift.moduleEquiv (R := Ag)
                  (M := Ag ⧸ Ideal.span (Set.range (dotProductEquiv Ag (Fin c) fg)))).symm.toLinearMap.comp
                eIJg.symm.toLinearMap)))
            Ag (ModuleCat.of Ag Lg) (zero_add c)
            (resg.extMk
              (isoKg.hom.f c ≫ ModuleCat.ofHom
                (LinearMap.smulRight
                  (exteriorPower.ιMultiDual Ag c (Pi.basisFun Ag (Fin c)) topS)
                  ((Shrink.linearEquiv Ag (LocalizedModule S L)).symm
                    (LocalizedModule.mk l (1 : S)))))
              (c + 1) rfl hf0g)) =
            ((LinearMap.id : Bg →ₗ[Bg] Bg) ⊗ₜ[Bg]
              (exteriorPower.ιMultiDual Bg c bg topS)) ⊗ₜ[Ag]
              ((Shrink.linearEquiv Ag (LocalizedModule S L)).symm
                (LocalizedModule.mk l (1 : S))))
      (P : Type u) [AddCommGroup P] [Module B P] [Module A P] [IsScalarTower A B P]
      [Module.Invertible B P]
      [Module Bg (Shrink.{u} (LocalizedModule S P))]
      [Module.Invertible Bg (Shrink.{u} (LocalizedModule S P))]
      [IsScalarTower Ag Bg (Shrink.{u} (LocalizedModule S P))]
      (hle : I ≤ Ideal.comap (algebraMap A Ag) Ig)
      (hPgmod : ∀ (r : Ag) (x : Shrink.{u} (LocalizedModule S P)),
        (Ideal.Quotient.mk Ig r) • x = r • x)
      (φ : P →ₗ[B] B) (φg : Shrink.{u} (LocalizedModule S P) →ₗ[Bg] Bg)
      (hφg : ∀ p, φg ((Shrink.linearEquiv Ag (LocalizedModule S P)).symm
          (LocalizedModule.mk p (1 : S))) =
        (Ideal.quotientMap Ig (algebraMap A Ag) hle) (φ p)),
      (Fg.toFun Lg (Shrink.{u} (LocalizedModule S P)))
        (Abelian.Ext.mapExactFunctor F
          ((Fam.toFun L P).symm
            ((φ ⊗ₜ[B] exteriorPower.ιMultiDual B c bf topS) ⊗ₜ[A] l))) =
        (φg ⊗ₜ[Bg] exteriorPower.ιMultiDual Bg c bg topS) ⊗ₜ[Ag]
          ((Shrink.linearEquiv Ag (LocalizedModule S L)).symm
            (LocalizedModule.mk l (1 : S))) := by
  intro I B Ag fg Ig Bg F Lg PgB topS Fam Fg hFam_nat hFg_nat bf eIJ res isoK heIJ hres bg
    eIJg resg isoKg heIJg hresg hPB eB heB l _ hf0 hf0g hkf hkfg P _ _ _ _ _ _ _ _ hle hPgmod φ
    φg hφg
  letI : Module Bg PgB := Module.IsTorsionBySet.module hPB
  let Pg := Shrink.{u} (LocalizedModule S P)
  let mkL : Lg := (Shrink.linearEquiv Ag (LocalizedModule S L)).symm
    (LocalizedModule.mk l (1 : S))
  let volB : (⋀[B]^c I.Cotangent) →ₗ[B] B := exteriorPower.ιMultiDual B c bf topS
  let volBg : (⋀[Bg]^c Ig.Cotangent) →ₗ[Bg] Bg := exteriorPower.ιMultiDual Bg c bg topS
  let φ_f : Module.Dual A (Fin c → A) := dotProductEquiv A (Fin c) f
  let kA : Abelian.Ext (ModuleCat.of A B) (ModuleCat.of A L) c :=
    Abelian.Ext.precompOfLinear
      (Abelian.Ext.mk₀ (ModuleCat.ofHom
        ((ULift.moduleEquiv (R := A)
            (M := A ⧸ Ideal.span (Set.range φ_f))).symm.toLinearMap.comp
          eIJ.symm.toLinearMap)))
      A (ModuleCat.of A L) (zero_add c)
      (res.extMk
        (isoK.hom.f c ≫ ModuleCat.ofHom
          (LinearMap.smulRight
            (exteriorPower.ιMultiDual A c (Pi.basisFun A (Fin c)) topS) l))
        (c + 1) rfl hf0)
  let φ_fg : Module.Dual Ag (Fin c → Ag) := dotProductEquiv Ag (Fin c) fg
  let kAg : Abelian.Ext (ModuleCat.of Ag Bg) (ModuleCat.of Ag Lg) c :=
    Abelian.Ext.precompOfLinear
      (Abelian.Ext.mk₀ (ModuleCat.ofHom
        ((ULift.moduleEquiv (R := Ag)
            (M := Ag ⧸ Ideal.span (Set.range φ_fg))).symm.toLinearMap.comp
          eIJg.symm.toLinearMap)))
      Ag (ModuleCat.of Ag Lg) (zero_add c)
      (resg.extMk
        (isoKg.hom.f c ≫ ModuleCat.ofHom
          (LinearMap.smulRight
            (exteriorPower.ιMultiDual Ag c (Pi.basisFun Ag (Fin c)) topS) mkL))
        (c + 1) rfl hf0g)
  have hsymm : (Fam.toFun L P).symm ((φ ⊗ₜ[B] volB) ⊗ₜ[A] l) =
      Abelian.Ext.precompOfLinear
        (Abelian.Ext.mk₀ (ModuleCat.ofHom (φ.restrictScalars A)))
        A (ModuleCat.of A L) (zero_add c) kA := by
    apply (Fam.toFun L P).injective
    rw [LinearEquiv.apply_symm_apply, ← hFam_nat L P B φ kA, hkf]
    rfl
  let eBsymmA : Bg →ₗ[Ag] PgB :=
    { toFun := eB.symm
      map_add' := eB.symm.map_add
      map_smul' := fun r x => eB.symm.map_smul (Ideal.Quotient.mk Ig r) x }
  let φgA : Pg →ₗ[Ag] Bg :=
    { toFun := φg
      map_add' := φg.map_add
      map_smul' := fun r x => by
        rw [← hPgmod r x]
        exact φg.map_smul (Ideal.Quotient.mk Ig r) x }
  have hFφ : F.map (ModuleCat.ofHom (φ.restrictScalars A)) =
      ModuleCat.ofHom φgA ≫ ModuleCat.ofHom eBsymmA := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro z
    obtain ⟨p, r, rfl⟩ := weaklyRegularTopExtLocalizedFamily_localizedGeneration S z
    have h1 : (F.map (ModuleCat.ofHom (φ.restrictScalars A))).hom
          ((Shrink.linearEquiv Ag (LocalizedModule S P)).symm (LocalizedModule.mk p (1 : S))) =
        eB.symm (φg ((Shrink.linearEquiv Ag (LocalizedModule S P)).symm
          (LocalizedModule.mk p (1 : S)))) := by
      rw [hφg p]
      apply eB.injective
      rw [eB.apply_symm_apply]
      obtain ⟨b, hb⟩ := Ideal.Quotient.mk_surjective (φ p)
      have hfm : (F.map (ModuleCat.ofHom (φ.restrictScalars A))).hom
            ((Shrink.linearEquiv Ag (LocalizedModule S P)).symm (LocalizedModule.mk p (1 : S))) =
          (Shrink.linearEquiv Ag (LocalizedModule S B)).symm (LocalizedModule.mk (φ p) (1 : S)) := by
        haveI : IsLocalizedModule S ((ModuleCat.of A P).localizedModuleMkLinearMap S) :=
          ModuleCat.localizedModule_isLocalizedModule _ _
        haveI : IsLocalizedModule S ((ModuleCat.of A B).localizedModuleMkLinearMap S) :=
          ModuleCat.localizedModule_isLocalizedModule _ _
        exact IsLocalizedModule.map_apply S ((ModuleCat.of A P).localizedModuleMkLinearMap S)
          ((ModuleCat.of A B).localizedModuleMkLinearMap S) (φ.restrictScalars A) p
      rw [hfm, ← hb, heB b]
      rfl
    exact (map_smul _ _ _).trans ((congrArg (r • ·) h1).trans (by
      show r • eB.symm (φg _) = eBsymmA (φgA (r • _))
      rw [map_smul, map_smul]
      rfl))
  have hkosz := weaklyRegularTopExtKoszulLoc f S L eIJ res isoK heIJ hres
    eIJg resg isoKg heIJg hresg hPB eB heB l hf0 hf0g
  rw [hsymm]
  have hmap : Abelian.Ext.mapExactFunctor F
      (Abelian.Ext.precompOfLinear
        (Abelian.Ext.mk₀ (ModuleCat.ofHom (φ.restrictScalars A)))
        A (ModuleCat.of A L) (zero_add c) kA) =
      Abelian.Ext.precompOfLinear
        (Abelian.Ext.mk₀ (ModuleCat.ofHom φgA))
        Ag (ModuleCat.of Ag Lg) (zero_add c) kAg := by
    change Abelian.Ext.mapExactFunctor F
        ((Abelian.Ext.mk₀ (ModuleCat.ofHom (φ.restrictScalars A))).comp kA (zero_add c)) = _
    rw [Abelian.Ext.mapExactFunctor_comp, Abelian.Ext.mapExactFunctor_mk₀, hFφ]
    exact (Abelian.Ext.mk₀_comp_mk₀_assoc (ModuleCat.ofHom φgA)
      (ModuleCat.ofHom eBsymmA) (Abelian.Ext.mapExactFunctor F kA)).symm.trans
      (congrArg (Abelian.Ext.mk₀ (ModuleCat.ofHom φgA) |>.comp · (zero_add c)) hkosz)
  rw [hmap]
  exact (hFg_nat Lg Pg Bg φg kAg).symm.trans
    (congrArg (TensorProduct.map _ (LinearMap.id : Lg →ₗ[Ag] Lg)) hkfg)

end HodgeAtoms
