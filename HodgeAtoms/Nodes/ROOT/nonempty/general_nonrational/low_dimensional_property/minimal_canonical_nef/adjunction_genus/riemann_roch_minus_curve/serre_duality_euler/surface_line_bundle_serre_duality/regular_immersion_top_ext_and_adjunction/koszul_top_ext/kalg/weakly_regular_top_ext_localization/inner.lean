module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Category.ModuleCat.Ext.HasExt
public import Mathlib.Algebra.Category.ModuleCat.Localization
public import Mathlib.Algebra.Homology.DerivedCategory.Ext.Map
public import Mathlib.CategoryTheory.Abelian.Projective.Ext
public import Mathlib.LinearAlgebra.ExteriorPower.Basis
public import Mathlib.RingTheory.Ideal.Cotangent
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.RingTheory.Localization.Basic
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.low_dimensional_property.minimal_canonical_nef.adjunction_genus.riemann_roch_minus_curve.serre_duality_euler.surface_line_bundle_serre_duality.regular_immersion_top_ext_and_adjunction.koszul_top_ext.koszul_top_family

import Mathlib.Algebra.Module.LocalizedModule.IsLocalization
import Mathlib.RingTheory.Finiteness.Basic
import Mathlib.RingTheory.Localization.Module
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.low_dimensional_property.minimal_canonical_nef.adjunction_genus.riemann_roch_minus_curve.serre_duality_euler.surface_line_bundle_serre_duality.regular_immersion_top_ext_and_adjunction.koszul_top_ext.kalg.localized_invertible_module_shrink_invertible
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.low_dimensional_property.minimal_canonical_nef.adjunction_genus.riemann_roch_minus_curve.serre_duality_euler.surface_line_bundle_serre_duality.regular_immersion_top_ext_and_adjunction.koszul_top_ext.kalg.weakly_regular_top_ext_torsion
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.low_dimensional_property.minimal_canonical_nef.adjunction_genus.riemann_roch_minus_curve.serre_duality_euler.surface_line_bundle_serre_duality.regular_immersion_top_ext_and_adjunction.koszul_top_ext.kalg.weakly_regular_top_ext_localization.hunit
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.low_dimensional_property.minimal_canonical_nef.adjunction_genus.riemann_roch_minus_curve.serre_duality_euler.surface_line_bundle_serre_duality.regular_immersion_top_ext_and_adjunction.koszul_top_ext.kalg.weakly_regular_top_ext_localization.dual_loc
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.low_dimensional_property.minimal_canonical_nef.adjunction_genus.riemann_roch_minus_curve.serre_duality_euler.surface_line_bundle_serre_duality.regular_immersion_top_ext_and_adjunction.koszul_top_ext.kalg.weakly_regular_top_ext_localization.ext_loc
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.low_dimensional_property.minimal_canonical_nef.adjunction_genus.riemann_roch_minus_curve.serre_duality_euler.surface_line_bundle_serre_duality.regular_immersion_top_ext_and_adjunction.koszul_top_ext.kalg.weakly_regular_top_ext_localization.tmulscale
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.low_dimensional_property.minimal_canonical_nef.adjunction_genus.riemann_roch_minus_curve.serre_duality_euler.surface_line_bundle_serre_duality.regular_immersion_top_ext_and_adjunction.koszul_top_ext.kalg.weakly_regular_top_ext_localization.omegaunique

public section

open CategoryTheory
open scoped TensorProduct

namespace HodgeAtoms

universe u

/-- The inner invertible-module clause of `weaklyRegularTopExtLocalization`, given
the two canonical Koszul top-Ext families over `A` and over the localization at
`g`, their Koszul formula data, and the quotient shrinkage equivalence: for every
invertible `B`-module `P`, the localized family over `Ag` is compatible with
localization of the global family, with the pure-tensor formula, the localization
square, and naturality in isomorphisms `Pg -> Bg`. -/
@[blueprint "weakly_regular_top_ext_inner"]
theorem weaklyRegularTopExtLocalizationInner
    {A : Type u} [CommRing A] [IsNoetherianRing A] {c : ℕ} (f : Fin c → A)
    (L : Type u) [AddCommGroup L] [Module A L] [Module.Invertible A L] (g : A) :
    let S := Submonoid.powers g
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
    let HBq := (Bg →ₗ[Bg] Bg) ⊗[Bg] ((⋀[Bg]^c Ig.Cotangent) →ₗ[Bg] Bg)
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
              ⟨fun gg a x => gg.map_smul (Ideal.Quotient.mk I a) x⟩ mid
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
              ⟨fun gg a x => gg.map_smul (Ideal.Quotient.mk Ig a) x⟩ mid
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
      (hcocyc_f : ∀ l : L, res.complex.d (c + 1) c ≫ (isoK.hom.f c ≫ ModuleCat.ofHom
          (LinearMap.smulRight
            (exteriorPower.ιMultiDual A c (Pi.basisFun A (Fin c)) topS) l)) = 0)
      (hLg : Module.Invertible Ag Lg)
      (hkf : let HB := (B →ₗ[B] B) ⊗[B] ((⋀[B]^c I.Cotangent) →ₗ[B] B)
        letI : Module A HB := Module.compHom HB (Ideal.Quotient.mk I)
        ∀ (l : L) (hf0 : res.complex.d (c + 1) c ≫ (isoK.hom.f c ≫ ModuleCat.ofHom
            (LinearMap.smulRight
              (exteriorPower.ιMultiDual A c (Pi.basisFun A (Fin c)) topS) l)) = 0),
          (Fam.toFun L B)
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
      (bg : Module.Basis (Fin c) Bg Ig.Cotangent)
      (eIJg : (Ag ⧸ Ideal.span (Set.range (dotProductEquiv Ag (Fin c) fg))) ≃ₗ[Ag] Bg)
      (resg : ProjectiveResolution
        (ModuleCat.of Ag (ULift.{u} (Ag ⧸ Ideal.span (Set.range (dotProductEquiv Ag (Fin c) fg))))))
      (isoKg : resg.complex ≅ TauCeti.koszulComplex (dotProductEquiv Ag (Fin c) fg))
      (heIJg : ∀ a, eIJg (Ideal.Quotient.mk (Ideal.span (Set.range (dotProductEquiv Ag (Fin c) fg))) a) =
        Ideal.Quotient.mk Ig a)
      (hresg : resg.π = isoKg.hom ≫
        koszulAugmentationChainMap Ag (Fin c → Ag) (dotProductEquiv Ag (Fin c) fg))
      (hcocyc_fg : ∀ l : Lg, resg.complex.d (c + 1) c ≫ (isoKg.hom.f c ≫ ModuleCat.ofHom
          (LinearMap.smulRight
            (exteriorPower.ιMultiDual Ag c (Pi.basisFun Ag (Fin c)) topS) l)) = 0)
      (hkfg : let HB := (Bg →ₗ[Bg] Bg) ⊗[Bg] ((⋀[Bg]^c Ig.Cotangent) →ₗ[Bg] Bg)
        letI : Module Ag HB := Module.compHom HB (Ideal.Quotient.mk Ig)
        ∀ (l : Lg) (hf0 : resg.complex.d (c + 1) c ≫ (isoKg.hom.f c ≫ ModuleCat.ofHom
            (LinearMap.smulRight
              (exteriorPower.ιMultiDual Ag c (Pi.basisFun Ag (Fin c)) topS) l)) = 0),
          (Fg.toFun Lg Bg)
            (Abelian.Ext.precompOfLinear
              (Abelian.Ext.mk₀ (ModuleCat.ofHom
                ((ULift.moduleEquiv (R := Ag)
                    (M := Ag ⧸ Ideal.span (Set.range (dotProductEquiv Ag (Fin c) fg)))).symm.toLinearMap.comp
                  eIJg.symm.toLinearMap)))
              Ag (ModuleCat.of Ag Lg) (zero_add c)
              (resg.extMk
                (isoKg.hom.f c ≫ ModuleCat.ofHom
                  (LinearMap.smulRight
                    (exteriorPower.ιMultiDual Ag c (Pi.basisFun Ag (Fin c)) topS) l))
                (c + 1) rfl hf0)) =
              ((LinearMap.id : Bg →ₗ[Bg] Bg) ⊗ₜ[Bg]
                (exteriorPower.ιMultiDual Bg c bg topS)) ⊗ₜ[Ag] l)
      (hPB : Module.IsTorsionBySet Ag PgB Ig)
      (eB : letI : Module Bg PgB := Module.IsTorsionBySet.module hPB; PgB ≃ₗ[Bg] Bg)
      (heB : ∀ a, eB ((Shrink.linearEquiv Ag (LocalizedModule S B)).symm
          (LocalizedModule.mk (Ideal.Quotient.mk I a) (1 : S))) =
        Ideal.Quotient.mk Ig (algebraMap A Ag a))
      (hIg : Ig = I.map (algebraMap A Ag))
      (hle : I ≤ Ideal.comap (algebraMap A Ag) Ig)
      (hbg_cot : ∀ i, bg i = (Ideal.mapCotangent I Ig (Algebra.ofId A Ag) hle) (bf i))
      (θquot : letI : Module Ag ((Bg →ₗ[Bg] Bg) ⊗[Bg] ((⋀[Bg]^c Ig.Cotangent) →ₗ[Bg] Bg)) := Module.compHom ((Bg →ₗ[Bg] Bg) ⊗[Bg] ((⋀[Bg]^c Ig.Cotangent) →ₗ[Bg] Bg)) (Ideal.Quotient.mk Ig); Abelian.Ext (ModuleCat.of Ag Bg) (ModuleCat.of Ag Lg) c ≃ₗ[Ag] (((Bg →ₗ[Bg] Bg) ⊗[Bg] ((⋀[Bg]^c Ig.Cotangent) →ₗ[Bg] Bg)) ⊗[Ag] Lg)) (hθquot : θquot = Fg.toFun Lg Bg),
      let qB : B →+* Bg := Ideal.quotientMap Ig (algebraMap A Ag) hle
      let cot : I.Cotangent →ₗ[A] Ig.Cotangent :=
        Ideal.mapCotangent I Ig (Algebra.ofId A Ag) hle
      ∀ (P : Type u) [AddCommGroup P] [Module B P] [Module A P] [IsScalarTower A B P]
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
             letI : Module Ag HBq := Module.compHom HBq (Ideal.Quotient.mk Ig)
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
               TensorProduct.map midA (LinearMap.id : Lg →ₗ[Ag] Lg) (θquot y)) := by
  intro S I B Ag fg Ig Bg F Lg PgB topS HBq Fam Fg hFam_nat hFg_nat bf eIJ res isoK heIJ hres
    hcocyc_f hLg hkf bg eIJg resg isoKg heIJg hresg hcocyc_fg hkfg hPB eB heB hIg hle hbg_cot
    θquot hθquot qB cot
  intro P _ _ _ _ _
  let Pg := Shrink.{u} (LocalizedModule S P)
  obtain ⟨hP', hPgInv'⟩ := localizedInvertibleModuleShrinkInvertible S I (P := P)
  have hP : Module.IsTorsionBySet Ag Pg Ig := by rwa [hIg]
  letI : Module Bg Pg := Module.IsTorsionBySet.module hP
  have localizedInvertible (J : Ideal Ag) (hJ : J = I.map (algebraMap A Ag))
      (hTorsion : Module.IsTorsionBySet Ag Pg J) :
      letI : Module (Ag ⧸ J) Pg := Module.IsTorsionBySet.module hTorsion
      Module.Invertible (Ag ⧸ J) Pg := by
    subst J
    exact hPgInv'
  have hPgInv : Module.Invertible Bg Pg := localizedInvertible Ig hIg hP
  haveI : IsScalarTower Ag Bg Pg := Module.IsTorsionBySet.isScalarTower hP
  have htor_P := weaklyRegularTopExtTorsion fg Fg Lg Pg
  let θg := Fg.toFun Lg Pg
  haveI : Module.Finite A B := Module.Finite.of_surjective
    (Ideal.Quotient.mkₐ A I).toLinearMap Ideal.Quotient.mk_surjective
  haveI : Module.Finite A P := Module.Finite.trans B P
  obtain ⟨eExt, extMap, hextLoc, hextMap_eq, heExt_mk⟩ :=
    weaklyRegularTopExtExtLoc g c P L
  let HB := (P →ₗ[B] B) ⊗[B] ((⋀[B]^c I.Cotangent) →ₗ[B] B)
  letI : Module A HB := Module.compHom HB (Ideal.Quotient.mk I)
  let Target := HB ⊗[A] L
  let HBg := (Pg →ₗ[Bg] Bg) ⊗[Bg] ((⋀[Bg]^c Ig.Cotangent) →ₗ[Bg] Bg)
  letI : Module Ag HBg := Module.compHom HBg (Ideal.Quotient.mk Ig)
  let Targetg := HBg ⊗[Ag] Lg
  letI : Module A Targetg := Module.compHom Targetg (algebraMap A Ag)
  let Etgt := Abelian.Ext (F.obj (ModuleCat.of A P)) (F.obj (ModuleCat.of A L)) c
  letI : Module A Etgt := Module.compHom Etgt (algebraMap A Ag)
  let θgA : Etgt ≃ₗ[A] Targetg :=
    { toFun := θg
      invFun := θg.symm
      left_inv := θg.left_inv
      right_inv := θg.right_inv
      map_add' := θg.map_add
      map_smul' := fun a x => θg.map_smul (algebraMap A Ag a) x }
  let targetMap : Target →ₗ[A] Targetg :=
    θgA.toLinearMap.comp (extMap.comp (Fam.toFun L P).symm.toLinearMap)
  have hTarget : IsLocalizedModule S targetMap := by
    have hsource := (IsLocalizedModule.comp_iff_of_bijective_right S
      (Fam.toFun L P).symm.toLinearMap (Fam.toFun L P).symm.bijective).mpr hextLoc
    exact (IsLocalizedModule.comp_iff_of_bijective_left S θgA.toLinearMap θgA.bijective).mpr hsource
  refine ⟨hP, hPgInv, htor_P.1, htor_P.2, θg, eExt, targetMap, hTarget, ?_, heExt_mk, ?_, ?_⟩
  · -- Pure tensor formula for `targetMap`.
    intro φ ω l
    obtain ⟨φg, ωg, hφg, hωg_m, hωg_bg⟩ :=
      weaklyRegularTopExtDualLoc I S Ig hle P hP bf bg hbg_cot φ ω
    refine ⟨φg, ωg, hφg, hωg_m, ?_⟩
    let volB : (⋀[B]^c I.Cotangent) →ₗ[B] B := exteriorPower.ιMultiDual B c bf topS
    let volBg : (⋀[Bg]^c Ig.Cotangent) →ₗ[Bg] Bg := exteriorPower.ιMultiDual Bg c bg topS
    have hvolB_self : volB (exteriorPower.ιMulti B c bf) = 1 := by
      simpa only [volB, exteriorPower.ιMulti_family_eq_ιMulti] using
        exteriorPower.ιMultiDual_apply_diag (R := B) (n := c) (b := bf) topS
    have hvolBg_self : volBg (exteriorPower.ιMulti Bg c bg) = 1 := by
      simpa only [volBg, exteriorPower.ιMulti_family_eq_ιMulti] using
        exteriorPower.ιMultiDual_apply_diag (R := Bg) (n := c) (b := bg) topS
    obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (ω (exteriorPower.ιMulti B c bf))
    have hω_eq : ω = Ideal.Quotient.mk I a • volB := by
      apply weaklyRegularTopExtLocalizedFamily_omegaUnique bf
      rw [LinearMap.smul_apply, hvolB_self, smul_eq_mul, mul_one]
      exact ha.symm
    have hωg_eq : ωg = Ideal.Quotient.mk Ig (algebraMap A Ag a) • volBg := by
      apply weaklyRegularTopExtLocalizedFamily_omegaUnique bg
      rw [hωg_bg, ← ha, LinearMap.smul_apply, hvolBg_self, smul_eq_mul, mul_one]
      rfl
    let mkL := (Shrink.linearEquiv Ag (LocalizedModule S L)).symm (LocalizedModule.mk l (1 : S))
    suffices hunit : targetMap ((φ ⊗ₜ[B] volB) ⊗ₜ[A] l) = (φg ⊗ₜ[Bg] volBg) ⊗ₜ[Ag] mkL by
      have hL_eq : ((φ ⊗ₜ[B] ω) ⊗ₜ[A] l : Target) = a • ((φ ⊗ₜ[B] volB) ⊗ₜ[A] l) := by
        rw [hω_eq]
        exact weaklyRegularTopExtTmulScale (Ideal.Quotient.mk I) (fun r z => rfl) φ volB a l
      have hR_eq : ((φg ⊗ₜ[Bg] ωg) ⊗ₜ[Ag] mkL : Targetg) =
          algebraMap A Ag a • ((φg ⊗ₜ[Bg] volBg) ⊗ₜ[Ag] mkL) := by
        rw [hωg_eq]
        exact weaklyRegularTopExtTmulScale (Ideal.Quotient.mk Ig) (fun r z => rfl) φg volBg
          (algebraMap A Ag a) mkL
      rw [hL_eq, targetMap.map_smul, hR_eq]
      exact congrArg (algebraMap A Ag a • ·) hunit
    -- Compare via the Koszul top class of `l` and `mkL`.
    haveI : Module.Invertible Ag Lg := hLg
    haveI : Module.Invertible Bg Pg := hPgInv
    change θg (extMap ((Fam.toFun L P).symm ((φ ⊗ₜ[B] volB) ⊗ₜ[A] l))) =
      (φg ⊗ₜ[Bg] volBg) ⊗ₜ[Ag] mkL
    rw [hextMap_eq]
    exact weaklyRegularTopExtLocalizationUnit f S L Fam Fg hFam_nat hFg_nat bf eIJ res isoK
      heIJ hres bg eIJg resg isoKg heIJg hresg hPB eB heB l (hcocyc_f l) (hcocyc_fg mkL)
      (hkf l (hcocyc_f l)) (hkfg mkL (hcocyc_fg mkL)) P hle (fun r x => rfl) φ φg hφg
  · -- Localization square for `targetMap`.
    refine ⟨IsLocalizedModule.fromLocalizedModule.bij S targetMap, fun x => ?_⟩
    letI : IsLocalizedModule S targetMap := hTarget
    simp only [IsLocalizedModule.fromLocalizedModule_mk, heExt_mk x]
    simp [targetMap, θgA, hextMap_eq]
    rfl
  · -- Naturality in `eP : Pg ≃ₗ[Bg] Bg`.
    intro eP y
    rw [hθquot]
    exact (Fg.natural_module Lg Pg Bg eP y).symm

end HodgeAtoms
