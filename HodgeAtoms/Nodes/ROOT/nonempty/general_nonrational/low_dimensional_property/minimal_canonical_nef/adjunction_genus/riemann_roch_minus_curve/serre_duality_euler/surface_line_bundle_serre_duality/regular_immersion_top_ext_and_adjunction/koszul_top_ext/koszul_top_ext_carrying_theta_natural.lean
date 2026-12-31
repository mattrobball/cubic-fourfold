module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.low_dimensional_property.minimal_canonical_nef.adjunction_genus.riemann_roch_minus_curve.serre_duality_euler.surface_line_bundle_serre_duality.regular_immersion_top_ext_and_adjunction.koszul_top_ext.kalg.weakly_regular_top_ext_localization
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.low_dimensional_property.minimal_canonical_nef.adjunction_genus.riemann_roch_minus_curve.serre_duality_euler.surface_line_bundle_serre_duality.regular_immersion_top_ext_and_adjunction.koszul_top_ext.kalg.weakly_regular_top_ext_localization.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.low_dimensional_property.minimal_canonical_nef.adjunction_genus.riemann_roch_minus_curve.serre_duality_euler.surface_line_bundle_serre_duality.regular_immersion_top_ext_and_adjunction.koszul_top_ext.kalg.weakly_regular_top_ext_localization.canonical_family
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.low_dimensional_property.minimal_canonical_nef.adjunction_genus.riemann_roch_minus_curve.serre_duality_euler.surface_line_bundle_serre_duality.regular_immersion_top_ext_and_adjunction.koszul_top_ext.kalg.weakly_regular_top_ext_localization.unique
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.low_dimensional_property.minimal_canonical_nef.adjunction_genus.riemann_roch_minus_curve.serre_duality_euler.surface_line_bundle_serre_duality.regular_immersion_top_ext_and_adjunction.koszul_top_ext.kalg.weakly_regular_top_ext_family
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.low_dimensional_property.minimal_canonical_nef.adjunction_genus.riemann_roch_minus_curve.serre_duality_euler.surface_line_bundle_serre_duality.regular_immersion_top_ext_and_adjunction.koszul_top_ext.kalg.weakly_regular_top_ext_torsion
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.low_dimensional_property.minimal_canonical_nef.adjunction_genus.riemann_roch_minus_curve.serre_duality_euler.surface_line_bundle_serre_duality.regular_immersion_top_ext_and_adjunction.koszul_top_ext.kalg.localized_quotient_shrink_linear_equiv
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.low_dimensional_property.minimal_canonical_nef.adjunction_genus.riemann_roch_minus_curve.serre_duality_euler.surface_line_bundle_serre_duality.regular_immersion_top_ext_and_adjunction.koszul_top_ext.kalg.weakly_regular_top_ext_localization.inner

public section

open CategoryTheory
open scoped TensorProduct

namespace HodgeAtoms

universe u

/-- Full naturality of a Koszul top-Ext family: the target identification commutes with
precomposition along every linear map of invertible modules, not only isomorphisms.
This is the property produced by `weaklyRegularTopExtCanonicalFamily`. -/
abbrev KoszulTopExtFamily.NaturalAll
    {A : Type u} [CommRing A] {c : ℕ} {f : Fin c → A} (Fam : KoszulTopExtFamily f) : Prop :=
  ∀ (L : Type u) [AddCommGroup L] [Module A L] [Module.Invertible A L]
    (P : Type u) [AddCommGroup P] [Module (A ⧸ Ideal.ofList (List.ofFn f)) P]
    [Module A P] [IsScalarTower A (A ⧸ Ideal.ofList (List.ofFn f)) P]
    [Module.Invertible (A ⧸ Ideal.ofList (List.ofFn f)) P]
    (P' : Type u) [AddCommGroup P'] [Module (A ⧸ Ideal.ofList (List.ofFn f)) P']
    [Module A P'] [IsScalarTower A (A ⧸ Ideal.ofList (List.ofFn f)) P']
    [Module.Invertible (A ⧸ Ideal.ofList (List.ofFn f)) P']
    (u : P →ₗ[A ⧸ Ideal.ofList (List.ofFn f)] P'),
    let I : Ideal A := Ideal.ofList (List.ofFn f)
    let B := A ⧸ I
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
    ∀ x : Abelian.Ext (ModuleCat.of A P') (ModuleCat.of A L) c,
      TensorProduct.map midA (LinearMap.id : L →ₗ[A] L) ((Fam.toFun L P') x) =
        (Fam.toFun L P)
          (Abelian.Ext.precompOfLinear
            (Abelian.Ext.mk₀ (ModuleCat.ofHom (u.restrictScalars A)))
            A (ModuleCat.of A L) (zero_add c) x)

/-- Any Koszul top-Ext family that is natural under every linear map of invertible modules
(not only isomorphisms) satisfies the canonical localization specification. The proof is
the construction of `weaklyRegularTopExtLocalization`, which only uses the Koszul formula
and this full naturality. -/
theorem weaklyRegularTopExtLocalizationSpec_of_natural
    {A : Type u} [CommRing A] [IsNoetherianRing A] {c : ℕ} (f : Fin c → A)
    (hf : RingTheory.Sequence.IsWeaklyRegular A (List.ofFn f))
    (Fam : KoszulTopExtFamily f)
    (hFam_nat : Fam.NaturalAll) :
    weaklyRegularTopExtLocalizationSpec f Fam := by
  classical
  rw [weaklyRegularTopExtLocalizationSpec_def]
  let I : Ideal A := Ideal.ofList (List.ofFn f)
  let B := A ⧸ I
  let topS : Set.powersetCard (Fin c) c :=
    ⟨Finset.univ, by
      rw [Set.powersetCard.mem_iff]
      simp [Finset.card_univ, Fintype.card_fin]⟩
  intro _ _ _ L _ _ _ g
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

/-- The sealed canonical family is fully natural: it is the canonicalization of any family
with the same quotient values, and canonicalizations satisfy the localization specification,
so the uniqueness theorem identifies them. -/
theorem weaklyRegularTopExtLocalizedFamily_naturalAll
    {A : Type u} [CommRing A] [IsNoetherianRing A] {c : ℕ} (f : Fin c → A)
    (hf : RingTheory.Sequence.IsWeaklyRegular A (List.ofFn f)) :
    (weaklyRegularTopExtLocalizedFamily f hf).NaturalAll := by
  obtain ⟨F', _hB, hnat⟩ :=
    weaklyRegularTopExtCanonicalFamily f (weaklyRegularTopExtLocalizedFamily f hf)
  have hspec : weaklyRegularTopExtLocalizationSpec f F' :=
    weaklyRegularTopExtLocalizationSpec_of_natural f hf F' hnat
  have heq : F' = weaklyRegularTopExtLocalizedFamily f hf :=
    weaklyRegularTopExtLocalizedFamily_unique f hf F' _ hspec
      (weaklyRegularTopExtLocalizedFamily_meetsSpec f hf)
  rw [← heq]
  exact hnat

end HodgeAtoms
