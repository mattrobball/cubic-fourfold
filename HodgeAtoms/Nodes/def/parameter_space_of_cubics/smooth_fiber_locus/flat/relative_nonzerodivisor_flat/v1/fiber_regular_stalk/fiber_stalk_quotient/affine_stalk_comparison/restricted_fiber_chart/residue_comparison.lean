module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.ResidueField

/-!
# Residue fields on an affine open chart

The canonical affine chart identifies the residue field of the open subscheme
with the algebraic residue field of the corresponding prime.  We prove the unique
factorisation of the residue-field point through the open inclusion, compatibility
with evaluation of sections, and the corresponding identity of scheme morphisms.
-/

public section

open CategoryTheory AlgebraicGeometry

universe u

namespace HodgeAtoms

set_option backward.isDefEq.respectTransparency false in
@[blueprint "def.parameter_space_of_cubics.smooth_fiber_locus.flat.relative_nonzerodivisor_flat.v1.fiber_regular_stalk.fiber_stalk_quotient.affine_stalk_comparison.restricted_fiber_chart.residue_comparison"]
theorem restrictedFiberResidueComparison
    {S : Scheme.{u}} (V : S.Opens) (hV : IsAffineOpen V)
    (s : S) (hs : s ∈ V) :
    let sV : V.toScheme := ⟨s, hs⟩
    let R := Γ(S, V)
    let eV : V.toScheme ≅ Spec R := hV.isoSpec
    let p : Spec R := eV.hom sV
    letI : p.asIdeal.IsPrime := p.isPrime
    let ks := S.fromSpecResidueField s
    let v := IsOpenImmersion.lift V.ι ks (by
      intro x hx
      rcases hx with ⟨y, rfl⟩
      simpa [ks] using hs)
    let ρp : R ⟶ CommRingCat.of p.asIdeal.ResidueField :=
      CommRingCat.ofHom (algebraMap R p.asIdeal.ResidueField)
    let aRF : S.residueField (V.ι sV) ≅ V.toScheme.residueField sV :=
      (IsLocalRing.ResidueField.mapEquiv
        (asIso (V.ι.stalkMap sV)).commRingCatIsoToRingEquiv).toCommRingCatIso
    let eRF : (Spec R).residueField p ≅ V.toScheme.residueField sV :=
      (IsLocalRing.ResidueField.mapEquiv
        (asIso (eV.hom.stalkMap sV)).commRingCatIsoToRingEquiv).toCommRingCatIso
    let α : S.residueField s ≅ CommRingCat.of p.asIdeal.ResidueField :=
      aRF ≪≫ eRF.symm ≪≫
          Scheme.Spec.residueFieldIso R p
    v ≫ V.ι = ks ∧
      (∀ w : Spec (S.residueField s) ⟶ V.toScheme,
        w ≫ V.ι = ks → w = v) ∧
      S.presheaf.germ V s hs ≫ S.residue s ≫ α.hom = ρp ∧
      v ≫ eV.hom = Spec.map α.inv ≫ Spec.map ρp := by
  intro sV R eV p ks v ρp aRF eRF α
  have haRF : aRF.hom = V.ι.residueFieldMap sV := rfl
  have heRF : eRF.hom = eV.hom.residueFieldMap sV := rfl
  have hv : v ≫ V.ι = ks := IsOpenImmersion.lift_fac _ _ _
  refine ⟨hv, ?_, ?_, ?_⟩
  · intro w hw
    exact (cancel_mono V.ι).mp (hw.trans hv.symm)
  · have hg : V.topIso.inv ≫ V.toScheme.presheaf.germ ⊤ sV trivial =
        S.presheaf.germ V s hs ≫ V.ι.stalkMap sV := by
      rw [← V.stalkIso_inv sV, ← V.germ_stalkIso_inv ⊤ sV trivial]
      simp only [Scheme.Opens.topIso_inv, ← Category.assoc,
        TopCat.Presheaf.germ_res]
      rfl
    have ha : S.evaluation V s hs ≫ aRF.hom =
        V.topIso.inv ≫ V.toScheme.Γevaluation sV := by
      change (S.presheaf.germ V s hs ≫ S.residue s) ≫ aRF.hom = _
      erw [Category.assoc, haRF,
        Scheme.residue_residueFieldMap V.ι sV, ← Category.assoc, ← hg, Category.assoc]
    have he : (Spec R).Γevaluation p ≫ eRF.hom =
        (Scheme.ΓSpecIso R).hom ≫ V.topIso.inv ≫ V.toScheme.Γevaluation sV := by
      rw [heRF, Scheme.Γevaluation_naturality]
      change hV.isoSpec.hom.appTop ≫ V.toScheme.Γevaluation sV = _
      rw [hV.isoSpec_hom_appTop, Category.assoc]
    have hρ : ρp ≫ (Scheme.Spec.residueFieldIso R p).inv ≫ eRF.hom =
        V.topIso.inv ≫ V.toScheme.Γevaluation sV := by
      dsimp only [ρp]
      rw [Scheme.Spec.algebraMap_residueFieldIso_inv_assoc]
      change (Scheme.ΓSpecIso R).inv ≫ (Spec R).Γevaluation p ≫ eRF.hom = _
      rw [he, Iso.inv_hom_id_assoc]
    apply (cancel_mono (Scheme.Spec.residueFieldIso R p).inv).mp
    apply (cancel_mono eRF.hom).mp
    change (S.evaluation V s hs ≫ α.hom) ≫
      (Scheme.Spec.residueFieldIso R p).inv ≫ eRF.hom = _
    simp only [α, Iso.trans_hom, Iso.symm_hom, Category.assoc,
      Iso.hom_inv_id_assoc, Iso.inv_hom_id, Category.comp_id]
    exact ha.trans hρ.symm
  · have hv' : v = Spec.map aRF.inv ≫ V.toScheme.fromSpecResidueField sV := by
      apply (cancel_mono V.ι).mp
      rw [hv, Category.assoc,
        ← Scheme.Hom.SpecMap_residueFieldMap_fromSpecResidueField, ← haRF,
        ← Spec.map_comp_assoc, aRF.hom_inv_id, Spec.map_id, Category.id_comp]
      rfl
    rw [hv', Category.assoc,
      ← Scheme.Hom.SpecMap_residueFieldMap_fromSpecResidueField, ← heRF,
      ← Scheme.Spec.map_residueFieldIso_inv_eq_fromSpecResidueField]
    simp only [α, Iso.trans_inv, Iso.symm_inv, Spec.map_comp, Category.assoc]
    rfl

end HodgeAtoms
