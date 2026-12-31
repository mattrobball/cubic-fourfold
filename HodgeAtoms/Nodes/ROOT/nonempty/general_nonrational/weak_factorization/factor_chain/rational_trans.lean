module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.Birational.Birational
public import Mathlib.AlgebraicGeometry.Birational.Composition

@[expose] public section

open AlgebraicGeometry CategoryTheory

namespace HodgeAtoms

universe u

/-- The rational map of a composite of partial isomorphisms is the composite of the rational maps. -/
@[blueprint "ROOT.nonempty.general_nonrational.weak_factorization.factor_chain.rational_trans"]
theorem partialIso_trans_toRationalMap {X Y Z : Scheme.{u}} [IsIntegral X] [IsIntegral Y]
    (f : X.PartialIso Y) (g : Y.PartialIso Z) (r : X.RationalMap Y) [r.IsDominant]
    (hr : f.toRationalMap = r) :
    (f.trans g).toRationalMap = r.comp g.toRationalMap := by
  subst hr
  have hf_dom : IsDominant f.toPartialMap.hom := by
    dsimp [Scheme.PartialIso.toPartialMap]
    have := Opens.isDominant_ι f.dense_target
    infer_instance
  change (f.trans g).toPartialMap.toRationalMap =
    f.toPartialMap.toRationalMap.comp g.toPartialMap.toRationalMap
  rw [Scheme.RationalMap.toRationalMap_comp, Scheme.PartialMap.toRationalMap_eq_iff]
  have hV : Dense ((f.target ⊓ g.source : Y.Opens) : Set Y) :=
    f.dense_target.inter_of_isOpen_right g.dense_source g.source.is_open'
  let f' := f.restrictTarget (f.target ⊓ g.source) hV inf_le_left
  let g' := g.restrictSource (f.target ⊓ g.source) hV inf_le_right
  have hf'_target : f'.target = f.target ⊓ g.source := rfl
  have hg'_source : g'.source = f.target ⊓ g.source := rfl
  have hf'_le : f'.source ≤ f.source := by
    rintro x ⟨y, _, rfl⟩
    exact y.2
  have hf'_inv : f'.iso.inv ≫ X.homOfLE hf'_le =
      (Y.isoOfEq hf'_target).hom ≫ Y.homOfLE inf_le_left ≫ f.iso.inv := by
    rw [← cancel_mono f.source.ι]
    simp only [Category.assoc, Scheme.homOfLE_ι]
    have h_lhs : f'.iso.inv ≫ f'.source.ι =
        (Y.isoOfEq hf'_target).hom ≫ (Scheme.Opens.isoOfLE inf_le_left).inv ≫
          (f.target.ι ⁻¹ᵁ (f.target ⊓ g.source)).ι ≫ f.iso.inv ≫ f.source.ι := by
      dsimp [f', Scheme.PartialIso.restrictTarget, Scheme.PartialIso.restrictSource,
        Scheme.PartialIso.symm]
      simp only [Category.assoc, Scheme.Hom.isoImage_hom_ι, Scheme.Hom.isoImage_hom_ι_assoc,
        Scheme.isoOfEq_rfl, Iso.refl_hom, Category.id_comp]
    rw [h_lhs]
    have h_iso : (Scheme.Opens.isoOfLE inf_le_left).inv ≫
        (f.target.ι ⁻¹ᵁ (f.target ⊓ g.source)).ι = Y.homOfLE inf_le_left := by
      rw [← cancel_mono f.target.ι]
      simp
    rw [← Category.assoc (Scheme.Opens.isoOfLE inf_le_left).inv, h_iso]
  have hf'_eq : f'.iso.hom ≫ (Y.isoOfEq hf'_target).hom ≫ Y.homOfLE inf_le_left =
      X.homOfLE hf'_le ≫ f.iso.hom := by
    rw [← cancel_epi f'.iso.inv, Iso.inv_hom_id_assoc, ← Category.assoc,
      ← cancel_mono f.iso.inv, Category.assoc, Category.assoc, Iso.hom_inv_id, Category.comp_id]
    simpa [Category.assoc] using hf'_inv.symm
  have hg'_eq : g'.iso.hom ≫ g'.target.ι =
      (Y.isoOfEq hg'_source).hom ≫ Y.homOfLE inf_le_right ≫ g.iso.hom ≫ g.target.ι := by
    dsimp [g', Scheme.PartialIso.restrictSource]
    simp only [Category.assoc, Scheme.Hom.isoImage_hom_ι, Scheme.Hom.isoImage_hom_ι_assoc,
      Scheme.isoOfEq_rfl, Iso.refl_hom, Category.id_comp]
    rw [← Category.assoc]
    congr 1
    simp [← cancel_mono g.source.ι]
  have hWr : (f.trans g).source ≤ (f.toPartialMap.comp g.toPartialMap).domain := by
    rintro x ⟨y, ⟨z, hz, rfl⟩, rfl⟩
    dsimp [Scheme.PartialIso.symm] at z hz
    refine ⟨f.iso.inv z, ?_, rfl⟩
    change (f.iso.hom ≫ f.target.ι) (f.iso.inv z) ∈ (g.source : Set Y)
    rw [Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply f.iso.inv f.iso.hom, f.iso.inv_hom_id]
    exact hz.2
  refine ⟨(f.trans g).toPartialMap.domain, (f.trans g).toPartialMap.dense_domain, le_rfl, hWr, ?_⟩
  simp only [Scheme.PartialMap.restrict_hom, Scheme.homOfLE_rfl, Category.id_comp]
  dsimp only [Scheme.PartialIso.toPartialMap, Scheme.PartialIso.trans, Scheme.PartialIso.trans',
    Scheme.PartialMap.comp, Iso.trans_hom]
  have hWr' : f'.source ≤ f.source.ι ''ᵁ (f.iso.hom ≫ f.target.ι) ⁻¹ᵁ g.source := hWr
  change (f'.iso.hom ≫ (Y.isoOfEq (hf'_target.trans hg'_source.symm)).hom ≫ g'.iso.hom) ≫
      g'.target.ι =
    X.homOfLE hWr' ≫
      (f.source.ι.isoImage ((f.iso.hom ≫ f.target.ι) ⁻¹ᵁ g.source)).inv ≫
        (f.iso.hom ≫ f.target.ι) ∣_ g.source ≫ g.iso.hom ≫ g.target.ι
  rw [Category.assoc, Category.assoc, hg'_eq]
  have hmid : f'.iso.hom ≫ (Y.isoOfEq (hf'_target.trans hg'_source.symm)).hom ≫
      (Y.isoOfEq hg'_source).hom ≫ Y.homOfLE inf_le_right =
      X.homOfLE hWr' ≫
        (f.source.ι.isoImage ((f.iso.hom ≫ f.target.ι) ⁻¹ᵁ g.source)).inv ≫
          (f.iso.hom ≫ f.target.ι) ∣_ g.source := by
    rw [← cancel_mono g.source.ι]
    simp only [Category.assoc, Scheme.homOfLE_ι, morphismRestrict_ι, Scheme.isoOfEq_hom_ι]
    have h1 : f'.iso.hom ≫ f'.target.ι =
        (f'.iso.hom ≫ (Y.isoOfEq hf'_target).hom ≫ Y.homOfLE inf_le_left) ≫ f.target.ι := by
      simp
    rw [h1, hf'_eq]
    simp only [Category.assoc]
    have h2 : X.homOfLE hf'_le =
        X.homOfLE hWr' ≫
          (f.source.ι.isoImage ((f.iso.hom ≫ f.target.ι) ⁻¹ᵁ g.source)).inv ≫
            ((f.iso.hom ≫ f.target.ι) ⁻¹ᵁ g.source).ι := by
      rw [← cancel_mono f.source.ι]
      simpa using (Scheme.homOfLE_ι X hWr').symm
    rw [h2, Category.assoc, Category.assoc]
  have hmid' := congrArg (· ≫ g.iso.hom ≫ g.target.ι) hmid
  simpa only [Category.assoc] using hmid'

end HodgeAtoms
