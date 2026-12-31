module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_symmetric_monoidal
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_symmetric_monoidal.child5_comparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.scheme_derived_pullback_oplax_monoidal
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.scheme_derived_pullback_oplax_monoidal_public.localizationData
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_symmetric_monoidal.child5
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_symmetric_monoidal.child5.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.scheme_derived_pullback_oplax_monoidal_public.localizationMonoidal

public section

open CategoryTheory HomologicalComplex MonoidalCategory
open CategoryTheory.Functor.LaxMonoidal
open TauCeti.SheafOfModules (ringCatSheaf)

set_option synthInstance.maxSize 512
set_option backward.isDefEq.respectTransparency false

universe w

namespace CategoryTheory.Sheaf

/-- The tensor comparison of the total derived pullback, computed on flat-term K-flat
complexes through the comparison with the pullback of complexes. -/
theorem ringedToposTotalLeftPullback_δ_flatKFlat
    {C D : Type w} [Category.{w} C] [Category.{w} D]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D}
    [J.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [K.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [HasWeakSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
    [HasWeakSheafify K AddCommGrpCat.{w}] [K.WEqualsLocallyBijective AddCommGrpCat.{w}]
    (R : Sheaf J CommRingCat.{w}) (S : Sheaf K CommRingCat.{w})
    (g : RingedToposMorphism R S)
    [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf R))]
    [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf S))] :
    let AR := SheafOfModules.{w} (ringCatSheaf R)
    let AS := SheafOfModules.{w} (ringCatSheaf S)
    let PcR := (HodgeAtoms.SchemeFlatCochain.sourceData R).flatKFlat
    let PcS := (HodgeAtoms.SchemeFlatCochain.sourceData S).flatKFlat
    letI := (HodgeAtoms.SchemeFlatCochain.sourceData R).monoidal
    letI := (HodgeAtoms.SchemeFlatCochain.sourceData S).monoidal
    letI : PcR.IsMonoidal := flat_kflat_monoidal_closure R
    letI : PcS.IsMonoidal := flat_kflat_monoidal_closure S
    letI := _root_.derived_monoidal_structure R
    letI := _root_.derived_monoidal_structure S
    letI : (PcR.ι ⋙ DerivedCategory.Q).Monoidal :=
      HodgeAtoms.SchemeFlatCochain.quotientMonoidal R
    letI : (PcS.ι ⋙ DerivedCategory.Q).Monoidal :=
      HodgeAtoms.SchemeFlatCochain.quotientMonoidal S
    letI : (ringedToposTotalLeftPullback R S g).Monoidal :=
      (pullback_symmetric_monoidal R S g).toMonoidal
    letI : (flatKFlatCochainPullback R S g).Monoidal := flatKFlatCochainPullbackMonoidal R S g
    let qR : PcR.FullSubcategory ⥤ DerivedCategory AR := PcR.ι ⋙ DerivedCategory.Q
    let qS : PcS.FullSubcategory ⥤ DerivedCategory AS := PcS.ι ⋙ DerivedCategory.Q
    let L := ringedToposTotalLeftPullback R S g
    let F := flatKFlatCochainPullback R S g
    let κ : ∀ x : PcR.FullSubcategory, L.obj (qR.obj x) ⟶ qS.obj (F.obj x) := fun x =>
      L.map ((DerivedCategory.quotientCompQhIso AR).inv.app x.obj) ≫
        (totalLeftPullbackFlatKFlatComparison R S g).app x ≫
        (DerivedCategory.quotientCompQhIso AS).hom.app (F.obj x).obj
    ∀ x y : PcR.FullSubcategory,
      L.map (Functor.OplaxMonoidal.δ qR x y) ≫
          Functor.OplaxMonoidal.δ L (qR.obj x) (qR.obj y) ≫ (κ x ⊗ₘ κ y) =
        κ (x ⊗ y) ≫ qS.map (Functor.OplaxMonoidal.δ F x y) ≫
          Functor.OplaxMonoidal.δ qS (F.obj x) (F.obj y) := by
  intro AR AS PcR PcS qR qS L F κ x y
  let LR := (HodgeAtoms.SchemeFlatCochain.localizationData R).functor
  let LS := (HodgeAtoms.SchemeFlatCochain.localizationData S).functor
  let WR := (HomologicalComplex.quasiIso AR (ComplexShape.up ℤ)).inverseImage PcR.ι
  let WS := (HomologicalComplex.quasiIso AS (ComplexShape.up ℤ)).inverseImage PcS.ι
  let _ := (HodgeAtoms.SchemeFlatCochain.sourceData R).monoidal
  let _ := (HodgeAtoms.SchemeFlatCochain.sourceData S).monoidal
  let _ : PcR.IsMonoidal := flat_kflat_monoidal_closure R
  let _ : PcS.IsMonoidal := flat_kflat_monoidal_closure S
  let _ : WR.IsMonoidal := flat_kflat_quasi_isomorphisms_monoidal R
  let _ : WS.IsMonoidal := flat_kflat_quasi_isomorphisms_monoidal S
  let _ := _root_.derived_monoidal_structure R
  let _ := _root_.derived_monoidal_structure S
  let _ : LR.Monoidal := HodgeAtoms.SchemeFlatCochain.localizationMonoidal R
  let _ : LS.Monoidal := HodgeAtoms.SchemeFlatCochain.localizationMonoidal S
  let _ : L.Monoidal := (pullback_symmetric_monoidal R S g).toMonoidal
  let _ : F.Monoidal := flatKFlatCochainPullbackMonoidal R S g
  let _ : qR.Monoidal := HodgeAtoms.SchemeFlatCochain.quotientMonoidal R
  let _ : qS.Monoidal := HodgeAtoms.SchemeFlatCochain.quotientMonoidal S
  let _ : LR.IsLocalization WR := flatCochainLocalization R
  let _ : Localization.Lifting LR WR (F ⋙ LS) L := totalLeftPullbackFlatKFlatLifting R S g
  let l := Localization.Lifting.iso LR WR (F ⋙ LS) L
  let eR : LR ≅ qR := Functor.isoWhiskerLeft PcR.ι (DerivedCategory.quotientCompQhIso AR)
  let eS : LS ≅ qS := Functor.isoWhiskerLeft PcS.ι (DerivedCategory.quotientCompQhIso AS)
  have hμ : ∀ x y : PcR.FullSubcategory,
      μ L (LR.obj x) (LR.obj y) =
        (l.hom.app x ⊗ₘ l.hom.app y) ≫ μ (F ⋙ LS) x y ≫ l.inv.app (x ⊗ y) ≫
          L.map (Functor.OplaxMonoidal.δ LR x y) := by
    intro x y
    exact Localization.Monoidal.functorMonoidalOfComp_μ LR WR L (F ⋙ LS) x y
  have hδ : L.map (Functor.OplaxMonoidal.δ LR x y) ≫
        Functor.OplaxMonoidal.δ L (LR.obj x) (LR.obj y) ≫ (l.hom.app x ⊗ₘ l.hom.app y) =
      l.hom.app (x ⊗ y) ≫ Functor.OplaxMonoidal.δ (F ⋙ LS) x y := by
    have h : (l.hom.app x ⊗ₘ l.hom.app y) ≫ μ (F ⋙ LS) x y =
        μ L (LR.obj x) (LR.obj y) ≫ L.map (μ LR x y) ≫ l.hom.app (x ⊗ y) := by
      rw [hμ]
      simp only [Category.assoc]
      rw [← L.map_comp_assoc, Functor.Monoidal.δ_μ, L.map_id, Category.id_comp,
        Iso.inv_hom_id_app, Category.comp_id]
    rw [← cancel_mono (μ (F ⋙ LS) x y)]
    simp only [Category.assoc, Functor.Monoidal.δ_μ, Category.comp_id]
    rw [h, Functor.Monoidal.δ_μ_assoc, ← L.map_comp_assoc, Functor.Monoidal.δ_μ, L.map_id,
      Category.id_comp]
  have hqR : Functor.OplaxMonoidal.δ qR x y =
      eR.inv.app (x ⊗ y) ≫ Functor.OplaxMonoidal.δ LR x y ≫ (eR.hom.app x ⊗ₘ eR.hom.app y) :=
    Functor.Monoidal.transport_δ eR x y
  have hqS : Functor.OplaxMonoidal.δ qS (F.obj x) (F.obj y) =
      eS.inv.app (F.obj x ⊗ F.obj y) ≫ Functor.OplaxMonoidal.δ LS (F.obj x) (F.obj y) ≫
        (eS.hom.app (F.obj x) ⊗ₘ eS.hom.app (F.obj y)) :=
    Functor.Monoidal.transport_δ eS (F.obj x) (F.obj y)
  have hκ : ∀ z : PcR.FullSubcategory,
      κ z = L.map (eR.inv.app z) ≫ l.hom.app z ≫ eS.hom.app (F.obj z) := by
    intro z
    have hz : l.hom.app z = (totalLeftPullbackFlatKFlatComparison R S g).app z :=
      (totalLeftPullbackFlatKFlatLifting_app R S g z).trans
        (totalLeftPullbackFlatKFlatComparison_app R S g z).symm
    rw [hz]
    rfl
  have hn : eS.hom.app (F.obj (x ⊗ y)) ≫ qS.map (Functor.OplaxMonoidal.δ F x y) =
      LS.map (Functor.OplaxMonoidal.δ F x y) ≫ eS.hom.app (F.obj x ⊗ F.obj y) :=
    (eS.hom.naturality _).symm
  have hcancel : ∀ z : PcR.FullSubcategory,
      L.map (eR.hom.app z) ≫ κ z = l.hom.app z ≫ eS.hom.app (F.obj z) := by
    intro z
    rw [hκ, ← L.map_comp_assoc, Iso.hom_inv_id_app, L.map_id, Category.id_comp]
  rw [hqR, hqS, hκ (x ⊗ y)]
  simp only [L.map_comp, Category.assoc]
  rw [← Functor.OplaxMonoidal.δ_natural_assoc, tensorHom_comp_tensorHom, hcancel, hcancel,
    ← tensorHom_comp_tensorHom, reassoc_of% hδ, reassoc_of% hn, Iso.hom_inv_id_app_assoc,
    Functor.OplaxMonoidal.comp_δ]
  simp only [Category.assoc]

end CategoryTheory.Sheaf

end
