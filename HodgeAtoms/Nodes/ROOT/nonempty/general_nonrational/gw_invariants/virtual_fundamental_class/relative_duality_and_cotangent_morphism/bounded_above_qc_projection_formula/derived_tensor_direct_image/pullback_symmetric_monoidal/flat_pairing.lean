module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.derived_pullback_direct_image_adjunction.ringed_topos_pullback_cochain_comparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_symmetric_monoidal.child4
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_symmetric_monoidal.api
import Mathlib.CategoryTheory.Localization.Monoidal.Functor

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

/-- Compatibility of a comparison with tensor products, written with the inverses. -/
private theorem tensorator_of_cotensorator {A B C D : Type*} [Category* A] [Category* B]
    [Category* C] [Category* D] [MonoidalCategory A] [MonoidalCategory B] [MonoidalCategory C]
    [MonoidalCategory D] (q : A ⥤ C) [q.Monoidal] (q' : B ⥤ D) [q'.Monoidal] (F : A ⥤ B)
    [F.Monoidal] (L : C ⥤ D) [L.Monoidal] {x y : A}
    {κx : L.obj (q.obj x) ⟶ q'.obj (F.obj x)} {κy : L.obj (q.obj y) ⟶ q'.obj (F.obj y)}
    {κxy : L.obj (q.obj (x ⊗ y)) ⟶ q'.obj (F.obj (x ⊗ y))}
    (h : L.map (Functor.OplaxMonoidal.δ q x y) ≫
          Functor.OplaxMonoidal.δ L (q.obj x) (q.obj y) ≫ (κx ⊗ₘ κy) =
        κxy ≫ q'.map (Functor.OplaxMonoidal.δ F x y) ≫
          Functor.OplaxMonoidal.δ q' (F.obj x) (F.obj y)) :
    μ L (q.obj x) (q.obj y) ≫ L.map (μ q x y) ≫ κxy =
      (κx ⊗ₘ κy) ≫ μ q' (F.obj x) (F.obj y) ≫ q'.map (μ F x y) := by
  have h' := congrArg (fun t => μ L (q.obj x) (q.obj y) ≫ L.map (μ q x y) ≫ t ≫
    μ q' (F.obj x) (F.obj y) ≫ q'.map (μ F x y)) h
  simp only [Category.assoc, Functor.Monoidal.δ_μ_assoc, ← q'.map_comp, Functor.Monoidal.δ_μ,
    q'.map_id, Category.comp_id] at h'
  rw [← h', ← L.map_comp_assoc, Functor.Monoidal.μ_δ, L.map_id, Category.id_comp,
    Functor.Monoidal.μ_δ_assoc]

/-- The unit comparison of a functor obtained by localization, written with the inverses. -/
private theorem counit_of_unit {C D : Type*} [Category* C] [Category* D] [MonoidalCategory C]
    [MonoidalCategory D] (L : C ⥤ D) [L.Monoidal] {X : C} {Z : D} {u : X ⟶ 𝟙_ C} {l : L.obj X ≅ Z}
    {e : 𝟙_ D ⟶ Z} {h : Z ⟶ 𝟙_ D} (he : h ≫ e = 𝟙 _)
    (hε : Functor.LaxMonoidal.ε L = e ≫ l.inv ≫ L.map u) :
    l.hom ≫ h = L.map u ≫ Functor.OplaxMonoidal.η L := by
  have h1 : e ≫ l.inv ≫ L.map u ≫ Functor.OplaxMonoidal.η L = 𝟙 _ := by
    rw [← Category.assoc l.inv, ← Category.assoc e, ← hε, Functor.Monoidal.ε_η]
  have h2 : l.inv ≫ L.map u ≫ Functor.OplaxMonoidal.η L = h := by
    rw [← Category.comp_id h, ← h1, reassoc_of% he]
  rw [← h2, Iso.hom_inv_id_assoc]

/-- On a flat-term K-flat complex the comparison of the derived pullback with the pullback of
complexes is the comparison used to build the monoidal structure of the derived pullback. -/
theorem ringedToposPullbackCochainComparison_flatKFlat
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
    ∀ x : PcR.FullSubcategory,
      (ringedToposPullbackCochainComparison R S g).app x.obj = κ x := by
  intro AR AS PcR PcS qR qS L F κ x
  refine Eq.trans ?_ (congrArg (fun t => L.map ((DerivedCategory.quotientCompQhIso AR).inv.app x.obj) ≫
    t ≫ (DerivedCategory.quotientCompQhIso AS).hom.app (F.obj x).obj)
    (totalLeftPullbackFlatKFlatComparison_app R S g x)).symm
  refine Eq.trans ?_ (congrArg (fun t => L.map ((DerivedCategory.quotientCompQhIso AR).inv.app x.obj) ≫
    t) (Category.assoc _ _ _)).symm
  simp only [ringedToposPullbackCochainComparison, NatTrans.comp_app, Functor.whiskerRight_app,
    Functor.whiskerLeft_app, Functor.associator_hom_app, Functor.associator_inv_app,
    Category.id_comp]
  rfl

/-- The tensorator of the total derived pullback, computed on flat-term K-flat complexes. -/
theorem ringedToposTotalLeftPullback_μ_flatKFlat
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
    let κ := ringedToposPullbackCochainComparison R S g
    ∀ x y : PcR.FullSubcategory,
      μ L (qR.obj x) (qR.obj y) ≫ L.map (μ qR x y) ≫ κ.app (x ⊗ y).obj =
        (κ.app x.obj ⊗ₘ κ.app y.obj) ≫ μ qS (F.obj x) (F.obj y) ≫ qS.map (μ F x y) := by
  intro AR AS PcR PcS qR qS L F κ x y
  let _ : PcR.IsMonoidal := flat_kflat_monoidal_closure R
  let _ : PcS.IsMonoidal := flat_kflat_monoidal_closure S
  let _ := _root_.derived_monoidal_structure R
  let _ := _root_.derived_monoidal_structure S
  let _ : qR.Monoidal := HodgeAtoms.SchemeFlatCochain.quotientMonoidal R
  let _ : qS.Monoidal := HodgeAtoms.SchemeFlatCochain.quotientMonoidal S
  let _ : L.Monoidal := (pullback_symmetric_monoidal R S g).toMonoidal
  let _ : F.Monoidal := flatKFlatCochainPullbackMonoidal R S g
  have h := ringedToposTotalLeftPullback_δ_flatKFlat R S g x y
  refine tensorator_of_cotensorator qR qS F L ?_
  rw [ringedToposPullbackCochainComparison_flatKFlat R S g x,
    ringedToposPullbackCochainComparison_flatKFlat R S g y,
    ringedToposPullbackCochainComparison_flatKFlat R S g (x ⊗ y)]
  exact h

/-- The unit comparison of the total derived pullback, computed on the unit complex. -/
theorem ringedToposTotalLeftPullback_η_flatKFlat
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
    let κ := ringedToposPullbackCochainComparison R S g
    κ.app (𝟙_ PcR.FullSubcategory).obj ≫ qS.map (Functor.OplaxMonoidal.η F) ≫
        Functor.OplaxMonoidal.η qS =
      L.map (Functor.OplaxMonoidal.η qR) ≫ Functor.OplaxMonoidal.η L := by
  intro AR AS PcR PcS qR qS L F c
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
  let κ : ∀ x : PcR.FullSubcategory, L.obj (qR.obj x) ⟶ qS.obj (F.obj x) := fun x =>
    L.map ((DerivedCategory.quotientCompQhIso AR).inv.app x.obj) ≫
      (totalLeftPullbackFlatKFlatComparison R S g).app x ≫
      (DerivedCategory.quotientCompQhIso AS).hom.app (F.obj x).obj
  have hl : l.hom.app (𝟙_ _) ≫ Functor.OplaxMonoidal.η (F ⋙ LS) =
      L.map (Functor.OplaxMonoidal.η LR) ≫ Functor.OplaxMonoidal.η L :=
    counit_of_unit L (l := l.app (𝟙_ _)) (Functor.Monoidal.η_ε (F ⋙ LS))
      (Localization.Monoidal.functorMonoidalOfComp_ε LR WR L (F ⋙ LS))
  have hqR : Functor.OplaxMonoidal.η qR = eR.inv.app (𝟙_ _) ≫ Functor.OplaxMonoidal.η LR :=
    Functor.Monoidal.transport_η eR
  have hqS : Functor.OplaxMonoidal.η qS = eS.inv.app (𝟙_ _) ≫ Functor.OplaxMonoidal.η LS :=
    Functor.Monoidal.transport_η eS
  have hκ : ∀ z : PcR.FullSubcategory,
      κ z = L.map (eR.inv.app z) ≫ l.hom.app z ≫ eS.hom.app (F.obj z) := by
    intro z
    have hz : l.hom.app z = (totalLeftPullbackFlatKFlatComparison R S g).app z :=
      (totalLeftPullbackFlatKFlatLifting_app R S g z).trans
        (totalLeftPullbackFlatKFlatComparison_app R S g z).symm
    rw [hz]
    rfl
  have hc : c.app (𝟙_ PcR.FullSubcategory).obj = κ (𝟙_ _) :=
    ringedToposPullbackCochainComparison_flatKFlat R S g (𝟙_ _)
  have hn : eS.hom.app (F.obj (𝟙_ _)) ≫ qS.map (Functor.OplaxMonoidal.η F) =
      LS.map (Functor.OplaxMonoidal.η F) ≫ eS.hom.app (𝟙_ _) :=
    (eS.hom.naturality _).symm
  rw [hc, hκ, hqR, hqS, L.map_comp]
  simp only [Category.assoc]
  rw [← hl, reassoc_of% hn, Iso.hom_inv_id_app_assoc, Functor.OplaxMonoidal.comp_η]

end CategoryTheory.Sheaf
