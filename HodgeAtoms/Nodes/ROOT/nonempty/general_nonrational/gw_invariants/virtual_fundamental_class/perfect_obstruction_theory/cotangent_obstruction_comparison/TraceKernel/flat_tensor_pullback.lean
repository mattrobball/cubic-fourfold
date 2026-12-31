module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.ringed_site_derived_flat_tensor_iso.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_symmetric_monoidal.flat_pairing

public section
namespace HodgeAtoms.Stack
open CategoryTheory CategoryTheory.Sheaf MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal
open TauCeti.SheafOfModules (ringCatSheaf)
universe w
set_option synthInstance.maxSize 512
set_option backward.isDefEq.respectTransparency false

@[blueprint "HodgeAtoms.Stack.dmTraceKernel_flat_tensor_pullback"]
theorem dmTraceKernel_flat_tensor_pullback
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
      δ L (qR.obj x) (qR.obj y) ≫ (κ.app x.obj ⊗ₘ κ.app y.obj) ≫
          (ringedSiteDerivedFlatTensorIso S (F.obj x).obj (F.obj y).obj
            (F.obj x).property (F.obj y).property).hom =
        L.map (ringedSiteDerivedFlatTensorIso R x.obj y.obj x.property y.property).hom ≫
          κ.app (x ⊗ y).obj ≫ qS.map (δ F x y) := by
  intro AR AS PcR PcS qR qS L F κ x y
  let _ : PcR.IsMonoidal := flat_kflat_monoidal_closure R
  let _ : PcS.IsMonoidal := flat_kflat_monoidal_closure S
  let _ := _root_.derived_monoidal_structure R
  let _ := _root_.derived_monoidal_structure S
  let _ : qR.Monoidal := HodgeAtoms.SchemeFlatCochain.quotientMonoidal R
  let _ : qS.Monoidal := HodgeAtoms.SchemeFlatCochain.quotientMonoidal S
  let _ : L.Monoidal := (pullback_symmetric_monoidal R S g).toMonoidal
  let _ : F.Monoidal := flatKFlatCochainPullbackMonoidal R S g
  rw [ringedSiteDerivedFlatTensorIso_hom, ringedSiteDerivedFlatTensorIso_hom]
  change δ L (qR.obj x) (qR.obj y) ≫ (κ.app x.obj ⊗ₘ κ.app y.obj) ≫ μ qS (F.obj x) (F.obj y) =
    L.map (μ qR x y) ≫ κ.app (x ⊗ y).obj ≫ qS.map (δ F x y)
  have h := ringedToposTotalLeftPullback_μ_flatKFlat R S g x y
  apply (cancel_epi (μ L (qR.obj x) (qR.obj y))).mp
  rw [Functor.Monoidal.μ_δ_assoc, ← Category.assoc (L.map _),
    ← Category.assoc, h, Category.assoc, Category.assoc, ← qS.map_comp,
    Functor.Monoidal.μ_δ, qS.map_id, Category.comp_id]

end HodgeAtoms.Stack
