module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.dual_evaluation
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.dual_evaluation.pullback_cochain_dual
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.derived_pullback_direct_image_adjunction.ringed_topos_pullback_cochain_comparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_symmetric_monoidal
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.monoidal_internal_dual_comparison
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.dual_evaluation.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.dual_evaluation.map_dual_evaluation
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.dual_evaluation.pullback_evaluation
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.dual_evaluation.pairing
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_symmetric_monoidal.flat_pairing
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.ringed_site_derived_flat_tensor_iso.api

public section

open CategoryTheory MonoidalCategory MonoidalClosed Opposite
open CategoryTheory.Sheaf HomologicalComplex
open TauCeti.SheafOfModules (ringCatSheaf)

set_option synthInstance.maxSize 512
set_option backward.isDefEq.respectTransparency false

namespace HodgeAtoms.Stack

universe u w

/-- The localization of a pairing of flat-term K-flat complexes, written with the tensor and unit
comparisons of the localization functor. -/
private theorem flatTensorIso_pairing {C : Type u} [SmallCategory C]
    {J : GrothendieckTopology C} [J.HasSheafCompose (forget₂ CommRingCat RingCat.{u})]
    [HasWeakSheafify J AddCommGrpCat.{u}] [J.WEqualsLocallyBijective AddCommGrpCat.{u}]
    (R : Sheaf J CommRingCat.{u})
    [HasDerivedCategory.{w} (SheafOfModules.{u} (ringCatSheaf R))] :
    let A := SheafOfModules.{u} (ringCatSheaf R)
    letI : MonoidalCategory (DerivedCategory A) := derived_monoidal_structure R
    letI : MonoidalCategory (CochainComplex A ℤ) := (SchemeFlatCochain.sourceData R).monoidal
    let S := (SchemeFlatCochain.sourceData R).flatKFlat
    letI : S.IsMonoidal := flat_kflat_monoidal_closure R
    let q : S.FullSubcategory ⥤ DerivedCategory A := S.ι ⋙ DerivedCategory.Q
    letI : q.Monoidal := SchemeFlatCochain.quotientMonoidal.{u, w} R
    let unitIso : 𝟙_ (DerivedCategory A) ≅
        DerivedCategory.Q.obj (HomologicalComplex.tensorUnit A (ComplexShape.up ℤ)) :=
      (DerivedCategory.quotientCompQhIso A).app
        (HomologicalComplex.tensorUnit A (ComplexShape.up ℤ))
    ∀ (x y : S.FullSubcategory)
      (ev : HomologicalComplex.tensorObj x.obj y.obj ⟶
        HomologicalComplex.tensorUnit A (ComplexShape.up ℤ)),
      (ringedSiteDerivedFlatTensorIso R x.obj y.obj x.property y.property).hom ≫
          DerivedCategory.Q.map ev ≫ unitIso.inv =
        Functor.LaxMonoidal.μ q x y ≫ q.map (S.homMk ev : x ⊗ y ⟶ 𝟙_ S.FullSubcategory) ≫
          Functor.OplaxMonoidal.η q := by
  intro A S q unitIso x y ev
  have hμ := ringedSiteDerivedFlatTensorIso_hom R x.obj y.obj x.property y.property
  exact congrArg₂ (fun a b => a ≫ DerivedCategory.Q.map ev ≫ b) hμ
    (Category.comp_id unitIso.inv).symm

variable {C D : Type w} [SmallCategory.{w} C] [SmallCategory.{w} D]
  {J : GrothendieckTopology C} {K : GrothendieckTopology D}
  [J.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
  [K.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
  [HasWeakSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
  [HasWeakSheafify K AddCommGrpCat.{w}] [K.WEqualsLocallyBijective AddCommGrpCat.{w}]
  (R : Sheaf J CommRingCat.{w}) (S : Sheaf K CommRingCat.{w}) (g : RingedToposMorphism R S)
  [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf R))]
  [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf S))]

/-- The evaluation maps from the signed dual of a complex to its derived dual are compatible with
derived pullback along a morphism of ringed topoi: the pullback of the evaluation map of `P`,
followed by the comparison of the pullback of a derived dual with the derived dual of the pullback,
is the evaluation map of the pullback of `P`, up to the comparisons of complexes. -/
theorem isDerivedCochainDualEvaluation_pullback [hadd : (modulePullback R S g).Additive]
    (P : CochainComplex (SheafOfModules.{w} (ringCatSheaf R)) ℤ) :
    letI := derived_monoidal_structure R
    letI := derived_monoidal_structure S
    letI := (derivedSheafMonoidalClosed R).some
    letI := (derivedSheafMonoidalClosed S).some
    letI : (ringedToposTotalLeftPullback R S g).Monoidal :=
      (pullback_symmetric_monoidal R S g).toMonoidal
    let Fc := (modulePullback R S g).mapHomologicalComplex (ComplexShape.up ℤ)
    let L := ringedToposTotalLeftPullback R S g
    let QR := DerivedCategory.Q (C := SheafOfModules.{w} (ringCatSheaf R))
    let QS := DerivedCategory.Q (C := SheafOfModules.{w} (ringCatSheaf S))
    let c := ringedToposPullbackCochainComparison R S g
    ∀ (e : QR.obj ((sheafCochainDual R).obj (op P)) ⟶ (ihom (QR.obj P)).obj (𝟙_ _))
      (_ : isDerivedCochainDualEvaluation R P e)
      (e' : QS.obj ((sheafCochainDual S).obj (op (Fc.obj P))) ⟶
        (ihom (QS.obj (Fc.obj P))).obj (𝟙_ _))
      (_ : isDerivedCochainDualEvaluation S (Fc.obj P) e'),
      L.map e ≫ monoidalInternalDualComparison L (QR.obj P) =
        c.app ((sheafCochainDual R).obj (op P)) ≫
          QS.map (pullbackCochainDualComparison R S g P) ≫ e' ≫
            (MonoidalClosed.pre (c.app P)).app (𝟙_ _) := by
  intro Fc L QR QS c e he e' he'
  let AR := SheafOfModules.{w} (ringCatSheaf R)
  let AS := SheafOfModules.{w} (ringCatSheaf S)
  let PcR := (SchemeFlatCochain.sourceData R).flatKFlat
  let PcS := (SchemeFlatCochain.sourceData S).flatKFlat
  let _ := (SchemeFlatCochain.sourceData R).monoidal
  let _ := (SchemeFlatCochain.sourceData S).monoidal
  let _ : PcR.IsMonoidal := flat_kflat_monoidal_closure R
  let _ : PcS.IsMonoidal := flat_kflat_monoidal_closure S
  let _ := derived_monoidal_structure R
  let _ := derived_monoidal_structure S
  let _ := (derivedSheafMonoidalClosed R).some
  let _ := (derivedSheafMonoidalClosed S).some
  let qR : PcR.FullSubcategory ⥤ DerivedCategory AR := PcR.ι ⋙ DerivedCategory.Q
  let qS : PcS.FullSubcategory ⥤ DerivedCategory AS := PcS.ι ⋙ DerivedCategory.Q
  let F := flatKFlatCochainPullback R S g
  let _ : qR.Monoidal := SchemeFlatCochain.quotientMonoidal R
  let _ : qS.Monoidal := SchemeFlatCochain.quotientMonoidal S
  let _ : L.Monoidal := (pullback_symmetric_monoidal R S g).toMonoidal
  let _ : F.Monoidal := flatKFlatCochainPullbackMonoidal R S g
  let γ := pullbackCochainDualComparison R S g P
  obtain ⟨ev, P₀, D₀, p, d, hp, hd, hpi, hdi, hev, hpair⟩ :=
    Eq.mp (isDerivedCochainDualEvaluation_eq R P e) he
  obtain ⟨ev', -, -, -, -, -, -, -, -, hev', -⟩ :=
    Eq.mp (isDerivedCochainDualEvaluation_eq S (Fc.obj P) e') he'
  let x : PcR.FullSubcategory := ⟨P₀, hp⟩
  let y : PcR.FullSubcategory := ⟨D₀, hd⟩
  have h1 := hpair.trans (flatTensorIso_pairing R x y (HomologicalComplex.tensorHom p d ≫ ev))
  have h2 := (isDerivedCochainDualEvaluation_pairing S (Fc.obj P) e' he' _ _
    (F.obj x).property (F.obj y).property (Fc.map p) (Fc.map d ≫ γ) ev' hev').trans
      (flatTensorIso_pairing S (F.obj x) (F.obj y)
        (HomologicalComplex.tensorHom (Fc.map p) (Fc.map d ≫ γ) ≫ ev'))
  have h3 := flatKFlatCochainPullback_evaluation R S g P p d hp hd ev hev ev' hev'
  have hb : L.map (QR.map d) ≫ c.app _ ≫ QS.map γ =
      c.app D₀ ≫ QS.map (Fc.map d ≫ γ) := by
    refine ((Category.assoc _ _ _).symm.trans (congrArg (fun t => t ≫ QS.map γ)
      (c.naturality d))).trans ?_
    refine (Category.assoc _ _ _).trans (congrArg (fun t => c.app D₀ ≫ t) ?_)
    exact (QS.map_comp _ _).symm
  refine (map_dualEvaluation_eq qR qS F L (fun z => c.app z.obj) (fun f => c.naturality f.hom)
    (ringedToposTotalLeftPullback_μ_flatKFlat R S g)
    (ringedToposTotalLeftPullback_η_flatKFlat R S g) (P₀ := x) (D₀ := y)
    (QR.map p) (QR.map d) (QS.map (Fc.map p)) (QS.map (Fc.map d ≫ γ)) (c.app P)
    (c.app _ ≫ QS.map γ) (c.naturality p) hb _ _ h3 e e' h1 h2).trans ?_
  exact Category.assoc _ _ _

end HodgeAtoms.Stack
