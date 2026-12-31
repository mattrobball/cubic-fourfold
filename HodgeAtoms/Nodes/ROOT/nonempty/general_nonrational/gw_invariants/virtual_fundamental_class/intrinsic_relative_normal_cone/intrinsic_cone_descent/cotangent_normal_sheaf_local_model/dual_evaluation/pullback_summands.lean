module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_symmetric_monoidal.child4
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.scheme_derived_pullback_oplax_monoidal
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.scheme_derived_pullback_oplax_monoidal_public.localizationData
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.derived_pullback_direct_image_adjunction.ringed_topos_pullback_cochain_comparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_symmetric_monoidal
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_symmetric_monoidal.child5_comparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.dual_evaluation.pullback_cochain_dual
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.dual_evaluation.map_dual_evaluation
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_symmetric_monoidal.child4_mu.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_symmetric_monoidal.child4_mu_app.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_symmetric_monoidal.child4_epsilon
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_symmetric_monoidal.child4_epsilon_comm

public section

open CategoryTheory MonoidalCategory MonoidalClosed Opposite
open CategoryTheory.Sheaf HomologicalComplex
open TauCeti.SheafOfModules (ringCatSheaf)

set_option synthInstance.maxSize 512
set_option backward.isDefEq.respectTransparency false

namespace HodgeAtoms.Stack

universe w

variable {C D : Type w} [SmallCategory.{w} C] [SmallCategory.{w} D]
  {J : GrothendieckTopology C} {K : GrothendieckTopology D}
  [J.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
  [K.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
  [HasWeakSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
  [HasWeakSheafify K AddCommGrpCat.{w}] [K.WEqualsLocallyBijective AddCommGrpCat.{w}]
  (R : Sheaf J CommRingCat.{w}) (S : Sheaf K CommRingCat.{w}) (g : RingedToposMorphism R S)
  [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf R))]
  [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf S))]

/-- A retraction of `v ≫ e ≫ u⁻¹`, for isomorphisms `u`, `v` and `e`, is determined. -/
private theorem eq_of_section {A : Type*} [Category* A] {V V' U U' : A} (v : V ≅ V') (u : U ≅ U')
    {e : V' ⟶ U'} {e' : U' ⟶ V'} (h₂ : e' ≫ e = 𝟙 _) {a : V ⟶ U} {b : U ⟶ V}
    (ha : a = v.hom ≫ e ≫ u.inv) (hab : a ≫ b = 𝟙 _) : b ≫ v.hom = u.hom ≫ e' := by
  have h : (u.hom ≫ e' ≫ v.inv) ≫ a = 𝟙 _ := by
    rw [ha]
    simp only [Category.assoc, Iso.inv_hom_id_assoc, reassoc_of% h₂, Iso.hom_inv_id]
  have hb : b = u.hom ≫ e' ≫ v.inv := by
    rw [← Category.id_comp b, ← h, Category.assoc, hab, Category.comp_id]
  rw [hb, Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id]

/-- The tensorator of the pullback of flat-term K-flat complexes on one summand. -/
theorem flatKFlatCochainPullback_ι_μ :
    let PcR := (SchemeFlatCochain.sourceData R).flatKFlat
    let PcS := (SchemeFlatCochain.sourceData S).flatKFlat
    letI : PcR.IsMonoidal := flat_kflat_monoidal_closure R
    letI : PcS.IsMonoidal := flat_kflat_monoidal_closure S
    letI : (flatKFlatCochainPullback R S g).Monoidal := flatKFlatCochainPullbackMonoidal R S g
    letI : (modulePullback R S g).Monoidal := modulePullbackMonoidal R S g
    let F := flatKFlatCochainPullback R S g
    ∀ (X Y : PcR.FullSubcategory) (p q n : ℤ) (h : p + q = n),
      ιTensorObj (F.obj X).obj (F.obj Y).obj p q n h ≫
          (Functor.LaxMonoidal.μ F X Y).hom.f n =
        Functor.LaxMonoidal.μ (modulePullback R S g) (X.obj.X p) (Y.obj.X q) ≫
          (modulePullback R S g).map (ιTensorObj X.obj Y.obj p q n h) := by
  intro PcR PcS F X Y p q n h
  letI : PcR.IsMonoidal := flat_kflat_monoidal_closure R
  letI : PcS.IsMonoidal := flat_kflat_monoidal_closure S
  letI : F.Monoidal := flatKFlatCochainPullbackMonoidal R S g
  letI : (modulePullback R S g).Monoidal := modulePullbackMonoidal R S g
  have hmu : (Functor.LaxMonoidal.μ F X Y).hom.f n = flatKFlatCochainPullbackMuApp R S g X Y n := by
    change (flatKFlatCochainPullbackMu R S g X Y).hom.f n = _
    erw [flatKFlatCochainPullbackMu_eq]
    rfl
  rw [hmu, flatKFlatCochainPullbackMuApp_eq]
  exact HomologicalComplex.ι_mapBifunctorDesc _ _ _ _

/-- The counit comparison of the pullback of flat-term K-flat complexes in degree zero. -/
theorem flatKFlatCochainPullback_η_f :
    let PcR := (SchemeFlatCochain.sourceData R).flatKFlat
    let PcS := (SchemeFlatCochain.sourceData S).flatKFlat
    letI : PcR.IsMonoidal := flat_kflat_monoidal_closure R
    letI : PcS.IsMonoidal := flat_kflat_monoidal_closure S
    letI : (flatKFlatCochainPullback R S g).Monoidal := flatKFlatCochainPullbackMonoidal R S g
    letI : (modulePullback R S g).Monoidal := modulePullbackMonoidal R S g
    let F := flatKFlatCochainPullback R S g
    (Functor.OplaxMonoidal.η F).hom.f 0 ≫
        (singleObjXSelf (ComplexShape.up ℤ) 0 (𝟙_ (SheafOfModules.{w} (ringCatSheaf S)))).hom =
      (modulePullback R S g).map
          (singleObjXSelf (ComplexShape.up ℤ) 0 (𝟙_ (SheafOfModules.{w} (ringCatSheaf R)))).hom ≫
        Functor.OplaxMonoidal.η (modulePullback R S g) := by
  intro PcR PcS F
  letI : PcR.IsMonoidal := flat_kflat_monoidal_closure R
  letI : PcS.IsMonoidal := flat_kflat_monoidal_closure S
  letI : F.Monoidal := flatKFlatCochainPullbackMonoidal R S g
  letI : (modulePullback R S g).Monoidal := modulePullbackMonoidal R S g
  let u := singleObjXSelf (ComplexShape.up ℤ) 0 (𝟙_ (SheafOfModules.{w} (ringCatSheaf R)))
  let v := singleObjXSelf (ComplexShape.up ℤ) 0 (𝟙_ (SheafOfModules.{w} (ringCatSheaf S)))
  have hε : (Functor.LaxMonoidal.ε F).hom.f 0 =
      v.hom ≫ Functor.LaxMonoidal.ε (modulePullback R S g) ≫ (modulePullback R S g).map u.inv := by
    exact HomologicalComplex.mkHomFromSingle_f _ (flatKFlatCochainPullbackEpsilonComm R S g)
  have h0 : (Functor.LaxMonoidal.ε F).hom.f 0 ≫ (Functor.OplaxMonoidal.η F).hom.f 0 = 𝟙 _ :=
    congrArg (fun t : 𝟙_ PcS.FullSubcategory ⟶ 𝟙_ PcS.FullSubcategory => t.hom.f 0)
      (Functor.Monoidal.ε_η F)
  exact eq_of_section v ((modulePullback R S g).mapIso u)
    (Functor.Monoidal.η_ε (modulePullback R S g)) hε h0

end HodgeAtoms.Stack
