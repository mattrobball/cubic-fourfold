module

public meta import HodgeAtoms.Blueprint.Attr

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_total_left_pullback_public.ringedToposTotalLeftPullback
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_total_left_pullback.derived_pullback_structures
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_symmetric_monoidal.child1
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.module_direct_image_adjunction_public.moduleDirectImage_comp_underlying
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.derived_homology_lift_iso_natural

public noncomputable section

open CategoryTheory CategoryTheory.Limits
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms.Stack

universe u

private theorem derivedHomologyLiftIso_natural_objPreimage
    {𝒜 ℬ : Type (u + 2)} [Category.{u + 1} 𝒜] [Category.{u + 1} ℬ]
    [Abelian 𝒜] [Abelian ℬ]
    [HasDerivedCategory.{u + 1} 𝒜] [HasDerivedCategory.{u + 1} ℬ]
    (F : 𝒜 ⥤ ℬ) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    (D : DerivedCategory 𝒜 ⥤ DerivedCategory ℬ)
    (lift : F.mapDerivedCategory ⟶ D) [IsIso lift]
    (θPre : ∀ M : CochainComplex 𝒜 ℤ,
      (DerivedCategory.homologyFunctor ℬ 0).obj (D.obj (DerivedCategory.Q.obj M)) ≅
        F.obj (M.homology 0))
    (hθPre_eq : ∀ M : CochainComplex 𝒜 ℤ,
      (θPre M).hom =
        (DerivedCategory.homologyFunctor ℬ 0).map (inv (lift.app (DerivedCategory.Q.obj M))) ≫
          (DerivedCategory.homologyFunctor ℬ 0).map (F.mapDerivedCategoryFactors.hom.app M) ≫
          (DerivedCategory.homologyFunctorFactors ℬ 0).hom.app
            ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj M) ≫
          ((M.sc 0).mapHomologyIso F).hom)
    {K K' : DerivedCategory 𝒜} (μ' : K' ⟶ K) :
    let C := DerivedCategory.Q.objPreimage K
    let k := DerivedCategory.Q.objObjPreimageIso K
    let θK : (DerivedCategory.homologyFunctor ℬ 0).obj (D.obj K) ≅
        F.obj ((DerivedCategory.homologyFunctor 𝒜 0).obj K) :=
      ((DerivedCategory.homologyFunctor ℬ 0).mapIso (D.mapIso k)).symm ≪≫ θPre C ≪≫
        F.mapIso (((DerivedCategory.homologyFunctorFactors 𝒜 0).app C).symm ≪≫
          (DerivedCategory.homologyFunctor 𝒜 0).mapIso k)
    let C' := DerivedCategory.Q.objPreimage K'
    let k' := DerivedCategory.Q.objObjPreimageIso K'
    let θK' : (DerivedCategory.homologyFunctor ℬ 0).obj (D.obj K') ≅
        F.obj ((DerivedCategory.homologyFunctor 𝒜 0).obj K') :=
      ((DerivedCategory.homologyFunctor ℬ 0).mapIso (D.mapIso k')).symm ≪≫ θPre C' ≪≫
        F.mapIso (((DerivedCategory.homologyFunctorFactors 𝒜 0).app C').symm ≪≫
          (DerivedCategory.homologyFunctor 𝒜 0).mapIso k')
    θK'.inv ≫ (DerivedCategory.homologyFunctor ℬ 0).map (D.map μ') =
      F.map ((DerivedCategory.homologyFunctor 𝒜 0).map μ') ≫ θK.inv := by
  intro C k θK C' k' θK'
  let θRaw (M : CochainComplex 𝒜 ℤ) :
      (DerivedCategory.homologyFunctor ℬ 0).obj (D.obj (DerivedCategory.Q.obj M)) ≅
        F.obj ((DerivedCategory.homologyFunctor 𝒜 0).obj (DerivedCategory.Q.obj M)) :=
    θPre M ≪≫ F.mapIso ((DerivedCategory.homologyFunctorFactors 𝒜 0).app M).symm
  have hθRaw_eq (M : CochainComplex 𝒜 ℤ) :
      (θRaw M).hom =
        (DerivedCategory.homologyFunctor ℬ 0).map (inv (lift.app (DerivedCategory.Q.obj M))) ≫
          (DerivedCategory.homologyFunctor ℬ 0).map (F.mapDerivedCategoryFactors.hom.app M) ≫
          (DerivedCategory.homologyFunctorFactors ℬ 0).hom.app
            ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj M) ≫
          ((M.sc 0).mapHomologyIso F).hom ≫
          F.map ((DerivedCategory.homologyFunctorFactors 𝒜 0).inv.app M) := by
    simp only [θRaw, Iso.trans_hom, Iso.symm_hom, Functor.mapIso_inv, Functor.mapIso_symm,
      hθPre_eq M, Category.assoc]
    rfl
  have hraw := derivedHomologyLiftIso_natural F D lift θRaw hθRaw_eq (k'.hom ≫ μ' ≫ k.inv)
  have hθ_nat_hom :
      (DerivedCategory.homologyFunctor ℬ 0).map (D.map μ') ≫ θK.hom =
        θK'.hom ≫ F.map ((DerivedCategory.homologyFunctor 𝒜 0).map μ') := by
    have hK : θK.hom = (DerivedCategory.homologyFunctor ℬ 0).map (D.map k.inv) ≫
        (θRaw C).hom ≫ F.map ((DerivedCategory.homologyFunctor 𝒜 0).map k.hom) := by
      simp only [θK, θRaw, Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom, Functor.mapIso_inv,
        Functor.map_comp, Category.assoc]
    have hK' : θK'.hom = (DerivedCategory.homologyFunctor ℬ 0).map (D.map k'.inv) ≫
        (θRaw C').hom ≫ F.map ((DerivedCategory.homologyFunctor 𝒜 0).map k'.hom) := by
      simp only [θK', θRaw, Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom, Functor.mapIso_inv,
        Functor.map_comp, Category.assoc]
    rw [hK, hK']
    have h1 : (DerivedCategory.homologyFunctor ℬ 0).map (D.map μ') ≫
        (DerivedCategory.homologyFunctor ℬ 0).map (D.map k.inv) =
        (DerivedCategory.homologyFunctor ℬ 0).map (D.map k'.inv) ≫
          (DerivedCategory.homologyFunctor ℬ 0).map (D.map (k'.hom ≫ μ' ≫ k.inv)) := by
      simp only [← CategoryTheory.Functor.map_comp, Iso.inv_hom_id_assoc]
    rw [← Category.assoc, h1, Category.assoc, reassoc_of% hraw]
    have h2 : F.map ((DerivedCategory.homologyFunctor 𝒜 0).map (k'.hom ≫ μ' ≫ k.inv)) ≫
        F.map ((DerivedCategory.homologyFunctor 𝒜 0).map k.hom) =
        F.map ((DerivedCategory.homologyFunctor 𝒜 0).map k'.hom) ≫
          F.map ((DerivedCategory.homologyFunctor 𝒜 0).map μ') := by
      simp only [← CategoryTheory.Functor.map_comp, Category.assoc, Iso.inv_hom_id, Category.comp_id]
    rw [Category.assoc, Category.assoc, h2]
  rw [Iso.inv_comp_eq, ← Category.assoc, Iso.eq_comp_inv]
  exact hθ_nat_hom

set_option backward.isDefEq.respectTransparency false in
/-- Naturality in the source complex of the adjoint degree-zero cohomology map induced by
a morphism out of the total left derived pullback along an exact ringed-topos morphism. -/
@[blueprint "ringed_topos_pullback_homology_comp_source"]
theorem ringedToposTotalLeftPullback_homEquiv_comp_source
    {C D : Type (u + 1)} [SmallCategory C] [SmallCategory D]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D}
    [J.HasSheafCompose (forget₂ CommRingCat RingCat.{u + 1})]
    [K.HasSheafCompose (forget₂ CommRingCat RingCat.{u + 1})]
    [HasWeakSheafify J AddCommGrpCat.{u + 1}] [J.WEqualsLocallyBijective AddCommGrpCat.{u + 1}]
    [HasWeakSheafify K AddCommGrpCat.{u + 1}] [K.WEqualsLocallyBijective AddCommGrpCat.{u + 1}]
    (R : Sheaf J CommRingCat.{u + 1}) (S : Sheaf K CommRingCat.{u + 1})
    (φ : Sheaf.RingedToposMorphism R S)
    [HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1} (ringCatSheaf R))]
    [HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1} (ringCatSheaf S))]
    (hLim : PreservesFiniteLimits (Sheaf.modulePullback R S φ))
    (hColim : PreservesFiniteColimits (Sheaf.modulePullback R S φ))
    {K₀ K' : DerivedCategory (SheafOfModules.{u + 1} (ringCatSheaf R))}
    {L : DerivedCategory (SheafOfModules.{u + 1} (ringCatSheaf S))}
    (μ' : K' ⟶ K₀) (μ : (Sheaf.ringedToposTotalLeftPullback R S φ).obj K₀ ⟶ L) :
    letI := hLim
    letI := hColim
    let F := Sheaf.modulePullback R S φ
    let LF := Sheaf.ringedToposTotalLeftPullback R S φ
    let adj := Sheaf.modulePullbackDirectImageAdjunction R S φ
    let C₀ := DerivedCategory.Q.objPreimage K₀
    let k₀ := DerivedCategory.Q.objObjPreimageIso K₀
    let h₀ := (Sheaf.ringedToposTotalLeftPullback_structures R S φ).2.2.choose_spec C₀ 0
    let θK : (DerivedCategory.homologyFunctor _ 0).obj (LF.obj K₀) ≅
        F.obj ((DerivedCategory.homologyFunctor _ 0).obj K₀) :=
      ((DerivedCategory.homologyFunctor _ 0).mapIso (LF.mapIso k₀)).symm ≪≫ h₀.choose ≪≫
        F.mapIso (((DerivedCategory.homologyFunctorFactors _ 0).app C₀).symm ≪≫
          (DerivedCategory.homologyFunctor _ 0).mapIso k₀)
    let C' := DerivedCategory.Q.objPreimage K'
    let k' := DerivedCategory.Q.objObjPreimageIso K'
    let h' := (Sheaf.ringedToposTotalLeftPullback_structures R S φ).2.2.choose_spec C' 0
    let θK' : (DerivedCategory.homologyFunctor _ 0).obj (LF.obj K') ≅
        F.obj ((DerivedCategory.homologyFunctor _ 0).obj K') :=
      ((DerivedCategory.homologyFunctor _ 0).mapIso (LF.mapIso k')).symm ≪≫ h'.choose ≪≫
        F.mapIso (((DerivedCategory.homologyFunctorFactors _ 0).app C').symm ≪≫
          (DerivedCategory.homologyFunctor _ 0).mapIso k')
    adj.homEquiv _ _ (θK'.inv ≫ (DerivedCategory.homologyFunctor _ 0).map (LF.map μ' ≫ μ)) =
      (DerivedCategory.homologyFunctor _ 0).map μ' ≫
        adj.homEquiv _ _ (θK.inv ≫ (DerivedCategory.homologyFunctor _ 0).map μ) := by
  intro F LF adj C₀ k₀ h₀ θK C' k' h' θK'
  let α := (sheafCompose K (forget₂ CommRingCat RingCat.{u + 1})).map φ.structureMap ≫
    (Functor.sheafPushforwardContinuousId RingCat.{u + 1} K).inv.app (ringCatSheaf S)
  let : (PresheafOfModules.pushforward.{u + 1} (F := 𝟭 D) α.hom).IsRightAdjoint :=
    Functor.isRightAdjoint_of_leftAdjointObjIsDefined_eq_top
      (PresheafOfModules.pullbackObjIsDefined_eq_top (F := 𝟭 D) α.hom)
  let : (SheafOfModules.pushforward.{u + 1} (F := 𝟭 D) (J := K) (K := K) α).IsRightAdjoint :=
    (SheafOfModules.PullbackConstruction.adjunction.{u + 1} (F := 𝟭 D) (J := K) (K := K) α).isRightAdjoint
  let : PreservesFiniteLimits F := hLim
  let : PreservesFiniteColimits F := hColim
  let : F.Additive :=
    Classical.choose (Sheaf.modulePullback_preserves_kflat_and_quasi_iso R S φ)
  let : Functor.HasLeftDerivedFunctor
      (F.mapHomotopyCategory (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh)
      (HomotopyCategory.quasiIso (SheafOfModules.{u + 1} (ringCatSheaf R)) (ComplexShape.up ℤ)) :=
    (Classical.choose_spec (Sheaf.modulePullback_preserves_kflat_and_quasi_iso R S φ)).2
  let W := HomotopyCategory.quasiIso (SheafOfModules.{u + 1} (ringCatSheaf R)) (ComplexShape.up ℤ)
  let LF₀ := Functor.totalLeftDerived
    (F.mapHomotopyCategory (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh) DerivedCategory.Qh W
  let lift : F.mapDerivedCategory ⟶ LF₀ :=
    Functor.leftDerivedLift LF₀ (Functor.totalLeftDerivedCounit _ _ _) W
      F.mapDerivedCategory F.mapDerivedCategoryFactorsh.hom
  have : IsIso lift := (Sheaf.ringedToposTotalLeftPullback_structures R S φ).2.2.choose
  have hθ_nat_inv := derivedHomologyLiftIso_natural_objPreimage F LF lift
    (fun M => ((Sheaf.ringedToposTotalLeftPullback_structures R S φ).2.2.choose_spec M 0).choose)
    (fun M => by
      rw [((Sheaf.ringedToposTotalLeftPullback_structures R S φ).2.2.choose_spec M 0).choose_spec]
      simp only [Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom]
      rfl)
    μ'
  rw [(DerivedCategory.homologyFunctor _ 0).map_comp, ← Category.assoc, hθ_nat_inv, Category.assoc,
    adj.homEquiv_naturality_left]

end HodgeAtoms.Stack
