module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_total_left_pullback_public.ringedToposTotalLeftPullback
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_total_left_pullback.module_pullback_coherence.modulePullbackCompIso
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_total_left_pullback.module_pullback_coherence.modulePullbackTwoIso
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_monoidal_coherence.child3_public.totalPullbackCompositionComparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_monoidal_coherence.child5_public.totalPullbackTwoMorphismComparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.two_morphism_vertical_composition
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_total_left_pullback.derived_pullback_structures
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_total_left_pullback.derived_pullback_coherence
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_total_left_pullback.module_pullback_coherence.coherence_app
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_monoidal_coherence.child3
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_monoidal_coherence.child5_public.totalPullbackTwoMorphismComparison.api
import HodgeAtoms.Nodes.def.stack_layer.users.relative_duality.child2.homology_commute
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.flat_scheme_degree_zero_comparison.composition.homology

public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Sheaf
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms.Stack

universe w

set_option quotPrecheck false in
local notation "H₀" => DerivedCategory.homologyFunctor _ (0 : ℤ)
set_option quotPrecheck false in
local notation "Qm" R:arg => DerivedCategory.Q (C := SheafOfModules (ringCatSheaf R))
set_option quotPrecheck false in
local notation "θp" R:arg S:arg φ:arg K:arg =>
  (((H₀).mapIso ((ringedToposTotalLeftPullback R S φ).mapIso
        ((Qm R).objObjPreimageIso K))).symm ≪≫
    ((ringedToposTotalLeftPullback_structures R S φ).2.2.choose_spec
      ((Qm R).objPreimage K) 0).choose ≪≫
    (modulePullback R S φ).mapIso (((DerivedCategory.homologyFunctorFactors
      (SheafOfModules (ringCatSheaf R)) 0).app ((Qm R).objPreimage K)).symm ≪≫
        (H₀).mapIso ((Qm R).objObjPreimageIso K)) :
    (H₀).obj ((ringedToposTotalLeftPullback R S φ).obj K) ≅
      (modulePullback R S φ).obj ((H₀).obj K))

set_option backward.isDefEq.respectTransparency false in
set_option cleanup.letToHave false in
/-- The homology comparison of the total derived pullback is the homology comparison of the
exact pullback, transported along the comparison of the two derived functors. -/
theorem derivedPullback_homologyIso_inv
    {C D : Type w} [Category.{w} C] [Category.{w} D]
    {J : GrothendieckTopology C} {K' : GrothendieckTopology D}
    [J.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [K'.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [HasWeakSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
    [HasWeakSheafify K' AddCommGrpCat.{w}] [K'.WEqualsLocallyBijective AddCommGrpCat.{w}]
    (R : Sheaf J CommRingCat.{w}) (S : Sheaf K' CommRingCat.{w}) (φ : RingedToposMorphism R S)
    [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf R))]
    [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf S))]
    [(modulePullback R S φ).Additive]
    [PreservesFiniteLimits (modulePullback R S φ)]
    [PreservesFiniteColimits (modulePullback R S φ)]
    [Functor.HasLeftDerivedFunctor
      ((modulePullback R S φ).mapHomotopyCategory (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh)
      (HomotopyCategory.quasiIso _ (ComplexShape.up ℤ))]
    (κ : (modulePullback R S φ).mapDerivedCategory ⋙ H₀ ≅ H₀ ⋙ modulePullback R S φ)
    (hκ : ∀ N : CochainComplex (SheafOfModules.{w} (ringCatSheaf R)) ℤ,
      κ.hom.app ((Qm R).obj N) =
        (H₀).map ((modulePullback R S φ).mapDerivedCategoryFactors.hom.app N) ≫
          (DerivedCategory.homologyFunctorFactors _ 0).hom.app
            (((modulePullback R S φ).mapHomologicalComplex (ComplexShape.up ℤ)).obj N) ≫
          ((N.sc 0).mapHomologyIso (modulePullback R S φ)).hom ≫
          (modulePullback R S φ).map ((DerivedCategory.homologyFunctorFactors _ 0).inv.app N)) :
    ∃ ℓ : (modulePullback R S φ).mapDerivedCategory ≅ ringedToposTotalLeftPullback R S φ,
      (∀ A, ℓ.hom.app (DerivedCategory.Qh.obj A) ≫
          (Functor.totalLeftDerivedCounit
            ((modulePullback R S φ).mapHomotopyCategory (ComplexShape.up ℤ) ⋙
              DerivedCategory.Qh)
            DerivedCategory.Qh (HomotopyCategory.quasiIso _ (ComplexShape.up ℤ))).app A =
          (modulePullback R S φ).mapDerivedCategoryFactorsh.hom.app A) ∧
      ∀ K, (θp R S φ K).inv = κ.inv.app K ≫ (H₀).map (ℓ.hom.app K) := by
  let F := modulePullback R S φ
  let D := Functor.totalLeftDerived
    (F.mapHomotopyCategory (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh)
    DerivedCategory.Qh (HomotopyCategory.quasiIso _ (ComplexShape.up ℤ))
  letI _hIso : IsIso (D.leftDerivedLift (Functor.totalLeftDerivedCounit
        (F.mapHomotopyCategory (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh)
        DerivedCategory.Qh (HomotopyCategory.quasiIso _ (ComplexShape.up ℤ)))
      (HomotopyCategory.quasiIso _ (ComplexShape.up ℤ)) F.mapDerivedCategory
      F.mapDerivedCategoryFactorsh.hom) :=
    (ringedToposTotalLeftPullback_structures R S φ).2.2.choose
  let ℓ : F.mapDerivedCategory ≅ D :=
    asIso (D.leftDerivedLift (Functor.totalLeftDerivedCounit
        (F.mapHomotopyCategory (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh)
        DerivedCategory.Qh (HomotopyCategory.quasiIso _ (ComplexShape.up ℤ)))
      (HomotopyCategory.quasiIso _ (ComplexShape.up ℤ)) F.mapDerivedCategory
      F.mapDerivedCategoryFactorsh.hom)
  refine ⟨ℓ, fun A => Functor.leftDerived_fac_app D (Functor.totalLeftDerivedCounit
      (F.mapHomotopyCategory (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh)
      DerivedCategory.Qh (HomotopyCategory.quasiIso _ (ComplexShape.up ℤ)))
    (HomotopyCategory.quasiIso _ (ComplexShape.up ℤ)) F.mapDerivedCategory
    F.mapDerivedCategoryFactorsh.hom A, fun K => ?_⟩
  let Cf := (Qm R).objPreimage K
  let kf := (Qm R).objObjPreimageIso K
  have hspec := ((ringedToposTotalLeftPullback_structures R S φ).2.2.choose_spec Cf 0).choose_spec
  have hA : (θp R S φ K).hom = (H₀).map (ℓ.inv.app K) ≫ κ.hom.app K := by
    have hκK : κ.hom.app K = (H₀).map (F.mapDerivedCategory.map kf.inv) ≫
        ((H₀).map (F.mapDerivedCategoryFactors.hom.app Cf) ≫
          (DerivedCategory.homologyFunctorFactors _ 0).hom.app
            ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj Cf) ≫
          ((Cf.sc 0).mapHomologyIso F).hom ≫
          F.map ((DerivedCategory.homologyFunctorFactors _ 0).inv.app Cf)) ≫
        F.map ((H₀).map kf.hom) := by
      have hnat : (H₀).map (F.mapDerivedCategory.map kf.hom) ≫ κ.hom.app K =
          κ.hom.app ((Qm R).obj Cf) ≫ F.map ((H₀).map kf.hom) := κ.hom.naturality kf.hom
      have hc : (H₀).map (F.mapDerivedCategory.map kf.inv) ≫
          (H₀).map (F.mapDerivedCategory.map kf.hom) = 𝟙 _ := by
        rw [← Functor.map_comp, ← Functor.map_comp, kf.inv_hom_id]
        simp
      rw [← hκ Cf, ← hnat, ← Category.assoc, hc, Category.id_comp]
    have hθ : (θp R S φ K).hom = (H₀).map (D.map kf.inv) ≫
        (H₀).map (ℓ.inv.app (DerivedCategory.Q.obj Cf)) ≫
        (H₀).map (F.mapDerivedCategoryFactors.hom.app Cf) ≫
        (DerivedCategory.homologyFunctorFactors _ 0).hom.app
          ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj Cf) ≫
        ((Cf.sc 0).mapHomologyIso F).hom ≫
        F.map ((DerivedCategory.homologyFunctorFactors _ 0).inv.app Cf ≫ (H₀).map kf.hom) := by
      simp only [Iso.trans_hom, hspec]
      simp only [ℓ, Iso.trans_hom, NatTrans.comp_app, Functor.mapIso_hom, Functor.mapIso_inv,
        Iso.symm_hom, asIso_hom, ← (H₀).map_comp, ← F.map_comp,
        Category.assoc, asIso_inv, NatIso.isIso_inv_app, Iso.app_inv, Iso.app_hom]
      rfl
    have hnatℓ : ℓ.inv.app K = D.map kf.inv ≫ ℓ.inv.app (DerivedCategory.Q.obj Cf) ≫
        F.mapDerivedCategory.map kf.hom := by
      calc ℓ.inv.app K
          = ℓ.inv.app K ≫ F.mapDerivedCategory.map kf.inv ≫
              F.mapDerivedCategory.map kf.hom := by simp
        _ = D.map kf.inv ≫ ℓ.inv.app (DerivedCategory.Q.obj Cf) ≫
            F.mapDerivedCategory.map kf.hom := by
            rw [← ℓ.inv.naturality_assoc kf.inv]
    have hc' : (H₀).map (F.mapDerivedCategory.map kf.hom) ≫
        (H₀).map (F.mapDerivedCategory.map kf.inv) = 𝟙 _ := by
      rw [← Functor.map_comp, ← Functor.map_comp, kf.hom_inv_id]
      simp
    rw [hθ, hκK, hnatℓ]
    simp only [Functor.map_comp, Category.assoc]
    erw [reassoc_of% hc']
  refine (cancel_epi (θp R S φ K).hom).1 ?_
  rw [Iso.hom_inv_id, hA]
  have h1 : κ.hom.app K ≫ κ.inv.app K = 𝟙 _ := κ.hom_inv_id_app K
  have h2 : (H₀).map (ℓ.inv.app K) ≫ (H₀).map (ℓ.hom.app K) = 𝟙 _ := by
    rw [← Functor.map_comp, ℓ.inv_hom_id_app]
    exact (H₀).map_id _
  rw [Category.assoc, reassoc_of% h1]
  exact h2.symm

set_option backward.isDefEq.respectTransparency false in
set_option cleanup.letToHave false in
/-- The degree-zero homology map of a composite of derived pullback maps is the composite
of the two degree-zero homology maps. -/
theorem derivedPullback_degreeZero_comp
    {C₁ : Type w} [Category.{w} C₁] {J₁ : GrothendieckTopology C₁}
    [J₁.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [HasWeakSheafify J₁ AddCommGrpCat.{w}] [J₁.WEqualsLocallyBijective AddCommGrpCat.{w}]
    {C₂ : Type w} [Category.{w} C₂] {J₂ : GrothendieckTopology C₂}
    [J₂.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [HasWeakSheafify J₂ AddCommGrpCat.{w}] [J₂.WEqualsLocallyBijective AddCommGrpCat.{w}]
    {C₃ : Type w} [Category.{w} C₃] {J₃ : GrothendieckTopology C₃}
    [J₃.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [HasWeakSheafify J₃ AddCommGrpCat.{w}] [J₃.WEqualsLocallyBijective AddCommGrpCat.{w}]
    (R₁ : Sheaf J₁ CommRingCat.{w}) (R₂ : Sheaf J₂ CommRingCat.{w})
    (R₃ : Sheaf J₃ CommRingCat.{w})
    (φ : RingedToposMorphism R₁ R₂) (ψ : RingedToposMorphism R₂ R₃)
    (χ χ' : RingedToposMorphism R₁ R₃)
    (t₁ : RingedToposMorphism.Iso χ χ')
    (t₂ : RingedToposMorphism.Iso χ' (RingedToposMorphism.comp φ ψ))
    [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf R₁))]
    [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf R₂))]
    [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf R₃))]
    [(modulePullback R₁ R₂ φ).Additive] [(modulePullback R₂ R₃ ψ).Additive]
    [(modulePullback R₁ R₃ χ).Additive] [(modulePullback R₁ R₃ χ').Additive]
    [(modulePullback R₁ R₃ (RingedToposMorphism.comp φ ψ)).Additive]
    [Functor.HasLeftDerivedFunctor
      ((modulePullback R₁ R₂ φ).mapHomotopyCategory (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh)
      (HomotopyCategory.quasiIso _ (ComplexShape.up ℤ))]
    [Functor.HasLeftDerivedFunctor
      ((modulePullback R₂ R₃ ψ).mapHomotopyCategory (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh)
      (HomotopyCategory.quasiIso _ (ComplexShape.up ℤ))]
    [Functor.HasLeftDerivedFunctor
      ((modulePullback R₁ R₃ χ).mapHomotopyCategory (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh)
      (HomotopyCategory.quasiIso _ (ComplexShape.up ℤ))]
    [Functor.HasLeftDerivedFunctor
      ((modulePullback R₁ R₃ χ').mapHomotopyCategory (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh)
      (HomotopyCategory.quasiIso _ (ComplexShape.up ℤ))]
    [Functor.HasLeftDerivedFunctor
      ((modulePullback R₁ R₃ (RingedToposMorphism.comp φ ψ)).mapHomotopyCategory
        (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh)
      (HomotopyCategory.quasiIso _ (ComplexShape.up ℤ))]
    [PreservesFiniteLimits (modulePullback R₁ R₂ φ)]
    [PreservesFiniteColimits (modulePullback R₁ R₂ φ)]
    [PreservesFiniteLimits (modulePullback R₂ R₃ ψ)]
    [PreservesFiniteColimits (modulePullback R₂ R₃ ψ)]
    [PreservesFiniteLimits (modulePullback R₁ R₃ χ)]
    [PreservesFiniteColimits (modulePullback R₁ R₃ χ)]
    (K : DerivedCategory (SheafOfModules.{w} (ringCatSheaf R₁)))
    (L : DerivedCategory (SheafOfModules.{w} (ringCatSheaf R₂)))
    (M : DerivedCategory (SheafOfModules.{w} (ringCatSheaf R₃)))
    (μ : (ringedToposTotalLeftPullback R₁ R₂ φ).obj K ⟶ L)
    (ν : (ringedToposTotalLeftPullback R₂ R₃ ψ).obj L ⟶ M)
    (κφ : (modulePullback R₁ R₂ φ).mapDerivedCategory ⋙ H₀ ≅ H₀ ⋙ modulePullback R₁ R₂ φ)
    (hκφ : ∀ N : CochainComplex (SheafOfModules.{w} (ringCatSheaf R₁)) ℤ,
      κφ.hom.app ((Qm R₁).obj N) =
        (H₀).map ((modulePullback R₁ R₂ φ).mapDerivedCategoryFactors.hom.app N) ≫
          (DerivedCategory.homologyFunctorFactors _ 0).hom.app
            (((modulePullback R₁ R₂ φ).mapHomologicalComplex (ComplexShape.up ℤ)).obj N) ≫
          ((N.sc 0).mapHomologyIso (modulePullback R₁ R₂ φ)).hom ≫
          (modulePullback R₁ R₂ φ).map ((DerivedCategory.homologyFunctorFactors _ 0).inv.app N))
    (κψ : (modulePullback R₂ R₃ ψ).mapDerivedCategory ⋙ H₀ ≅ H₀ ⋙ modulePullback R₂ R₃ ψ)
    (hκψ : ∀ N : CochainComplex (SheafOfModules.{w} (ringCatSheaf R₂)) ℤ,
      κψ.hom.app ((Qm R₂).obj N) =
        (H₀).map ((modulePullback R₂ R₃ ψ).mapDerivedCategoryFactors.hom.app N) ≫
          (DerivedCategory.homologyFunctorFactors _ 0).hom.app
            (((modulePullback R₂ R₃ ψ).mapHomologicalComplex (ComplexShape.up ℤ)).obj N) ≫
          ((N.sc 0).mapHomologyIso (modulePullback R₂ R₃ ψ)).hom ≫
          (modulePullback R₂ R₃ ψ).map ((DerivedCategory.homologyFunctorFactors _ 0).inv.app N))
    (κχ : (modulePullback R₁ R₃ χ).mapDerivedCategory ⋙ H₀ ≅ H₀ ⋙ modulePullback R₁ R₃ χ)
    (hκχ : ∀ N : CochainComplex (SheafOfModules.{w} (ringCatSheaf R₁)) ℤ,
      κχ.hom.app ((Qm R₁).obj N) =
        (H₀).map ((modulePullback R₁ R₃ χ).mapDerivedCategoryFactors.hom.app N) ≫
          (DerivedCategory.homologyFunctorFactors _ 0).hom.app
            (((modulePullback R₁ R₃ χ).mapHomologicalComplex (ComplexShape.up ℤ)).obj N) ≫
          ((N.sc 0).mapHomologyIso (modulePullback R₁ R₃ χ)).hom ≫
          (modulePullback R₁ R₃ χ).map ((DerivedCategory.homologyFunctorFactors _ 0).inv.app N))
    (ℓφ : (modulePullback R₁ R₂ φ).mapDerivedCategory ≅
      ringedToposTotalLeftPullback R₁ R₂ φ)
    (hℓφ : ∀ A, ℓφ.hom.app (DerivedCategory.Qh.obj A) ≫
          (Functor.totalLeftDerivedCounit
            ((modulePullback R₁ R₂ φ).mapHomotopyCategory (ComplexShape.up ℤ) ⋙
              DerivedCategory.Qh)
            DerivedCategory.Qh (HomotopyCategory.quasiIso _ (ComplexShape.up ℤ))).app A =
          (modulePullback R₁ R₂ φ).mapDerivedCategoryFactorsh.hom.app A)
    (ℓψ : (modulePullback R₂ R₃ ψ).mapDerivedCategory ≅
      ringedToposTotalLeftPullback R₂ R₃ ψ)
    (hℓψ : ∀ A, ℓψ.hom.app (DerivedCategory.Qh.obj A) ≫
          (Functor.totalLeftDerivedCounit
            ((modulePullback R₂ R₃ ψ).mapHomotopyCategory (ComplexShape.up ℤ) ⋙
              DerivedCategory.Qh)
            DerivedCategory.Qh (HomotopyCategory.quasiIso _ (ComplexShape.up ℤ))).app A =
          (modulePullback R₂ R₃ ψ).mapDerivedCategoryFactorsh.hom.app A)
    (ℓχ : (modulePullback R₁ R₃ χ).mapDerivedCategory ≅
      ringedToposTotalLeftPullback R₁ R₃ χ)
    (hℓχ : ∀ A, ℓχ.hom.app (DerivedCategory.Qh.obj A) ≫
          (Functor.totalLeftDerivedCounit
            ((modulePullback R₁ R₃ χ).mapHomotopyCategory (ComplexShape.up ℤ) ⋙
              DerivedCategory.Qh)
            DerivedCategory.Qh (HomotopyCategory.quasiIso _ (ComplexShape.up ℤ))).app A =
          (modulePullback R₁ R₃ χ).mapDerivedCategoryFactorsh.hom.app A)
    :
    (κχ.inv.app K ≫ (H₀).map (ℓχ.hom.app K)) ≫ (H₀).map
        ((totalPullbackTwoMorphismComparison t₁).hom.app K ≫
          (totalPullbackTwoMorphismComparison t₂).hom.app K ≫
          (totalPullbackCompositionComparison φ ψ).hom.app K ≫
          (ringedToposTotalLeftPullback R₂ R₃ ψ).map μ ≫ ν) =
      (modulePullbackTwoIso (t₁.trans t₂) ≪≫ modulePullbackCompIso φ ψ).hom.app ((H₀).obj K) ≫
        (modulePullback R₂ R₃ ψ).map ((κφ.inv.app K ≫ (H₀).map (ℓφ.hom.app K)) ≫ (H₀).map μ) ≫
        (κψ.inv.app L ≫ (H₀).map (ℓψ.hom.app L)) ≫ (H₀).map ν := by
  let Fφ := modulePullback R₁ R₂ φ
  let Fψ := modulePullback R₂ R₃ ψ
  let Fχ := modulePullback R₁ R₃ χ
  let Lφ := ringedToposTotalLeftPullback R₁ R₂ φ
  let Lψ := ringedToposTotalLeftPullback R₂ R₃ ψ
  let Ψ : Fχ ≅ Fφ ⋙ Fψ :=
    modulePullbackTwoIso (t₁.trans t₂) ≪≫ modulePullbackCompIso φ ψ
  obtain ⟨ψ', hψ, hB⟩ := exactHomologyComparison_comp Fφ Fψ Fχ Ψ κφ hκφ κψ hκψ κχ hκχ
  have hLDχ : Fχ.mapDerivedCategory.IsLeftDerivedFunctor Fχ.mapDerivedCategoryFactorsh.hom
      (HomotopyCategory.quasiIso _ (ComplexShape.up ℤ)) :=
    Functor.isLeftDerivedFunctor_of_inverts (L := DerivedCategory.Qh)
      (F := Fχ.mapHomotopyCategory (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh)
      _ Fχ.mapDerivedCategory Fχ.mapDerivedCategoryFactorsh
  have hEq : ℓχ ≪≫ (totalPullbackTwoMorphismComparison t₁ ≪≫
        totalPullbackTwoMorphismComparison t₂ ≪≫ totalPullbackCompositionComparison φ ψ) =
      ψ' ≪≫ Functor.isoWhiskerRight ℓφ Fψ.mapDerivedCategory ≪≫
        Functor.isoWhiskerLeft Lφ ℓψ := by
    refine derivedPullback_iso_eq_of_counit
      (F₁ := Fχ.mapHomotopyCategory (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh)
      (F₂ := Fφ.mapHomotopyCategory (ComplexShape.up ℤ) ⋙
        Fψ.mapHomotopyCategory (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh)
      (L₁ := Fχ.mapDerivedCategory) (G := Lφ ⋙ Lψ)
      Fχ.mapDerivedCategoryFactorsh.hom _ _
      (fun X => Lψ.map ((Functor.totalLeftDerivedCounit
            (Fφ.mapHomotopyCategory (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh)
            DerivedCategory.Qh (HomotopyCategory.quasiIso _ (ComplexShape.up ℤ))).app
          ((HomotopyCategory.quotient _ _).obj X)) ≫
        (Functor.totalLeftDerivedCounit
          (Fψ.mapHomotopyCategory (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh)
          DerivedCategory.Qh (HomotopyCategory.quasiIso _ (ComplexShape.up ℤ))).app
          ((HomotopyCategory.quotient _ _).obj
            ((Fφ.mapHomologicalComplex (ComplexShape.up ℤ)).obj X)))
      (fun X => DerivedCategory.Qh.mapIso ((HomotopyCategory.quotient _ _).mapIso
        ((Functor.mapHomologicalComplexCompIso Ψ.symm (ComplexShape.up ℤ)).symm.app X)))
      (fun X => ?_) (fun X => ?_)
    · have hτ : DerivedCategory.Qh.map ((HomotopyCategory.quotient _ _).map
            ((NatIso.mapHomologicalComplex (modulePullbackTwoIso t₁)
              (ComplexShape.up ℤ)).hom.app X)) ≫
          DerivedCategory.Qh.map ((HomotopyCategory.quotient _ _).map
            ((NatIso.mapHomologicalComplex (modulePullbackTwoIso t₂)
              (ComplexShape.up ℤ)).hom.app X)) ≫
          DerivedCategory.Qh.map ((HomotopyCategory.quotient _ _).map
            ((Functor.mapHomologicalComplexCompIso (modulePullbackCompIso φ ψ).symm
              (ComplexShape.up ℤ)).inv.app X)) =
          DerivedCategory.Qh.map ((HomotopyCategory.quotient _ _).map
            ((Functor.mapHomologicalComplexCompIso Ψ.symm (ComplexShape.up ℤ)).inv.app X)) := by
        have hΨ : ∀ N, Ψ.hom.app N = (modulePullbackTwoIso t₁).hom.app N ≫
            (modulePullbackTwoIso t₂).hom.app N ≫ (modulePullbackCompIso φ ψ).hom.app N :=
          fun N => by simp [Ψ, modulePullbackTwoIso_trans_app]
        simp only [← Functor.map_comp]
        congr 2
        refine HomologicalComplex.hom_ext _ _ fun k => ?_
        exact (hΨ (X.X k)).symm
      have h1 := totalPullbackCompositionComparison_counit φ ψ X
      have h2 := totalPullbackTwoMorphismComparison_hom_app_counit t₂ X
      have h3 := totalPullbackTwoMorphismComparison_hom_app_counit t₁ X
      have h4 := hℓχ ((HomotopyCategory.quotient _ _).obj X)
      simp only [Iso.trans_hom, NatTrans.comp_app, Category.assoc]
      erw [h1, reassoc_of% h2, reassoc_of% h3, reassoc_of% h4]
      exact congrArg (fun k => Fχ.mapDerivedCategoryFactorsh.hom.app
        ((HomotopyCategory.quotient _ _).obj X) ≫ k) hτ
    · have h1 := hℓφ ((HomotopyCategory.quotient _ _).obj X)
      have h2 := hℓψ ((HomotopyCategory.quotient _ _).obj
        ((Fφ.mapHomologicalComplex (ComplexShape.up ℤ)).obj X))
      simp only [Iso.trans_hom, NatTrans.comp_app, Functor.isoWhiskerRight_hom,
        Functor.isoWhiskerLeft_hom, Functor.whiskerRight_app, Functor.whiskerLeft_app,
        Category.assoc]
      erw [← ℓψ.hom.naturality_assoc, ← Fψ.mapDerivedCategory.map_comp_assoc, h1, h2]
      rw [CategoryTheory.Functor.mapDerivedCategoryFactorsh_hom_app,
        CategoryTheory.Functor.mapDerivedCategoryFactorsh_hom_app,
        CategoryTheory.Functor.mapDerivedCategoryFactorsh_hom_app]
      simp only [Functor.map_comp, Category.assoc]
      let Y := (Fφ.mapHomologicalComplex (ComplexShape.up ℤ)).obj X
      have m1 : DerivedCategory.Qh.map
          ((Fφ.mapHomotopyCategoryFactors (ComplexShape.up ℤ)).inv.app X) = 𝟙 _ := by
        change DerivedCategory.Qh.map (𝟙 _) = 𝟙 _
        exact DerivedCategory.Qh.map_id _
      have m2 : DerivedCategory.Qh.map
          ((Fψ.mapHomotopyCategoryFactors (ComplexShape.up ℤ)).inv.app Y) = 𝟙 _ := by
        change DerivedCategory.Qh.map (𝟙 _) = 𝟙 _
        exact DerivedCategory.Qh.map_id _
      have m3 : DerivedCategory.Qh.map
          ((Fχ.mapHomotopyCategoryFactors (ComplexShape.up ℤ)).inv.app X) = 𝟙 _ := by
        change DerivedCategory.Qh.map (𝟙 _) = 𝟙 _
        exact DerivedCategory.Qh.map_id _
      have c1 : Fψ.mapDerivedCategory.map
            ((DerivedCategory.quotientCompQhIso (SheafOfModules (ringCatSheaf R₂))).inv.app Y) ≫
          Fψ.mapDerivedCategory.map (DerivedCategory.Qh.map
            ((Fφ.mapHomotopyCategoryFactors (ComplexShape.up ℤ)).inv.app X)) ≫
          Fψ.mapDerivedCategory.map
            ((DerivedCategory.quotientCompQhIso (SheafOfModules (ringCatSheaf R₂))).hom.app Y) =
          𝟙 _ := by
        have h0 : (DerivedCategory.quotientCompQhIso
              (SheafOfModules (ringCatSheaf R₂))).inv.app Y ≫
            DerivedCategory.Qh.map
              ((Fφ.mapHomotopyCategoryFactors (ComplexShape.up ℤ)).inv.app X) ≫
            (DerivedCategory.quotientCompQhIso
              (SheafOfModules (ringCatSheaf R₂))).hom.app Y = 𝟙 _ := by
          erw [m1, Category.id_comp, Iso.inv_hom_id_app]
        erw [← Functor.map_comp, ← Functor.map_comp, h0]
        exact Fψ.mapDerivedCategory.map_id _
      have c2 : Fψ.mapDerivedCategory.map (Fφ.mapDerivedCategoryFactors.inv.app X) ≫
          Fψ.mapDerivedCategory.map (Fφ.mapDerivedCategoryFactors.hom.app X) = 𝟙 _ := by
        rw [← Functor.map_comp, Iso.inv_hom_id_app]
        exact Fψ.mapDerivedCategory.map_id _
      have c3 : Fψ.mapDerivedCategoryFactors.inv.app Y ≫
          Fψ.mapDerivedCategoryFactors.hom.app Y = 𝟙 _ :=
        Fψ.mapDerivedCategoryFactors.inv_hom_id_app Y
      have n1 := ψ'.hom.naturality
        ((DerivedCategory.quotientCompQhIso (SheafOfModules (ringCatSheaf R₁))).hom.app X)
      erw [reassoc_of% c1, ← reassoc_of% n1, hψ X]
      simp only [Category.assoc]
      erw [reassoc_of% c2, reassoc_of% c3]
      congr 2
      erw [m2, m3, Category.comp_id, Category.id_comp]
      exact (DerivedCategory.quotientCompQhIso
        (SheafOfModules (ringCatSheaf R₃))).inv.naturality _
  have hEqK : ℓχ.hom.app K ≫ (totalPullbackTwoMorphismComparison t₁).hom.app K ≫
        (totalPullbackTwoMorphismComparison t₂).hom.app K ≫
        (totalPullbackCompositionComparison φ ψ).hom.app K =
      ψ'.hom.app K ≫ Fψ.mapDerivedCategory.map (ℓφ.hom.app K) ≫ ℓψ.hom.app (Lφ.obj K) := by
    have h := congrArg (fun e => e.hom.app K) hEq
    simpa [Category.assoc] using h
  have hn : ℓψ.hom.app (Lφ.obj K) ≫ Lψ.map μ =
      Fψ.mapDerivedCategory.map μ ≫ ℓψ.hom.app L := (ℓψ.hom.naturality μ).symm
  have hκ : Fψ.map ((H₀).map (ℓφ.hom.app K ≫ μ)) ≫ κψ.inv.app L =
      κψ.inv.app (Fφ.mapDerivedCategory.obj K) ≫
        (H₀).map (Fψ.mapDerivedCategory.map (ℓφ.hom.app K ≫ μ)) :=
    κψ.inv.naturality (ℓφ.hom.app K ≫ μ)
  have hBK : κχ.inv.app K ≫ (H₀).map (ψ'.hom.app K) =
      Ψ.hom.app ((H₀).obj K) ≫ Fψ.map (κφ.inv.app K) ≫
        κψ.inv.app (Fφ.mapDerivedCategory.obj K) := by
    have h1 : Ψ.hom.app ((H₀).obj K) =
        κχ.inv.app K ≫ (H₀).map (ψ'.hom.app K) ≫
          κψ.hom.app (Fφ.mapDerivedCategory.obj K) ≫ Fψ.map (κφ.hom.app K) := by
      rw [← hB K]
      exact (κχ.inv_hom_id_app_assoc K _).symm
    have h2 : Fψ.map (κφ.hom.app K) ≫ Fψ.map (κφ.inv.app K) = 𝟙 _ := by
      rw [← Fψ.map_comp]
      erw [κφ.hom_inv_id_app, Fψ.map_id]
    have h3 : κψ.hom.app (Fφ.mapDerivedCategory.obj K) ≫
        κψ.inv.app (Fφ.mapDerivedCategory.obj K) = 𝟙 _ := κψ.hom_inv_id_app _
    rw [h1]
    simp only [Category.assoc]
    erw [reassoc_of% h2, h3, Category.comp_id]
  have hμ : (totalPullbackTwoMorphismComparison t₁).hom.app K ≫
        (totalPullbackTwoMorphismComparison t₂).hom.app K ≫
        (totalPullbackCompositionComparison φ ψ).hom.app K ≫ Lψ.map μ ≫ ν =
      (totalPullbackTwoMorphismComparison t₁).hom.app K ≫
        (totalPullbackTwoMorphismComparison t₂).hom.app K ≫
        (totalPullbackCompositionComparison φ ψ).hom.app K ≫ Lψ.map μ ≫ ν := rfl
  have hmain : ℓχ.hom.app K ≫ (totalPullbackTwoMorphismComparison t₁).hom.app K ≫
        (totalPullbackTwoMorphismComparison t₂).hom.app K ≫
        (totalPullbackCompositionComparison φ ψ).hom.app K ≫ Lψ.map μ ≫ ν =
      ψ'.hom.app K ≫ Fψ.mapDerivedCategory.map (ℓφ.hom.app K ≫ μ) ≫ ℓψ.hom.app L ≫ ν := by
    have h := congrArg (fun k => k ≫ Lψ.map μ ≫ ν) hEqK
    simp only [Category.assoc] at h
    refine h.trans ?_
    rw [Functor.map_comp, Category.assoc]
    erw [reassoc_of% hn]
  change (κχ.inv.app K ≫ (H₀).map (ℓχ.hom.app K)) ≫ (H₀).map
        ((totalPullbackTwoMorphismComparison t₁).hom.app K ≫
          (totalPullbackTwoMorphismComparison t₂).hom.app K ≫
          (totalPullbackCompositionComparison φ ψ).hom.app K ≫ Lψ.map μ ≫ ν) =
      Ψ.hom.app ((H₀).obj K) ≫
        Fψ.map ((κφ.inv.app K ≫ (H₀).map (ℓφ.hom.app K)) ≫ (H₀).map μ) ≫
        (κψ.inv.app L ≫ (H₀).map (ℓψ.hom.app L)) ≫ (H₀).map ν
  rw [Category.assoc, ← Functor.map_comp, hmain, Functor.map_comp, reassoc_of% hBK,
    Category.assoc (κφ.inv.app K), ← Functor.map_comp (H₀) (ℓφ.hom.app K), Fψ.map_comp]
  simp only [Category.assoc]
  erw [reassoc_of% hκ]
  simp only [Functor.map_comp, Category.assoc]

end HodgeAtoms.Stack
