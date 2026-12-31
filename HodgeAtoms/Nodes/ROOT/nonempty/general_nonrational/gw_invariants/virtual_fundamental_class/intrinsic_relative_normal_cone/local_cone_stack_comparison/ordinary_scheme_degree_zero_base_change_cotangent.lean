module

public meta import HodgeAtoms.Blueprint.Attr

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.ringed_topos_cotangent_base_change
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.smooth_target_relative_differential.degree_zero_augmentation
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_total_left_pullback_public.ringedToposTotalLeftPullback
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_total_left_pullback.derived_pullback_structures
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_symmetric_monoidal.child1
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.module_direct_image_adjunction_public.moduleDirectImage_comp_underlying

public import Mathlib.Algebra.Homology.DerivedCategory.FullyFaithful

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.ringed_topos_cotangent_map_degree_zero_compat
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.ringed_topos_pullback_homology_comp_source
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.ringed_topos_cotangent_base_change.api

public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Sheaf
open Opposite
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms.Stack

universe u

local notation "H₀" => DerivedCategory.homologyFunctor _ (0 : ℤ)

/-- Degree-zero compatibility is stable under precomposition in the source: if it holds for
`c = Lφ*(μ') ≫ μ` then it holds for the composite of `H⁰(μ')` with the adjoint of `μ`. -/
private theorem ringedToposTotalLeftPullback_degreeZero_transport
    {C D : Type (u + 1)} [SmallCategory C] [SmallCategory D]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D}
    [J.HasSheafCompose (forget₂ CommRingCat RingCat.{u + 1})]
    [K.HasSheafCompose (forget₂ CommRingCat RingCat.{u + 1})]
    [HasWeakSheafify J AddCommGrpCat.{u + 1}] [J.WEqualsLocallyBijective AddCommGrpCat.{u + 1}]
    [HasWeakSheafify K AddCommGrpCat.{u + 1}] [K.WEqualsLocallyBijective AddCommGrpCat.{u + 1}]
    (R : Sheaf J CommRingCat.{u + 1}) (S : Sheaf K CommRingCat.{u + 1})
    (φ : RingedToposMorphism R S)
    [HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1} (ringCatSheaf R))]
    [HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1} (ringCatSheaf S))]
    (hLim : PreservesFiniteLimits (Sheaf.modulePullback R S φ))
    (hColim : PreservesFiniteColimits (Sheaf.modulePullback R S φ))
    {K₀ K' : DerivedCategory (SheafOfModules.{u + 1} (ringCatSheaf R))}
    {L : DerivedCategory (SheafOfModules.{u + 1} (ringCatSheaf S))}
    (μ' : K' ⟶ K₀) (μ : (ringedToposTotalLeftPullback R S φ).obj K₀ ⟶ L)
    (c : (ringedToposTotalLeftPullback R S φ).obj K' ⟶ L)
    (hμ : (ringedToposTotalLeftPullback R S φ).map μ' ≫ μ = c)
    {Ω₁ : SheafOfModules.{u + 1} (ringCatSheaf R)} {Ω₂ : SheafOfModules.{u + 1} (ringCatSheaf S)}
    (γ₁ : (H₀).obj K' ⟶ Ω₁) (γ₂ : (H₀).obj L ⟶ Ω₂)
    (diffMap : Ω₁ ⟶ (Sheaf.moduleDirectImage φ).obj Ω₂) :
    letI := hLim
    letI := hColim
    let F := Sheaf.modulePullback R S φ
    let LF := ringedToposTotalLeftPullback R S φ
    let adj := Sheaf.modulePullbackDirectImageAdjunction R S φ
    let C₀ := DerivedCategory.Q.objPreimage K₀
    let k₀ := DerivedCategory.Q.objObjPreimageIso K₀
    let h₀ := (ringedToposTotalLeftPullback_structures R S φ).2.2.choose_spec C₀ 0
    let θK : (H₀).obj (LF.obj K₀) ≅ F.obj ((H₀).obj K₀) :=
      ((H₀).mapIso (LF.mapIso k₀)).symm ≪≫ h₀.choose ≪≫
        F.mapIso (((DerivedCategory.homologyFunctorFactors _ 0).app C₀).symm ≪≫ (H₀).mapIso k₀)
    let C' := DerivedCategory.Q.objPreimage K'
    let k' := DerivedCategory.Q.objObjPreimageIso K'
    let h' := (ringedToposTotalLeftPullback_structures R S φ).2.2.choose_spec C' 0
    let θK' : (H₀).obj (LF.obj K') ≅ F.obj ((H₀).obj K') :=
      ((H₀).mapIso (LF.mapIso k')).symm ≪≫ h'.choose ≪≫
        F.mapIso (((DerivedCategory.homologyFunctorFactors _ 0).app C').symm ≪≫ (H₀).mapIso k')
    adj.homEquiv _ _ (θK'.inv ≫ (H₀).map c) ≫ (Sheaf.moduleDirectImage φ).map γ₂ =
        γ₁ ≫ diffMap →
      ((H₀).map μ' ≫ adj.homEquiv _ _ (θK.inv ≫ (H₀).map μ)) ≫
        (Sheaf.moduleDirectImage φ).map γ₂ = γ₁ ≫ diffMap := by
  intro F LF adj C₀ k₀ h₀ θK C' k' h' θK' h
  subst hμ
  have hc := ringedToposTotalLeftPullback_homEquiv_comp_source R S φ hLim hColim μ' μ
  exact (congrArg (fun z => z ≫ (Sheaf.moduleDirectImage φ).map γ₂) hc.symm).trans h

/-- Degree-zero differential compatibility for any factorisation `Lη*(μ') ≫ μ` of the cotangent
base change map of a commutative square of ringed topoi whose pullback `η*` is exact. -/
theorem ringedToposCotangentBaseChange_degreeZero_factor
    {C₁ C₂ C₃ C₄ : Type (u + 1)}
    [SmallCategory C₁] [SmallCategory C₂] [SmallCategory C₃] [SmallCategory C₄]
    {J₁ : GrothendieckTopology C₁} {J₂ : GrothendieckTopology C₂}
    {J₃ : GrothendieckTopology C₃} {J₄ : GrothendieckTopology C₄}
    [J₁.HasSheafCompose (forget₂ CommRingCat RingCat.{u + 1})]
    [J₂.HasSheafCompose (forget₂ CommRingCat RingCat.{u + 1})]
    [J₃.HasSheafCompose (forget₂ CommRingCat RingCat.{u + 1})]
    [J₄.HasSheafCompose (forget₂ CommRingCat RingCat.{u + 1})]
    [HasWeakSheafify J₁ AddCommGrpCat.{u + 1}] [J₁.WEqualsLocallyBijective AddCommGrpCat.{u + 1}]
    [HasWeakSheafify J₂ AddCommGrpCat.{u + 1}] [J₂.WEqualsLocallyBijective AddCommGrpCat.{u + 1}]
    {R₁ : Sheaf J₁ CommRingCat.{u + 1}} {R₂ : Sheaf J₂ CommRingCat.{u + 1}}
    {B₁ : Sheaf J₃ CommRingCat.{u + 1}} {B₂ : Sheaf J₄ CommRingCat.{u + 1}}
    (g₁ : RingedToposMorphism B₁ R₁) (g₂ : RingedToposMorphism B₂ R₂)
    (ηZ : RingedToposMorphism B₁ B₂) (ηP : RingedToposMorphism R₁ R₂)
    (δ : RingedToposMorphism.Iso (g₁.comp ηP) (ηZ.comp g₂))
    [HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1} (ringCatSheaf R₁))]
    [HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1} (ringCatSheaf R₂))]
    (hLim : PreservesFiniteLimits (Sheaf.modulePullback R₁ R₂ ηP))
    (hColim : PreservesFiniteColimits (Sheaf.modulePullback R₁ R₂ ηP))
    (K : DerivedCategory (SheafOfModules.{u + 1} (ringCatSheaf R₁)))
    (μ' : ringedToposCotangentComplex.{u + 1} g₁ ⟶ K)
    (μ : (ringedToposTotalLeftPullback R₁ R₂ ηP).obj K ⟶
      ringedToposCotangentComplex.{u + 1} g₂)
    (hμ : (ringedToposTotalLeftPullback R₁ R₂ ηP).map μ' ≫ μ =
      ringedToposCotangentBaseChange g₁ g₂ ηZ ηP δ) :
    let F := Sheaf.modulePullback R₁ R₂ ηP
    let D := ringedToposTotalLeftPullback R₁ R₂ ηP
    letI := hLim
    letI := hColim
    let C := (DerivedCategory.Q (C := SheafOfModules.{u + 1} (ringCatSheaf R₁))).objPreimage K
    let k := (DerivedCategory.Q (C := SheafOfModules.{u + 1} (ringCatSheaf R₁))).objObjPreimageIso K
    let h := (ringedToposTotalLeftPullback_structures R₁ R₂ ηP).2.2.choose_spec C 0
    let θ : ((H₀).obj (D.obj K)) ≅ F.obj ((H₀).obj K) :=
      ((H₀).mapIso (D.mapIso k)).symm ≪≫ h.choose ≪≫
        F.mapIso (((DerivedCategory.homologyFunctorFactors (SheafOfModules.{u + 1} (ringCatSheaf R₁)) 0).app C).symm ≪≫ (H₀).mapIso k)
    let adj := Sheaf.modulePullbackDirectImageAdjunction R₁ R₂ ηP
    let m₀ := adj.homEquiv _ _ (θ.inv ≫ (H₀).map μ)
    let Ω₁ := (sheafDifferentialPair g₁.structureMap).1
    let Ω₂ := (sheafDifferentialPair g₂.structureMap).1
    let aug₁ := (cotangentDegreeZeroAugmentation_existsUnique g₁.structureMap).choose
    let aug₂ := (cotangentDegreeZeroAugmentation_existsUnique g₂.structureMap).choose
    let γ₁ := (H₀).map (DerivedCategory.Q.map aug₁) ≫
      (DerivedCategory.singleFunctorCompHomologyFunctorIso _ 0).hom.app Ω₁
    let γ₂ := (H₀).map (DerivedCategory.Q.map aug₂) ≫
      (DerivedCategory.singleFunctorCompHomologyFunctorIso _ 0).hom.app Ω₂
    let ηTypes := eqToIso (Sheaf.moduleDirectImage_comp_underlying ηP)
    let TP := SheafOfModules.toSheaf (ringCatSheaf R₁) ⋙
      sheafCompose _ (forget AddCommGrpCat.{u + 1})
    let TQ := SheafOfModules.toSheaf (ringCatSheaf R₂) ⋙
      sheafCompose _ (forget AddCommGrpCat.{u + 1})
    let d₂_sh : (sheafCompose _ (forget CommRingCat.{u + 1})).obj R₂ ⟶ TQ.obj Ω₂ :=
      ⟨{ app := fun T => TypeCat.ofHom (fun z => (sheafDifferentialPair g₂.structureMap).2.d z)
         naturality := fun _ _ f => by
           ext z
           exact (sheafDifferentialPair g₂.structureMap).2.d_map f z }⟩
    ∃ diffMap : Ω₁ ⟶ (Sheaf.moduleDirectImage ηP).obj Ω₂,
      ((H₀).map μ' ≫ m₀) ≫ (Sheaf.moduleDirectImage ηP).map γ₂ = γ₁ ≫ diffMap ∧
      ∀ (T : C₁ᵒᵖ) (a : R₁.obj.obj T),
        (ηTypes.hom.app Ω₂).hom.app T
          ((TP.map diffMap).hom.app T ((sheafDifferentialPair g₁.structureMap).2.d a)) =
        (ηP.geometric.R.map d₂_sh).hom.app T
          (((RingedToposMorphism.ringedInverseDirectAdjunction ηP.geometric).homEquiv _ _
            ηP.structureMap).hom.app T a) := by
  intro F D C k h θ adj m₀ Ω₁ Ω₂ aug₁ aug₂ γ₁ γ₂ ηTypes TP TQ d₂_sh
  let base := RingedToposMorphism.squareBaseRingMap g₁ g₂ ηZ ηP δ
  obtain ⟨diffMap, hdiff_hom, hdiff_eval⟩ :=
    ringedToposCotangentMap_degreeZero_compat g₁.structureMap g₂.structureMap ηP base.1 base.2
      hLim hColim
  refine ⟨diffMap, ?_, fun T a => hdiff_eval T.unop a⟩
  exact ringedToposTotalLeftPullback_degreeZero_transport R₁ R₂ ηP hLim hColim
    (K' := DerivedCategory.Q.obj (cotangentCochainComplexOfSheafMap g₁.structureMap))
    (L := DerivedCategory.Q.obj (cotangentCochainComplexOfSheafMap g₂.structureMap))
    μ' μ (ringedToposCotangentMap g₁.structureMap g₂.structureMap ηP base.1 base.2)
    (hμ.trans (ringedToposCotangentBaseChange_def g₁ g₂ ηZ ηP δ)) γ₁ γ₂ diffMap hdiff_hom

end HodgeAtoms.Stack
