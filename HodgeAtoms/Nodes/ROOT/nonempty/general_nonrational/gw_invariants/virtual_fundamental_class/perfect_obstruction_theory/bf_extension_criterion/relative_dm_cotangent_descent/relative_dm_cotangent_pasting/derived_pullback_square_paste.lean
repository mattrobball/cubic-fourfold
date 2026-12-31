module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_pasting.relative_dm_cotangent_descended_map_comp_public.ringedToposPastedPullbackComp
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cotangent_square_map_public.ringedToposDerivedPullbackSquareIso
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.two_morphism_identity

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_pasting.derived_pullback_paste_factorization
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_pasting.derived_pullback_paste_projection
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cotangent_square_map_public.ringedToposDerivedPullbackSquareIso.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.iso_alpha_unique
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.iso_api

public noncomputable section

namespace HodgeAtoms.Stack

open CategoryTheory CategoryTheory.Sheaf
open TauCeti.SheafOfModules (ringCatSheaf)

attribute [local instance] _root_.Child1

universe w

variable {C C₁ C' D E F : Type w}
  [SmallCategory C] [SmallCategory C₁] [SmallCategory C']
  [SmallCategory D] [SmallCategory E] [SmallCategory F]
  {J0 : GrothendieckTopology C} {J1 : GrothendieckTopology C₁} {J2 : GrothendieckTopology C'}
  {J3 : GrothendieckTopology D} {J4 : GrothendieckTopology E} {J5 : GrothendieckTopology F}
  {R : Sheaf J0 CommRingCat.{w}} {R₁ : Sheaf J1 CommRingCat.{w}}
  {R' : Sheaf J2 CommRingCat.{w}}
  {A : Sheaf J3 CommRingCat.{w}} {M : Sheaf J4 CommRingCat.{w}}
  {B : Sheaf J5 CommRingCat.{w}}
  [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf R))]
  [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf R₁))]
  [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf R'))]
  [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf A))]
  [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf M))]
  [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf B))]

set_option backward.isDefEq.respectTransparency false in
/-- Derived pullback square isomorphism for a two-step factorization whose first leg
varies and whose second leg is shared. Given cells for `π : A → M` over `a` and for
`pℓ : M → B` over `η`, and a factorization `q ≅ π.comp pℓ`, an outer cell whose
inverse-image isomorphism is the pasted composite has derived square isomorphism
equal to that paste: comparison of `η₀` with `a.comp η`, the second-leg square,
the first-leg square, and the pasted pullback comparison. -/
@[blueprint "derived_pullback_square_paste"]
theorem derivedPullbackSquarePaste
    (ε : RingedToposMorphism R A) (a : RingedToposMorphism R R₁)
    (εm : RingedToposMorphism R₁ M) (π : RingedToposMorphism A M)
    (pℓ : RingedToposMorphism M B) (q : RingedToposMorphism A B)
    (ε' : RingedToposMorphism R' B) (η : RingedToposMorphism R₁ R')
    (η₀ : RingedToposMorphism R R')
    [(modulePullback R₁ R' η).Additive]
    [Functor.HasLeftDerivedFunctor
      ((modulePullback R₁ R' η).mapHomotopyCategory (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh)
      (HomotopyCategory.quasiIso _ (ComplexShape.up ℤ))]
    [(modulePullback R R' η₀).Additive]
    [Functor.HasLeftDerivedFunctor
      ((modulePullback R R' η₀).mapHomotopyCategory (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh)
      (HomotopyCategory.quasiIso _ (ComplexShape.up ℤ))]
    [(modulePullback R R' (a.comp η)).Additive]
    [Functor.HasLeftDerivedFunctor
      ((modulePullback R R' (a.comp η)).mapHomotopyCategory (ComplexShape.up ℤ) ⋙
        DerivedCategory.Qh) (HomotopyCategory.quasiIso _ (ComplexShape.up ℤ))]
    [(modulePullback R R₁ a).Additive]
    [Functor.HasLeftDerivedFunctor
      ((modulePullback R R₁ a).mapHomotopyCategory (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh)
      (HomotopyCategory.quasiIso _ (ComplexShape.up ℤ))]
    (eπ : RingedToposMorphism.Iso (ε.comp π) (a.comp εm))
    (eℓ : RingedToposMorphism.Iso (εm.comp pℓ) (η.comp ε'))
    (σ : RingedToposMorphism.Iso q (π.comp pℓ))
    (α : RingedToposMorphism.Iso η₀ (a.comp η))
    (en : RingedToposMorphism.Iso (ε.comp q) (η₀.comp ε'))
    (hen : en.toGeometricIso.alpha =
      Functor.isoWhiskerLeft ε.geometric.L σ.toGeometricIso.alpha ≪≫
        (Functor.associator ε.geometric.L π.geometric.L pℓ.geometric.L).symm ≪≫
        Functor.isoWhiskerRight eπ.toGeometricIso.alpha pℓ.geometric.L ≪≫
        Functor.associator a.geometric.L εm.geometric.L pℓ.geometric.L ≪≫
        Functor.isoWhiskerLeft a.geometric.L eℓ.toGeometricIso.alpha ≪≫
        (Functor.associator a.geometric.L η.geometric.L ε'.geometric.L).symm ≪≫
        Functor.isoWhiskerRight α.toGeometricIso.alpha.symm ε'.geometric.L) :
    ringedToposDerivedPullbackSquareIso.{w} ε ε' η₀ q en =
      (Functor.isoWhiskerRight
          ((Sheaf.totalPullbackTwoMorphismComparison.{w} α) ≪≫
            (CategoryTheory.Sheaf.totalPullbackCompositionComparison.{w} a η))
          (ringedToposTotalLeftPullback R' B ε')) ≪≫
        ((ringedToposTotalLeftPullback R R₁ a).associator
          (ringedToposTotalLeftPullback R₁ R' η)
          (ringedToposTotalLeftPullback R' B ε')) ≪≫
        ((ringedToposTotalLeftPullback R R₁ a).isoWhiskerLeft
          (ringedToposDerivedPullbackSquareIso.{w} εm ε' η pℓ eℓ)) ≪≫
        (((ringedToposTotalLeftPullback R R₁ a).associator
          (ringedToposTotalLeftPullback R₁ M εm)
          (ringedToposTotalLeftPullback M B pℓ)).symm) ≪≫
        (Functor.isoWhiskerRight
          (ringedToposDerivedPullbackSquareIso.{w} ε εm a π eπ)
          (ringedToposTotalLeftPullback M B pℓ)) ≪≫
        ((ringedToposTotalLeftPullback R A ε).associator
          (ringedToposTotalLeftPullback A M π)
          (ringedToposTotalLeftPullback M B pℓ)) ≪≫
        ((ringedToposTotalLeftPullback R A ε).isoWhiskerLeft
          (ringedToposPastedPullbackComp π pℓ q σ)) := by
  obtain ⟨c₁, hc₁, hs₁⟩ :=
    derivedPullbackPasteFactorization ε a εm π pℓ q eπ σ
  obtain ⟨c₂, hc₂, hs₂⟩ :=
    derivedPullbackPasteProjection a εm ε' η η₀ pℓ eℓ α
  have hcell : en = c₁.trans c₂ := by
    apply RingedToposMorphism.Iso.eq_of_alpha_eq
    simp only [RingedToposMorphism.Iso.trans_alpha, hen, hc₁, hc₂, Iso.trans_assoc]
  have hPaste := ringedToposDerivedPullbackSquareIso_trans
    ε q (a.comp εm) pℓ η₀ ε' c₁ c₂
  refine (congrArg (fun cell =>
    ringedToposDerivedPullbackSquareIso.{w} ε ε' η₀ q cell) hcell).trans (hPaste.trans ?_)
  rw [hs₂, hs₁]
  apply Iso.ext
  simp only [← Functor.isoWhiskerRight_symm, Iso.trans_hom, Iso.symm_hom,
    Category.assoc, Iso.hom_inv_id_assoc]

end HodgeAtoms.Stack
