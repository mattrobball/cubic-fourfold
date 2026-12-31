module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_total_left_pullback_public.ringedToposTotalLeftPullback
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_total_left_pullback.module_pullback_coherence.moduleDirectImageMapOfEta
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_total_left_pullback
import Mathlib.CategoryTheory.Functor.Derived.LeftDerived

/-! # Total left derived pullback along a map of inverse images

For ringed-topos morphisms `f f' : R ⟶ S` and a ring-compatible natural
transformation `η : f.L ⟶ f'.L` of inverse images, the derived map
`modulePullbackMapOfEta η` induces, by `Functor.leftDerivedNatTrans`, a natural
transformation of total left derived pullbacks
`ringedToposTotalLeftPullback R S f ⟶ ringedToposTotalLeftPullback R S f'`,
characterized by the usual factorization through the total-left-derived
counits and the derived map of ordinary pullbacks. This is step 1b of the
route in assessment #1042 for `homotopy_projection_counit_base_change`. -/

public section

open CategoryTheory
open TauCeti.SheafOfModules (ringCatSheaf)
universe w

namespace CategoryTheory.Sheaf

section TotalPullbackMapOfEta

variable {C D : Type w} [Category.{w} C] [Category.{w} D]
variable {J : GrothendieckTopology C} {K : GrothendieckTopology D}
variable [J.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
  [HasWeakSheafify J AddCommGrpCat.{w}]
  [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
  [K.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
  [HasWeakSheafify K AddCommGrpCat.{w}]
  [K.WEqualsLocallyBijective AddCommGrpCat.{w}]
variable {R : Sheaf J CommRingCat.{w}} {S : Sheaf K CommRingCat.{w}}
variable [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf R))]
variable [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf S))]

set_option backward.isDefEq.respectTransparency false in
/-- The map of total left derived pullbacks induced by a ring-compatible map
`η` of inverse images, derived from `modulePullbackMapOfEta η`. -/
noncomputable def ringedToposTotalLeftPullbackMapOfEta
    {f f' : RingedToposMorphism R S} (η : f.geometric.L ⟶ f'.geometric.L)
    (hη : (sheafCompose J (forget CommRingCat.{w})).map
        ((RingedToposMorphism.ringedInverseDirectAdjunction f'.geometric).homEquiv R S
          f'.structureMap) ≫
      (conjugateEquiv f'.geometric.adj f.geometric.adj η).app
        ((sheafCompose K (forget CommRingCat.{w})).obj S) =
      (sheafCompose J (forget CommRingCat.{w})).map
        ((RingedToposMorphism.ringedInverseDirectAdjunction f.geometric).homEquiv R S
          f.structureMap)) :
    ringedToposTotalLeftPullback R S f ⟶ ringedToposTotalLeftPullback R S f' := by
  letI : (modulePullback R S f).Additive :=
    (modulePullback_preserves_kflat_and_quasi_iso R S f).choose
  letI : (modulePullback R S f').Additive :=
    (modulePullback_preserves_kflat_and_quasi_iso R S f').choose
  letI : ((modulePullback R S f).mapHomotopyCategory (ComplexShape.up ℤ) ⋙
        DerivedCategory.Qh).HasLeftDerivedFunctor
      (HomotopyCategory.quasiIso (SheafOfModules.{w} (ringCatSheaf R))
        (ComplexShape.up ℤ)) :=
    (modulePullback_preserves_kflat_and_quasi_iso R S f).choose_spec.2
  letI : ((modulePullback R S f').mapHomotopyCategory (ComplexShape.up ℤ) ⋙
        DerivedCategory.Qh).HasLeftDerivedFunctor
      (HomotopyCategory.quasiIso (SheafOfModules.{w} (ringCatSheaf R))
        (ComplexShape.up ℤ)) :=
    (modulePullback_preserves_kflat_and_quasi_iso R S f').choose_spec.2
  haveI hLeftRaw : (((modulePullback R S f').mapHomotopyCategory
        (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh).totalLeftDerived
        DerivedCategory.Qh
        (HomotopyCategory.quasiIso (SheafOfModules.{w} (ringCatSheaf R))
          (ComplexShape.up ℤ))).IsLeftDerivedFunctor
      (Functor.totalLeftDerivedCounit
        ((modulePullback R S f').mapHomotopyCategory (ComplexShape.up ℤ) ⋙
          DerivedCategory.Qh)
        DerivedCategory.Qh
        (HomotopyCategory.quasiIso (SheafOfModules.{w} (ringCatSheaf R))
          (ComplexShape.up ℤ)))
      (HomotopyCategory.quasiIso (SheafOfModules.{w} (ringCatSheaf R))
        (ComplexShape.up ℤ)) := inferInstance
  haveI : (ringedToposTotalLeftPullback R S f').IsLeftDerivedFunctor
      (Functor.totalLeftDerivedCounit
        ((modulePullback R S f').mapHomotopyCategory (ComplexShape.up ℤ) ⋙
          DerivedCategory.Qh)
        DerivedCategory.Qh
        (HomotopyCategory.quasiIso (SheafOfModules.{w} (ringCatSheaf R))
          (ComplexShape.up ℤ)))
      (HomotopyCategory.quasiIso (SheafOfModules.{w} (ringCatSheaf R))
        (ComplexShape.up ℤ)) := hLeftRaw
  exact Functor.leftDerivedNatTrans
    (ringedToposTotalLeftPullback R S f) (ringedToposTotalLeftPullback R S f')
    (Functor.totalLeftDerivedCounit
      ((modulePullback R S f).mapHomotopyCategory (ComplexShape.up ℤ) ⋙
        DerivedCategory.Qh)
      DerivedCategory.Qh
      (HomotopyCategory.quasiIso (SheafOfModules.{w} (ringCatSheaf R))
        (ComplexShape.up ℤ)))
    (Functor.totalLeftDerivedCounit
      ((modulePullback R S f').mapHomotopyCategory (ComplexShape.up ℤ) ⋙
        DerivedCategory.Qh)
      DerivedCategory.Qh
      (HomotopyCategory.quasiIso (SheafOfModules.{w} (ringCatSheaf R))
        (ComplexShape.up ℤ)))
    (HomotopyCategory.quasiIso (SheafOfModules.{w} (ringCatSheaf R))
      (ComplexShape.up ℤ))
    (Functor.whiskerRight
      ((modulePullbackMapOfEta η hη).mapHomotopyCategory (ComplexShape.up ℤ))
      DerivedCategory.Qh)

set_option backward.isDefEq.respectTransparency false in
/-- Factorization of `ringedToposTotalLeftPullbackMapOfEta`: whiskering by the
homotopy-category localization and composing with the total-left-derived
counit for `f'` equals the counit for `f` followed by the derived ordinary
pullback map. -/
theorem ringedToposTotalLeftPullbackMapOfEta_fac
    {f f' : RingedToposMorphism R S} (η : f.geometric.L ⟶ f'.geometric.L)
    (hη : (sheafCompose J (forget CommRingCat.{w})).map
        ((RingedToposMorphism.ringedInverseDirectAdjunction f'.geometric).homEquiv R S
          f'.structureMap) ≫
      (conjugateEquiv f'.geometric.adj f.geometric.adj η).app
        ((sheafCompose K (forget CommRingCat.{w})).obj S) =
      (sheafCompose J (forget CommRingCat.{w})).map
        ((RingedToposMorphism.ringedInverseDirectAdjunction f.geometric).homEquiv R S
          f.structureMap)) :
    letI : (modulePullback R S f).Additive :=
      (modulePullback_preserves_kflat_and_quasi_iso R S f).choose
    letI : (modulePullback R S f').Additive :=
      (modulePullback_preserves_kflat_and_quasi_iso R S f').choose
    letI : ((modulePullback R S f).mapHomotopyCategory (ComplexShape.up ℤ) ⋙
          DerivedCategory.Qh).HasLeftDerivedFunctor
        (HomotopyCategory.quasiIso (SheafOfModules.{w} (ringCatSheaf R))
          (ComplexShape.up ℤ)) :=
      (modulePullback_preserves_kflat_and_quasi_iso R S f).choose_spec.2
    letI : ((modulePullback R S f').mapHomotopyCategory (ComplexShape.up ℤ) ⋙
          DerivedCategory.Qh).HasLeftDerivedFunctor
        (HomotopyCategory.quasiIso (SheafOfModules.{w} (ringCatSheaf R))
          (ComplexShape.up ℤ)) :=
      (modulePullback_preserves_kflat_and_quasi_iso R S f').choose_spec.2
    Functor.whiskerLeft DerivedCategory.Qh
        (ringedToposTotalLeftPullbackMapOfEta η hη) ≫
      Functor.totalLeftDerivedCounit
        ((modulePullback R S f').mapHomotopyCategory (ComplexShape.up ℤ) ⋙
          DerivedCategory.Qh)
        DerivedCategory.Qh
        (HomotopyCategory.quasiIso (SheafOfModules.{w} (ringCatSheaf R))
          (ComplexShape.up ℤ)) =
    Functor.totalLeftDerivedCounit
        ((modulePullback R S f).mapHomotopyCategory (ComplexShape.up ℤ) ⋙
          DerivedCategory.Qh)
        DerivedCategory.Qh
        (HomotopyCategory.quasiIso (SheafOfModules.{w} (ringCatSheaf R))
          (ComplexShape.up ℤ)) ≫
      Functor.whiskerRight
        ((modulePullbackMapOfEta η hη).mapHomotopyCategory (ComplexShape.up ℤ))
        DerivedCategory.Qh := by
  letI : (modulePullback R S f).Additive :=
    (modulePullback_preserves_kflat_and_quasi_iso R S f).choose
  letI : (modulePullback R S f').Additive :=
    (modulePullback_preserves_kflat_and_quasi_iso R S f').choose
  letI : ((modulePullback R S f).mapHomotopyCategory (ComplexShape.up ℤ) ⋙
        DerivedCategory.Qh).HasLeftDerivedFunctor
      (HomotopyCategory.quasiIso (SheafOfModules.{w} (ringCatSheaf R))
        (ComplexShape.up ℤ)) :=
    (modulePullback_preserves_kflat_and_quasi_iso R S f).choose_spec.2
  letI : ((modulePullback R S f').mapHomotopyCategory (ComplexShape.up ℤ) ⋙
        DerivedCategory.Qh).HasLeftDerivedFunctor
      (HomotopyCategory.quasiIso (SheafOfModules.{w} (ringCatSheaf R))
        (ComplexShape.up ℤ)) :=
    (modulePullback_preserves_kflat_and_quasi_iso R S f').choose_spec.2
  haveI hLeftRaw : (((modulePullback R S f').mapHomotopyCategory
        (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh).totalLeftDerived
        DerivedCategory.Qh
        (HomotopyCategory.quasiIso (SheafOfModules.{w} (ringCatSheaf R))
          (ComplexShape.up ℤ))).IsLeftDerivedFunctor
      (Functor.totalLeftDerivedCounit
        ((modulePullback R S f').mapHomotopyCategory (ComplexShape.up ℤ) ⋙
          DerivedCategory.Qh)
        DerivedCategory.Qh
        (HomotopyCategory.quasiIso (SheafOfModules.{w} (ringCatSheaf R))
          (ComplexShape.up ℤ)))
      (HomotopyCategory.quasiIso (SheafOfModules.{w} (ringCatSheaf R))
        (ComplexShape.up ℤ)) := inferInstance
  haveI : (ringedToposTotalLeftPullback R S f').IsLeftDerivedFunctor
      (Functor.totalLeftDerivedCounit
        ((modulePullback R S f').mapHomotopyCategory (ComplexShape.up ℤ) ⋙
          DerivedCategory.Qh)
        DerivedCategory.Qh
        (HomotopyCategory.quasiIso (SheafOfModules.{w} (ringCatSheaf R))
          (ComplexShape.up ℤ)))
      (HomotopyCategory.quasiIso (SheafOfModules.{w} (ringCatSheaf R))
        (ComplexShape.up ℤ)) := hLeftRaw
  exact Functor.leftDerivedNatTrans_fac _ _ _ _ _ _

end TotalPullbackMapOfEta

end CategoryTheory.Sheaf
