module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cotangent_square_map_public.ringedToposDerivedPullbackSquareIso.factorization.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.flat_matching.single_factor
public section

namespace HodgeAtoms.Stack

open CategoryTheory CategoryTheory.Sheaf
open TauCeti.SheafOfModules (ringCatSheaf)

universe w

variable {C D C' D' : Type w}
  [SmallCategory C] [SmallCategory D] [SmallCategory C'] [SmallCategory D']
  {J : GrothendieckTopology C} {K : GrothendieckTopology D}
  {J' : GrothendieckTopology C'} {K' : GrothendieckTopology D'}
  [J.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
  [HasWeakSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
  [K.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
  [HasWeakSheafify K AddCommGrpCat.{w}] [K.WEqualsLocallyBijective AddCommGrpCat.{w}]
  [J'.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
  [HasWeakSheafify J' AddCommGrpCat.{w}] [J'.WEqualsLocallyBijective AddCommGrpCat.{w}]
  [K'.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
  [HasWeakSheafify K' AddCommGrpCat.{w}] [K'.WEqualsLocallyBijective AddCommGrpCat.{w}]
  {R : Sheaf J CommRingCat.{w}} {S : Sheaf K CommRingCat.{w}}
  {R' : Sheaf J' CommRingCat.{w}} {S' : Sheaf K' CommRingCat.{w}}
  (f : RingedToposMorphism R S) (f' : RingedToposMorphism R' S')
  (h : RingedToposMorphism R R') (g : RingedToposMorphism S S')
  (e : RingedToposMorphism.Iso (f.comp g) (h.comp f'))
  [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf R))]
  [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf R'))]
  [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf S))]
  [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf S'))]

set_option backward.isDefEq.respectTransparency false in
/-- Transport the single comparison around an invertible square, keeping
the ordinary transport explicit for evaluation on sections. -/
theorem chartSingle_square (n : ℤ) (M : SheafOfModules.{w} (ringCatSheaf R))
    {N : SheafOfModules.{w} (ringCatSheaf S')}
    (ψ : (modulePullback S S' g).obj ((modulePullback R S f).obj M) ⟶ N) :
    (ringedToposDerivedPullbackSquareIso f f' h g e).hom.app
        ((DerivedCategory.singleFunctor _ n).obj M) ≫
      (ringedToposTotalLeftPullback S S' g).map (ringedToposSinglePullbackComparison f n M) ≫
      ringedToposSinglePullbackComparison g n ((modulePullback R S f).obj M) ≫
      (DerivedCategory.singleFunctor _ n).map ψ =
    (ringedToposTotalLeftPullback R' S' f').map (ringedToposSinglePullbackComparison h n M) ≫
      ringedToposSinglePullbackComparison f' n ((modulePullback R R' h).obj M) ≫
      (DerivedCategory.singleFunctor _ n).map
        ((modulePullbackCompIso h f').inv.app M ≫ (modulePullbackTwoIso e).inv.app M ≫
          (modulePullbackCompIso f g).hom.app M ≫ ψ) := by
  let : (modulePullback R S f).Additive :=
    (modulePullback_preserves_kflat_and_quasi_iso R S f).choose
  let : ((modulePullback R S f).mapHomotopyCategory (ComplexShape.up ℤ) ⋙
      DerivedCategory.Qh).HasLeftDerivedFunctor
      (HomotopyCategory.quasiIso (SheafOfModules.{w} (ringCatSheaf R)) (ComplexShape.up ℤ)) :=
    (modulePullback_preserves_kflat_and_quasi_iso R S f).choose_spec.2
  let : (modulePullback R' S' f').Additive :=
    (modulePullback_preserves_kflat_and_quasi_iso R' S' f').choose
  let : ((modulePullback R' S' f').mapHomotopyCategory (ComplexShape.up ℤ) ⋙
      DerivedCategory.Qh).HasLeftDerivedFunctor
      (HomotopyCategory.quasiIso (SheafOfModules.{w} (ringCatSheaf R')) (ComplexShape.up ℤ)) :=
    (modulePullback_preserves_kflat_and_quasi_iso R' S' f').choose_spec.2
  let : (modulePullback R R' h).Additive :=
    (modulePullback_preserves_kflat_and_quasi_iso R R' h).choose
  let : ((modulePullback R R' h).mapHomotopyCategory (ComplexShape.up ℤ) ⋙
      DerivedCategory.Qh).HasLeftDerivedFunctor
      (HomotopyCategory.quasiIso (SheafOfModules.{w} (ringCatSheaf R)) (ComplexShape.up ℤ)) :=
    (modulePullback_preserves_kflat_and_quasi_iso R R' h).choose_spec.2
  let : (modulePullback S S' g).Additive :=
    (modulePullback_preserves_kflat_and_quasi_iso S S' g).choose
  let : ((modulePullback S S' g).mapHomotopyCategory (ComplexShape.up ℤ) ⋙
      DerivedCategory.Qh).HasLeftDerivedFunctor
      (HomotopyCategory.quasiIso (SheafOfModules.{w} (ringCatSheaf S)) (ComplexShape.up ℤ)) :=
    (modulePullback_preserves_kflat_and_quasi_iso S S' g).choose_spec.2
  let : (modulePullback R S' (f.comp g)).Additive :=
    (modulePullback_preserves_kflat_and_quasi_iso R S' (f.comp g)).choose
  let : ((modulePullback R S' (f.comp g)).mapHomotopyCategory (ComplexShape.up ℤ) ⋙
      DerivedCategory.Qh).HasLeftDerivedFunctor
      (HomotopyCategory.quasiIso (SheafOfModules.{w} (ringCatSheaf R)) (ComplexShape.up ℤ)) :=
    (modulePullback_preserves_kflat_and_quasi_iso R S' (f.comp g)).choose_spec.2
  let : (modulePullback R S' (h.comp f')).Additive :=
    (modulePullback_preserves_kflat_and_quasi_iso R S' (h.comp f')).choose
  let : ((modulePullback R S' (h.comp f')).mapHomotopyCategory (ComplexShape.up ℤ) ⋙
      DerivedCategory.Qh).HasLeftDerivedFunctor
      (HomotopyCategory.quasiIso (SheafOfModules.{w} (ringCatSheaf R)) (ComplexShape.up ℤ)) :=
    (modulePullback_preserves_kflat_and_quasi_iso R S' (h.comp f')).choose_spec.2
  rw [ringedToposDerivedPullbackSquareIso_eq_factorization]
  simp only [Iso.trans_hom, Iso.symm_hom, NatTrans.comp_app, Category.assoc]
  apply (cancel_epi ((totalPullbackCompositionComparison h f').hom.app
    ((DerivedCategory.singleFunctor _ n).obj M))).mp
  rw [Iso.hom_inv_id_app_assoc, chartSingle_factor, ← ringedToposSinglePullbackComparison_comp,
    Iso.hom_inv_id_app_assoc]

end HodgeAtoms.Stack
