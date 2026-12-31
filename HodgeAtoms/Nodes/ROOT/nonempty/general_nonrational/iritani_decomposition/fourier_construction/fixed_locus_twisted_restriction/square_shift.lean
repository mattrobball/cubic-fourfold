module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cotangent_square_map_public.ringedToposDerivedPullbackSquareIso.factorization.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.two_shift
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.pull_shift
public section

namespace HodgeAtoms.Stack

open CategoryTheory CategoryTheory.Sheaf
open TauCeti.SheafOfModules (ringCatSheaf)

universe w

variable {C D C' D' : Type w}
  [SmallCategory C] [SmallCategory D] [SmallCategory C'] [SmallCategory D']
  {J : GrothendieckTopology C} {K : GrothendieckTopology D}
  {J' : GrothendieckTopology C'} {K' : GrothendieckTopology D'}
  {R : Sheaf J CommRingCat.{w}} {S : Sheaf K CommRingCat.{w}}
  {R' : Sheaf J' CommRingCat.{w}} {S' : Sheaf K' CommRingCat.{w}}
  (f : RingedToposMorphism R S) (f' : RingedToposMorphism R' S')
  (h : RingedToposMorphism R R') (g : RingedToposMorphism S S')
  (e : RingedToposMorphism.Iso (f.comp g) (h.comp f'))
  [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf R))]
  [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf R'))]
  [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf S))]
  [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf S'))]
attribute [local instance] _root_.Child1

/-- A ringed topos pullback square commutes with the adjunction shifts. -/
theorem bigJFixed_square_shift :
    letI := unboundedTotalDirectImageCommShift f
    letI : (ringedToposTotalLeftPullback R S f).CommShift ℤ :=
      (derivedPullbackDirectImageAdjunction R S f).derivedAdj.leftAdjointCommShift ℤ
    letI := unboundedTotalDirectImageCommShift f'
    letI : (ringedToposTotalLeftPullback R' S' f').CommShift ℤ :=
      (derivedPullbackDirectImageAdjunction R' S' f').derivedAdj.leftAdjointCommShift ℤ
    letI := unboundedTotalDirectImageCommShift h
    letI : (ringedToposTotalLeftPullback R R' h).CommShift ℤ :=
      (derivedPullbackDirectImageAdjunction R R' h).derivedAdj.leftAdjointCommShift ℤ
    letI := unboundedTotalDirectImageCommShift g
    letI : (ringedToposTotalLeftPullback S S' g).CommShift ℤ :=
      (derivedPullbackDirectImageAdjunction S S' g).derivedAdj.leftAdjointCommShift ℤ
    NatTrans.CommShift (ringedToposDerivedPullbackSquareIso f f' h g e).hom ℤ := by
  let := unboundedTotalDirectImageCommShift f
  let : (ringedToposTotalLeftPullback R S f).CommShift ℤ :=
    (derivedPullbackDirectImageAdjunction R S f).derivedAdj.leftAdjointCommShift ℤ
  let := unboundedTotalDirectImageCommShift f'
  let : (ringedToposTotalLeftPullback R' S' f').CommShift ℤ :=
    (derivedPullbackDirectImageAdjunction R' S' f').derivedAdj.leftAdjointCommShift ℤ
  let := unboundedTotalDirectImageCommShift h
  let : (ringedToposTotalLeftPullback R R' h).CommShift ℤ :=
    (derivedPullbackDirectImageAdjunction R R' h).derivedAdj.leftAdjointCommShift ℤ
  let := unboundedTotalDirectImageCommShift g
  let : (ringedToposTotalLeftPullback S S' g).CommShift ℤ :=
    (derivedPullbackDirectImageAdjunction S S' g).derivedAdj.leftAdjointCommShift ℤ
  let := unboundedTotalDirectImageCommShift (f.comp g)
  let : (ringedToposTotalLeftPullback R S' (f.comp g)).CommShift ℤ :=
    (derivedPullbackDirectImageAdjunction R S' (f.comp g)).derivedAdj.leftAdjointCommShift ℤ
  let := unboundedTotalDirectImageCommShift (h.comp f')
  let : (ringedToposTotalLeftPullback R S' (h.comp f')).CommShift ℤ :=
    (derivedPullbackDirectImageAdjunction R S' (h.comp f')).derivedAdj.leftAdjointCommShift ℤ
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
  let u : ringedToposTotalLeftPullback R S' (f.comp g) ≅ ringedToposTotalLeftPullback R S f ⋙ ringedToposTotalLeftPullback S S' g := totalPullbackCompositionComparison f g
  let v : ringedToposTotalLeftPullback R S' (h.comp f') ≅ ringedToposTotalLeftPullback R R' h ⋙ ringedToposTotalLeftPullback R' S' f' := totalPullbackCompositionComparison h f'
  let w : ringedToposTotalLeftPullback R S' (f.comp g) ≅ ringedToposTotalLeftPullback R S' (h.comp f') := totalPullbackTwoMorphismComparison.{w} (f := f.comp g) (f' := h.comp f') e
  have hu : NatTrans.CommShift u.hom ℤ := bigJFixed_pull_shift f g
  have hv : NatTrans.CommShift v.hom ℤ := bigJFixed_pull_shift h f'
  have hw : NatTrans.CommShift w.hom ℤ := bigJFixed_two_shift e
  rw [ringedToposDerivedPullbackSquareIso_eq_factorization]
  change NatTrans.CommShift (v.inv ≫ w.inv ≫ u.hom) ℤ
  infer_instance

end HodgeAtoms.Stack
