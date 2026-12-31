module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cotangent_square_map_public.ringedToposDerivedPullbackSquareIso
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_monoidal_coherence.child3_public.totalPullbackCompositionComparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_monoidal_coherence.child5_public.totalPullbackTwoMorphismComparison
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cotangent_square_map_public.ringedToposDerivedPullbackSquareIso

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

set_option backward.isDefEq.respectTransparency false in
/-- The derived pullback square isomorphism factors through the composite pullbacks:
the inverse composition comparison of `(h, f')`, the inverse derived 2-morphism comparison,
and the composition comparison of `(f, g)`. -/
theorem ringedToposDerivedPullbackSquareIso_eq_factorization :
    letI : (modulePullback R S f).Additive :=
      (modulePullback_preserves_kflat_and_quasi_iso R S f).choose
    letI : ((modulePullback R S f).mapHomotopyCategory (ComplexShape.up ℤ) ⋙
        DerivedCategory.Qh).HasLeftDerivedFunctor
        (HomotopyCategory.quasiIso (SheafOfModules.{w} (ringCatSheaf R)) (ComplexShape.up ℤ)) :=
      (modulePullback_preserves_kflat_and_quasi_iso R S f).choose_spec.2
    letI : (modulePullback R' S' f').Additive :=
      (modulePullback_preserves_kflat_and_quasi_iso R' S' f').choose
    letI : ((modulePullback R' S' f').mapHomotopyCategory (ComplexShape.up ℤ) ⋙
        DerivedCategory.Qh).HasLeftDerivedFunctor
        (HomotopyCategory.quasiIso (SheafOfModules.{w} (ringCatSheaf R')) (ComplexShape.up ℤ)) :=
      (modulePullback_preserves_kflat_and_quasi_iso R' S' f').choose_spec.2
    letI : (modulePullback R R' h).Additive :=
      (modulePullback_preserves_kflat_and_quasi_iso R R' h).choose
    letI : ((modulePullback R R' h).mapHomotopyCategory (ComplexShape.up ℤ) ⋙
        DerivedCategory.Qh).HasLeftDerivedFunctor
        (HomotopyCategory.quasiIso (SheafOfModules.{w} (ringCatSheaf R)) (ComplexShape.up ℤ)) :=
      (modulePullback_preserves_kflat_and_quasi_iso R R' h).choose_spec.2
    letI : (modulePullback S S' g).Additive :=
      (modulePullback_preserves_kflat_and_quasi_iso S S' g).choose
    letI : ((modulePullback S S' g).mapHomotopyCategory (ComplexShape.up ℤ) ⋙
        DerivedCategory.Qh).HasLeftDerivedFunctor
        (HomotopyCategory.quasiIso (SheafOfModules.{w} (ringCatSheaf S)) (ComplexShape.up ℤ)) :=
      (modulePullback_preserves_kflat_and_quasi_iso S S' g).choose_spec.2
    letI : (modulePullback R S' (f.comp g)).Additive :=
      (modulePullback_preserves_kflat_and_quasi_iso R S' (f.comp g)).choose
    letI : ((modulePullback R S' (f.comp g)).mapHomotopyCategory (ComplexShape.up ℤ) ⋙
        DerivedCategory.Qh).HasLeftDerivedFunctor
        (HomotopyCategory.quasiIso (SheafOfModules.{w} (ringCatSheaf R)) (ComplexShape.up ℤ)) :=
      (modulePullback_preserves_kflat_and_quasi_iso R S' (f.comp g)).choose_spec.2
    letI : (modulePullback R S' (h.comp f')).Additive :=
      (modulePullback_preserves_kflat_and_quasi_iso R S' (h.comp f')).choose
    letI : ((modulePullback R S' (h.comp f')).mapHomotopyCategory (ComplexShape.up ℤ) ⋙
        DerivedCategory.Qh).HasLeftDerivedFunctor
        (HomotopyCategory.quasiIso (SheafOfModules.{w} (ringCatSheaf R)) (ComplexShape.up ℤ)) :=
      (modulePullback_preserves_kflat_and_quasi_iso R S' (h.comp f')).choose_spec.2
    ringedToposDerivedPullbackSquareIso f f' h g e =
      (totalPullbackCompositionComparison h f').symm ≪≫
        (totalPullbackTwoMorphismComparison e).symm ≪≫
          totalPullbackCompositionComparison f g := by
  rfl

end HodgeAtoms.Stack
