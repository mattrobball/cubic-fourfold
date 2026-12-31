module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.flat_scheme_degree_zero_comparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.flat_scheme_degree_zero_comparison.composition.section_mate
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.ordinary_scheme_degree_zero_model
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.scheme_etale_zariski_module_presheaf.api.scheme_etale_zariski_module_presheaf_map
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.ringed_topos_cotangent_base_change
public import TauCeti.AlgebraicGeometry.Modules.Differentials.Pullback
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.flat_scheme_degree_zero_comparison.composition.chosen_sections
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.flat_scheme_degree_zero_comparison.composition.naturality.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.ambient_difference_comparison_squares.cotangent_lift_sections

public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Sheaf AlgebraicGeometry
open TopologicalSpace Opposite TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open HodgeAtoms.SchemeEtaleZariski
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms.Stack

universe u

local notation "SmallRing" X:arg =>
  structureSheafCommRing (StackInGroupoids.toSchPseudofunctor (schemeStack X))
local notation "H₀" => DerivedCategory.homologyFunctor _ (0 : ℤ)
local notation "ε" X:arg => etaleZariskiRingedToposMorphism X

set_option quotPrecheck false in
local notation "SS" X:arg => StackInGroupoids.toSchPseudofunctor (schemeStack X)

variable {X Y : Scheme.{u}} (r : Y ⟶ X) [Flat r]
  [locX : HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1} (ringCatSheaf (SmallRing X)))]
  [locY : HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1} (ringCatSheaf (SmallRing Y)))]

set_option backward.isDefEq.respectTransparency false in
set_option cleanup.letToHave false in
/-- The ordinary cotangent map has the section equation of the cotangent base change map. -/
theorem cotangentMap_sections_absolute_of_eq
    (hX : IsDeligneMumford (schemeStack X)) (hY : IsDeligneMumford (schemeStack Y))
    (hZ : IsDeligneMumford (schemeStack (Spec (.of (ULift.{u} ℤ)))))
    (s : X ⟶ (Spec (.of (ULift.{u} ℤ)))) (s' : Y ⟶ (Spec (.of (ULift.{u} ℤ)))) (hs : r ≫ s = s')
    {ηZ : RingedToposMorphism (SmallRing (Spec (.of (ULift.{u} ℤ)))) (SmallRing (Spec (.of (ULift.{u} ℤ))))}
    {δ : RingedToposMorphism.Iso ((inducedEtaleRingedToposMorphism (schemeStackMap s) hZ hX).comp (inducedEtaleRingedToposMorphism (schemeStackMap r) hX hY)) (ηZ.comp (inducedEtaleRingedToposMorphism (schemeStackMap s') hZ hY))}
    [PreservesFiniteLimits (Sheaf.modulePullback (SmallRing X) (SmallRing Y)
      (inducedEtaleRingedToposMorphism (schemeStackMap r) hX hY))]
    [PreservesFiniteColimits (Sheaf.modulePullback (SmallRing X) (SmallRing Y)
      (inducedEtaleRingedToposMorphism (schemeStackMap r) hX hY))]
    :
    letI : X.Over (Spec (.of (ULift.{u} ℤ))) := ⟨s⟩
    letI : Y.Over (Spec (.of (ULift.{u} ℤ))) := ⟨s'⟩
    haveI : r.IsOver (Spec (.of (ULift.{u} ℤ))) := ⟨hs⟩
    ∀ (U : X.Opens) (x : (X.relativeDifferentials (ULift.{u} ℤ)).val.obj (op U)),
      ULift.up.{u + 1} (((Scheme.Modules.pullbackPushforwardAdjunction r).homEquiv _ _ (TauCeti.AlgebraicGeometry.cotangentMap (ULift.{u} ℤ) r)).app U x) =
        (@ordinarySchemeDegreeZeroModel (.of (ULift.{u} ℤ)) Y (Spec (.of (ULift.{u} ℤ))) (Iso.refl _) s' locY).exists.choose.inv.app (op ((Opens.map r.base).obj U)) (mateSection r (degreeZeroMate r (dmEtaleCotangentComplex (schemeStackMap s) hX hZ) (dmEtaleCotangentComplex (schemeStackMap s') hY hZ) (ringedToposCotangentBaseChange (inducedEtaleRingedToposMorphism (schemeStackMap s) hZ hX) (inducedEtaleRingedToposMorphism (schemeStackMap s') hZ hY) ηZ (inducedEtaleRingedToposMorphism (schemeStackMap r) hX hY) δ)) U ((@ordinarySchemeDegreeZeroModel (.of (ULift.{u} ℤ)) X (Spec (.of (ULift.{u} ℤ))) (Iso.refl _) s locX).exists.choose.hom.app (op U) (ULift.up x))) := by
  subst hs
  exact cotangentMap_sections_of_baseChange (R := .of (ULift.{u} ℤ)) (Iso.refl _) s r _ rfl

set_option backward.isDefEq.respectTransparency false in
set_option cleanup.letToHave false in
/-- The ordinary cotangent map has the section equation of the cotangent base change map. -/
theorem cotangentMap_sections_absolute
    (hX : IsDeligneMumford (schemeStack X)) (hY : IsDeligneMumford (schemeStack Y))
    (hZ : IsDeligneMumford (schemeStack (Spec (.of (ULift.{u} ℤ)))))
    {ηZ : RingedToposMorphism (SmallRing (Spec (.of (ULift.{u} ℤ)))) (SmallRing (Spec (.of (ULift.{u} ℤ))))}
    {δ : RingedToposMorphism.Iso ((inducedEtaleRingedToposMorphism (schemeStackMap (specULiftZIsTerminal.from X)) hZ hX).comp (inducedEtaleRingedToposMorphism (schemeStackMap r) hX hY)) (ηZ.comp (inducedEtaleRingedToposMorphism (schemeStackMap (specULiftZIsTerminal.from Y)) hZ hY))}
    [PreservesFiniteLimits (Sheaf.modulePullback (SmallRing X) (SmallRing Y)
      (inducedEtaleRingedToposMorphism (schemeStackMap r) hX hY))]
    [PreservesFiniteColimits (Sheaf.modulePullback (SmallRing X) (SmallRing Y)
      (inducedEtaleRingedToposMorphism (schemeStackMap r) hX hY))]
    :
    letI : X.Over (Spec (.of (ULift.{u} ℤ))) := ⟨(specULiftZIsTerminal.from X)⟩
    letI : Y.Over (Spec (.of (ULift.{u} ℤ))) := ⟨(specULiftZIsTerminal.from Y)⟩
    haveI : r.IsOver (Spec (.of (ULift.{u} ℤ))) := ⟨specULiftZIsTerminal.hom_ext _ _⟩
    ∀ (U : X.Opens) (x : (X.relativeDifferentials (ULift.{u} ℤ)).val.obj (op U)),
      ULift.up.{u + 1} (((Scheme.Modules.pullbackPushforwardAdjunction r).homEquiv _ _ (TauCeti.AlgebraicGeometry.cotangentMap (ULift.{u} ℤ) r)).app U x) =
        (@ordinarySchemeDegreeZeroModel (.of (ULift.{u} ℤ)) Y (Spec (.of (ULift.{u} ℤ))) (Iso.refl _) (specULiftZIsTerminal.from Y) locY).exists.choose.inv.app (op ((Opens.map r.base).obj U)) (mateSection r (degreeZeroMate r (dmEtaleCotangentComplex (schemeStackMap (specULiftZIsTerminal.from X)) hX hZ) (dmEtaleCotangentComplex (schemeStackMap (specULiftZIsTerminal.from Y)) hY hZ) (ringedToposCotangentBaseChange (inducedEtaleRingedToposMorphism (schemeStackMap (specULiftZIsTerminal.from X)) hZ hX) (inducedEtaleRingedToposMorphism (schemeStackMap (specULiftZIsTerminal.from Y)) hZ hY) ηZ (inducedEtaleRingedToposMorphism (schemeStackMap r) hX hY) δ)) U ((@ordinarySchemeDegreeZeroModel (.of (ULift.{u} ℤ)) X (Spec (.of (ULift.{u} ℤ))) (Iso.refl _) (specULiftZIsTerminal.from X) locX).exists.choose.hom.app (op U) (ULift.up x))) := by
  exact cotangentMap_sections_absolute_of_eq r hX hY hZ _ _ (specULiftZIsTerminal.hom_ext _ _)

set_option backward.isDefEq.respectTransparency false in
set_option cleanup.letToHave false in
/-- A commuting square of derived maps gives a commuting square of module maps, when the first
map `c` has the section equation of `μ₀`. -/
theorem comparison_square_of_sections
    (hX : IsDeligneMumford (schemeStack X)) (hY : IsDeligneMumford (schemeStack Y))
    {K K' : DerivedCategory (SheafOfModules.{u + 1} (ringCatSheaf (SmallRing X)))}
    {L L' : DerivedCategory (SheafOfModules.{u + 1} (ringCatSheaf (SmallRing Y)))}
    {A A' : X.Modules} {B B' : Y.Modules}
    (a : uliftModulePresheaf.{u + 1} X.ringCatSheaf.obj A.val ≅ schemeEtaleZariskiModulePresheaf X ((H₀).obj K))
    (a' : uliftModulePresheaf.{u + 1} X.ringCatSheaf.obj A'.val ≅ schemeEtaleZariskiModulePresheaf X ((H₀).obj K'))
    (b : uliftModulePresheaf.{u + 1} Y.ringCatSheaf.obj B.val ≅ schemeEtaleZariskiModulePresheaf Y ((H₀).obj L))
    (b' : uliftModulePresheaf.{u + 1} Y.ringCatSheaf.obj B'.val ≅ schemeEtaleZariskiModulePresheaf Y ((H₀).obj L'))
    (ν : K ⟶ K') (ν' : L ⟶ L') (μ : (dmStackDerivedPullback (schemeStackMap r) hX hY).obj K' ⟶ L') (μ₀ : (dmStackDerivedPullback (schemeStackMap r) hX hY).obj K ⟶ L)
    (hsq : (dmStackDerivedPullback (schemeStackMap r) hX hY).map ν ≫ μ = μ₀ ≫ ν') (t : A ⟶ A') (t' : B ⟶ B')
    (ht : ∀ (U : X.Opens) (ξ : Γ(A, U)), a'.hom.app (op U) (ULift.up (t.app U ξ)) =
      (schemeEtaleZariskiModulePresheafMap ((H₀).map ν)).choose.app (op U) (a.hom.app (op U) (ULift.up ξ)))
    (ht' : ∀ (U : Y.Opens) (ξ : Γ(B, U)), b'.hom.app (op U) (ULift.up (t'.app U ξ)) =
      (schemeEtaleZariskiModulePresheafMap ((H₀).map ν')).choose.app (op U) (b.hom.app (op U) (ULift.up ξ)))
    (c : (Scheme.Modules.pullback r).obj A ⟶ B)
    (hc : ∀ [PreservesFiniteLimits (Sheaf.modulePullback (SmallRing X) (SmallRing Y)
          (inducedEtaleRingedToposMorphism (schemeStackMap r) hX hY))]
        [PreservesFiniteColimits (Sheaf.modulePullback (SmallRing X) (SmallRing Y)
          (inducedEtaleRingedToposMorphism (schemeStackMap r) hX hY))], ∀ (U : X.Opens) (x : A.val.obj (op U)),
      ULift.up.{u + 1} (((Scheme.Modules.pullbackPushforwardAdjunction r).homEquiv _ _ c).app U x) =
        b.inv.app (op ((Opens.map r.base).obj U)) (mateSection r (degreeZeroMate r K L μ₀) U (a.hom.app (op U) (ULift.up x)))) :
    (Scheme.Modules.pullback r).map t ≫
        ((flatSchemeDegreeZeroComparison r K' L' A' B' a' b').choose_spec.choose_spec μ).exists.choose =
      c ≫ t' := by
  haveI := (flatSchemeDegreeZeroComparison r K' L' A' B' a' b').choose
  haveI := (flatSchemeDegreeZeroComparison r K' L' A' B' a' b').choose_spec.choose
  exact naturality_of_sections r a a' b b' ν ν' μ μ₀ hsq t t'
    (fun U x => (ht U x).trans
      ((schemeEtaleZariskiModulePresheafMap ((H₀).map ν)).choose_spec U _))
    (fun U x => (ht' U x).trans
      ((schemeEtaleZariskiModulePresheafMap ((H₀).map ν')).choose_spec U _)) _ _
    (chosen_sections r K' L' A' B' a' b' μ) hc

set_option backward.isDefEq.respectTransparency false in
set_option cleanup.letToHave false in
/-- Compatibility of two absolute-to-relative maps with a flat base change, from the square of
derived maps. -/
theorem flatDegreeZero_absolute_square
    (hX : IsDeligneMumford (schemeStack X)) (hY : IsDeligneMumford (schemeStack Y))
    (hZ : IsDeligneMumford (schemeStack (Spec (.of (ULift.{u} ℤ)))))
    (K : DerivedCategory (SheafOfModules.{u + 1} (ringCatSheaf (SmallRing X))))
    (K' : DerivedCategory (SheafOfModules.{u + 1} (ringCatSheaf (SmallRing Y))))
    (Ω : X.Modules) (Ω' : Y.Modules)
    (model : uliftModulePresheaf.{u + 1} X.ringCatSheaf.obj Ω.val ≅
      schemeEtaleZariskiModulePresheaf X ((H₀).obj K))
    (model' : uliftModulePresheaf.{u + 1} Y.ringCatSheaf.obj Ω'.val ≅
      schemeEtaleZariskiModulePresheaf Y ((H₀).obj K'))
    (ν : dmEtaleCotangentComplex (schemeStackMap (specULiftZIsTerminal.from X))
      hX
      hZ ⟶ K)
    (ν' : dmEtaleCotangentComplex (schemeStackMap (specULiftZIsTerminal.from Y))
      hY
      hZ ⟶ K')
    (μ : (dmStackDerivedPullback (schemeStackMap r)
      hX
      hY).obj K ⟶ K')
    {ηZ : RingedToposMorphism (SmallRing (Spec (.of (ULift.{u} ℤ)))) (SmallRing (Spec (.of (ULift.{u} ℤ))))}
    {δ : RingedToposMorphism.Iso
      ((inducedEtaleRingedToposMorphism (schemeStackMap (specULiftZIsTerminal.from X))
          hZ
          hX).comp
        (inducedEtaleRingedToposMorphism (schemeStackMap r)
          hX
          hY))
      (ηZ.comp
        (inducedEtaleRingedToposMorphism (schemeStackMap (specULiftZIsTerminal.from Y))
          hZ
          hY))}
    (hsq : (dmStackDerivedPullback (schemeStackMap r)
        hX
        hY).map ν ≫ μ =
      (ringedToposCotangentBaseChange
          (inducedEtaleRingedToposMorphism (schemeStackMap (specULiftZIsTerminal.from X))
            hZ
            hX)
          (inducedEtaleRingedToposMorphism (schemeStackMap (specULiftZIsTerminal.from Y))
            hZ
            hY)
          ηZ
          (inducedEtaleRingedToposMorphism (schemeStackMap r)
            hX
            hY) δ) ≫ ν') :
    letI : X.Over (Spec (.of (ULift.{u} ℤ))) := ⟨specULiftZIsTerminal.from X⟩
    letI : Y.Over (Spec (.of (ULift.{u} ℤ))) := ⟨specULiftZIsTerminal.from Y⟩
    haveI : r.IsOver (Spec (.of (ULift.{u} ℤ))) := ⟨specULiftZIsTerminal.hom_ext _ _⟩
    let a := (@ordinarySchemeDegreeZeroModel (.of (ULift.{u} ℤ)) X (Spec (.of (ULift.{u} ℤ))) (Iso.refl _)
      (specULiftZIsTerminal.from X) locX).exists.choose
    let b := (@ordinarySchemeDegreeZeroModel (.of (ULift.{u} ℤ)) Y (Spec (.of (ULift.{u} ℤ))) (Iso.refl _)
      (specULiftZIsTerminal.from Y) locY).exists.choose
    ∀ (t : X.relativeDifferentials (ULift.{u} ℤ) ⟶ Ω)
      (t' : Y.relativeDifferentials (ULift.{u} ℤ) ⟶ Ω')
      (_ : ∀ (U : X.Opens) (ξ : Γ(X.relativeDifferentials (ULift.{u} ℤ), U)),
        model.hom.app (op U) (ULift.up (t.app U ξ)) =
          (schemeEtaleZariskiModulePresheafMap ((H₀).map ν)).choose.app (op U)
            (a.hom.app (op U) (ULift.up ξ)))
      (_ : ∀ (U : Y.Opens) (ξ : Γ(Y.relativeDifferentials (ULift.{u} ℤ), U)),
        model'.hom.app (op U) (ULift.up (t'.app U ξ)) =
          (schemeEtaleZariskiModulePresheafMap ((H₀).map ν')).choose.app (op U)
            (b.hom.app (op U) (ULift.up ξ))),
      (Scheme.Modules.pullback r).map t ≫
          ((flatSchemeDegreeZeroComparison r K K' Ω Ω' model model').choose_spec.choose_spec
            μ).exists.choose =
        TauCeti.AlgebraicGeometry.cotangentMap (ULift.{u} ℤ) r ≫ t' := by
  intro a b t t' ht ht'
  exact comparison_square_of_sections r hX hY a model b model' ν ν' μ _ hsq t t' ht ht' _
    (cotangentMap_sections_absolute r hX hY hZ)

end HodgeAtoms.Stack
