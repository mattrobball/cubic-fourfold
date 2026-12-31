module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.dual_evaluation.dual_realization
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.dual_evaluation.complex_square
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_symmetric_monoidal
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.monoidal_internal_dual_comparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cotangent_square_map_public.ringedToposDerivedPullbackSquareIso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.dual_evaluation.dual_realization.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.dual_evaluation.realization_square

/-! # The realization of the derived dual of a pulled back complex restricts along a square -/

public section

open CategoryTheory MonoidalCategory MonoidalClosed Opposite
open CategoryTheory.Sheaf
open TauCeti.SheafOfModules (ringCatSheaf)

set_option synthInstance.maxSize 512
set_option backward.isDefEq.respectTransparency false

namespace HodgeAtoms.Stack

universe w

variable {C D C' D' : Type w}
  [SmallCategory C] [SmallCategory D] [SmallCategory C'] [SmallCategory D']
  {J : GrothendieckTopology C} {K : GrothendieckTopology D}
  {J' : GrothendieckTopology C'} {K' : GrothendieckTopology D'}
  {R : Sheaf J CommRingCat.{w}} {S : Sheaf K CommRingCat.{w}}
  {R' : Sheaf J' CommRingCat.{w}} {S' : Sheaf K' CommRingCat.{w}}
  [J.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
  [K.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
  [J'.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
  [K'.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
  [HasWeakSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
  [HasWeakSheafify K AddCommGrpCat.{w}] [K.WEqualsLocallyBijective AddCommGrpCat.{w}]
  [HasWeakSheafify J' AddCommGrpCat.{w}] [J'.WEqualsLocallyBijective AddCommGrpCat.{w}]
  [HasWeakSheafify K' AddCommGrpCat.{w}] [K'.WEqualsLocallyBijective AddCommGrpCat.{w}]
  (f : RingedToposMorphism R S) (f' : RingedToposMorphism R' S')
  (h : RingedToposMorphism R R') (g : RingedToposMorphism S S')
  (e : RingedToposMorphism.Iso (f.comp g) (h.comp f'))

variable
  [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf R))]
  [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf R'))]
  [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf S))]
  [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf S'))]

/-- For a commuting square of ringed topoi, a complex `P` and a complex `P'` isomorphic to the
pullback of `P` along `f`, the pullback along `f'` of the realization of the derived dual of `Lh^* P`
is the realization of the derived dual of `Lg^* P'`. -/
theorem pullbackDualRealization_square
    [(modulePullback R S f).Additive] [(modulePullback R' S' f').Additive]
    [(modulePullback R R' h).Additive] [(modulePullback S S' g).Additive]
    (P : CochainComplex (SheafOfModules.{w} (ringCatSheaf R)) ℤ)
    (P' : CochainComplex (SheafOfModules.{w} (ringCatSheaf S)) ℤ)
    (r : ((modulePullback R S f).mapHomologicalComplex (ComplexShape.up ℤ)).obj P ≅ P') :
    letI := derived_monoidal_structure R'
    letI := derived_monoidal_structure S'
    letI := (derivedSheafMonoidalClosed R').some
    letI := (derivedSheafMonoidalClosed S').some
    letI : (ringedToposTotalLeftPullback R' S' f').Monoidal :=
      (pullback_symmetric_monoidal R' S' f').toMonoidal
    let QS' := DerivedCategory.Q (C := SheafOfModules.{w} (ringCatSheaf S'))
    let σ := (modulePullbackCompIso h f').symm ≪≫
      (modulePullbackTwoIso.{w} (R := R) (S := S') (f := f.comp g) (f' := h.comp f') e).symm ≪≫
        modulePullbackCompIso f g
    let Fh := (modulePullback R R' h).mapHomologicalComplex (ComplexShape.up ℤ)
    let Fg := (modulePullback S S' g).mapHomologicalComplex (ComplexShape.up ℤ)
    let L := ringedToposTotalLeftPullback R' S' f'
    let b := (ringedToposDerivedPullbackSquareIso f f' h g e).hom.app (DerivedCategory.Q.obj P) ≫
      (ringedToposTotalLeftPullback S S' g).map
        ((ringedToposPullbackCochainComparison R S f).app P ≫ DerivedCategory.Q.map r.hom)
    L.map (pullbackDualRealization R R' h P) ≫
        monoidalInternalDualComparison L
          ((ringedToposTotalLeftPullback R R' h).obj (DerivedCategory.Q.obj P)) =
      (ringedToposPullbackCochainComparison R' S' f').app (Fh.obj ((sheafCochainDual R).obj (op P))) ≫
        QS'.map ((mapCochainSquare σ.hom).app ((sheafCochainDual R).obj (op P)) ≫
          Fg.map (pullbackCochainDualComparison R S f P) ≫
            Fg.map ((sheafCochainDual S).map r.inv.op)) ≫
        pullbackDualRealization S S' g P' ≫ (pre b).app (𝟙_ _) := by
  intro QS' σ Fh Fg L b
  rw [pullbackDualRealization_eq, pullbackDualRealization_eq]
  exact isDerivedCochainDualEvaluation_restrict f' (Fh.obj P) (Fh.obj ((sheafCochainDual R).obj (op P)))
    (Fg.obj P') (Fg.obj ((sheafCochainDual S).obj (op P'))) (pullbackCochainDualComparison R R' h P)
    (pullbackCochainDualComparison S S' g P') _ _
    (pullbackCochainDualComparison_square_iso f f' h g e P P' r) _ _ b
    (ringedToposDerivedPullbackSquareIso_cochain_iso f f' h g e P P' r) _
    (isDerivedCochainDualEvaluation_derivedDualEvaluation R' _) _
    (isDerivedCochainDualEvaluation_derivedDualEvaluation S' _)

end HodgeAtoms.Stack
