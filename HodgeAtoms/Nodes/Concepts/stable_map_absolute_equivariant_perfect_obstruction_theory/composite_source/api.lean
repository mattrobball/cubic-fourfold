module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.stack_cotangent_transitivity_for_composite
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.cech_triangle.api
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.triangle.api

import all HodgeAtoms.Nodes.Concepts.stack_cotangent_transitivity_canonical
import Mathlib.CategoryTheory.MorphismProperty.Basic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_descent_counit
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_descent_unit_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_qcoh
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_le
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cotangent_square_map_public.ringedToposDerivedPullbackSquareIso.api.ringedToposCotangentDescendedMap_apply

public noncomputable section
open CategoryTheory CategoryTheory.Pretriangulated AlgebraicGeometry TauCeti.AlgebraicGeometry
open CategoryTheory.Sheaf
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image
namespace HodgeAtoms.Stack

universe u
set_option backward.isDefEq.respectTransparency false
attribute [local instance] smallEtaleHasDerivedCategory cechSiteHasDerivedCategory _root_.Child1
local notation "Ringed" a:arg =>
  SimplicialSpaceEtaleSite.ringedToposMorphism a
    (SimplicialSpaceEtaleSite.pullbackFunctor_isSiteMorphism a)

variable {X B S : StackInGroupoids.{u}}
  {g : StackInGroupoids.Hom X B} {h : StackInGroupoids.Hom B S}
  (hX : IsDeligneMumford X) (hB : IsAlgebraicStack B) (hS : IsAlgebraicStack S)
  (pG : RelativeDmCotangentPresentation g)
  (pF : RelativeDmCotangentPresentation (g.vcomp h))
  (P : RelativeDmCotangentPresentationMap (X := X) (S := S) (X' := X) (S' := B)
    pF pG (𝟙 X.toSchPseudofunctor) h
    (Bicategory.leftUnitor (B := SchPseudofunctor.{u}) (g.vcomp h)))


/-- The descended source of the composite comparison is the direct image
of the pulled back cotangent complex, compatibly with the base change map. -/
theorem dmCotangentToCechComposite_sourceIso :
    let t := smoothAtlasCechMap h hB hS pF.base pG.base P.baseMap P.baseComm
    let d := presentationCechMap hX hB pG
    let p := relativeCechSquareSourceMap hX.isAlgebraicStack hX.isAlgebraicStack
      (𝟙 X.toSchPseudofunctor) (𝟙 X.toSchPseudofunctor)
      (stackIdentity_isRepresentable X) (stackIdentity_isRepresentable X)
      (𝟙 X.toSchPseudofunctor) (𝟙 X.toSchPseudofunctor)
      ((Bicategory.rightUnitor (B := SchPseudofunctor.{u}) (𝟙 X.toSchPseudofunctor)).trans
        (Bicategory.leftUnitor (B := SchPseudofunctor.{u}) (𝟙 X.toSchPseudofunctor)).symm)
      pF.source pG.source P.sourceMap P.sourceComm
    let W := unboundedTotalDirectImage (relativeCotangentAugmentation hX.isAlgebraicStack
      (𝟙 X.toSchPseudofunctor) (stackIdentity_isRepresentable X) pG.source hX)
    let H := P.totalSquares hX hX hS hB
    let F := Ringed (presentationCechMap hX hS pF)
    ∃ i : pF.cotangentObject hX hS ≅ W.obj
      ((ringedToposTotalLeftPullback _ _ (Ringed p)).obj (ringedToposCotangentComplex.{u+1} F)),
      i.hom ≫ W.map (ringedToposCotangentBaseChange.{u+1} F
        ((Ringed t).comp (Ringed d)) (RingedToposMorphism.id _) (Ringed p)
        (H.1.choose_spec.choose.trans (ringedToposIsoSymm (RingedToposMorphism.leftUnitor _)))) =
          dmCotangentToCechComposite hX hB hS pG pF P := by
  intro t d p W H F
  let ε := relativeCotangentAugmentation hX.isAlgebraicStack
    (𝟙 X.toSchPseudofunctor) (stackIdentity_isRepresentable X) pF.source hX
  let ε' := relativeCotangentAugmentation hX.isAlgebraicStack
    (𝟙 X.toSchPseudofunctor) (stackIdentity_isRepresentable X) pG.source hX
  let η := inducedEtaleRingedToposMorphism (𝟙 X.toSchPseudofunctor) hX hX
  let M := pF.cotangentObject hX hS
  let u := (derivedPullbackDirectImageAdjunction.{u+1} _ _ ε').derivedAdj
  let a := (dmDerivedPullbackIdentityIso X hX).app M
  have hu : IsIso (u.unit.app M) := relativeDmCotangentUnitIso pG hX hB M 0
    (relativeDmCotangent_isLE pF hX hS)
    (relativeDmCotangent_cohomology_isQuasicoherent pF hX hS) u
  have hc := relativeDmCotangentDescent_counit_isIso pF hX hS
  have hu' := (NatTrans.isIso_app_iff_of_iso u.unit a).mpr hu
  obtain ⟨i, hi⟩ := ringedToposCotangentDescendedMap_sourceIso.{u+1} ε ε' η
    (Ringed p) (RingedToposMorphism.id _) F ((Ringed t).comp (Ringed d))
    H.2.choose_spec.choose_spec.choose
    (H.1.choose_spec.choose.trans (ringedToposIsoSymm (RingedToposMorphism.leftUnitor _))) hu' hc
  refine ⟨a.symm ≪≫ i, ?_⟩
  dsimp only [Iso.trans_hom, Iso.symm_hom]
  rw [Category.assoc, hi]
  rfl

end HodgeAtoms.Stack
