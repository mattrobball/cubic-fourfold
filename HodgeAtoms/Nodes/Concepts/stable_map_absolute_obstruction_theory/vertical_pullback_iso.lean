module
public import HodgeAtoms.Nodes.Concepts.stack_cotangent_transitivity_canonical
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.Vanishing
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_descent_counit
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cotangent_square_map_public.ringedToposDerivedPullbackSquareIso.api.ringedToposCotangentDescendedMap_apply
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_descent_unit_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_le
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_qcoh
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.stacks_08F4_dm_derived_pullback_qcoh

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open CategoryTheory.Sheaf
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image

namespace HodgeAtoms.Stack

universe u
attribute [local instance] smallEtaleHasDerivedCategory cechSiteHasDerivedCategory _root_.Child1
local notation "Ringed" a:arg =>
  SimplicialSpaceEtaleSite.ringedToposMorphism a
    (SimplicialSpaceEtaleSite.pullbackFunctor_isSiteMorphism a)

set_option backward.isDefEq.respectTransparency false in
/-- The pullback of the descended cotangent object is the descent of its Čech pullback.
Under this identification the map to the composite is the descended base-change map. -/
theorem smoothRelativeCotangentPullbackIso
    {X B S : StackInGroupoids.{u}}
    {g : StackInGroupoids.Hom X B} {h : StackInGroupoids.Hom B S}
    (hX : IsDeligneMumford X) (hB : IsDeligneMumford B) (hS : IsAlgebraicStack S)
    (pG : RelativeDmCotangentPresentation g) (A : RelativeDmCotangentPresentation h)
    (p : representedSmoothCech X hX.isAlgebraicStack pG.source ⟶
      representedSmoothCech B hB.isAlgebraicStack A.source) :
    let ε := relativeCotangentAugmentation hB.isAlgebraicStack (𝟙 B.toSchPseudofunctor)
      (stackIdentity_isRepresentable B) A.source hB
    let ε' := relativeCotangentAugmentation hX.isAlgebraicStack (𝟙 X.toSchPseudofunctor)
      (stackIdentity_isRepresentable X) pG.source hX
    let η := inducedEtaleRingedToposMorphism g hB hX
    let F := Ringed (presentationCechMap hB hS A)
    let d := ringedToposIsoSymm (RingedToposMorphism.leftUnitor (F.comp (Ringed p)))
    ∀ e : RingedToposMorphism.Iso (ε.comp (Ringed p)) (η.comp ε'),
    ∃ i : (dmStackDerivedPullback g hB hX).obj (A.cotangentObject hB hS) ≅
        (unboundedTotalDirectImage ε').obj
          ((ringedToposTotalLeftPullback _ _ (Ringed p)).obj (ringedToposCotangentComplex.{u + 1} F)),
      i.hom ≫ (unboundedTotalDirectImage ε').map
          (ringedToposCotangentBaseChange.{u + 1} F (F.comp (Ringed p))
            (RingedToposMorphism.id _) (Ringed p) d) =
        ringedToposCotangentDescendedMap ε ε' η (Ringed p) (RingedToposMorphism.id _)
          F (F.comp (Ringed p)) e d := by
  intro ε ε' η F d e
  let L := A.cotangentObject hB hS
  let M := (dmStackDerivedPullback g hB hX).obj L
  have hle : M.IsLE 0 :=
    dmStackDerivedPullback_isLE_zero g hB hX L (relativeDmCotangent_isLE A hB hS)
  have hu := relativeDmCotangentUnitIso pG hX hB.isAlgebraicStack M 0 hle
    (stacksTag08F4DerivedPullbackQcoh g hB hX L
      (relativeDmCotangent_cohomology_isQuasicoherent A hB hS))
    (derivedPullbackDirectImageAdjunction.{u + 1} _ _ ε').derivedAdj
  exact ringedToposCotangentDescendedMap_sourceIso ε ε' η (Ringed p) (RingedToposMorphism.id _)
    F (F.comp (Ringed p)) e d hu (relativeDmCotangentDescent_counit_isIso A hB hS)

end HodgeAtoms.Stack
