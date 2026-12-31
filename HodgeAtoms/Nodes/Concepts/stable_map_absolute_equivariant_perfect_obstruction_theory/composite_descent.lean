module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.stack_cotangent_transitivity_for_composite
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.cech_triangle.api
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.triangle.api

import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.composite_source.api
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.composite_tower
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.composite_vanishing
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.composite_source_level
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.composite_differentials
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.composite_smooth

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


/-- For a smooth lift the descended comparison from the absolute presentation to the composite of the two Čech maps is invertible. -/
theorem dmCotangentToCechComposite_isIso
    (_hlift : IsSmoothAtlasLift h pF.base pG.base P.baseMap P.baseComm) :
    IsIso (dmCotangentToCechComposite hX hB hS pG pF P) := by
  let t := smoothAtlasCechMap h hB hS pF.base pG.base P.baseMap P.baseComm
  let d := presentationCechMap hX hB pG
  let H := P.totalSquares hX hX hS hB
  let p := smoothAtlasCechMap (𝟙 X.toSchPseudofunctor) hX.isAlgebraicStack
    hX.isAlgebraicStack pF.source pG.source P.sourceMap P.sourceComm
  let ε := relativeCotangentAugmentation hX.isAlgebraicStack
    (𝟙 X.toSchPseudofunctor) (stackIdentity_isRepresentable X) pG.source hX
  have hs := smoothSourceCech_level hX pG pF P _hlift
  have hd := smoothAtlasRelativeDifferentials_isZero hX pF.source pG.source
    P.sourceMap P.sourceComm hs
  let l := Classical.choice (simplicialSmooth_cotangentIso p hs)
  have hz := Limits.IsZero.of_iso hd ((unboundedTotalDirectImage ε).mapIso l)
  have hi := cotangentBaseChange_directImage_of_relative_zero (presentationCechMap hX hS pF)
    p ε ((Ringed t).comp (Ringed d))
    (H.1.choose_spec.choose.trans (ringedToposIsoSymm (RingedToposMorphism.leftUnitor _))) hz
  obtain ⟨i, he⟩ := dmCotangentToCechComposite_sourceIso hX hB hS pG pF P
  rw [← he]
  exact (isIso_comp_left_iff i.hom _).mpr hi

end HodgeAtoms.Stack
