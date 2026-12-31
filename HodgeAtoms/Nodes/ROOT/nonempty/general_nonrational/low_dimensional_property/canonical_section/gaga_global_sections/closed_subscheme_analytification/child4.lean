module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.low_dimensional_property.canonical_section.gaga_global_sections.closed_subscheme_quotient_descent
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.low_dimensional_property.canonical_section.gaga_global_sections.closed_subscheme_analytification.child4.projective_ideal_analytic_subspace
public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
public import Oka.Algebra.Category.ModuleCat.Sheaf.Coherent.Basic
public import Oka.Geometry.RingedSpace.LocallyRingedSpace.Modules
public import TauCeti.Topology.Sheaves.Cohomology.Instances

public section

open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite
open scoped Manifold ContDiff

namespace HodgeAtoms

/-- For a closed immersion into complex projective N-space with coherent kernel ideal, the
descended map from the analytic closed subspace to the kernel subscheme, its transport to the
source, the induced ring-sheaf map, and the module pullback with its adjunction unit. -/
@[blueprint "ROOT.nonempty.general_nonrational.low_dimensional_property.canonical_section.gaga_global_sections.closed_subscheme_analytification.child4"]
structure closed_immersion_analytification_data
    (N : ℕ) {X : Scheme}
    (i : X ⟶ ProjectiveSpace (Fin (N + 1)) (Spec (CommRingCat.of ℂ)))
    [IsClosedImmersion i]
    (hI : SheafOfModules.IsCoherent i.ker.toModules) where
  /-- The descended evaluation map to the kernel subscheme. -/
  descendedHom : (projectiveIdealAnalyticSubspace N i.ker hI).toLocallyRingedSpace ⟶
    i.ker.subscheme.toLocallyRingedSpace
  /-- The comparison map to the source of the closed immersion. -/
  sourceHom : (projectiveIdealAnalyticSubspace N i.ker hI).toLocallyRingedSpace ⟶ X.toLocallyRingedSpace
  /-- The ring-sheaf map along the comparison map to the source. -/
  ringSheafMap : X.toLocallyRingedSpace.ringSheaf ⟶
    ((Opens.map sourceHom.base).sheafPushforwardContinuous RingCat
      (Opens.grothendieckTopology ↑X.toLocallyRingedSpace.toPresheafedSpace)
      (Opens.grothendieckTopology
        ↑(projectiveIdealAnalyticSubspace N i.ker hI).toLocallyRingedSpace.toPresheafedSpace)).obj
      (projectiveIdealAnalyticSubspace N i.ker hI).toLocallyRingedSpace.ringSheaf
  /-- The adjunction between module pullback and pushforward along the ring-sheaf map. -/
  adjunction :
    letI : (PresheafOfModules.pushforward ringSheafMap.hom).IsRightAdjoint :=
      PresheafOfModules.instIsRightAdjointPushforward _
    letI : (SheafOfModules.pushforward ringSheafMap).IsRightAdjoint :=
      SheafOfModules.instIsRightAdjointPushforward ringSheafMap
    SheafOfModules.pullback ringSheafMap ⊣ SheafOfModules.pushforward ringSheafMap
  /-- The pullback of each module sheaf on the source. -/
  modulePullback : SheafOfModules X.toLocallyRingedSpace.ringSheaf →
    SheafOfModules (projectiveIdealAnalyticSubspace N i.ker hI).toLocallyRingedSpace.ringSheaf
  /-- The component of the adjunction unit at each module sheaf. -/
  unit : ∀ F, F ⟶ (SheafOfModules.pushforward ringSheafMap).obj (modulePullback F)
  descendedHom_eq : descendedHom =
    Classical.choose (Classical.choose_spec (closed_subscheme_quotient_descent N i.ker hI)).1.2
  sourceHom_eq : sourceHom =
    Classical.choose (Classical.choose_spec (closed_subscheme_quotient_descent N i.ker hI)).1.2 ≫
      (asIso i.toImage).inv.toLRSHom
  sourceHom_eq_comp : sourceHom = descendedHom ≫ (asIso i.toImage).inv.toLRSHom
  ringSheafMap_eq : ringSheafMap = sourceHom.toRingSheafHom
  adjunction_eq :
    letI : (PresheafOfModules.pushforward ringSheafMap.hom).IsRightAdjoint :=
      PresheafOfModules.instIsRightAdjointPushforward _
    letI : (SheafOfModules.pushforward ringSheafMap).IsRightAdjoint :=
      SheafOfModules.instIsRightAdjointPushforward ringSheafMap
    adjunction = SheafOfModules.pullbackPushforwardAdjunction ringSheafMap
  modulePullback_eq :
    letI : (PresheafOfModules.pushforward ringSheafMap.hom).IsRightAdjoint :=
      PresheafOfModules.instIsRightAdjointPushforward _
    letI : (SheafOfModules.pushforward ringSheafMap).IsRightAdjoint :=
      SheafOfModules.instIsRightAdjointPushforward ringSheafMap
    ∀ F, modulePullback F = (SheafOfModules.pullback ringSheafMap).obj F
  unit_eq :
    letI : (PresheafOfModules.pushforward ringSheafMap.hom).IsRightAdjoint :=
      PresheafOfModules.instIsRightAdjointPushforward _
    letI : (SheafOfModules.pushforward ringSheafMap).IsRightAdjoint :=
      SheafOfModules.instIsRightAdjointPushforward ringSheafMap
    ∀ F, HEq (unit F) ((SheafOfModules.pullbackPushforwardAdjunction ringSheafMap).unit.app F)

end HodgeAtoms

end
