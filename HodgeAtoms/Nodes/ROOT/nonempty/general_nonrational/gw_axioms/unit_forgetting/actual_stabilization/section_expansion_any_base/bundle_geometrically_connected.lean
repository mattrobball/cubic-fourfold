module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.ProjectiveBundle.Basic
public import Mathlib.AlgebraicGeometry.Geometrically.Connected
import TauCeti.AlgebraicGeometry.ProjectiveBundle.BaseChange
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.section_expansion_any_base.bundle_field_irreducible

public section

open CategoryTheory AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

open Limits TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.ProjectiveBundles

/-- A surjective projective bundle projection is geometrically connected
even when the module need not be locally free. -/
theorem projectiveBundle_geometricallyConnected {C : Scheme.{u}}
    (F : C.Modules) [F.IsQuasicoherent] [Surjective (projectiveBundle.projection C F)] :
    GeometricallyConnected (projectiveBundle.projection C F) := by
  refine ⟨geometrically_iff_of_isClosedUnderIsomorphisms.mpr fun K _ x => ?_⟩
  let E : QuasicoherentSheaf C := ⟨F, inferInstance⟩
  let G := (QuasicoherentSheaf.pullback x).obj E
  let e : projectiveBundle _ G.obj ≅ pullback (projectiveBundle.projection C F) x :=
    (projectiveBundle.isPullback x E).flip.isoPullback
  obtain ⟨y, _⟩ := (pullback.snd (projectiveBundle.projection C F) x).surjective
    (IsLocalRing.closedPoint K)
  have : Nonempty (projectiveBundle _ G.obj) := ⟨e.inv y⟩
  have := projectiveBundle_irreducible_over_field K G.obj
  exact e.hom.homeomorph.connectedSpace_iff.mp inferInstance

end HodgeAtoms.Stack
