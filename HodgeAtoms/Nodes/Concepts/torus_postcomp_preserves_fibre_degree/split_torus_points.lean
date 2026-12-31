module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.torus_reparametrizations
public import Other.AlgebraicGeometry.ComplexPoint.Basic
public import Mathlib.Topology.Connected.PathConnected
import HodgeAtoms.Nodes.«def».stack_layer.split_torus_over_spec_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.homological_degree_substack.smooth_integral_complex_points_connected
import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.Manifold
import TauCeti.Algebra.AlgebraicGroup.SplitTorus.Reductive.Over
import TauCeti.Algebra.MonoidAlgebra.IntegrallyClosed

public section

open CategoryTheory AlgebraicGeometry

namespace HodgeAtoms

/-- The complex points of a split torus over `Spec ℂ`, with their analytic topology, form a path
connected space. -/
@[blueprint "split_torus_complex_points_path_connected"]
theorem splitTorus_complexPoints_pathConnectedSpace
    (T : Grp (Over (Spec (CommRingCat.of ℂ)))) (hT : IsSplitTorusOver T) :
    PathConnectedSpace (complexAnalytification.obj T.X) := by
  obtain ⟨ι, hι, ⟨e⟩⟩ := hT
  let X : Over (Spec (CommRingCat.of ℂ)) := (TauCeti.SplitTorus.groupScheme ℂ ι).X
  have hX : X.left = Spec (CommRingCat.of
      (MonoidAlgebra ℂ (TauCeti.SplitTorus.characterGroup ι))) :=
    TauCeti.DiagonalizableGroup.groupScheme_X_left ℂ (TauCeti.SplitTorus.characterGroup ι)
  have : IsDomain (CommRingCat.of
      (MonoidAlgebra ℂ (TauCeti.SplitTorus.characterGroup ι))) :=
    inferInstanceAs (IsDomain (MonoidAlgebra ℂ (Multiplicative (ι →₀ ℤ))))
  have hInt : IsIntegral X.left := by
    rw [hX]
    infer_instance
  have hSm : Smooth X.hom := by
    change Smooth (TauCeti.SplitTorus.groupScheme ℂ ι).X.hom
    rw [TauCeti.SplitTorus.groupScheme, TauCeti.DiagonalizableGroup.groupScheme_def]
    have := TauCeti.SplitTorus.algebraSmooth_coordinateRing ℂ ι
    change Smooth (Spec.map (CommRingCat.ofHom (algebraMap ℂ
      (TauCeti.DiagonalizableGroup.coordinateRing ℂ
        (TauCeti.SplitTorus.characterGroup ι)).obj)))
    exact (HasRingHomProperty.Spec_iff (P := @Smooth)).mpr (RingHom.smooth_algebraMap.mpr this)
  have hQc : QuasiCompact X.hom := by
    change QuasiCompact (TauCeti.SplitTorus.groupScheme ℂ ι).X.hom
    infer_instance
  have hConn : ConnectedSpace (complexAnalytification.obj X) :=
    (smoothIntegralComplexPointsConnected X).2
  have hLoc : LocallyPathConnectedSpace (complexAnalytification.obj X) := by
    change LocallyPathConnectedSpace (ComplexPoint X)
    exact ComplexPoint.locallyPathConnectedSpace X
  have hPath : PathConnectedSpace (complexAnalytification.obj X) :=
    PathConnectedSpace.of_locallyPathConnectedSpace
  let i : X ≅ T.X := (Grp.forget _).mapIso (e ≪≫ splitTorusOverSpecIso ℂ ι).symm
  have hs : Function.Surjective (complexAnalytification.map i.hom) :=
    (TopCat.homeoOfIso (complexAnalytification.mapIso i)).surjective
  exact hs.pathConnectedSpace (complexAnalytification.map i.hom).hom.continuous

end HodgeAtoms
