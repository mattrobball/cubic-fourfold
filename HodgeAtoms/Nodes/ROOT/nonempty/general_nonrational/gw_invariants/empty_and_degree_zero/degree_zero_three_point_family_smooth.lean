module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.genus_zero
public import TauCeti.AlgebraicGeometry.Curves.PointedPrestable.DualGraph
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.empty_and_degree_zero.three_point_genus_zero_stable_no_edges
import HodgeAtoms.Nodes.«def».stack_layer.genus_zero.pullback
import Mathlib.AlgebraicGeometry.Morphisms.SmoothFiber
import Mathlib.AlgebraicGeometry.Morphisms.LocalFlatDescent

public section

open CategoryTheory AlgebraicGeometry Limits
open TauCeti.AlgebraicGeometry

namespace HodgeAtoms

universe u

/-- A genus-zero three-pointed prestable family over an arbitrary base whose geometric
fibres have stable dual graphs is smooth over the base. -/
@[blueprint "degree_zero_three_point_family_smooth"]
theorem degreeZero_threePoint_family_smooth {S : Scheme.{u}}
    (C : PointedPrestableFamily S 3)
    (hGenus : Stack.GenusZero C.toBase)
    (hStable : ∀ (Ω : Type u) [Field Ω] [IsAlgClosed Ω] (x : Spec (.of Ω) ⟶ S),
      (C.pullback x).dualGraph.IsStable) :
    Smooth C.toBase := by
  apply Smooth.of_smooth_fiberToSpecResidueField
  intro y
  -- An algebraic closure of the residue field at `y`, as a geometric point.
  let e : Spec (.of (AlgebraicClosure ↥(S.residueField y))) ⟶
      Spec (S.residueField y) :=
    Spec.map (CommRingCat.ofHom (algebraMap ↥(S.residueField y) _))
  let r : Spec (S.residueField y) ⟶ S := S.fromSpecResidueField y
  let xΩ : Spec (.of (AlgebraicClosure ↥(S.residueField y))) ⟶ S := e ≫ r
  -- The geometric fibre over the algebraic closure is smooth, by the no-edges
  -- lemma over an algebraically closed field.
  have hGgenus : Stack.GenusZero (C.pullback xΩ).toBase :=
    Stack.GenusZero.of_isPullback
      (IsPullback.of_hasPullback C.toBase xΩ) hGenus
  have hsmoothG : Smooth (C.pullback xΩ).toBase :=
    Scheme.Hom.smoothLocus_eq_top_iff.mp
      (threePointGenusZeroStable_noEdges _ (C.pullback xΩ) hGgenus
        (hStable _ xΩ)).2
  haveI hsmoothSnd : Smooth (pullback.snd C.toBase xΩ) := hsmoothG
  -- Descend smoothness along `e : Spec Ω ⟶ Spec κ(y)`, which is flat, surjective
  -- and quasi-compact.
  have heFlat : Flat e := by infer_instance
  have heSurj : Surjective e := by infer_instance
  have heQC : QuasiCompact e := by infer_instance
  refine MorphismProperty.of_pullback_snd_of_descendsAlong
    (P := @Smooth) (Q := @Surjective ⊓ @Flat ⊓ @QuasiCompact) (g := e)
    ⟨⟨heSurj, heFlat⟩, heQC⟩ ?_
  -- The base change of the residue-field fibre along `e` is the geometric fibre:
  -- pullback pasting identifies the two squares.
  have hpaste := (IsPullback.of_hasPullback (C.toBase.fiberToSpecResidueField y) e).paste_horiz
    (IsPullback.of_hasPullback C.toBase r)
  rw [← hpaste.isoPullback_hom_snd]
  exact smooth_comp _ _

end HodgeAtoms
