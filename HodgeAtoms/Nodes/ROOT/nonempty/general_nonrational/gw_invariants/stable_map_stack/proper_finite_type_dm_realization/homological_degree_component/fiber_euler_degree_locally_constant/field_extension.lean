module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.homological_degree_component.fiber_euler_degree_pullback
public import Mathlib.AlgebraicGeometry.Morphisms.QuasiCompact
public import Mathlib.AlgebraicGeometry.Morphisms.QuasiSeparated
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.hilbert_locus.hilbert_graph_rigidified_cut_exists_public.fiberEulerDegree
public import Mathlib.Data.FunLike.Fintype
import Mathlib.RingTheory.PicardGroup
import TauCeti.AlgebraicGeometry.Modules.Pullback.Flat

@[expose] public section

open CategoryTheory Limits AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace HodgeAtoms.HilbertGraph

/-- Extending the ground field of a fibre of a quasi-compact quasi-separated morphism preserves its Euler degree. -/
@[blueprint "fiber_euler_degree_field_extension"]
theorem fiberEulerDegree_fieldExtension.{u} {X S Y : Scheme.{u}}
    (p : X ⟶ S) [AlgebraicGeometry.QuasiCompact p]
    [AlgebraicGeometry.QuasiSeparated p] (g : X ⟶ Y) (H : InvertibleSheaf Y)
    {k K : Type u} [Field k] [Field K] (φ : CommRingCat.of k ⟶ CommRingCat.of K)
    (s : Spec (.of k) ⟶ S) :
    fiberEulerDegree p g H K (Spec.map φ ≫ s) = fiberEulerDegree p g H k s := by
  rw [← fiberEulerDegree_pullback p g H K s (Spec.map φ)]
  let F : Scheme.{u} := pullback p s
  let q : F ⟶ Spec (.of k) := pullback.snd p s
  let t := pullback.fst p s ≫ g
  let σ := Spec.map φ
  let _ : Algebra k K := φ.hom.toAlgebra
  let _ : F.Over (Spec (.of k)) := ⟨q⟩
  let _ : (pullback q σ).Over (Spec (.of K)) := ⟨pullback.snd q σ⟩
  have : AlgebraicGeometry.QuasiCompact q :=
    inferInstanceAs (AlgebraicGeometry.QuasiCompact (pullback.snd p s))
  have : AlgebraicGeometry.QuasiSeparated q :=
    inferInstanceAs (AlgebraicGeometry.QuasiSeparated (pullback.snd p s))
  have : CompactSpace F := QuasiCompact.compactSpace_of_compactSpace q
  have : QuasiSeparatedSpace F := quasiSeparatedSpace_of_quasiSeparated q
  let L := (InvertibleSheaf.pullback t).obj H
  have hcomp :
      ((InvertibleSheaf.pullback (pullback.fst q σ ≫ t)).obj H).obj ≅
        ((InvertibleSheaf.pullback (pullback.fst q σ)).obj L).obj := by
    simpa only [L, InvertibleSheaf.pullback_obj_obj, Functor.comp_obj] using
      ((Scheme.Modules.pullbackComp (pullback.fst q σ) t).app H.obj).symm
  exact (InvertibleSheaf.eulerDegree_congr K hcomp).trans
    (InvertibleSheaf.eulerDegree_pullback (IsPullback.of_hasPullback q σ) L)

end HodgeAtoms.HilbertGraph
