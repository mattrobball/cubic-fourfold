module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.LineBundle.Pullback
import TauCeti.AlgebraicGeometry.Pullback.Carrier
import StacksFrontier.AlgebraicGeometry.Modules.PullbackVanishing
import StacksFrontier.AlgebraicGeometry.ProjRepresentsF1.ZeroNotInvertible
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.bihomogeneous_hilbert_representable.euler

public section

open CategoryTheory Limits AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- A morphism to a line bundle cannot become both zero and invertible at a point. -/
theorem disjoint_of_zero_isIso_pullbacks {X S T : Scheme.{u}} {M : X.Modules}
    (L : InvertibleSheaf X) (a : M ⟶ L.obj) (s : S ⟶ X) (t : T ⟶ X)
    (hs : (Scheme.Modules.pullback s).map a = 0)
    (ht : IsIso ((Scheme.Modules.pullback t).map a)) :
    Disjoint (Set.range s) (Set.range t) := by
  let W := pullback s t
  let x : W ⟶ X := pullback.snd s t ≫ t
  have hv : (Scheme.Modules.pullback x).map a = 0 := by
    let H (f : W ⟶ X) : Prop := (Scheme.Modules.pullback f).map a = 0
    have h : H (pullback.fst s t ≫ s) :=
      Stacks.AlgebraicGeometry.Scheme.Modules.pullback_map_eq_zero_of_comp (pullback.fst s t) s a hs
    exact (congrArg H (pullback.condition (f := s) (g := t))).mp h
  have : IsIso ((Scheme.Modules.pullback x).map a) := by
    have h := (Scheme.Modules.pullbackComp (pullback.snd s t) t).hom.naturality a
    rw [Functor.comp_map] at h
    exact IsIso.of_isIso_fac_left h.symm
  have hz : IsZero ((Scheme.Modules.pullback x).obj L.obj) := by
    rw [IsZero.iff_id_eq_zero, ← cancel_epi ((Scheme.Modules.pullback x).map a),
      Category.comp_id, comp_zero]
    exact hv
  rw [← InvertibleSheaf.pullback_obj_obj] at hz
  have he : IsEmpty W := Stacks.AlgebraicGeometry.ProjRepresentsF1.isEmpty_of_isZero_of_isInvertible
    W _ (HodgeAtoms.BihomogeneousHilbert.stacksIsInvertibleInvertibleSheafObj W
      ((InvertibleSheaf.pullback x).obj L)) hz
  apply Set.disjoint_left.mpr
  rintro _ ⟨b, rfl⟩ hb
  have hm : b ∈ Set.range (pullback.fst s t) := by
    rw [Scheme.Pullback.range_fst_of_isPullback (IsPullback.of_hasPullback s t)]
    exact hb
  exact he.false hm.choose

end HodgeAtoms.Stack
