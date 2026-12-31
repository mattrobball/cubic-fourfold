module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.Modules.Biprod
public import TauCeti.AlgebraicGeometry.LineBundle.Pullback
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Biproducts
import TauCeti.AlgebraicGeometry.Pullback.Carrier
import StacksFrontier.AlgebraicGeometry.Modules.PullbackVanishing
import StacksFrontier.AlgebraicGeometry.ProjRepresentsF1.ZeroNotInvertible
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.bihomogeneous_hilbert_representable.euler

public section

open CategoryTheory Limits AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- The two summands generating a line quotient cannot vanish at the same point. -/
theorem disjoint_of_biprod_quotient {X Y S T : Scheme.{u}} (p : Y ⟶ X)
    {A B M : X.Modules} (q : A ⊞ B ⟶ M) [Epi q]
    (L : InvertibleSheaf Y) (u : (Scheme.Modules.pullback p).obj M ⟶ L.obj) [Epi u]
    (s : S ⟶ Y) (t : T ⟶ Y)
    (hs : (Scheme.Modules.pullback s).map
      ((Scheme.Modules.pullback p).map (biprod.inl ≫ q) ≫ u) = 0)
    (ht : (Scheme.Modules.pullback t).map
      ((Scheme.Modules.pullback p).map (biprod.inr ≫ q) ≫ u) = 0) :
    Disjoint (Set.range s) (Set.range t) := by
  let W := pullback s t
  let x : W ⟶ Y := pullback.fst s t ≫ s
  let F := Scheme.Modules.pullback p ⋙ Scheme.Modules.pullback x
  have : (Scheme.Modules.pullback p).IsLeftAdjoint :=
    ⟨_, ⟨Scheme.Modules.pullbackPushforwardAdjunction p⟩⟩
  have : (Scheme.Modules.pullback x).IsLeftAdjoint :=
    ⟨_, ⟨Scheme.Modules.pullbackPushforwardAdjunction x⟩⟩
  have : F.IsLeftAdjoint := Functor.isLeftAdjoint_comp _ _
  have : PreservesBinaryBiproducts F :=
    preservesBinaryBiproducts_of_preservesBinaryCoproducts F
  let v := F.map q ≫ (Scheme.Modules.pullback x).map u
  have : Epi v := epi_comp _ _
  have hl : F.map biprod.inl ≫ v = 0 := by
    dsimp only [v]
    rw [← Category.assoc, ← F.map_comp, Functor.comp_map, ← Functor.map_comp]
    exact Stacks.AlgebraicGeometry.Scheme.Modules.pullback_map_eq_zero_of_comp
      (pullback.fst s t) s _ hs
  have hr : F.map biprod.inr ≫ v = 0 := by
    dsimp only [v]
    rw [← Category.assoc, ← F.map_comp, Functor.comp_map, ← Functor.map_comp]
    change (Scheme.Modules.pullback (pullback.fst s t ≫ s)).map _ = 0
    rw [pullback.condition]
    exact Stacks.AlgebraicGeometry.Scheme.Modules.pullback_map_eq_zero_of_comp
      (pullback.snd s t) t _ ht
  have hv : v = 0 := by
    rw [← cancel_epi (F.mapBiprod A B).inv, comp_zero, Functor.mapBiprod_inv]
    apply biprod.hom_ext'
    · rw [← Category.assoc, biprod.inl_desc, hl, comp_zero]
    · rw [← Category.assoc, biprod.inr_desc, hr, comp_zero]
  have hz : IsZero ((Scheme.Modules.pullback x).obj L.obj) := by
    rw [IsZero.iff_id_eq_zero, ← cancel_epi v, Category.comp_id, comp_zero]
    exact hv
  rw [← InvertibleSheaf.pullback_obj_obj] at hz
  have he : IsEmpty W := Stacks.AlgebraicGeometry.ProjRepresentsF1.isEmpty_of_isZero_of_isInvertible
    W _ (HodgeAtoms.BihomogeneousHilbert.stacksIsInvertibleInvertibleSheafObj W
      ((InvertibleSheaf.pullback x).obj L)) hz
  apply Set.disjoint_left.mpr
  rintro _ ⟨a, rfl⟩ ha
  have hm : a ∈ Set.range (pullback.fst s t) := by
    rw [Scheme.Pullback.range_fst_of_isPullback (IsPullback.of_hasPullback s t)]
    exact ha
  exact he.false hm.choose

end HodgeAtoms.Stack
