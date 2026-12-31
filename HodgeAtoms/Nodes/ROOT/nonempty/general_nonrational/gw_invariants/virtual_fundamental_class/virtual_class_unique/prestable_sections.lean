module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.AlgebraicSpace.Basic
public import TauCeti.AlgebraicGeometry.Curves.Prestable
public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
import StacksFrontier.AlgebraicGeometry.Thickenings.BaseChange
import TauCeti.AlgebraicGeometry.Morphisms.Thickening
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.stable_map_groupoid.nodal_families.child1
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.virtual_class_unique.artin_test_ext
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.virtual_class_unique.reduced_constant
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.virtual_class_unique.projection_cell_artin_constant

public section
namespace HodgeAtoms.Stack
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces

/-- Compare the two sections over a nilpotent thickening of a geometric point. -/
theorem prestable_nilpotent_sections_eq {X S : Scheme.{0}} {Z : SchemePresheaf.{0}}
    {k : Type} [Field k] [IsAlgClosed k] (p : S ⟶ Spec (.of k))
    (f : X ⟶ S) [PrestableFamily f] (hZ : IsAlgebraicSpace Z)
    (q : Z ⟶ yoneda.obj (Spec (.of k))) (z : yoneda.obj X ⟶ Z)
    (hz : z ≫ q = yoneda.map (f ≫ p))
    (hp : ∀ (L : Type) [Field L] [IsAlgClosed L] (x y : Spec (.of L) ⟶ X),
      x ≫ f = y ≫ f → yoneda.map x ≫ z = yoneda.map y ≫ z)
    (a b : S ⟶ X) (ha : a ≫ f = 𝟙 _) (hb : b ≫ f = 𝟙 _)
    (i : Spec (.of k) ⟶ S) [IsClosedImmersion i] (hi : IsNilpotent i.ker)
    (hip : i ≫ p = 𝟙 _) : yoneda.map a ≫ z = yoneda.map b ≫ z := by
  let j := pullback.fst f i
  let t := pullback.snd f i
  have hj : IsNilpotent j.ker := by
    obtain ⟨n, hn⟩ := hi
    exact ⟨n, Stacks.Thickenings.ker_pow_eq_bot_of_isPullback
      (IsPullback.of_hasPullback f i) inferInstance (n := n) hn⟩
  have := isThickening_of_isNilpotent_ker j hj
  have : IsReduced (pullback f i) :=
    Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.stable_map_groupoid.nodal_families.prestableFamily_geometricFiber_isReduced f k i
  have e : j ≫ f = t ≫ i := pullback.condition
  refine projection_cell_artin_constant f j hj hZ z t (yoneda.map (i ≫ a) ≫ z) ?_ a b ha hb
  apply algebraicSpace_reduced_constant t hZ q
  · rw [Category.assoc, hz, ← yoneda.map_comp, Category.assoc, ← Category.assoc a,
      ha, Category.id_comp, hip, CategoryTheory.Functor.map_id]
  · rw [Category.assoc, hz, ← yoneda.map_comp, ← Category.assoc j, e,
      Category.assoc, hip, Category.comp_id]
  · intro L hL hL' d
    rw [← yoneda.map_comp_assoc, ← yoneda.map_comp_assoc]
    apply hp
    rw [Category.assoc d, e, Category.assoc (d ≫ t), Category.assoc i, ha,
      Category.comp_id, Category.assoc]

/-- A map from a prestable family locally of finite type over an algebraically
closed field that is constant on geometric fibres agrees on sections. -/
theorem prestable_sections_of_geometric_eq {X S : Scheme.{0}} {Z : SchemePresheaf.{0}}
    {k : Type} [Field k] [IsAlgClosed k] (p : S ⟶ Spec (.of k)) [LocallyOfFiniteType p]
    (f : X ⟶ S) [PrestableFamily f] (hZ : IsAlgebraicSpace Z)
    (q : Z ⟶ yoneda.obj (Spec (.of k))) (z : yoneda.obj X ⟶ Z)
    (hz : z ≫ q = yoneda.map (f ≫ p))
    (hp : ∀ (L : Type) [Field L] [IsAlgClosed L] (x y : Spec (.of L) ⟶ X),
      x ≫ f = y ≫ f → yoneda.map x ≫ z = yoneda.map y ≫ z)
    (a b : S ⟶ X) (ha : a ≫ f = 𝟙 _) (hb : b ≫ f = 𝟙 _) :
    yoneda.map a ≫ z = yoneda.map b ≫ z := by
  apply algebraicSpace_nilpotent_test_ext p hZ
  intro D j hj hn d hd
  let A := pullback.lift (d ≫ a) (𝟙 D) (show (d ≫ a) ≫ f = 𝟙 D ≫ d by simp [ha])
  let B := pullback.lift (d ≫ b) (𝟙 D) (show (d ≫ b) ≫ f = 𝟙 D ≫ d by simp [hb])
  have e : yoneda.map A ≫ yoneda.map (pullback.fst f d) ≫ z =
      yoneda.map B ≫ yoneda.map (pullback.fst f d) ≫ z := by
    refine prestable_nilpotent_sections_eq (d ≫ p) (pullback.snd f d) hZ q _ ?_ ?_
      A B (pullback.lift_snd _ _ _) (pullback.lift_snd _ _ _) j hn hd
    · rw [Category.assoc, hz, ← yoneda.map_comp, ← Category.assoc, pullback.condition, Category.assoc]
    · intro L hL hL' x y h
      rw [← yoneda.map_comp_assoc, ← yoneda.map_comp_assoc]
      apply hp
      rw [Category.assoc, Category.assoc, pullback.condition, ← Category.assoc, h, Category.assoc]
  dsimp only [A, B] at e
  rwa [← yoneda.map_comp_assoc, ← yoneda.map_comp_assoc, pullback.lift_fst,
    pullback.lift_fst, yoneda.map_comp_assoc, yoneda.map_comp_assoc] at e

/-- Constancy on geometric fibres implies equality on arbitrary pairs
of test points over the same base map. -/
theorem prestable_geometric_pair_eq {X S : Scheme.{0}} {Z : SchemePresheaf.{0}}
    {k : Type} [Field k] [IsAlgClosed k] (p : S ⟶ Spec (.of k)) [LocallyOfFiniteType p]
    (f : X ⟶ S) [PrestableFamily f] (hZ : IsAlgebraicSpace Z)
    (q : Z ⟶ yoneda.obj (Spec (.of k))) (z : yoneda.obj X ⟶ Z)
    (hz : z ≫ q = yoneda.map (f ≫ p))
    (hp : ∀ (L : Type) [Field L] [IsAlgClosed L] (x y : Spec (.of L) ⟶ X),
      x ≫ f = y ≫ f → yoneda.map x ≫ z = yoneda.map y ≫ z)
    {T : Scheme.{0}} (a b : T ⟶ X) (hab : a ≫ f = b ≫ f) :
    yoneda.map a ≫ z = yoneda.map b ≫ z := by
  let l := pullback.fst f f
  let r := pullback.snd f f
  let d := l ≫ f
  have h : r ≫ f = d := pullback.condition.symm
  let A := pullback.lift l (𝟙 _) (show l ≫ f = 𝟙 _ ≫ d from (Category.id_comp d).symm)
  let B := pullback.lift r (𝟙 _) (show r ≫ f = 𝟙 _ ≫ d from h.trans (Category.id_comp d).symm)
  have e : yoneda.map A ≫ yoneda.map (pullback.fst f d) ≫ z =
      yoneda.map B ≫ yoneda.map (pullback.fst f d) ≫ z := by
    refine prestable_sections_of_geometric_eq (d ≫ p) (pullback.snd f d) hZ q _ ?_ ?_
      A B (pullback.lift_snd _ _ _) (pullback.lift_snd _ _ _)
    · rw [Category.assoc, hz, ← yoneda.map_comp, ← Category.assoc, pullback.condition, Category.assoc]
    · intro L hL hL' x y he
      rw [← yoneda.map_comp_assoc, ← yoneda.map_comp_assoc]
      apply hp
      rw [Category.assoc, Category.assoc, pullback.condition, ← Category.assoc, he, Category.assoc]
  dsimp only [A, B] at e
  rw [← yoneda.map_comp_assoc, ← yoneda.map_comp_assoc, pullback.lift_fst, pullback.lift_fst] at e
  have eq := congrArg (yoneda.map (pullback.lift a b hab) ≫ ·) e
  dsimp only [l, r] at eq
  rwa [← yoneda.map_comp_assoc, ← yoneda.map_comp_assoc, pullback.lift_fst, pullback.lift_snd] at eq

end HodgeAtoms.Stack
