module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.AlgebraicSpace.Basic
public import Mathlib.AlgebraicGeometry.AlgClosed.Basic
public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
import StacksFrontier.AlgebraicGeometry.Spaces.PointsAndCoverings.GeometricPoints
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.virtual_class_unique.agree_near_etaleAtlas
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.virtual_class_unique.closed_points_cover

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.virtual_class_unique.artin_test_ext

public section
namespace HodgeAtoms.Stack
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces

theorem nilpotent_test_near {X : Scheme.{0}} {Z : SchemePresheaf.{0}}
    {k : Type} [Field k] [IsAlgClosed k] (p : X ⟶ Spec (.of k)) [LocallyOfFiniteType p]
    (hZ : IsAlgebraicSpace Z) (f g : yoneda.obj X ⟶ Z)
    (i : Spec (.of k) ⟶ X) (hi : i ≫ p = 𝟙 _)
    (h : ∀ (D : Scheme.{0}) (l : Spec (.of k) ⟶ D) [IsClosedImmersion l], IsNilpotent l.ker →
      ∀ (d : D ⟶ X), l ≫ d = i → yoneda.map d ≫ f = yoneda.map d ≫ g) :
    ∃ (W : Scheme.{0}) (w : W ⟶ X), Etale w ∧
      (∃ t : Spec (.of k) ⟶ W, t ≫ w = i) ∧ yoneda.map w ≫ f = yoneda.map w ≫ g := by
  have hi' := h _ (𝟙 _) (by exact ⟨1, by simp⟩) i (Category.id_comp i)
  obtain ⟨V, hV, u, hu, W, hW, w, hw, j, a, b, hj, hab, ea, eb⟩ :=
    affine_etale_common_lift i hZ f g hi'
  have hjp : j ≫ w ≫ p = 𝟙 _ := by rw [← Category.assoc, hj, hi]
  have : IsClosedImmersion j := Scheme.Hom.isClosedImmersion_of_comp_eq_id j hjp
  have : IsLocallyNoetherian W := LocallyOfFiniteType.isLocallyNoetherian (w ≫ p)
  have tests : ∀ (D : Scheme.{0}) (l : Spec (.of k) ⟶ D) [IsClosedImmersion l], IsNilpotent l.ker →
      ∀ (d : D ⟶ W), l ≫ d = j → yoneda.map (d ≫ a) ≫ u = yoneda.map (d ≫ b) ≫ u := by
    intro D l hl hn d hd
    have t := h D l hn (d ≫ w) (by rw [← Category.assoc, hd, hj])
    rw [yoneda.map_comp d w, Category.assoc, Category.assoc] at t
    rw [yoneda.map_comp d a, yoneda.map_comp d b, Category.assoc, Category.assoc, ea, eb, t]
  obtain ⟨U, hU, he⟩ := agree_near_etaleAtlas u hu a b j hab tests
  have hr : Set.range j.base ⊆ Set.range U.ι.base := by
    rw [U.range_ι]
    rintro _ ⟨x, rfl⟩
    change x ∈ j ⁻¹ᵁ U
    rw [hU]
    trivial
  refine ⟨_, U.ι ≫ w, inferInstance, ⟨IsOpenImmersion.lift U.ι j hr, ?_⟩, ?_⟩
  · rw [← Category.assoc, IsOpenImmersion.lift_fac, hj]
  · rw [yoneda.map_comp U.ι w, Category.assoc, Category.assoc, ← ea, ← eb,
      ← yoneda.map_comp_assoc, ← yoneda.map_comp_assoc, he]


end HodgeAtoms.Stack
