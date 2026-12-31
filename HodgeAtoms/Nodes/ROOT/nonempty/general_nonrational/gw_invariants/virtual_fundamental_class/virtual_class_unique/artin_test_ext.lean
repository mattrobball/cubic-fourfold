module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.AlgebraicSpace.Basic
public import Mathlib.AlgebraicGeometry.AlgClosed.Basic
public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
import StacksFrontier.AlgebraicGeometry.Spaces.PointsAndCoverings.GeometricPoints
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.virtual_class_unique.agree_near_etaleAtlas
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.virtual_class_unique.closed_points_cover

public section
namespace HodgeAtoms.Stack
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces

/-- Factor a field point through one affine member of an open cover. -/
theorem geometric_point_affine_open_lift {X : Scheme.{0}} {k : Type} [Field k]
    (i : Spec (.of k) ⟶ X) :
    ∃ (W : Scheme.{0}) (_ : IsAffine W) (w : W ⟶ X) (_ : IsOpenImmersion w)
      (j : Spec (.of k) ⟶ W), j ≫ w = i := by
  obtain ⟨c, y, hy⟩ := X.affineCover.exists_eq (i ⟨⊥, inferInstance⟩)
  let w := X.affineCover.f c
  have hr : Set.range i.base ⊆ Set.range w.base := by
    rintro _ ⟨x, rfl⟩
    rw [Subsingleton.elim x (⟨⊥, inferInstance⟩ : Spec (.of k))]
    exact ⟨y, hy⟩
  exact ⟨_, inferInstance, w, inferInstance, IsOpenImmersion.lift w i hr,
    IsOpenImmersion.lift_fac w i hr⟩

/-- Two maps agreeing at a geometric point lift to the same affine étale chart
on a pointed affine étale neighbourhood, with the same value at the point. -/
theorem affine_etale_common_lift {X : Scheme.{0}} {Z : SchemePresheaf.{0}}
    {k : Type} [Field k] [IsAlgClosed k] (i : Spec (.of k) ⟶ X)
    (hZ : IsAlgebraicSpace Z) (f g : yoneda.obj X ⟶ Z)
    (h : yoneda.map i ≫ f = yoneda.map i ≫ g) :
    ∃ (V : Scheme.{0}) (_ : IsAffine V) (u : yoneda.obj V ⟶ Z)
      (_ : MorphismProperty.presheaf @Etale u)
      (W : Scheme.{0}) (_ : IsAffine W) (w : W ⟶ X) (_ : Etale w)
      (j : Spec (.of k) ⟶ W) (a b : W ⟶ V), j ≫ w = i ∧ j ≫ a = j ≫ b ∧
        yoneda.map a ≫ u = yoneda.map w ≫ f ∧ yoneda.map b ≫ u = yoneda.map w ≫ g := by
  obtain ⟨Y, v, hv⟩ := hZ.exists_etaleAtlas
  let z := yoneda.map i ≫ f
  let R := hv.relativelyRepresentable
  have := hv.etale_snd z
  have := hv.surjective_snd z
  obtain ⟨s, hs⟩ := Stacks.AlgebraicGeometry.Space.exists_section_of_surjective_etale_spec k (R.snd z)
  obtain ⟨V, ha, o, ho, t, ht⟩ := geometric_point_affine_open_lift (s ≫ R.fst' z)
  let u := yoneda.map o ≫ v
  have hu : MorphismProperty.presheaf @Etale u := by
    have : MorphismProperty.IsStableUnderComposition @Etale.{0} :=
      MorphismProperty.IsMultiplicative.toIsStableUnderComposition
    have : (MorphismProperty.presheaf @Etale.{0}).IsStableUnderComposition :=
      MorphismProperty.relative_isStableUnderComposition (F := yoneda) (P := @Etale.{0})
    exact MorphismProperty.comp_mem _ _ _ (MorphismProperty.relative_map (inferInstance : Etale o)) hv.etale
  have et : yoneda.map t ≫ u = z := by
    dsimp only [u]
    rw [← Functor.map_comp_assoc, ht, Functor.map_comp, Category.assoc, (R.isPullback' z).w,
      ← Category.assoc, ← Functor.map_comp, hs, CategoryTheory.Functor.map_id, Category.id_comp]
  let r := hu.rep
  let l := r.lift' t i (show yoneda.map t ≫ u = yoneda.map i ≫ f from et)
  let m := r.lift' t i (show yoneda.map t ≫ u = yoneda.map i ≫ g from et.trans h)
  have hl : l ≫ r.snd f = i := r.lift'_snd _ _ _
  have hm : m ≫ r.snd g = i := r.lift'_snd _ _ _
  have hlf : l ≫ r.fst' f = t := r.lift'_fst _ _ _
  have hmf : m ≫ r.fst' g = t := r.lift'_fst _ _ _
  have : Etale (r.snd f) := hu.property_snd f
  have : Etale (r.snd g) := hu.property_snd g
  let d := pullback.lift l m (hl.trans hm.symm)
  obtain ⟨W, hw, e, he, j, hj⟩ := geometric_point_affine_open_lift d
  let a := e ≫ pullback.fst (r.snd f) (r.snd g)
  let b := e ≫ pullback.snd (r.snd f) (r.snd g)
  have ja : j ≫ a = l := by dsimp only [a, d] at *; rw [← Category.assoc, hj, pullback.lift_fst]
  have jb : j ≫ b = m := by dsimp only [b, d] at *; rw [← Category.assoc, hj, pullback.lift_snd]
  have ab : a ≫ r.snd f = b ≫ r.snd g := by
    dsimp only [a, b]
    rw [Category.assoc, pullback.condition, Category.assoc]
  refine ⟨V, ha, u, hu, W, hw, a ≫ r.snd f, inferInstance, j, a ≫ r.fst' f, b ≫ r.fst' g,
    ?_, ?_, ?_, ?_⟩
  · rw [← Category.assoc, ja, hl]
  · rw [← Category.assoc j a, ← Category.assoc j b, ja, jb, hlf, hmf]
  · rw [Functor.map_comp, Category.assoc, (r.isPullback' f).w, yoneda.map_comp a (r.snd f), Category.assoc]
  · rw [ab, Functor.map_comp, Category.assoc, (r.isPullback' g).w, yoneda.map_comp b (r.snd g), Category.assoc]


/-- Nilpotent thickenings of rational points detect maps to algebraic spaces
from schemes locally of finite type over an algebraically closed field. -/
theorem algebraicSpace_nilpotent_test_ext {X : Scheme.{0}} {Z : SchemePresheaf.{0}}
    {k : Type} [Field k] [IsAlgClosed k] (p : X ⟶ Spec (.of k)) [LocallyOfFiniteType p]
    (hZ : IsAlgebraicSpace Z) (f g : yoneda.obj X ⟶ Z)
    (h : ∀ (D : Scheme.{0}) (j : Spec (.of k) ⟶ D) [IsClosedImmersion j], IsNilpotent j.ker →
      ∀ (d : D ⟶ X), j ≫ d ≫ p = 𝟙 _ → yoneda.map d ≫ f = yoneda.map d ≫ g) :
    f = g := by
  apply etale_local_eq_of_closed_points p hZ f g
  intro i hi
  have hi' := h _ (𝟙 _) (by exact ⟨1, by simp⟩) i (by simpa using hi)
  obtain ⟨V, hV, u, hu, W, hW, w, hw, j, a, b, hj, hab, ea, eb⟩ :=
    affine_etale_common_lift i hZ f g hi'
  have hjp : j ≫ w ≫ p = 𝟙 _ := by rw [← Category.assoc, hj, hi]
  have : IsClosedImmersion j := Scheme.Hom.isClosedImmersion_of_comp_eq_id j hjp
  have : IsLocallyNoetherian W := LocallyOfFiniteType.isLocallyNoetherian (w ≫ p)
  have tests : ∀ (D : Scheme.{0}) (l : Spec (.of k) ⟶ D) [IsClosedImmersion l], IsNilpotent l.ker →
      ∀ (d : D ⟶ W), l ≫ d = j → yoneda.map (d ≫ a) ≫ u = yoneda.map (d ≫ b) ≫ u := by
    intro D l hl hn d hd
    have t := h D l hn (d ≫ w) (by rw [Category.assoc, ← Category.assoc l d, hd, hjp])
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
