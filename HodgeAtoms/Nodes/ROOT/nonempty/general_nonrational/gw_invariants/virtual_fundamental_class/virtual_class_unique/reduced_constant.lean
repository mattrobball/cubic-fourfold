module

import StacksFrontier.AlgebraicGeometry.Spaces.ReducedClosedSubspace
import TauCeti.AlgebraicGeometry.Morphisms.Separated
import TauCeti.AlgebraicGeometry.Morphisms.LocallyQuasiFinite
public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.AlgebraicSpace.Basic
public import Mathlib.AlgebraicGeometry.AlgClosed.Basic
public import Mathlib.AlgebraicGeometry.Noetherian
import TauCeti.AlgebraicGeometry.RationalPoint.Geometric
import StacksFrontier.Topology.Sober.SpecializationStableNeighborhood
import StacksFrontier.AlgebraicGeometry.Morphisms.Misc.ClosedImmersionReducedLift
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.virtual_class_unique.artin_test_ext
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.virtual_class_unique.closed_points_cover

public section
namespace HodgeAtoms.Stack
open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces

/-- A map from a reduced Noetherian scheme taking only closed values is
constant near a given section, relative to the field. -/
theorem reduced_map_constant_near_point {W V : Scheme.{0}} {k : Type} [Field k]
    [IsReduced W] [TopologicalSpace.NoetherianSpace W] [IsAffine V]
    (p : V ⟶ Spec (.of k)) (a : W ⟶ V) (j : Spec (.of k) ⟶ W)
    (hj : j ≫ a ≫ p = 𝟙 _) (hc : ∀ x, IsClosed ({a x} : Set V)) :
    ∃ U : W.Opens, j ⁻¹ᵁ U = ⊤ ∧ U.ι ≫ a = U.ι ≫ (a ≫ p) ≫ (j ≫ a) := by
  let v := j ≫ a
  have hv : v ≫ p = 𝟙 _ := (Category.assoc j a p).trans hj
  have : IsClosedImmersion v := Scheme.Hom.isClosedImmersion_of_comp_eq_id v hv
  have hcl : IsClosed (Set.range v) := v.isClosedEmbedding.isClosed_range
  have he {x y : W} (h : x ⤳ y) : a y = a x :=
    (hc x).closure_subset_iff.mpr (Set.Subset.refl _) (h.map a.continuous).mem_closure
  have hop : IsOpen (a ⁻¹' Set.range v) := by
    refine Stacks.StableUnderSpecialization.isOpen_of_stableUnderGeneralization
      (hcl.preimage a.continuous).stableUnderSpecialization ?_
      TopologicalSpace.NoetherianSpace.finite_irreducibleComponents
    intro y x h hy
    change a y ∈ Set.range v at hy
    change a x ∈ Set.range v
    rwa [← he h]
  let U : W.Opens := ⟨_, hop⟩
  refine ⟨U, ?_, ?_⟩
  · apply top_unique
    intro x _
    exact ⟨x, rfl⟩
  · have hr : Set.range (U.ι ≫ a) ⊆ Set.range v := by
      rintro _ ⟨x, rfl⟩
      exact x.property
    let l := Stacks.AlgebraicGeometry.IsClosedImmersion.liftOfReduced v (U.ι ≫ a) hr
    have hl : l ≫ v = U.ι ≫ a :=
      Stacks.AlgebraicGeometry.IsClosedImmersion.liftOfReduced_fac _ _ _
    have hl' : U.ι ≫ a ≫ p = l := by
      rw [← Category.assoc, ← hl, Category.assoc, hv, Category.comp_id]
    exact hl.symm.trans ((congrArg (· ≫ v) hl'.symm).trans (Category.assoc U.ι (a ≫ p) v))

/-- The values of an affine étale lift of a geometrically constant map
are closed, since the chart fibre is étale over the ground field. -/
theorem affine_etale_chart_closed_values {W V : Scheme.{0}} {Z : SchemePresheaf.{0}}
    {k : Type} [Field k] [IsAlgClosed k] [IsAffine V]
    (u : yoneda.obj V ⟶ Z) (hu : MorphismProperty.presheaf @Etale u)
    (z : yoneda.obj (Spec (.of k)) ⟶ Z) (q : Z ⟶ yoneda.obj (Spec (.of k)))
    (hz : z ≫ q = 𝟙 _) (a : W ⟶ V) (p : W ⟶ Spec (.of k))
    (h : ∀ (L : Type) [Field L] [IsAlgClosed L] (d : Spec (.of L) ⟶ W),
      yoneda.map (d ≫ a) ≫ u = yoneda.map (d ≫ p) ≫ z) :
    ∀ x, IsClosed ({a x} : Set V) := by
  intro x
  let K := W.residueField x
  let L := AlgebraicClosure K
  let d := Spec.map (CommRingCat.ofHom (algebraMap K L)) ≫ W.fromSpecResidueField x
  let r := hu.rep
  let l := r.lift' (d ≫ a) (d ≫ p) (h L d)
  have hl : l ≫ r.fst' z = d ≫ a := r.lift'_fst _ _ _
  have : Etale (r.snd z) := hu.property_snd z
  let y := IsLocalRing.closedPoint L
  obtain ⟨s, hs, hsy⟩ := Scheme.Hom.exists_comp_eq_and_apply_eq_of_isAlgClosed
    (Ω := k) (r.snd z) (l y)
  let b := s ≫ r.fst' z
  let t := yoneda.preimage (u ≫ q)
  have hb : b ≫ t = 𝟙 _ := by
    apply yoneda.map_injective
    dsimp only [b, t]
    rw [yoneda.map_comp, yoneda.map_preimage, yoneda.map_comp, Category.assoc,
      ← Category.assoc (yoneda.map (r.fst' z)), (r.isPullback' z).w, Category.assoc,
      hz, Category.comp_id, ← yoneda.map_comp, hs]
    rw [show CommRingCat.ofHom (algebraMap k k) = 𝟙 (CommRingCat.of k) by rfl, Spec.map_id]
  have : IsClosedImmersion b := Scheme.Hom.isClosedImmersion_of_comp_eq_id b hb
  have he : Set.range b = {a x} := by
    apply Set.range_eq_singleton
    intro y₀

    dsimp only [b]
    rw [Scheme.Hom.comp_apply, hsy]
    change (l ≫ r.fst' z) y = _
    rw [hl]
    exact congrArg a (W.fromSpecResidueField_apply x _)
  exact he ▸ b.isClosedEmbedding.isClosed_range

/-- A morphism from a reduced scheme locally of finite type over an algebraically
closed field to an algebraic space over the field is constant if it is so on
all geometric points, including those over larger algebraically closed fields. -/
theorem algebraicSpace_reduced_constant {X : Scheme.{0}} {Z : SchemePresheaf.{0}}
    {k : Type} [Field k] [IsAlgClosed k] (p : X ⟶ Spec (.of k))
    [LocallyOfFiniteType p] [IsReduced X] (hZ : IsAlgebraicSpace Z)
    (q : Z ⟶ yoneda.obj (Spec (.of k))) (z : yoneda.obj (Spec (.of k)) ⟶ Z)
    (hz : z ≫ q = 𝟙 _) (f : yoneda.obj X ⟶ Z) (hf : f ≫ q = yoneda.map p)
    (h : ∀ (L : Type) [Field L] [IsAlgClosed L] (d : Spec (.of L) ⟶ X),
      yoneda.map d ≫ f = yoneda.map (d ≫ p) ≫ z) :
    f = yoneda.map p ≫ z := by
  apply etale_local_eq_of_closed_points p hZ
  intro i hi
  obtain ⟨V, hV, u, hu, W, hW, w, hw, j, a, b, hj, _, ea, _⟩ :=
    affine_etale_common_lift i hZ f (yoneda.map p ≫ z)
      (by rw [h k i, yoneda.map_comp, Category.assoc])
  have hc : ∀ x, IsClosed ({a x} : Set V) := by
    apply affine_etale_chart_closed_values u hu z q hz a (w ≫ p)
    intro L hL hL' d
    rw [yoneda.map_comp d a, Category.assoc, ea, ← yoneda.map_comp_assoc,
      h L (d ≫ w), Category.assoc d w p]
  let t := yoneda.preimage (u ≫ q)
  have at' : a ≫ t = w ≫ p := by
    apply yoneda.map_injective
    dsimp only [t]
    rw [yoneda.map_comp a, yoneda.map_preimage, ← Category.assoc, ea,
      Category.assoc, hf, yoneda.map_comp]
  have hjt : j ≫ a ≫ t = 𝟙 _ := by rw [at', ← Category.assoc, hj, hi]
  have : IsReduced W := Stacks.AlgebraicGeometry.isReduced_of_etale w
  have : IsLocallyNoetherian W := LocallyOfFiniteType.isLocallyNoetherian (w ≫ p)
  have : TopologicalSpace.NoetherianSpace W := by
    have : IsNoetherianRing Γ(W, ⊤) := IsLocallyNoetherian.component_noetherian ⟨⊤, isAffineOpen_top W⟩
    exact noetherianSpace_of_isAffine
  obtain ⟨U, hU, he⟩ := reduced_map_constant_near_point t a j hjt hc
  have hr : Set.range j.base ⊆ Set.range U.ι.base := by
    rw [U.range_ι]
    rintro _ ⟨x, rfl⟩
    change x ∈ j ⁻¹ᵁ U
    rw [hU]
    trivial
  have e : yoneda.map (j ≫ a) ≫ u = z := by
    rw [yoneda.map_comp, Category.assoc, ea, ← yoneda.map_comp_assoc, hj, h k i, hi,
      CategoryTheory.Functor.map_id, Category.id_comp]
  refine ⟨_, U.ι ≫ w, inferInstance, ⟨IsOpenImmersion.lift U.ι j hr, ?_⟩, ?_⟩
  · rw [← Category.assoc, IsOpenImmersion.lift_fac, hj]
  · rw [yoneda.map_comp U.ι w, Category.assoc, ← ea, ← yoneda.map_comp_assoc, he,
      at', yoneda.map_comp U.ι, Category.assoc, yoneda.map_comp (w ≫ p),
      Category.assoc, e, yoneda.map_comp w p, Category.assoc, Category.assoc]

end HodgeAtoms.Stack
