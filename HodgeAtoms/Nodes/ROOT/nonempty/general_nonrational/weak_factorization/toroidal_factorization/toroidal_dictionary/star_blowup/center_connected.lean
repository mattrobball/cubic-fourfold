module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.subdivision.toric_map_public.toricMap
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.toroidal_dictionary.star_blowup.orbit_closure
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.toroidal_dictionary.realization_exists.coordinate_subspace
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.toroidal_dictionary.star_blowup.orbit_coordinate
import Hironaka.Resolution.Algebraic.Kol07.ComponentwiseTransforms
import Hironaka.Resolution.Algebraic.Wlo05.EmbeddedRegWindow
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.FieldTheory.IsSepClosed
import StacksFrontier.AlgebraicGeometry.Morphisms.Open.OverField
import StacksFrontier.AlgebraicGeometry.Variety.Geometrically.IrreducibleSeparablyClosed

/-!
# The closed set of an interior cone lies over the origin, with irreducible fibres

Let `τ` be a cone of the fan of a cell `c` which meets the interior of the orthant. Its closed set
lies over the origin of the affine space on the rays of `c`. After a base change `b : V ⟶ 𝔸`, its
preimage is a product over `ℂ` of the zero locus of the coordinates in `V` and of the closed set.
-/

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace

local notation "𝐒" => Spec (CommRingCat.of ℂ)

namespace HodgeAtoms

/-- The origin of an affine space over the complex numbers. -/
private noncomputable def originPoint (n : Type) : 𝐒 ⟶ 𝔸(n; 𝐒) :=
  AffineSpace.homOfVector (𝟙 _) 0

private theorem originPoint_over (n : Type) : originPoint n ≫ (𝔸(n; 𝐒) ↘ 𝐒) = 𝟙 _ :=
  AffineSpace.homOfVector_over _ _

/-- A morphism from a reduced scheme to an affine space whose image lies in the zero locus of all
coordinates is the origin. -/
private theorem eq_comp_originPoint {n : Type} {X : Scheme.{0}} [IsReduced X] (g : X ⟶ 𝔸(n; 𝐒))
    (h : ∀ (r : n) (x : X), g x ∈ (𝔸(n; 𝐒)).zeroLocus (U := ⊤) {AffineSpace.coord 𝐒 r}) :
    g = (g ≫ (𝔸(n; 𝐒) ↘ 𝐒)) ≫ originPoint n := by
  refine AffineSpace.hom_ext ?_ fun r => ?_
  · rw [Category.assoc, originPoint_over, Category.comp_id]
  · have h1 := appTop_coord_eq_zero g r (h r)
    rw [h1, Scheme.Hom.comp_appTop, CommRingCat.comp_apply, originPoint,
      AffineSpace.homOfVector_appTop_coord, Pi.zero_apply, map_zero]

/-- The coordinates vanish at the image of the origin. -/
private theorem originPoint_mem_zeroLocus {n : Type} (r : n) (z : 𝐒) :
    originPoint n z ∈ (𝔸(n; 𝐒)).zeroLocus (U := ⊤) {AffineSpace.coord 𝐒 r} := by
  refine (mem_zeroLocus_coord_iff _ r z).2 fun h => ?_
  rw [originPoint, AffineSpace.homOfVector_appTop_coord, Pi.zero_apply, Scheme.basicOpen_zero] at h
  exact h

/-- Let `f : X ⟶ 𝔸` be a morphism to an affine space and `Z` an irreducible closed subset of `X`
lying over the origin. After a base change `b : V ⟶ 𝔸`, the preimage of `Z` has irreducible fibres
over the common zero locus of the coordinates in `V`, and is open over it. -/
private theorem fibres_preimage_closed {n : Type} [Finite n] {X V P : Scheme.{0}}
    (f : X ⟶ 𝔸(n; 𝐒)) (Z : Closeds X) (hZ : IsIrreducible (Z : Set X))
    (hf : ∀ (r : n) (y : X), y ∈ Z → f y ∈ (𝔸(n; 𝐒)).zeroLocus (U := ⊤) {AffineSpace.coord 𝐒 r})
    {p : P ⟶ V} {q : P ⟶ X} {b : V ⟶ 𝔸(n; 𝐒)} (hq : IsPullback p q b f)
    (D : Set V)
    (hD : ∀ v, v ∈ D ↔ ∀ r, b v ∈ (𝔸(n; 𝐒)).zeroLocus (U := ⊤) {AffineSpace.coord 𝐒 r})
    (A : Set P) (hA : ∀ x, x ∈ A ↔ q x ∈ Z) :
    (∀ x ∈ A, p x ∈ D) ∧ (∀ v ∈ D, IsIrreducible (A ∩ p ⁻¹' {v})) ∧
      ∀ O : Set P, IsOpen O → ∃ N : Set V, IsOpen N ∧ p '' (A ∩ O) = D ∩ N := by
  have hpq (x : P) : b (p x) = f (q x) :=
    (Scheme.Hom.comp_apply _ _ _).symm.trans ((congrArg
      (fun k : P ⟶ 𝔸(n; 𝐒) => k x) hq.w).trans (Scheme.Hom.comp_apply _ _ _))
  have hAD (x : P) (hx : x ∈ A) : p x ∈ D := (hD _).2 fun r => by
    rw [hpq]
    exact hf r _ ((hA x).1 hx)
  -- The reduced closed subscheme `T` of `τ` and its morphism to the origin.
  let I := Scheme.IdealSheafData.vanishingIdeal (Z)
  let i := I.subschemeι
  have hrange (y : X) :
      y ∈ Set.range i ↔ y ∈ Z := by
    have h1 := Scheme.IdealSheafData.range_subschemeι I
    rw [Hironaka.Sequence.support_vanishingIdeal_eq] at h1
    exact iff_of_eq (congrArg (y ∈ ·) h1)
  have hred : IsReduced I.subscheme :=
    Hironaka.Resolution.isReduced_subscheme_vanishingIdeal Z
  have hirr : IrreducibleSpace I.subscheme := by
    have h1 : IsIrreducible (Set.range i) := by
      have h2 : Set.range i = Z := Set.ext hrange
      rw [h2]
      exact hZ
    have h3 : IrreducibleSpace (Set.range i) := Subtype.irreducibleSpace h1
    let e := i.isClosedEmbedding.isEmbedding.toHomeomorph
    exact e.symm.surjective.irreducibleSpace e.symm.continuous
  let t := (i ≫ f) ≫ (𝔸(n; 𝐒) ↘ 𝐒)
  have ht : i ≫ f = t ≫ originPoint (n) :=
    eq_comp_originPoint _ fun r x => by
      rw [Scheme.Hom.comp_apply]
      exact hf r _ ((hrange _).1 ⟨x, rfl⟩)
  have hgeom : GeometricallyIrreducible t :=
    Stacks.AlgebraicGeometry.geometricallyIrreducible_of_irreducibleSpace_of_isSepClosed ℂ _ t
  have hopen : UniversallyOpen t := Stacks.AlgebraicGeometry.universallyOpen_of_field ℂ t
  -- `E` is the zero locus of the coordinates, `Q` the preimage of `T`, and `Q = E × T`.
  have hE := IsPullback.of_hasPullback b (originPoint (n))
  have hQ := IsPullback.of_hasPullback q i
  have hQ' := hQ.flip.paste_vert hq.flip
  rw [ht] at hQ'
  let j := pullback.fst b (originPoint (n))
  let k := pullback.fst q i
  let g := hE.lift (k ≫ p) (pullback.snd q i ≫ t)
    ((hQ'.w.symm.trans (Category.assoc _ _ _).symm))
  have hgj : g ≫ j = k ≫ p := hE.lift_fst _ _ _
  have hsq : IsPullback (pullback.snd q i) g t (pullback.snd b (originPoint (n))) := by
    refine IsPullback.of_bot (v₂₁ := j) (v₂₂ := originPoint (n)) (h₃₁ := b) ?_
      (hE.lift_snd _ _ _).symm hE.flip
    exact hgj.symm ▸ hQ'
  have hg : GeometricallyIrreducible g :=
    MorphismProperty.of_isPullback (P := @GeometricallyIrreducible) hsq hgeom
  have hgo : UniversallyOpen g := MorphismProperty.of_isPullback (P := @UniversallyOpen) hsq hopen
  have hgopen : IsOpenMap g := g.isOpenMap
  have hgj' (w : (pullback q i : Scheme.{0})) : j (g w) = p (k w) :=
    (Scheme.Hom.comp_apply _ _ _).symm.trans ((congrArg
      (fun e : (pullback q i : Scheme.{0}) ⟶ V => e w) hgj).trans (Scheme.Hom.comp_apply _ _ _))
  have hk (x : P) : x ∈ Set.range k ↔ x ∈ A := by
    constructor
    · rintro ⟨w, rfl⟩
      refine (hA _).2 ((hrange _).1 ⟨pullback.snd q i w, ?_⟩)
      rw [← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply]
      exact (congrArg (fun e : (pullback q i : Scheme.{0}) ⟶ _ => e w) hQ.w).symm
    · intro hx
      obtain ⟨y, hy⟩ := (hrange _).2 ((hA _).1 hx)
      obtain ⟨w, hw, -⟩ := Scheme.exists_preimage_of_isPullback hQ x y hy.symm
      exact ⟨w, hw⟩
  have hj (v : V) : v ∈ Set.range j ↔ v ∈ D := by
    constructor
    · rintro ⟨w, rfl⟩
      refine (hD _).2 fun r => ?_
      have h1 : b (j w) = originPoint (n) (pullback.snd b (originPoint (n)) w) :=
        (Scheme.Hom.comp_apply _ _ _).symm.trans ((congrArg
          (fun e : (pullback b (originPoint (n)) : Scheme.{0}) ⟶ _ => e w) hE.w).trans
            (Scheme.Hom.comp_apply _ _ _))
      rw [h1]
      exact originPoint_mem_zeroLocus r _
    · intro hv
      let s := V.fromSpecResidueField v
      have h1 := eq_comp_originPoint (s ≫ b) fun r z => by
        rw [Scheme.Hom.comp_apply, Scheme.fromSpecResidueField_apply]
        exact (hD v).1 hv r
      let z : Spec (V.residueField v) := IsLocalRing.closedPoint (V.residueField v)
      exact ⟨hE.lift s _ h1 z, (Scheme.Hom.comp_apply _ _ _).symm.trans
        ((congrArg (fun e : Spec (V.residueField v) ⟶ V => e z) (hE.lift_fst s _ h1)).trans
          (Scheme.fromSpecResidueField_apply _ _))⟩
  have hjemb : Topology.IsEmbedding j := by
    have hs : IsClosedImmersion (originPoint (n)) := by
      have h1 : IsClosedImmersion (originPoint (n) ≫ (𝔸(n; 𝐒) ↘ 𝐒)) := by
        rw [originPoint_over]
        infer_instance
      exact IsClosedImmersion.of_comp (originPoint (n)) (𝔸(n; 𝐒) ↘ 𝐒)
    have h2 : IsClosedImmersion j :=
      MorphismProperty.of_isPullback (P := @IsClosedImmersion) hE.flip hs
    exact j.isClosedEmbedding.isEmbedding
  refine ⟨hAD, fun v hv => ?_, fun O hO => ?_⟩
  · obtain ⟨d, rfl⟩ := (hj v).2 hv
    have h1 : IsIrreducible (g ⁻¹' {d}) := g.isIrreducible_preimage hgopen isIrreducible_singleton
    have h2 : A ∩ p ⁻¹' {j d} = k '' (g ⁻¹' {d}) := by
      ext x
      constructor
      · rintro ⟨hx, hxd⟩
        obtain ⟨w, rfl⟩ := (hk x).2 hx
        exact ⟨w, hjemb.injective ((hgj' w).trans hxd), rfl⟩
      · rintro ⟨w, hw, rfl⟩
        exact ⟨(hk _).1 ⟨w, rfl⟩, (hgj' w).symm.trans (congrArg j hw)⟩
    rw [h2]
    exact h1.image _ k.continuous.continuousOn
  · obtain ⟨N, hN, hNg⟩ := hjemb.isInducing.isOpen_iff.1 (hgopen _ (hO.preimage k.continuous))
    refine ⟨N, hN, Set.ext fun v => ⟨?_, ?_⟩⟩
    · rintro ⟨x, ⟨hx, hxO⟩, rfl⟩
      refine ⟨hAD x hx, ?_⟩
      obtain ⟨w, rfl⟩ := (hk x).2 hx
      have h1 : g w ∈ j ⁻¹' N := by
        rw [hNg]
        exact ⟨w, hxO, rfl⟩
      rw [← hgj' w]
      exact h1
    · rintro ⟨hv, hvN⟩
      obtain ⟨d, rfl⟩ := (hj v).2 hv
      have h1 : d ∈ g '' (k ⁻¹' O) := by
        rw [← hNg]
        exact hvN
      obtain ⟨w, hw, rfl⟩ := h1
      exact ⟨k w, ⟨(hk _).1 ⟨w, rfl⟩, hw⟩, (hgj' w).symm⟩

variable {K : ConeComplex.{0}} (Δ : K.Subdivision) (c : K.Cell) [Fintype (K.rays c)]

/-- The closed set of a cone meeting the interior of the orthant lies over the origin. -/
theorem coord_eq_zero_of_mem_coneClosedSet {τ : (Δ.fan c).cones}
    (hτ : ∃ v ∈ τ.1, ∀ r : K.rays c, 0 < v r) (r : K.rays c)
    {y : (Δ.fan c).algebraicRealization} (hy : y ∈ coneClosedSet (Δ.fan c) τ) :
    (Δ.toricMap c).left y ∈ (𝔸(K.rays c; 𝐒)).zeroLocus (U := ⊤) {AffineSpace.coord 𝐒 r} := by
  by_contra hne
  obtain ⟨σ, y₀, rfl⟩ := (Δ.fan c).exists_affineToricChartι_apply_eq y
  obtain ⟨ρ, -, hρ, hyρ⟩ := exists_face_of_coord_ne_zero Δ c σ r ⟨y₀, rfl⟩ hne
  obtain ⟨v, hv, hpos⟩ := hτ
  exact (hpos r).ne' (hρ v ((mem_coneClosedSet (Δ.fan c) τ _).1 hy ρ hyρ hv))

/-- Let `τ` be a cone of the regular fan at a cell `c` meeting the interior of the orthant, and let
`p : P ⟶ V` be the pullback of the toric morphism at `c` along `b : V ⟶ 𝔸`. Write `A` for the
preimage in `P` of the closed set of `τ` and `D` for the common zero locus in `V` of the coordinates.
Then `A` lies over `D`, its fibres over the points of `D` are irreducible, and `A` is open
over `D`. -/
theorem fibres_preimage_coneClosedSet (hΔ : (Δ.fan c).IsRegular) {τ : (Δ.fan c).cones}
    (hτ : ∃ v ∈ τ.1, ∀ r : K.rays c, 0 < v r) {V P : Scheme.{0}} {p : P ⟶ V}
    {q : P ⟶ (Δ.fan c).algebraicRealization} {b : V ⟶ 𝔸(K.rays c; 𝐒)}
    (hq : IsPullback p q b (Δ.toricMap c).left) :
    let D : Set V := {v | ∀ r, b v ∈ (𝔸(K.rays c; 𝐒)).zeroLocus (U := ⊤) {AffineSpace.coord 𝐒 r}}
    let A : Set P := {x | q x ∈ coneClosedSet (Δ.fan c) τ}
    (∀ x ∈ A, p x ∈ D) ∧ (∀ v ∈ D, IsIrreducible (A ∩ p ⁻¹' {v})) ∧
      ∀ O : Set P, IsOpen O → ∃ N : Set V, IsOpen N ∧ p '' (A ∩ O) = D ∩ N := by
  intro D A
  exact fibres_preimage_closed (Δ.toricMap c).left (coneClosedSet (Δ.fan c) τ)
    (isIrreducible_coneClosedSet (Δ.fan c) hΔ τ)
    (fun r _ hy => coord_eq_zero_of_mem_coneClosedSet Δ c hτ r hy) hq D (fun _ => Iff.rfl) A
    fun _ => Iff.rfl

end HodgeAtoms
