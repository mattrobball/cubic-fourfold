module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.AlgebraicGeometry.AffineSpace
public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import Mathlib.AlgebraicGeometry.Morphisms.Separated

/-!
# Common zero loci of coordinates under a smooth morphism to an affine space
-/

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

local notation "𝐒" => Spec (CommRingCat.of ℂ)

namespace HodgeAtoms

/-- A coordinate vanishes at the image of a point exactly when the pulled back function does. -/
theorem mem_zeroLocus_coord_iff {n : Type} {V : Scheme.{0}} (b : V ⟶ 𝔸(n; 𝐒)) (r : n)
    (x : V) : b x ∈ (𝔸(n; 𝐒)).zeroLocus (U := ⊤) {AffineSpace.coord 𝐒 r} ↔
      x ∉ V.basicOpen (b.appTop (AffineSpace.coord 𝐒 r)) := by
  have h1 := Scheme.preimage_basicOpen b (AffineSpace.coord 𝐒 r)
  rw [Scheme.zeroLocus_singleton]
  exact not_congr (iff_of_eq (congrArg (x ∈ ·) h1))

/-- On a reduced scheme, a coordinate which vanishes at every point is zero. -/
theorem appTop_coord_eq_zero {n : Type} {X : Scheme.{0}} [IsReduced X] (g : X ⟶ 𝔸(n; 𝐒)) (r : n)
    (h : ∀ x : X, g x ∈ (𝔸(n; 𝐒)).zeroLocus (U := ⊤) {AffineSpace.coord 𝐒 r}) :
    g.appTop (AffineSpace.coord 𝐒 r) = 0 :=
  (basicOpen_eq_bot_iff _).1 (eq_bot_iff.2 fun x hx =>
    ((mem_zeroLocus_coord_iff g r x).1 (h x) hx).elim)

/-- Let `b` be a smooth morphism to a finite-dimensional affine space over the complex numbers. The
common zero locus of a set of coordinates is the image of a closed immersion of a scheme which is
smooth over the complex numbers. -/
theorem exists_smooth_coordinate_zeroLocus {n : Type} [Finite n] {V : Scheme.{0}}
    (b : V ⟶ 𝔸(n; 𝐒)) [Smooth b] (S : Set n) : ∃ (D : Scheme.{0}) (j : D ⟶ V), IsClosedImmersion j ∧
      Smooth (j ≫ b ≫ (𝔸(n; 𝐒) ↘ 𝐒)) ∧ ∀ v : V, v ∈ Set.range j ↔
        ∀ r ∈ S, b v ∈ (𝔸(n; 𝐒)).zeroLocus (U := ⊤) {AffineSpace.coord 𝐒 r} := by
  classical
  let n' := {k : n // k ∉ S}
  have : Finite n' := inferInstanceAs (Finite {k : n // k ∉ S})
  let ρ : 𝔸(n; 𝐒) ⟶ 𝔸(n'; 𝐒) :=
    AffineSpace.homOfVector (𝔸(n; 𝐒) ↘ 𝐒) fun k => AffineSpace.coord 𝐒 k.1
  let i : 𝔸(n'; 𝐒) ⟶ 𝔸(n; 𝐒) :=
    AffineSpace.homOfVector (𝔸(n'; 𝐒) ↘ 𝐒) fun k =>
      if hk : k ∉ S then AffineSpace.coord 𝐒 (⟨k, hk⟩ : n') else 0
  have hρ : ρ ≫ (𝔸(n'; 𝐒) ↘ 𝐒) = 𝔸(n; 𝐒) ↘ 𝐒 := AffineSpace.homOfVector_over _ _
  have hi : i ≫ (𝔸(n; 𝐒) ↘ 𝐒) = 𝔸(n'; 𝐒) ↘ 𝐒 := AffineSpace.homOfVector_over _ _
  have hρc (k : n') : ρ.appTop (AffineSpace.coord 𝐒 k) = AffineSpace.coord 𝐒 k.1 :=
    AffineSpace.homOfVector_appTop_coord _ _ _
  have hic (k : n) : i.appTop (AffineSpace.coord 𝐒 k) =
      if hk : k ∉ S then AffineSpace.coord 𝐒 (⟨k, hk⟩ : n') else 0 :=
    AffineSpace.homOfVector_appTop_coord _ _ _
  have hiρ : i ≫ ρ = 𝟙 _ := by
    refine AffineSpace.hom_ext ?_ fun k => ?_
    · rw [Category.assoc, hρ, hi, Category.id_comp]
    · rw [Scheme.Hom.comp_appTop, CommRingCat.comp_apply, hρc, hic, dite_eq_left k.2,
        Scheme.Hom.id_appTop, CommRingCat.id_apply]
  -- A morphism from a reduced scheme factors through `i` when the coordinates in `S` vanish.
  have hfac {X : Scheme.{0}} [IsReduced X] (g : X ⟶ 𝔸(n; 𝐒)) (hg : ∀ r ∈ S, ∀ x : X,
      g x ∈ (𝔸(n; 𝐒)).zeroLocus (U := ⊤) {AffineSpace.coord 𝐒 r}) : g = (g ≫ ρ) ≫ i := by
    refine AffineSpace.hom_ext ?_ fun k => ?_
    · rw [Category.assoc, hi, Category.assoc, hρ]
    · rw [Scheme.Hom.comp_appTop, CommRingCat.comp_apply, hic, Scheme.Hom.comp_appTop,
        CommRingCat.comp_apply]
      by_cases hk : k ∉ S
      · rw [dite_eq_left hk, hρc]
      · rw [dite_eq_right hk, map_zero, map_zero, appTop_coord_eq_zero g k (hg k (not_not.1 hk))]
  have hzero (r : n) (hr : r ∈ S) (w : 𝔸(n'; 𝐒)) :
      i w ∈ (𝔸(n; 𝐒)).zeroLocus (U := ⊤) {AffineSpace.coord 𝐒 r} := by
    refine (mem_zeroLocus_coord_iff i r w).2 fun hw => ?_
    rw [hic, dite_eq_right (not_not.2 hr), Scheme.basicOpen_zero] at hw
    exact hw
  have hsep : IsSeparated ρ := by
    have h1 : IsSeparated (ρ ≫ (𝔸(n'; 𝐒) ↘ 𝐒)) := hρ.symm ▸ inferInstance
    exact IsSeparated.of_comp ρ (𝔸(n'; 𝐒) ↘ 𝐒)
  have hcl : IsClosedImmersion i := by
    have h1 : IsClosedImmersion (i ≫ ρ) := hiρ.symm ▸ inferInstance
    exact IsClosedImmersion.of_comp i ρ
  have hD := IsPullback.of_hasPullback b i
  have hs : Smooth (pullback.snd b i) := inferInstance
  refine ⟨pullback b i, pullback.fst b i, inferInstance, ?_, fun v => ⟨?_, fun hv => ?_⟩⟩
  · have h1 : pullback.fst b i ≫ b ≫ (𝔸(n; 𝐒) ↘ 𝐒) = pullback.snd b i ≫ (𝔸(n'; 𝐒) ↘ 𝐒) := by
      rw [← Category.assoc, hD.w, Category.assoc, hi]
    rw [h1]
    infer_instance
  · rintro ⟨w, rfl⟩ r hr
    have h1 : b (pullback.fst b i w) = i (pullback.snd b i w) := by
      rw [← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, hD.w]
    rw [h1]
    exact hzero r hr _
  · let s := V.fromSpecResidueField v
    have h1 := hfac (s ≫ b) fun r hr z => by
      rw [Scheme.Hom.comp_apply, Scheme.fromSpecResidueField_apply]
      exact hv r hr
    let z : Spec (V.residueField v) := IsLocalRing.closedPoint (V.residueField v)
    exact ⟨hD.lift s _ h1 z, (Scheme.Hom.comp_apply _ _ _).symm.trans
      ((congrArg (fun e : Spec (V.residueField v) ⟶ V => e z) (hD.lift_fst s _ h1)).trans
        (Scheme.fromSpecResidueField_apply _ _))⟩

end HodgeAtoms
