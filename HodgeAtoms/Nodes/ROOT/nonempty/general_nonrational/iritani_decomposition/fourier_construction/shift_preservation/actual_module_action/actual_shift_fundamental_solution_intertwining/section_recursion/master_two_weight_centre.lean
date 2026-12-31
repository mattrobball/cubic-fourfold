module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.Projective
public import HodgeAtoms.Nodes.«def».iritani.master_blowup
import HodgeAtoms.Nodes.«def».algebraic_bundle_chern_class.pullback_basis
import HodgeAtoms.Nodes.«def».iritani.master_curve_coordinate_equiv.projective_line_coordinates
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.exceptional_hyperplane_classes.degeneration_geometry_exists.fixed_components_fixed_characterization.chart_setup
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.exceptional_hyperplane_classes.degeneration_geometry_exists.fixed_components_fixed_characterization.pl_chart
public import HodgeAtoms.Nodes.«def».standard_projective_line_scaling_action.morphism_public.scalingActionEndpoint
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.exceptional_hyperplane_classes.degeneration_geometry_exists.fixed_components_fixed_characterization.centre_comap
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.exceptional_hyperplane_classes.degeneration_geometry_exists.fixed_components_fixed_characterization.centre_chart_ideal
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.exceptional_hyperplane_classes.degeneration_geometry_exists.fixed_components_fixed_characterization.slice_ker_chart
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.exceptional_hyperplane_classes.degeneration_geometry_exists.fixed_components_fixed_characterization.prod_chart_ring.api
import TauCeti.AlgebraicGeometry.IdealSheaf.Affine
import TauCeti.AlgebraicGeometry.Morphisms.Separated
import StacksFrontier.AlgebraicGeometry.Morphisms.Affine.BaseChange
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.master_two_weight_charts
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.master_two_weight_ideal
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.master_two_weight_line

public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory
open AlgebraicGeometry.ComplexProjectiveSpace
open scoped AlgebraicGeometry MonObj TensorProduct

namespace HodgeAtoms

attribute [local instance] MvPolynomial.gradedAlgebra

set_option quotPrecheck false
set_option cleanup.letToHave false
set_option autoImplicit false
local notation "S" => Spec (CommRingCat.of ℂ)
local notation "PL" => (Over.mk (ProjectiveSpace.toBase (Fin 2) S) : Over S)
local notation "Pr[" n "]" => (Over.mk (ProjectiveSpace.toBase (Fin (n + 1)) S) : Over S)
set_option hygiene false in
local notation "𝒜" => MvPolynomial.homogeneousSubmodule (Fin 2) (ULift.{0} ℤ)
set_option hygiene false in
local notation "D0" => (pullback.snd (terminal.from S) (terminal.from (Proj 𝒜))) ⁻¹ᵁ
  Proj.basicOpen 𝒜 (MvPolynomial.X (0 : Fin 2))
local notation "slice[" X "]" => CartesianMonoidalCategory.lift (𝟙 X)
  (toUnit X ≫ scalingActionEndpoint (B := S) (0 : Fin 2))
local notation "UA[" XX "," AA "]" =>
  (pullback.fst (XX).hom (PL).hom) ⁻¹ᵁ (AA).1 ⊓ (pullback.snd (XX).hom (PL).hom) ⁻¹ᵁ D0

/-- Every nonzero complex number is the constant value of an invertible function on an open subset
of a complex scheme. -/
theorem masterTwoWeight_exists_const {Z : Over S} (U : Z.left.Opens) (κ : ℂ) (hκ : κ ≠ 0) :
    ∃ s : Γ(Z.left, U), IsUnit s ∧
      ∀ p : ComplexPoint Z, p.underlying ∈ U → Point.evaluate U s p = κ := by
  let φ : ℂ →+* Γ(Z.left, U) := (Z.hom.appLE ⊤ U le_top).hom.comp
    (Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv.hom
  refine ⟨φ κ, (isUnit_iff_ne_zero.mpr hκ).map φ, fun p hp => ?_⟩
  have hle := complexPoint_top_le_preimage p hp
  apply (ConcreteCategory.bijective_of_isIso
    (Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv).injective
  refine (complexPoint_inv_evaluate_eq_appLE U _ p hle).trans ?_
  have key : ∀ (f : S ⟶ S) (_ : f = 𝟙 S) (h : (⊤ : Scheme.Opens S) ≤ f ⁻¹ᵁ ⊤),
      f.appLE ⊤ ⊤ h = 𝟙 _ := by
    rintro _ rfl h
    exact (Scheme.Hom.appLE_eq_app (f := 𝟙 S) (U := ⊤)).trans (Scheme.Hom.id_app _)
  have h1 := Scheme.Hom.appLE_comp_appLE p.left Z.hom ⊤ U ⊤ le_top hle
  rw [key _ (Over.w p)] at h1
  exact DFunLike.congr_fun (congrArg CommRingCat.Hom.hom h1)
    ((Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv.hom κ)

/-- On a standard chart of the product with the projective line the ideal of the blowup centre is
generated by the functions of the ideal on the first factor and the affine coordinate of the
line. -/
theorem masterTwoWeight_centre_ideal_zero (X : Over S) (I : X.left.IdealSheafData)
    (A : X.left.affineOpens) :
    (masterBlowupCentre X I).ideal ⟨UA[X,A], prodChartUIsAffineOpen X A⟩ =
      (I.ideal A).map ((pullback.fst X.hom (PL).hom).appLE A.1 UA[X,A] inf_le_left).hom ⊔
        Ideal.span {(pullback.snd X.hom (PL).hom).appLE D0 UA[X,A] inf_le_right plChartS0} := by
  have hD0 : IsAffineOpen (D0 : (PL).left.Opens) := by
    have : LocallyOfFiniteType (PL).hom :=
      inferInstanceAs (LocallyOfFiniteType (ProjectiveSpace.toBase (Fin 2) S))
    obtain ⟨U, -, hU, -⟩ := masterTwoWeight_exists_charts (𝟙 PL)
    have h0 : (U 0).1 = D0 := masterTwoWeight_opens_ext (X := PL) fun p => by
      obtain ⟨⟨v, hv⟩, rfl⟩ := surjective_vectorToComplexPoint p
      exact (hU _ v hv (Category.comp_id _) 0).trans (masterTwoWeight_line_mem_iff v hv).symm
    exact h0 ▸ (U 0).2
  rw [masterCentreEqSup, Scheme.IdealSheafData.ideal_sup, Pi.sup_apply,
    Scheme.IdealSheafData.ideal_comap_of_le I (pullback.fst X.hom (PL).hom) A
      ⟨UA[X,A], prodChartUIsAffineOpen X A⟩ inf_le_left]
  congr 1
  have h1 := sliceKer_ideal_map X A hD0
  rw [← prodChartRingIso_sndpull X A hD0 plChartS0] at h1
  have h2 := Ideal.comap_map_of_bijective (prodChartRingIso X A).toRingHom
    (prodChartRingIso X A).bijective
    (I := (slice[X]).left.ker.ideal ⟨UA[X,A], prodChartUIsAffineOpen X A⟩)
  rw [← h2, h1]
  have h3 := Ideal.comap_map_of_bijective (prodChartRingIso X A).toRingHom
    (prodChartRingIso X A).bijective
    (I := Ideal.span {(pullback.snd X.hom (PL).hom).appLE D0 UA[X,A] inf_le_right plChartS0})
  refine Eq.trans ?_ h3
  rw [Ideal.map_span, Set.image_singleton]
  rfl

/-- The blowup centre is empty over an affine open of the product with the projective line which
misses the zero slice. -/
theorem masterTwoWeight_centre_ideal_top (X : Over S) (I : X.left.IdealSheafData)
    (V : (X ⊗ PL).left.affineOpens)
    (hV : ∀ a : X.left, (slice[X]).left a ∉ V.1) :
    (masterBlowupCentre X I).ideal V = ⊤ := by
  have : IsSeparated (PL).hom :=
    inferInstanceAs (IsSeparated (ProjectiveSpace.toBase (Fin 2) S))
  have : IsSeparated (pullback.fst X.hom (PL).hom) := inferInstance
  have : IsClosedImmersion (slice[X]).left :=
    Scheme.Hom.isClosedImmersion_of_comp_eq_id _ (sliceEndpointFstSnd X (0 : Fin 2)).1
  have key : ∀ W : X.left.Opens, W = ⊥ → ∀ s t : Γ(X.left, W), s = t := by
    rintro _ rfl s t
    exact Subsingleton.elim s t
  have h1 : (slice[X]).left ⁻¹ᵁ V.1 = ⊥ := by
    ext a
    exact iff_of_false (hV a) id
  rw [masterCentreEqSup, Scheme.IdealSheafData.ideal_sup, Pi.sup_apply, eq_top_iff]
  refine le_trans ?_ le_sup_right
  rw [Scheme.Hom.ker_apply, ← eq_top_iff, Ideal.eq_top_iff_one]
  exact key _ h1 _ _

/-- The zero slice misses every open subset lying over an open subset of the projective line which
does not contain the zero endpoint. -/
theorem masterTwoWeight_slice_notMem (X : Over S) (W : (PL).left.Opens)
    (hW : (vectorToComplexPoint (n := 1) (Pi.single 0 (1 : ℂ))
      (Pi.single_ne_zero_iff.mpr one_ne_zero)).underlying ∉ W)
    (V : (X ⊗ PL).left.Opens) (hV : V ≤ (pullback.snd X.hom (PL).hom) ⁻¹ᵁ W) (a : X.left) :
    (slice[X]).left a ∉ V := by
  intro ha
  apply hW
  rw [← scalingActionEndpoint_eq_vector]
  have h1 : ((slice[X]).left ≫ pullback.snd X.hom (PL).hom) a ∈ W := hV ha
  rw [(sliceEndpointFstSnd X (0 : Fin 2)).2] at h1
  have h2 : X.hom a = IsLocalRing.closedPoint ℂ := @Subsingleton.elim (PrimeSpectrum ℂ) _ _ _
  have h3 : (X.hom ≫ (scalingActionEndpoint (B := S) (0 : Fin 2)).left) a =
      (scalingActionEndpoint (B := S) (0 : Fin 2)).left (X.hom a) := Scheme.Hom.comp_apply _ _ _
  rw [h3, h2] at h1
  exact h1

/-- Values of products of functions pulled back from the two factors of a product with the
projective line. -/
theorem masterTwoWeight_evaluate_prod (X : Over S) {A : X.left.Opens} {W : (PL).left.Opens}
    {V : (X ⊗ PL).left.Opens} (hA : V ≤ (pullback.fst X.hom (PL).hom) ⁻¹ᵁ A)
    (hW : V ≤ (pullback.snd X.hom (PL).hom) ⁻¹ᵁ W) (p : ComplexPoint (X ⊗ PL))
    (hp : p.underlying ∈ V) :
    (∀ s, Point.evaluate V ((pullback.fst X.hom (PL).hom).appLE A V hA s) p =
      Point.evaluate A s (Point.map (fst X PL) p)) ∧
    ∀ s t, Point.evaluate V ((pullback.fst X.hom (PL).hom).appLE A V hA s *
        (pullback.snd X.hom (PL).hom).appLE W V hW t) p =
      Point.evaluate A s (Point.map (fst X PL) p) *
        Point.evaluate W t (Point.map (snd X PL) p) := by
  have h1 : ∀ s, Point.evaluate V ((pullback.fst X.hom (PL).hom).appLE A V hA s) p =
      Point.evaluate A s (Point.map (fst X PL) p) := fun s =>
    complexPoint_evaluate_appLE (fst X PL) hA s p hp
  have h2 : ∀ t, Point.evaluate V ((pullback.snd X.hom (PL).hom).appLE W V hW t) p =
      Point.evaluate W t (Point.map (snd X PL) p) := fun t =>
    complexPoint_evaluate_appLE (snd X PL) hW t p hp
  refine ⟨h1, fun s t => ?_⟩
  obtain ⟨e, he⟩ := masterTwoWeight_evaluate_ringHom p hp
  rw [← h1, ← h2, he, he, he, map_mul]

/-- The image of a family generating the unit ideal, multiplied by a function, generates the ideal
of that function. -/
theorem masterTwoWeight_span_range_mul {R R' K : Type} [CommRing R] [CommRing R'] (φ : R →+* R')
    (g : K → R) (hg : Ideal.span (Set.range g) = ⊤) (r : R') :
    Ideal.span (Set.range fun k => φ (g k) * r) = Ideal.span {r} := by
  have h1 : Ideal.span (Set.range fun k => φ (g k)) = ⊤ := by
    have h2 := congrArg (Ideal.map φ) hg
    rwa [Ideal.map_span, Ideal.map_top, ← Set.range_comp] at h2
  have h3 : Ideal.span (Set.range fun k => φ (g k)) * Ideal.span {r} = Ideal.span {r} := by
    rw [h1, Ideal.top_mul]
  rwa [Ideal.span_mul_span, Set.mul_singleton, ← Set.range_comp] at h3

section Local

variable (X : Over S) (I : X.left.IdealSheafData) {m n : ℕ} (F : ComplexPoint X → Fin m → ℂ)
  (G : ComplexPoint X → Fin (n + 1) → ℂ) (κ : ℂ)

local notation "locGen[" q "]" => ∃ (U : (X ⊗ PL).left.affineOpens)
  (h : Fin m ⊕ Fin (n + 1) → Γ((X ⊗ PL).left, U.1)),
  q ∈ U.1 ∧ (masterBlowupCentre X I).ideal U = Ideal.span (Set.range h) ∧
    ∀ p : ComplexPoint (X ⊗ PL), p.underlying ∈ U.1 → ∀ (y : CoordinateSpace 1)
      (hy : y ≠ 0), Point.map (snd X PL) p = vectorToComplexPoint y hy →
        ∃ c : ℂ, c ≠ 0 ∧
          (∀ k, Point.evaluate U.1 (h (Sum.inl k)) p =
            c * (F (Point.map (fst X PL) p) k * y 0)) ∧
          ∀ k, Point.evaluate U.1 (h (Sum.inr k)) p =
            c * (κ * G (Point.map (fst X PL) p) k * y 1)

/-- Local generators of the blowup centre over the standard zero chart of the projective line. -/
theorem masterTwoWeight_centre_local_zero
    (hs0 : ∀ (v : CoordinateSpace 1) (hv : v ≠ 0), v 0 ≠ 0 →
      Point.evaluate D0 plChartS0 (vectorToComplexPoint v hv) * v 0 = κ * v 1)
    (A : X.left.affineOpens) (f : Fin m → Γ(X.left, A.1)) (g : Fin (n + 1) → Γ(X.left, A.1))
    (hf : I.ideal A = Ideal.span (Set.range f)) (hg : Ideal.span (Set.range g) = ⊤)
    (hAp : ∀ p : ComplexPoint X, p.underlying ∈ A.1 → ∃ c : ℂ, c ≠ 0 ∧
      (∀ k, Point.evaluate A.1 (f k) p = c * F p k) ∧
        ∀ k, Point.evaluate A.1 (g k) p = c * G p k)
    (q : (X ⊗ PL).left) (hqA : (pullback.fst X.hom (PL).hom) q ∈ A.1)
    (hq : (pullback.snd X.hom (PL).hom) q ∈ (D0 : (PL).left.Opens)) : locGen[q] := by
  refine ⟨⟨UA[X,A], prodChartUIsAffineOpen X A⟩,
    Sum.elim (fun k => (pullback.fst X.hom (PL).hom).appLE A.1 UA[X,A] inf_le_left (f k))
      (fun k => (pullback.fst X.hom (PL).hom).appLE A.1 UA[X,A] inf_le_left (g k) *
        (pullback.snd X.hom (PL).hom).appLE D0 UA[X,A] inf_le_right plChartS0),
    ⟨hqA, hq⟩, ?_, ?_⟩
  · rw [masterTwoWeight_centre_ideal_zero, hf, Set.Sum.elim_range, Ideal.span_union,
      Ideal.map_span, ← Set.range_comp]
    exact congrArg (_ ⊔ ·) (masterTwoWeight_span_range_mul
      ((pullback.fst X.hom (PL).hom).appLE A.1 UA[X,A] inf_le_left).hom g hg _).symm
  · intro p hp y hy hpy
    obtain ⟨c, hc, hcF, hcG⟩ := hAp (Point.map (fst X PL) p) hp.1
    obtain ⟨ha, hab⟩ := masterTwoWeight_evaluate_prod X (A := A.1) (W := D0) (V := UA[X,A])
      inf_le_left inf_le_right p hp
    have hy0 : y 0 ≠ 0 := by
      rw [← masterTwoWeight_line_mem_iff y hy, ← hpy]
      exact hp.2
    have h1 := hs0 y hy hy0
    rw [← hpy] at h1
    refine ⟨c / y 0, div_ne_zero hc hy0, fun k => ?_, fun k => ?_⟩
    · refine (ha (f k)).trans ((hcF k).trans ?_)
      field_simp
    · refine (hab (g k) plChartS0).trans ?_
      rw [hcG k, div_mul_eq_mul_div, eq_div_iff hy0]
      linear_combination (c * G (Point.map (fst X PL) p) k) * h1

/-- Local generators of the blowup centre away from the zero endpoint of the projective line. -/
theorem masterTwoWeight_centre_local_infinity (hκ : κ ≠ 0) (W : (PL).left.Opens)
    (hW : ∀ (v : CoordinateSpace 1) (hv : v ≠ 0),
      (vectorToComplexPoint v hv).underlying ∈ W ↔ v 1 ≠ 0)
    (ρ : Γ((PL).left, W))
    (hρ : ∀ (v : CoordinateSpace 1) (hv : v ≠ 0), v 1 ≠ 0 →
      Point.evaluate W ρ (vectorToComplexPoint v hv) * v 1 = v 0)
    (A : X.left.affineOpens) (f : Fin m → Γ(X.left, A.1)) (g : Fin (n + 1) → Γ(X.left, A.1))
    (hg : Ideal.span (Set.range g) = ⊤)
    (hAp : ∀ p : ComplexPoint X, p.underlying ∈ A.1 → ∃ c : ℂ, c ≠ 0 ∧
      (∀ k, Point.evaluate A.1 (f k) p = c * F p k) ∧
        ∀ k, Point.evaluate A.1 (g k) p = c * G p k)
    (q : (X ⊗ PL).left) (hqA : (pullback.fst X.hom (PL).hom) q ∈ A.1)
    (hq : (pullback.snd X.hom (PL).hom) q ∈ W) : locGen[q] := by
  obtain ⟨V, hV, hqV, hle⟩ := TopologicalSpace.Opens.isBasis_iff_nbhd.mp
    (X ⊗ PL).left.isBasis_affineOpens (U := (pullback.fst X.hom (PL).hom) ⁻¹ᵁ A.1 ⊓
      (pullback.snd X.hom (PL).hom) ⁻¹ᵁ W) (x := q) ⟨hqA, hq⟩
  have hVA := hle.trans inf_le_left
  have hVW := hle.trans inf_le_right
  obtain ⟨cs, huc, hcs⟩ : ∃ s : Γ(pullback X.hom (PL).hom, V), IsUnit s ∧
      ∀ p : ComplexPoint (X ⊗ PL), p.underlying ∈ V → Point.evaluate V s p = κ :=
    masterTwoWeight_exists_const (Z := X ⊗ PL) V κ hκ
  refine ⟨⟨V, hV⟩,
    Sum.elim (fun k => (pullback.fst X.hom (PL).hom).appLE A.1 V hVA (f k) *
      (pullback.snd X.hom (PL).hom).appLE W V hVW ρ)
      (fun k => (pullback.fst X.hom (PL).hom).appLE A.1 V hVA (g k) * cs), hqV, ?_, ?_⟩
  · rw [masterTwoWeight_centre_ideal_top X I ⟨V, hV⟩ (masterTwoWeight_slice_notMem X W
      (fun h => (hW _ _).mp h (by simp)) V hVW), eq_comm, eq_top_iff,
      Set.Sum.elim_range, Ideal.span_union]
    refine le_trans ?_ le_sup_right
    exact ((masterTwoWeight_span_range_mul
      ((pullback.fst X.hom (PL).hom).appLE A.1 V hVA).hom g hg cs).trans
        (Ideal.span_singleton_eq_top.mpr huc)).ge
  · intro p hp y hy hpy
    have hp' : p.underlying ∈ V := hp
    obtain ⟨c, hc, hcF, hcG⟩ := hAp (Point.map (fst X PL) p) (hVA hp')
    obtain ⟨ha, hab⟩ := masterTwoWeight_evaluate_prod X hVA hVW p hp'
    have hy1 : y 1 ≠ 0 := by
      rw [← hW y hy, ← hpy]
      exact hVW hp'
    have h1 := hρ y hy hy1
    rw [← hpy] at h1
    refine ⟨c / y 1, div_ne_zero hc hy1, fun k => ?_, fun k => ?_⟩
    · refine (hab (f k) ρ).trans ?_
      rw [hcF k, div_mul_eq_mul_div, eq_div_iff hy1]
      linear_combination (c * F (Point.map (fst X PL) p) k) * h1
    · obtain ⟨e, he⟩ := masterTwoWeight_evaluate_ringHom p hp'
      have h2 := (ha (g k)).trans (hcG k)
      have h4 := hcs p hp'
      rw [he] at h2 h4
      refine (he _).trans ((map_mul e _ _).trans ?_)
      rw [h2, h4]
      field_simp

end Local

/-- The blowup centre `Z × 0` in the product of a closed subscheme of projective space with the
projective line is generated, near every point, by functions proportional to a finite family of
homogeneous expressions, each of which is linear in one of the two coordinates of the line. -/
theorem masterTwoWeight_centre_exists_coordinates (X : Over S) [LocallyOfFiniteType X.hom]
    [IsReduced X.left] {n : ℕ} (i : X ⟶ Pr[n]) [IsClosedImmersion i.left]
    (I : X.left.IdealSheafData) :
    ∃ (m : ℕ) (F : ComplexPoint X → Fin m → ℂ) (G : ComplexPoint X → Fin (n + 1) → ℂ),
      ∀ q : (X ⊗ PL).left, ∃ (U : (X ⊗ PL).left.affineOpens)
        (h : Fin m ⊕ Fin (n + 1) → Γ((X ⊗ PL).left, U.1)),
        q ∈ U.1 ∧ (masterBlowupCentre X I).ideal U = Ideal.span (Set.range h) ∧
          ∀ p : ComplexPoint (X ⊗ PL), p.underlying ∈ U.1 → ∀ (y : CoordinateSpace 1)
            (hy : y ≠ 0), Point.map (snd X PL) p = vectorToComplexPoint y hy →
              ∃ c : ℂ, c ≠ 0 ∧
                (∀ k, Point.evaluate U.1 (h (Sum.inl k)) p =
                  c * (F (Point.map (fst X PL) p) k * y 0)) ∧
                ∀ k, Point.evaluate U.1 (h (Sum.inr k)) p =
                  c * (G (Point.map (fst X PL) p) k * y 1) := by
  have hft : LocallyOfFiniteType (PL).hom :=
    inferInstanceAs (LocallyOfFiniteType (ProjectiveSpace.toBase (Fin 2) S))
  obtain ⟨m, F, G, hFG⟩ := masterTwoWeight_exists_ideal_coordinates i I
  obtain ⟨κ, hκ, hs0⟩ := masterTwoWeight_line_coordinate
  obtain ⟨W, -, hW, -, hfrac⟩ := masterTwoWeight_exists_charts (𝟙 PL)
  have hW1 : ∀ (v : CoordinateSpace 1) (hv : v ≠ 0),
      (vectorToComplexPoint v hv).underlying ∈ (W 1).1 ↔ v 1 ≠ 0 := fun v hv =>
    hW _ v hv (Category.comp_id _) 1
  have hcov : (D0 : (PL).left.Opens) ⊔ (W 1).1 = ⊤ := masterTwoWeight_opens_ext (X := PL) fun p => by
    obtain ⟨⟨v, hv⟩, rfl⟩ := surjective_vectorToComplexPoint p
    refine iff_of_true ?_ trivial
    by_cases h0 : v 0 = 0
    · refine Or.inr ((hW1 v hv).mpr fun h1 => hv (funext fun j => ?_))
      fin_cases j
      · exact h0
      · exact h1
    · exact Or.inl ((masterTwoWeight_line_mem_iff v hv).mpr h0)
  obtain ⟨ρ, hρ⟩ := hfrac 1 1 (MvPolynomial.X 0) (MvPolynomial.isHomogeneous_X ℂ 0)
  refine ⟨m, F, fun p k => κ * G p k, fun q => ?_⟩
  obtain ⟨A, f, g, hqA, hf, hg, hAp⟩ := hFG ((pullback.fst X.hom (PL).hom) q)
  have hq : (pullback.snd X.hom (PL).hom) q ∈ (D0 : (PL).left.Opens) ⊔ (W 1).1 := by
    rw [hcov]; trivial
  rcases hq with hq | hq
  · exact masterTwoWeight_centre_local_zero X I F G κ hs0 A f g hf hg hAp q hqA hq
  · refine masterTwoWeight_centre_local_infinity X I F G κ hκ (W 1).1 hW1 ρ ?_ A f g hg hAp q hqA hq
    intro v hv h1
    have h2 := hρ _ v hv (Category.comp_id _) h1
    rwa [pow_one, MvPolynomial.eval_X] at h2

end HodgeAtoms
