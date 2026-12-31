module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.toroidal_boundary_complex.api
public import Mathlib.AlgebraicGeometry.AffineSpace
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.toroidal_dictionary.realization_exists.coordinate_subspace
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.toroidal_dictionary.realization_exists.locally_irreducible
import StacksFrontier.AlgebraicGeometry.Morphisms.Misc.ClosedImmersionReducedLift
import Mathlib.RingTheory.MvPolynomial.Basic
import StacksFrontier.AlgebraicGeometry.Morphisms.Open.Generizing
import StacksFrontier.AlgebraicGeometry.NormalizationBaseChange.Composition

public section

open AlgebraicGeometry CategoryTheory TopologicalSpace

local notation "𝐒" => Spec (CommRingCat.of ℂ)

namespace HodgeAtoms

/-- A preirreducible set stays preirreducible after intersecting with an open set. -/
private theorem isPreirreducible_inter_isOpen {T : Type} [TopologicalSpace T] {S O : Set T}
    (hS : IsPreirreducible S) (hO : IsOpen O) : IsPreirreducible (S ∩ O) := by
  intro u v hu hv h2 h3
  obtain ⟨x, ⟨hx, hxO⟩, hxu⟩ := h2
  obtain ⟨y, ⟨hy, hyO⟩, hyv⟩ := h3
  obtain ⟨z, hz, ⟨hzO, hzu⟩, -, hzv⟩ := hS (O ∩ u) (O ∩ v)
    (hO.inter hu) (hO.inter hv) ⟨x, hx, hxO, hxu⟩ ⟨y, hy, hyO, hyv⟩
  exact ⟨z, ⟨hz, hzO⟩, hzu, hzv⟩

/-- Every point outside `U` lies on a boundary component. -/
private theorem exists_mem_component {T : Type} [TopologicalSpace T] {U : Set T} (hU : IsOpen U)
    {x : T} (hx : x ∉ U) :
    ∃ r : (toroidalBoundaryComplex T U).Ray, x ∈ toroidalBoundaryComplex.component r := by
  let x' : (Uᶜ : Set T) := ⟨x, hx⟩
  have hc : IsClosed (Uᶜ : Set T) := hU.isClosed_compl
  let E : IrreducibleCloseds T :=
    ⟨Subtype.val '' irreducibleComponent x',
      isIrreducible_irreducibleComponent.image _ continuous_subtypeVal.continuousOn,
      hc.isClosedMap_subtypeVal _ isClosed_irreducibleComponent⟩
  have hE : (E : Set T) ⊆ Uᶜ := by
    rintro _ ⟨y, -, rfl⟩
    exact y.2
  have hmax : Maximal (fun F : IrreducibleCloseds T => (F : Set T) ⊆ Uᶜ) E := by
    refine ⟨hE, fun F hF hEF => ?_⟩
    have hF' : IsIrreducible (Subtype.val ⁻¹' (F : Set T) : Set (Uᶜ : Set T)) := by
      have himg : Subtype.val '' (Subtype.val ⁻¹' (F : Set T) : Set (Uᶜ : Set T)) = F := by
        rw [Set.image_preimage_eq_inter_range, Subtype.range_coe]
        exact Set.inter_eq_left.2 hF
      refine ⟨?_, ?_⟩
      · obtain ⟨y, hy⟩ := F.isIrreducible.nonempty
        exact ⟨⟨y, hF hy⟩, hy⟩
      · intro u v hu hv h1 h2
        obtain ⟨u', hu', rfl⟩ := isOpen_induced_iff.1 hu
        obtain ⟨v', hv', rfl⟩ := isOpen_induced_iff.1 hv
        obtain ⟨y, hy, hyu⟩ := h1
        obtain ⟨z, hz, hzv⟩ := h2
        obtain ⟨w, hw, hwu, hwv⟩ := F.isIrreducible.isPreirreducible u' v' hu' hv'
          ⟨y, hy, hyu⟩ ⟨z, hz, hzv⟩
        exact ⟨⟨w, hF hw⟩, hw, hwu, hwv⟩
    have hsub : irreducibleComponent x' ⊆ Subtype.val ⁻¹' (F : Set T) := fun y hy =>
      hEF ⟨y, hy, rfl⟩
    have h := (irreducibleComponent_mem_irreducibleComponents x').2 hF' hsub
    intro y hy
    exact ⟨⟨y, hF hy⟩, h hy, rfl⟩
  have h : E ∈ Set.range (toroidalBoundaryComplex.component (T := T) (U := U)) := by
    rw [toroidalBoundaryComplex.range_component]
    exact hmax
  obtain ⟨r, hr⟩ := h
  refine ⟨r, ?_⟩
  rw [hr]
  exact ⟨x', mem_irreducibleComponent, rfl⟩

/-- A point of affine space over `ℂ` on the coordinate hyperplane of `i` and on those of all
coordinates `j` in a set has a generization on the hyperplane of `i` alone among them. -/
private theorem exists_generic_hyperplane {n : Type} (i : n) (y : 𝔸(n; 𝐒))
    (hy : y ∈ (𝔸(n; 𝐒)).zeroLocus (U := ⊤) {AffineSpace.coord 𝐒 i}) :
    ∃ w : 𝔸(n; 𝐒), w ⤳ y ∧ w ∈ (𝔸(n; 𝐒)).zeroLocus (U := ⊤) {AffineSpace.coord 𝐒 i} ∧
      ∀ j, w ∈ (𝔸(n; 𝐒)).zeroLocus (U := ⊤) {AffineSpace.coord 𝐒 j} → j = i := by
  let e := AffineSpace.SpecIso n (CommRingCat.of ℂ)
  have hcoord : ∀ (j : n) (z : Spec (CommRingCat.of (MvPolynomial n ℂ))),
      e.inv z ∈ (𝔸(n; 𝐒)).zeroLocus (U := ⊤) {AffineSpace.coord 𝐒 j} ↔
        (MvPolynomial.X j : MvPolynomial n ℂ) ∈ PrimeSpectrum.asIdeal z := by
    intro j z
    have h1 : (Spec (CommRingCat.of (MvPolynomial n ℂ))).basicOpen
        (e.inv.appTop (AffineSpace.coord 𝐒 j)) =
        PrimeSpectrum.basicOpen (MvPolynomial.X j : MvPolynomial n ℂ) := by
      rw [AffineSpace.SpecIso_inv_appTop_coord, basicOpen_eq_of_affine]
    refine (mem_zeroLocus_coord_iff e.inv j z).trans ?_
    rw [h1]
    exact not_not
  have hz : ∀ z : 𝔸(n; 𝐒), e.inv (e.hom z) = z := fun z => by
    rw [← Scheme.Hom.comp_apply, e.hom_inv_id]
    rfl
  have hprime : (Ideal.span {(MvPolynomial.X i : MvPolynomial n ℂ)}).IsPrime :=
    (Ideal.span_singleton_prime (MvPolynomial.X_ne_zero i)).2 MvPolynomial.prime_X
  let η : PrimeSpectrum (MvPolynomial n ℂ) := ⟨_, hprime⟩
  have hXi : (MvPolynomial.X i : MvPolynomial n ℂ) ∈ PrimeSpectrum.asIdeal (e.hom y) := by
    rw [← hcoord, hz]
    exact hy
  have hle : η ≤ (e.hom y : PrimeSpectrum (MvPolynomial n ℂ)) :=
    Ideal.span_le.2 (Set.singleton_subset_iff.2 hXi)
  refine ⟨e.inv η, ?_, ?_, fun j hj => ?_⟩
  · have h := ((PrimeSpectrum.le_iff_specializes _ _).1 hle).map e.inv.continuous
    rwa [hz] at h
  · exact (hcoord i η).2 (Ideal.subset_span rfl)
  · have h := (hcoord j η).1 hj
    rw [show PrimeSpectrum.asIdeal η = Ideal.span {(MvPolynomial.X i : MvPolynomial n ℂ)} from rfl,
      Ideal.mem_span_singleton] at h
    obtain ⟨c, hc⟩ := h
    by_contra hne
    classical
    have h' := congrArg (MvPolynomial.eval fun k => if k = i then (0 : ℂ) else 1) hc
    rw [map_mul, MvPolynomial.eval_X, MvPolynomial.eval_X, ite_eq_right hne, ite_eq_left rfl,
      zero_mul] at h'
    exact one_ne_zero h'

/-- Let `β` be a smooth coordinate map near a point `p` of a variety over `ℂ`, such that `U` is where
no coordinate vanishes and all coordinates vanish at `p`. Then near `p` the coordinate hyperplanes are
exactly the boundary components through `p`. -/
@[blueprint "exists_boundary_components_of_coordinates"]
theorem exists_boundary_components_of_coordinates {W : Over 𝐒}
    [LocallyOfFiniteType W.hom] [QuasiCompact W.hom] (U : W.left.Opens)
    [Finite (toroidalBoundaryComplex W.left (U : Set W.left)).Ray]
    {n : Type} [Finite n] {V : W.left.Opens} (β : V.toScheme ⟶ 𝔸(n; 𝐒)) [Smooth β]
    (hbd : ∀ x : V.toScheme, V.ι x ∈ U ↔
      ∀ i, β x ∉ (𝔸(n; 𝐒)).zeroLocus (U := ⊤) {AffineSpace.coord 𝐒 i})
    (p : V.toScheme)
    (hp : ∀ i, β p ∈ (𝔸(n; 𝐒)).zeroLocus (U := ⊤) {AffineSpace.coord 𝐒 i}) :
    ∃ (V' : W.left.Opens) (h : V' ≤ V), V.ι p ∈ V' ∧
      ∃ e : n ≃ {r : (toroidalBoundaryComplex W.left (U : Set W.left)).Ray //
          V.ι p ∈ toroidalBoundaryComplex.component r},
        ∀ (i : n) (x : V'.toScheme),
          β (W.left.homOfLE h x) ∈ (𝔸(n; 𝐒)).zeroLocus (U := ⊤) {AffineSpace.coord 𝐒 i} ↔
            V'.ι x ∈ toroidalBoundaryComplex.component (e i).1 := by
  classical
  have : NoetherianSpace W.left :=
    Stacks.AlgebraicGeometry.noetherianSpace_of_locallyOfFiniteType W.hom
  let Z : n → Set 𝔸(n; 𝐒) := fun i =>
    (𝔸(n; 𝐒)).zeroLocus (U := ⊤) {AffineSpace.coord 𝐒 i}
  -- The hyperplane `H i` in `W`, and an open `M i` around `p` on which it is irreducible.
  let H : n → Set W.left := fun i => V.ι '' (β ⁻¹' Z i)
  have hH : ∀ (i : n) (x : V.toScheme), V.ι x ∈ H i ↔ β x ∈ Z i := by
    intro i x
    exact V.ι.isOpenEmbedding.injective.mem_set_image
  have hM : ∀ i, ∃ M : W.left.Opens, V.ι p ∈ M ∧ IsIrreducible (H i ∩ M) := by
    intro i
    obtain ⟨D, j, hj, hs, hjr⟩ := exists_smooth_coordinate_zeroLocus β {i}
    have hrange : Set.range j = β ⁻¹' Z i := by
      ext v
      rw [hjr v]
      exact ⟨fun h => h i rfl, fun h k hk => by obtain rfl := hk; exact h⟩
    have hind : Topology.IsInducing (j ≫ V.ι) :=
      (V.ι.isOpenEmbedding.isEmbedding.comp j.isClosedEmbedding.isEmbedding).isInducing
    have : NoetherianSpace D := hind.noetherianSpace
    have hpj : p ∈ Set.range j := by
      rw [hrange]
      exact hp i
    obtain ⟨d, hd⟩ := hpj
    obtain ⟨Nset, hNsetOpen, hdNset, hNsetIrr⟩ :=
      Stacks.AlgebraicGeometry.exists_isOpen_isIrreducible_of_smooth (j ≫ β ≫ (𝔸(n; 𝐒) ↘ 𝐒)) d
    let N : D.Opens := ⟨Nset, hNsetOpen⟩
    have hdN : d ∈ N := hdNset
    have hN : IsIrreducible (N : Set D) := hNsetIrr
    obtain ⟨M, hMo, hMN⟩ := hind.isOpen_iff.1 N.isOpen
    refine ⟨⟨M, hMo⟩, ?_, ?_⟩
    · change V.ι p ∈ M
      have h : d ∈ (j ≫ V.ι) ⁻¹' M := by
        rw [hMN]
        exact hdN
      rwa [Set.mem_preimage, Scheme.Hom.comp_apply, hd] at h
    · have himg : (j ≫ V.ι) '' (N : Set D) = H i ∩ M := by
        rw [← hMN, Set.image_preimage_eq_inter_range]
        have hr : Set.range (j ≫ V.ι) = H i := by
          change _ = V.ι '' (β ⁻¹' Z i)
          rw [← hrange, ← Set.range_comp]
          rfl
        rw [hr, Set.inter_comm]
      change IsIrreducible (H i ∩ M)
      rw [← himg]
      exact hN.image _ (j ≫ V.ι).continuous.continuousOn
  choose M hpM hirr using hM
  let F : Set W.left := ⋃ r ∈ {r : (toroidalBoundaryComplex W.left (U : Set W.left)).Ray |
    V.ι p ∉ toroidalBoundaryComplex.component r}, (toroidalBoundaryComplex.component r : Set W.left)
  have hF : IsClosed F := Set.Finite.isClosed_biUnion (Set.toFinite _) fun r _ =>
    (toroidalBoundaryComplex.component r).isClosed
  have hpF : V.ι p ∉ F := by
    intro h
    obtain ⟨r, hr, hpr⟩ := Set.mem_iUnion₂.1 h
    exact hr hpr
  let O : Set W.left := (V : Set W.left) ∩ (⋂ i, (M i : Set W.left)) ∩ Fᶜ
  have hO : IsOpen O := (V.isOpen.inter (isOpen_iInter_of_finite fun i => (M i).isOpen)).inter
    hF.isOpen_compl
  let V' : W.left.Opens := ⟨O, hO⟩
  have hle : V' ≤ V := fun x hx => hx.1.1
  have hpV : V.ι p ∈ V := p.2
  have hpO : V.ι p ∈ O := ⟨⟨hpV, Set.mem_iInter.2 hpM⟩, hpF⟩
  have hHirr : ∀ i, IsIrreducible (H i ∩ O) := by
    intro i
    have h1 : H i ∩ O = (H i ∩ M i) ∩ O := by
      ext x
      exact ⟨fun h => ⟨⟨h.1, Set.mem_iInter.1 h.2.1.2 i⟩, h.2⟩, fun h => ⟨h.1.1, h.2⟩⟩
    rw [h1]
    exact ⟨⟨V.ι p, ⟨(hH i p).2 (hp i), hpM i⟩, hpO⟩,
      isPreirreducible_inter_isOpen (hirr i).isPreirreducible hO⟩
  -- Each hyperplane lies on a boundary component through `p`.
  have hcomp : ∀ i, ∃ r : (toroidalBoundaryComplex W.left (U : Set W.left)).Ray,
      V.ι p ∈ toroidalBoundaryComplex.component r ∧
        H i ∩ O ⊆ toroidalBoundaryComplex.component r := by
    intro i
    let t : Finset (Set W.left) := (Set.toFinite
      {r : (toroidalBoundaryComplex W.left (U : Set W.left)).Ray |
        V.ι p ∈ toroidalBoundaryComplex.component r}).toFinset.image
      fun r => (toroidalBoundaryComplex.component r : Set W.left)
    have hcov : H i ∩ O ⊆ ⋃₀ (t : Set (Set W.left)) := by
      rintro _ ⟨⟨x, hx, rfl⟩, hxO⟩
      have hxU : V.ι x ∉ U := fun h => (hbd x).1 h i hx
      obtain ⟨r, hr⟩ := exists_mem_component U.isOpen hxU
      have hpr : V.ι p ∈ toroidalBoundaryComplex.component r := by
        by_contra h
        exact hxO.2 (Set.mem_iUnion₂.2 ⟨r, h, hr⟩)
      exact Set.mem_sUnion.2 ⟨_, Finset.mem_image.2
        ⟨r, (Set.Finite.mem_toFinset _).2 hpr, rfl⟩, hr⟩
    obtain ⟨C, hC, hsub⟩ := isIrreducible_iff_sUnion_isClosed.1 (hHirr i) t (fun C hC => by
      obtain ⟨r, -, rfl⟩ := Finset.mem_image.1 hC
      exact (toroidalBoundaryComplex.component r).isClosed) hcov
    obtain ⟨r, hr, rfl⟩ := Finset.mem_image.1 hC
    exact ⟨r, by simpa using hr, hsub⟩
  choose r hpr hHr using hcomp
  have hcirr : ∀ s : (toroidalBoundaryComplex W.left (U : Set W.left)).Ray,
      V.ι p ∈ toroidalBoundaryComplex.component s →
        IsIrreducible ((toroidalBoundaryComplex.component s : Set W.left) ∩ O) := by
    intro s hs
    exact ⟨⟨V.ι p, hs, hpO⟩,
      (isPreirreducible_inter_isOpen
        (toroidalBoundaryComplex.component s).isIrreducible.isPreirreducible hO)⟩
  -- Each boundary component through `p` lies on a hyperplane.
  have hhyp : ∀ s : (toroidalBoundaryComplex W.left (U : Set W.left)).Ray,
      V.ι p ∈ toroidalBoundaryComplex.component s →
        ∃ i, (toroidalBoundaryComplex.component s : Set W.left) ∩ O ⊆ H i := by
    intro s hs
    let t : Finset (Set W.left) := (Set.toFinite (Set.univ : Set n)).toFinset.image
      fun i => closure (H i)
    have hcov : (toroidalBoundaryComplex.component s : Set W.left) ∩ O ⊆
        ⋃₀ (t : Set (Set W.left)) := by
      rintro x ⟨hxs, hxO⟩
      have hxV : x ∈ V := hxO.1.1
      have hxU : x ∉ U := toroidalBoundaryComplex.component_subset_compl s hxs
      let x0 : V.toScheme := ⟨x, hxV⟩
      have : ∃ i, β x0 ∈ Z i := by
        by_contra h
        exact hxU ((hbd x0).2 fun i hi => h ⟨i, hi⟩)
      obtain ⟨i, hi⟩ := this
      exact Set.mem_sUnion.2 ⟨_, Finset.mem_image.2
        ⟨i, (Set.Finite.mem_toFinset _).2 trivial, rfl⟩, subset_closure ⟨x0, hi, rfl⟩⟩
    obtain ⟨C, hC, hsub⟩ := isIrreducible_iff_sUnion_isClosed.1 (hcirr s hs) t (fun C hC => by
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hC
      exact isClosed_closure) hcov
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hC
    refine ⟨i, fun x hx => ?_⟩
    let x0 : V.toScheme := ⟨x, hx.2.1.1⟩
    have hcl : IsClosed (β ⁻¹' Z i) := (Scheme.zeroLocus_isClosed _ _).preimage β.continuous
    have hx0 : x0 ∈ closure (β ⁻¹' Z i) := by
      rw [V.ι.isOpenEmbedding.isInducing.closure_eq_preimage_closure_image]
      exact hsub hx
    rw [hcl.closure_eq] at hx0
    exact ⟨x0, hx0, rfl⟩
  -- Distinct coordinates cut out distinct hyperplanes near `p`.
  have hdist : ∀ i j, H i ∩ O ⊆ H j → i = j := by
    intro i j hij
    obtain ⟨w, hw, hwi, hwj⟩ := exists_generic_hyperplane i (β p) (hp i)
    obtain ⟨x, hxp, hxw⟩ := Stacks.AlgebraicGeometry.generalizingMap_of_isOpenMap β
      β.isOpenMap hw
    have hxO : V.ι x ∈ O := (hxp.map V.ι.continuous).mem_open hO hpO
    have hxi : V.ι x ∈ H i := (hH i x).2 (by rw [hxw]; exact hwi)
    have hxj := (hH j x).1 (hij ⟨hxi, hxO⟩)
    rw [hxw] at hxj
    exact (hwj j hxj).symm
  have heq : ∀ i, (toroidalBoundaryComplex.component (r i) : Set W.left) ∩ O ⊆ H i := by
    intro i
    obtain ⟨k, hk⟩ := hhyp (r i) (hpr i)
    obtain rfl : i = k := hdist i k fun x hx => hk ⟨hHr i hx, hx.2⟩
    exact hk
  have hinj : Function.Injective fun i =>
      (⟨r i, hpr i⟩ : {s : (toroidalBoundaryComplex W.left (U : Set W.left)).Ray //
        V.ι p ∈ toroidalBoundaryComplex.component s}) := by
    intro i j h
    have h' : r i = r j := congrArg Subtype.val h
    exact hdist i j fun x hx => heq j ⟨h' ▸ hHr i hx, hx.2⟩
  have hsurj : Function.Surjective fun i =>
      (⟨r i, hpr i⟩ : {s : (toroidalBoundaryComplex W.left (U : Set W.left)).Ray //
        V.ι p ∈ toroidalBoundaryComplex.component s}) := by
    rintro ⟨s, hs⟩
    obtain ⟨i, hi⟩ := hhyp s hs
    refine ⟨i, Subtype.ext ?_⟩
    by_contra hne
    have hsub : (toroidalBoundaryComplex.component s : Set W.left) ⊆
        toroidalBoundaryComplex.component (r i) := by
      have h1 : (toroidalBoundaryComplex.component s : Set W.left) ∩ O ⊆
          toroidalBoundaryComplex.component (r i) := fun x hx => hHr i ⟨hi hx, hx.2⟩
      refine (subset_closure_inter_of_isPreirreducible_of_isOpen
        (toroidalBoundaryComplex.component s).isIrreducible.isPreirreducible hO
        ⟨V.ι p, hs, hpO⟩).trans ?_
      exact closure_minimal h1 (toroidalBoundaryComplex.component (r i)).isClosed
    exact toroidalBoundaryComplex.component_not_subset_of_ne hne hsub
  refine ⟨V', hle, hpO, Equiv.ofBijective _ ⟨hinj, hsurj⟩, fun i x => ?_⟩
  have hι : V.ι (W.left.homOfLE hle x) = V'.ι x := by
    rw [← Scheme.Hom.comp_apply, Scheme.homOfLE_ι]
  change β (W.left.homOfLE hle x) ∈ Z i ↔ V'.ι x ∈ toroidalBoundaryComplex.component (r i)
  rw [← hH, hι]
  exact ⟨fun h => hHr i ⟨h, x.2⟩, fun h => heq i ⟨h, x.2⟩⟩

end HodgeAtoms
