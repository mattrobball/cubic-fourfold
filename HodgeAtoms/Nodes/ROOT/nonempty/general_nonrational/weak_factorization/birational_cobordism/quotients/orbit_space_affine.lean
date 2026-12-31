module

public import TauCeti.CategoryTheory.Monoidal.Cartesian.Action
public import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Scheme.Points
public import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import HodgeAtoms.Nodes.«def».affine_good_quotient_gm.affine_good_quotient
import Mathlib.AlgebraicGeometry.AlgClosed.Basic
import Mathlib.Topology.JacobsonSpace
import Mathlib.RingTheory.GradedAlgebra.Homogeneous.Ideal
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import HodgeAtoms.Nodes.«def».gm_weight_function
import HodgeAtoms.Nodes.«def».gm_weight_function.api
import HodgeAtoms.Nodes.«def».gm_weight_function.zpow_independence
import HodgeAtoms.Nodes.«def».affine_good_quotient_gm.affine_good_quotient.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.torification.local_toric_action.luna_fundamental_lemma.quotient_etale.field_points
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.torification.local_toric_action.coordinate_chart.unit_point
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.torification.local_toric_action.coordinate_chart.weight_grading
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.torification.local_toric_action.coordinate_chart.affine_quotient
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.torification.local_toric_action.coordinate_chart.chart_restriction

public section

open AlgebraicGeometry CategoryTheory MonoidalCategory CartesianMonoidalCategory
open TauCeti.DiagonalizableGroup
open scoped CategoryTheory.MonObj

namespace HodgeAtoms

universe u

/-- Let `q : V → Q` and `π : V → W` be surjective with `Q` affine, such that the functions on `Q`
descend to `W`. If every point of `V` over an open `O` of `W` has a neighbourhood over `O` which is
defined by a function from `Q`, then `W` is affine. -/
private theorem isAffine_of_separation {V W Q : Scheme.{u}} [IsAffine Q] (q : V ⟶ Q) (π : V ⟶ W)
    (hq : Function.Surjective q) (hπ : Function.Surjective π)
    (hinv : ∀ r : Γ(Q, ⊤), ∃ a : Γ(W, ⊤), π.appTop a = q.appTop r)
    (hinj : Function.Injective π.appTop)
    (hsep : ∀ (O : W.Opens) (v : V), π v ∈ O → ∃ r : Γ(Q, ⊤), v ∈ V.basicOpen (q.appTop r) ∧
      ∀ x ∈ V.basicOpen (q.appTop r), π x ∈ O) : IsAffine W := by
  choose φ hφ using hinv
  let f : Γ(Q, ⊤) →+* Γ(W, ⊤) :=
    { toFun := φ
      map_one' := hinj (by rw [hφ, map_one, map_one])
      map_mul' := fun a b => hinj (by rw [hφ, map_mul, map_mul, hφ, hφ])
      map_zero' := hinj (by rw [hφ, map_zero, map_zero])
      map_add' := fun a b => hinj (by rw [hφ, map_add, map_add, hφ, hφ]) }
  have hpre : ∀ r, π ⁻¹ᵁ W.basicOpen (φ r) = V.basicOpen (q.appTop r) := fun r => by
    rw [← hφ r]
    exact Scheme.preimage_basicOpen π (φ r)
  let s : Set Γ(Q, ⊤) := {r | IsAffineOpen (W.basicOpen (φ r))}
  have hs : Ideal.span s = ⊤ := by
    rw [← (isAffineOpen_top Q).iSup_basicOpen_eq_self_iff]
    refine top_le_iff.mp fun y _ => ?_
    obtain ⟨v, rfl⟩ := hq y
    obtain ⟨O, hO, hvO, -⟩ := exists_isAffineOpen_mem_and_subset (x := π v) (U := ⊤) trivial
    obtain ⟨r, hvr, hr⟩ := hsep O v hvO
    have hle : W.basicOpen (φ r) ≤ O := by
      intro w hw
      obtain ⟨x, rfl⟩ := hπ w
      have h1 : x ∈ π ⁻¹ᵁ W.basicOpen (φ r) := hw
      rw [hpre] at h1
      exact hr x h1
    have haff : IsAffineOpen (W.basicOpen (φ r)) := by
      have h1 := hO.basicOpen (W.presheaf.map (homOfLE (le_top : O ≤ ⊤)).op (φ r))
      rwa [Scheme.basicOpen_res, inf_eq_right.mpr hle] at h1
    have h1 : v ∈ q ⁻¹ᵁ Q.basicOpen r := by
      have h2 : q ⁻¹ᵁ Q.basicOpen r = V.basicOpen (q.appTop r) := Scheme.preimage_basicOpen q r
      rw [h2]
      exact hvr
    exact TopologicalSpace.Opens.mem_iSup.mpr ⟨⟨r, haff⟩, h1⟩
  refine isAffine_of_isAffineOpen_basicOpen (φ '' s) ?_ ?_
  · have h1 := congrArg (Ideal.map f) hs
    rw [Ideal.map_span, Ideal.map_top] at h1
    exact h1
  · rintro _ ⟨r, hr, rfl⟩
    exact hr

/-- Two disjoint closed subsets of an affine scheme are separated by two functions with sum one. -/
private theorem exists_add_eq_one_of_disjoint {V : Scheme.{u}} [IsAffine V] {T Z : Set V}
    (hT : IsClosed T) (hZ : IsClosed Z) (hTZ : Disjoint T Z) :
    ∃ f g : Γ(V, ⊤), f + g = 1 ∧ (∀ x ∈ T, x ∉ V.basicOpen f) ∧ ∀ x ∈ Z, x ∉ V.basicOpen g := by
  let h : V ≃ₜ Spec Γ(V, ⊤) := Scheme.homeoOfIso V.isoSpec
  have hzero : ∀ A : Set V, IsClosed A →
      PrimeSpectrum.zeroLocus (PrimeSpectrum.vanishingIdeal (h '' A) : Set Γ(V, ⊤)) = h '' A := by
    intro A hA
    rw [PrimeSpectrum.zeroLocus_vanishingIdeal_eq_closure]
    exact (h.isClosed_image.mpr hA).closure_eq
  have hempty : h '' T ∩ h '' Z = ∅ := by
    rw [← Set.image_inter h.injective, hTZ.inter_eq, Set.image_empty]
  have htop : PrimeSpectrum.vanishingIdeal (h '' T) ⊔ PrimeSpectrum.vanishingIdeal (h '' Z) =
      (⊤ : Ideal Γ(V, ⊤)) := by
    rw [← PrimeSpectrum.zeroLocus_empty_iff_eq_top, PrimeSpectrum.zeroLocus_sup, hzero T hT,
      hzero Z hZ]
    exact hempty
  obtain ⟨f, hf, g, hg, hfg⟩ := Submodule.mem_sup.mp
    (htop ▸ Submodule.mem_top : (1 : Γ(V, ⊤)) ∈ _)
  have key : ∀ (A : Set V) (a : Γ(V, ⊤)), a ∈ PrimeSpectrum.vanishingIdeal (h '' A) →
      ∀ x ∈ A, x ∉ V.basicOpen a := by
    intro A a ha x hx hxa
    rw [← Scheme.toSpecΓ_preimage_basicOpen] at hxa
    exact hxa ((PrimeSpectrum.mem_vanishingIdeal _ _).mp ha _ ⟨x, hx, rfl⟩)
  exact ⟨f, g, hfg, key T f hf, key Z g hg⟩

variable (K : Type u) [Field K]

local notation "𝐒" => Spec (CommRingCat.of K)
local notation "𝔾" => Grp.X (multiplicativeGroupScheme K)

/-- If a function vanishes at all translates of a rational point, then so does its part of weight
zero at the point. -/
private theorem appTop_decompose_zero [CharZero K] (V : Over 𝐒) [IsAffine V.left] [ModObj 𝔾 V]
    {A₀ : Type*} [CommRing A₀] [Algebra A₀ Γ(V.left, ⊤)] (𝒜 : ℤ → Submodule A₀ Γ(V.left, ⊤))
    [GradedRing 𝒜] (h𝒜 : ∀ d a, a ∈ 𝒜 d ↔ IsWeightFunction K V d a) (p : 𝟙_ (Over 𝐒) ⟶ V)
    (g : Γ(V.left, ⊤))
    (hg : ∀ t : 𝟙_ (Over 𝐒) ⟶ 𝔾, (p ≫ (TauCeti.translation V t).hom).left.appTop g = 0) :
    p.left.appTop (DirectSum.decompose 𝒜 g 0 : Γ(V.left, ⊤)) = 0 := by
  classical
  let T : Over 𝐒 := Scheme.asOver (Spec (CommRingCat.of K)) 𝐒
  let := V.hom.hironaka_sectionsAlgebra ⊤
  have halg := specMap_sectionsAlgebra_top K V
  obtain ⟨p₀, hp₀, hne, -⟩ := exists_value_unitPoint K V halg p
  have hread : Function.Injective (Scheme.ΓSpecIso (CommRingCat.of K)).inv :=
    (Scheme.ΓSpecIso (CommRingCat.of K)).symm.commRingCatIsoToRingEquiv.injective
  have h1 : ∀ c : Kˣ, ∑ d ∈ (DirectSum.decompose 𝒜 g).support,
      ((c ^ d : Kˣ) : K) * p₀ (DirectSum.decompose 𝒜 g d) = 0 := by
    intro c
    obtain ⟨t, ht, -⟩ := exists_groupPoint_of_unit K c
    have hc : Units.map (algebraMap K K).toMonoidHom c = c := Units.ext rfl
    have hsmul : toUnit T ≫ p ≫ (TauCeti.translation V t).hom =
        (toUnit T ≫ t) • (toUnit T ≫ p) := by
      rw [← Category.assoc, TauCeti.comp_translation_hom]
    have h2 : ((toUnit T ≫ t) • (toUnit T ≫ p)).left.appTop g = 0 := by
      rw [← hsmul, Over.comp_left, Scheme.Hom.comp_appTop, CommRingCat.comp_apply, hg, map_zero]
    rw [← DirectSum.sum_support_decompose 𝒜 g, map_sum] at h2
    apply hread
    refine ((map_sum _ _ _).trans ?_).trans (map_zero _).symm
    refine Eq.trans (Finset.sum_congr rfl fun d _ => ?_) h2
    have h3 := isWeightFunction_iff.mp ((h𝒜 d _).mp (SetLike.coe_mem (DirectSum.decompose 𝒜 g d)))
      K (toUnit T ≫ t) (toUnit T ≫ p) _ (hp₀ K _)
    rw [ht K, hc] at h3
    exact h3.symm
  have h2 := coefficients_eq_zero_of_forall_zpow K (DirectSum.decompose 𝒜 g).support
    (fun d => p₀ (DirectSum.decompose 𝒜 g d)) h1
  refine (hne _).mpr ?_
  by_cases h0 : (0 : ℤ) ∈ (DirectSum.decompose 𝒜 g).support
  · exact h2 0 h0
  · rw [DFinsupp.notMem_support_iff.mp h0, ZeroMemClass.coe_zero, map_zero]

/-- A function without zeros or poles is detected by its basic open: a function vanishes at a
rational point which does not lie in its basic open. -/
private theorem appTop_eq_zero_of_notMem (V : Over 𝐒) [IsAffine V.left] (p : 𝟙_ (Over 𝐒) ⟶ V)
    (a : Γ(V.left, ⊤)) (h : ∀ x ∈ Set.range p.left.base, x ∉ V.left.basicOpen a) :
    p.left.appTop a = 0 := by
  let := V.hom.hironaka_sectionsAlgebra ⊤
  obtain ⟨p₀, -, hne, hmem⟩ := exists_value_unitPoint K V (specMap_sectionsAlgebra_top K V) p
  by_contra h0
  have hS : Nonempty (𝟙_ (Over 𝐒)).left := inferInstanceAs (Nonempty (PrimeSpectrum K))
  obtain ⟨s⟩ := hS
  exact h _ ⟨s, rfl⟩ ((hmem _ ⟨s, rfl⟩ a).mpr fun h1 => h0 ((hne a).mpr h1))

/-- A closed point of a scheme locally of finite type over an algebraically closed field is the
image of a rational point. -/
private theorem exists_unitPoint_of_mem_closedPoints [IsAlgClosed K] (V : Over 𝐒)
    [LocallyOfFiniteType V.hom] (v : V.left) (hv : v ∈ closedPoints V.left) :
    ∃ p : 𝟙_ (Over 𝐒) ⟶ V, ∀ s, p.left s = v := by
  obtain ⟨x, hx⟩ := exists_fieldPoint_of_mem_closedPoints K V v hv
  obtain ⟨u, -⟩ := exists_unit_to_fieldPoint (K := K)
  refine ⟨u ≫ x, fun s => ?_⟩
  rw [← hx]
  exact congrArg x.left (Subsingleton.elim (α := PrimeSpectrum K) _ _)

/-- The image of a rational point of a scheme locally of finite type is closed. -/
private theorem isClosed_range_unitPoint [IsAlgClosed K] (W : Over 𝐒) [LocallyOfFiniteType W.hom]
    (p : 𝟙_ (Over 𝐒) ⟶ W) (s : (𝟙_ (Over 𝐒)).left) : IsClosed ({p.left s} : Set W.left) := by
  have h1 := (pointEquivClosedPoint W.hom ⟨p.left, Over.w p⟩).2
  rw [mem_closedPoints_iff, pointEquivClosedPoint_apply_coe] at h1
  have h2 : p.left s = p.left (IsLocalRing.closedPoint K) :=
    congrArg p.left (Subsingleton.elim (α := PrimeSpectrum K) _ _)
  rw [h2]
  exact h1

/-- Let `V` be an affine scheme of finite type over an algebraically closed field of
characteristic zero with an action of `𝔾ₘ`, and let `π : V → W` be a surjective invariant morphism
to a scheme locally of finite type such that the functions on `W` are the invariant functions on
`V`. Then `W` is affine. -/
theorem isAffine_of_orbitSpace [IsAlgClosed K] [CharZero K] (V W : Over 𝐒) [IsAffine V.left]
    [LocallyOfFiniteType V.hom] [LocallyOfFiniteType W.hom] [actV : ModObj 𝔾 V] (π : V ⟶ W)
    (hπ : actV.smul ≫ π = snd 𝔾 V ≫ π) (hsurj : Function.Surjective π.left)
    (hinj : Function.Injective π.left.appTop)
    (hinv : ∀ a : Γ(V.left, ⊤), (γ[𝔾, V]).left.appTop a = (snd 𝔾 V).left.appTop a →
      ∃ b, π.left.appTop b = a) : IsAffine W.left := by
  obtain ⟨Q, q, hq, hQ, hQft, -, hgood⟩ := exists_affineGoodQuotient_of_isAffine K V
  let : Algebra Γ(Q.left, ⊤) Γ(V.left, ⊤) := q.left.appTop.hom.toAlgebra
  obtain ⟨𝒜, _, h0, h𝒜⟩ := exists_weight_grading K V Q q hq hgood fun r => rfl
  have hJV : JacobsonSpace V.left := LocallyOfFiniteType.jacobsonSpace V.hom
  have htrans : ∀ (p : 𝟙_ (Over 𝐒) ⟶ V) (t : 𝟙_ (Over 𝐒) ⟶ 𝔾) (s : (𝟙_ (Over 𝐒)).left),
      π.left ((p ≫ (TauCeti.translation V t).hom).left s) = π.left (p.left s) := by
    intro p t s
    have h1 : (p ≫ (TauCeti.translation V t).hom) ≫ π = p ≫ π := by
      rw [Category.assoc, translation_hom_comp_invariant 𝔾 V W π hπ t]
    exact congrArg (fun k : 𝟙_ (Over 𝐒) ⟶ W => k.left s) h1
  refine isAffine_of_separation q.left π.left (affineGoodQuotient_surjective 𝔾 V Q q hq hgood).surj
    hsurj (fun r => hinv _ ?_) hinj fun O v hvO => ?_
  · rw [← CommRingCat.comp_apply, ← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop,
      ← Scheme.Hom.comp_appTop, hq]
  -- A closed point `v₀` over `O` in the closure of `v`, as a rational point `p`.
  obtain ⟨v₀, ⟨hv₀, hv₀O⟩, hv₀c⟩ := nonempty_inter_closedPoints
    (Z := closure {v} ∩ (π.left ⁻¹ᵁ O : Set V.left)) ⟨v, subset_closure rfl, hvO⟩
    (isClosed_closure.isLocallyClosed.inter (π.left ⁻¹ᵁ O).isOpen.isLocallyClosed)
  obtain ⟨p, hp⟩ := exists_unitPoint_of_mem_closedPoints K V v₀ hv₀c
  have hS : Nonempty (𝟙_ (Over 𝐒)).left := inferInstanceAs (Nonempty (PrimeSpectrum K))
  obtain ⟨s₀⟩ := hS
  -- The fibre through `v₀` and the complement of the preimage of `O`.
  have hw : IsClosed ({π.left v₀} : Set W.left) := by
    have h1 := isClosed_range_unitPoint K W (p ≫ π) s₀
    have h2 : (p ≫ π).left s₀ = π.left v₀ := congrArg π.left (hp s₀)
    rwa [h2] at h1
  obtain ⟨f, g, hfg, hf, hg⟩ := exists_add_eq_one_of_disjoint
    (T := π.left ⁻¹' {π.left v₀}) (Z := (π.left ⁻¹ᵁ O : Set V.left)ᶜ)
    (hw.preimage π.left.continuous) (π.left ⁻¹ᵁ O).isOpen.isClosed_compl (by
      rw [Set.disjoint_left]
      intro x hx hxO
      have hx' : π.left x = π.left v₀ := hx
      exact hxO (show π.left x ∈ O from hx' ▸ hv₀O))
  obtain ⟨r, hr⟩ := (h0 _).mp (SetLike.coe_mem (DirectSum.decompose 𝒜 g 0))
  refine ⟨r, ?_, fun x hx => ?_⟩
  · -- The part of weight zero of `g` does not vanish at `v₀`.
    have h1 : p.left.appTop (DirectSum.decompose 𝒜 f 0 : Γ(V.left, ⊤)) = 0 :=
      appTop_decompose_zero K V 𝒜 h𝒜 p f fun t => appTop_eq_zero_of_notMem K V _ f (by
        rintro _ ⟨s, rfl⟩
        refine hf _ ?_
        change π.left ((p ≫ (TauCeti.translation V t).hom).left s) = π.left v₀
        rw [htrans, hp])
    have h2 : (DirectSum.decompose 𝒜 f 0 : Γ(V.left, ⊤)) + DirectSum.decompose 𝒜 g 0 = 1 := by
      have h3 := DirectSum.decompose_of_mem_same 𝒜 (SetLike.GradedOne.one_mem (A := 𝒜))
      rw [← hfg, DirectSum.decompose_add, hfg] at h3
      exact h3
    have h3 : v₀ ∈ V.left.basicOpen (q.left.appTop r) := by
      by_contra h4
      have h5 := appTop_eq_zero_of_notMem K V p (q.left.appTop r) (by
        rintro _ ⟨s, rfl⟩
        rwa [hp])
      rw [hr] at h5
      have h6 := congrArg p.left.appTop h2
      rw [map_add, h1, h5, add_zero, map_one] at h6
      have : Nontrivial Γ((𝟙_ (Over 𝐒)).left, ⊤) :=
        (Scheme.ΓSpecIso (CommRingCat.of K)).commRingCatIsoToRingEquiv.toEquiv.nontrivial
      exact zero_ne_one h6
    exact (specializes_iff_mem_closure.mpr hv₀).mem_open (V.left.basicOpen _).isOpen h3
  · -- It vanishes outside the preimage of `O`.
    by_contra hxO
    obtain ⟨z, ⟨hz, hzO⟩, hzc⟩ := nonempty_inter_closedPoints
      (Z := (V.left.basicOpen (q.left.appTop r) : Set V.left) ∩ (π.left ⁻¹ᵁ O : Set V.left)ᶜ)
      ⟨x, hx, hxO⟩ ((V.left.basicOpen _).isOpen.isLocallyClosed.inter
        (π.left ⁻¹ᵁ O).isOpen.isClosed_compl.isLocallyClosed)
    obtain ⟨y, hy⟩ := exists_unitPoint_of_mem_closedPoints K V z hzc
    have h1 : y.left.appTop (DirectSum.decompose 𝒜 g 0 : Γ(V.left, ⊤)) = 0 :=
      appTop_decompose_zero K V 𝒜 h𝒜 y g fun t => appTop_eq_zero_of_notMem K V _ g (by
        rintro _ ⟨s, rfl⟩
        refine hg _ fun h2 => hzO ?_
        have h3 : π.left ((y ≫ (TauCeti.translation V t).hom).left s) ∈ O := h2
        rw [htrans, hy] at h3
        exact h3)
    let := V.hom.hironaka_sectionsAlgebra ⊤
    obtain ⟨y₀, -, hne, hmem⟩ := exists_value_unitPoint K V (specMap_sectionsAlgebra_top K V) y
    rw [← hr] at h1
    refine (hmem z ⟨s₀, hy s₀⟩ _).mp hz ((hne _).mp h1)

/-- Let `A` be a graded algebra over its part of degree zero `A₀`, let `I` be an ideal that contains
the part of degree zero of each of its elements, and let `p` be a prime of `A₀` in the image of the
spectrum of `A` that contains the preimage of `I`. Then `p` is the preimage of a prime of `A`
containing `I`. -/
private theorem exists_prime_of_degree_zero {A₀ A : Type*} [CommRing A₀] [CommRing A]
    [Algebra A₀ A] (𝒜 : ℤ → Submodule A₀ A) [GradedRing 𝒜]
    (h₀ : ∀ a, a ∈ 𝒜 0 ↔ ∃ r, algebraMap A₀ A r = a) {I : Ideal A}
    (hI : ∀ b ∈ I, (DirectSum.decompose 𝒜 b 0 : A) ∈ I) (p : PrimeSpectrum A₀)
    (hp : p ∈ Set.range (PrimeSpectrum.comap (algebraMap A₀ A)))
    (hpI : ∀ r, algebraMap A₀ A r ∈ I → r ∈ p.asIdeal) :
    ∃ P : PrimeSpectrum A, I ≤ P.asIdeal ∧ PrimeSpectrum.comap (algebraMap A₀ A) P = p := by
  classical
  obtain ⟨P₀, hP₀⟩ := hp
  have hmemP₀ : ∀ r, algebraMap A₀ A r ∈ P₀.asIdeal ↔ r ∈ p.asIdeal := by
    intro r
    rw [← hP₀, PrimeSpectrum.comap_asIdeal, Ideal.mem_comap]
  have hhom : ∀ x ∈ p.asIdeal.map (algebraMap A₀ A),
      (DirectSum.decompose 𝒜 x 0 : A) ∈ p.asIdeal.map (algebraMap A₀ A) := by
    intro x hx
    have h1 : (Ideal.span (algebraMap A₀ A '' (p.asIdeal : Set A₀))).IsHomogeneous 𝒜 :=
      Ideal.homogeneous_span 𝒜 _ (by
        rintro _ ⟨r, -, rfl⟩
        exact ⟨0, (h₀ _).mpr ⟨r, rfl⟩⟩)
    exact h1 0 hx
  have hle : p.asIdeal.map (algebraMap A₀ A) ≤ P₀.asIdeal :=
    Ideal.map_le_iff_le_comap.mpr fun r hr => (hmemP₀ r).mpr hr
  let ρ : A₀ →+* A ⧸ I := (Ideal.Quotient.mk I).comp (algebraMap A₀ A)
  have h1 : p ∈ Set.range (PrimeSpectrum.comap ρ) := by
    rw [PrimeSpectrum.mem_range_comap_iff]
    refine le_antisymm ?_ Ideal.le_comap_map
    intro r hr
    have h2 : Ideal.Quotient.mk I (algebraMap A₀ A r) ∈
        (p.asIdeal.map (algebraMap A₀ A)).map (Ideal.Quotient.mk I) := by
      rw [Ideal.map_map]
      exact hr
    obtain ⟨x, hx, hxr⟩ := (Ideal.mem_map_iff_of_surjective _
      Ideal.Quotient.mk_surjective).mp h2
    have h3 : algebraMap A₀ A r - x ∈ I := Ideal.Quotient.eq.mp hxr.symm
    have h4 := hI _ h3
    have h5 : (DirectSum.decompose 𝒜 (algebraMap A₀ A r - x) 0 : A) =
        algebraMap A₀ A r - DirectSum.decompose 𝒜 x 0 := by
      rw [DirectSum.decompose_sub]
      refine (AddSubgroupClass.coe_sub _ _).trans ?_
      rw [DirectSum.decompose_of_mem_same 𝒜 ((h₀ _).mpr ⟨r, rfl⟩)]
    obtain ⟨s, hs⟩ := (h₀ _).mp (SetLike.coe_mem (DirectSum.decompose 𝒜 x 0))
    have h6 : s ∈ p.asIdeal := (hmemP₀ s).mp (hle (hs ▸ hhom x hx))
    have h7 : r - s ∈ p.asIdeal := hpI _ (by rwa [map_sub, hs, ← h5])
    have h8 := p.asIdeal.add_mem h7 h6
    rwa [sub_add_cancel] at h8
  obtain ⟨P, hP⟩ := h1
  refine ⟨PrimeSpectrum.comap (Ideal.Quotient.mk I) P, ?_, ?_⟩
  · intro a ha
    change Ideal.Quotient.mk I a ∈ P.asIdeal
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr ha]
    exact zero_mem _
  · rw [← hP]
    rfl

/-- Let `V` be an affine scheme of finite type over an algebraically closed field of
characteristic zero with an action of `𝔾ₘ` and an affine good quotient `q : V → Q`. The image of
a closed subset that is stable under translations is closed. -/
theorem isClosed_image_of_affineGoodQuotient [IsAlgClosed K] [CharZero K] (V Q : Over 𝐒)
    [IsAffine V.left] [IsAffine Q.left] [LocallyOfFiniteType V.hom] [ModObj 𝔾 V] (q : V ⟶ Q)
    (hq : (γ[𝔾, V]).left ≫ q.left = (snd 𝔾 V).left ≫ q.left)
    (hgood : affineGoodQuotient 𝔾 V Q inferInstance q (by ext; exact hq)) {Z : Set V.left}
    (hZ : IsClosed Z) (hZt : ∀ t : 𝟙_ (Over 𝐒) ⟶ 𝔾, ∀ z ∈ Z,
      (TauCeti.translation V t).hom.left z ∈ Z) : IsClosed (q.left '' Z) := by
  classical
  let : Algebra Γ(Q.left, ⊤) Γ(V.left, ⊤) := q.left.appTop.hom.toAlgebra
  have halg : ∀ r, algebraMap Γ(Q.left, ⊤) Γ(V.left, ⊤) r = q.left.appTop r := fun r => rfl
  obtain ⟨𝒜, _, h0, h𝒜⟩ := exists_weight_grading K V Q q hq hgood halg
  have hJV : JacobsonSpace V.left := LocallyOfFiniteType.jacobsonSpace V.hom
  have hS : Nonempty (𝟙_ (Over 𝐒)).left := inferInstanceAs (Nonempty (PrimeSpectrum K))
  obtain ⟨s₀⟩ := hS
  let hV : V.left ≃ₜ PrimeSpectrum Γ(V.left, ⊤) := Scheme.homeoOfIso V.left.isoSpec
  let hQ : Q.left ≃ₜ PrimeSpectrum Γ(Q.left, ⊤) := Scheme.homeoOfIso Q.left.isoSpec
  have hVm : ∀ (z : V.left) (a : Γ(V.left, ⊤)), a ∈ (hV z).asIdeal ↔ z ∉ V.left.basicOpen a := by
    intro z a
    rw [← Scheme.toSpecΓ_preimage_basicOpen]
    exact not_not.symm
  have hQm : ∀ (y : Q.left) (r : Γ(Q.left, ⊤)), r ∈ (hQ y).asIdeal ↔ y ∉ Q.left.basicOpen r := by
    intro y r
    rw [← Scheme.toSpecΓ_preimage_basicOpen]
    exact not_not.symm
  have hpre : ∀ r, q.left ⁻¹ᵁ Q.left.basicOpen r = V.left.basicOpen (q.left.appTop r) := fun r =>
    Scheme.preimage_basicOpen q.left r
  have hcomm : ∀ z, PrimeSpectrum.comap (algebraMap Γ(Q.left, ⊤) Γ(V.left, ⊤)) (hV z) =
      hQ (q.left z) := by
    intro z
    apply PrimeSpectrum.ext
    ext r
    rw [PrimeSpectrum.comap_asIdeal, Ideal.mem_comap, halg, hVm, hQm, ← hpre]
    rfl
  let I : Ideal Γ(V.left, ⊤) := PrimeSpectrum.vanishingIdeal (hV '' Z)
  have hIm : ∀ a, a ∈ I ↔ ∀ z ∈ Z, z ∉ V.left.basicOpen a := by
    intro a
    rw [PrimeSpectrum.mem_vanishingIdeal, Set.forall_mem_image]
    exact forall₂_congr fun z _ => hVm z a
  have hI0 : ∀ b ∈ I, (DirectSum.decompose 𝒜 b 0 : Γ(V.left, ⊤)) ∈ I := by
    intro b hb
    rw [hIm] at hb ⊢
    intro z hz hzb
    obtain ⟨v, ⟨hv, hvb⟩, hvc⟩ := nonempty_inter_closedPoints
      (Z := Z ∩ (V.left.basicOpen (DirectSum.decompose 𝒜 b 0 : Γ(V.left, ⊤)) : Set V.left))
      ⟨z, hz, hzb⟩ (hZ.isLocallyClosed.inter (V.left.basicOpen _).isOpen.isLocallyClosed)
    obtain ⟨p, hp⟩ := exists_unitPoint_of_mem_closedPoints K V v hvc
    have h1 := appTop_decompose_zero K V 𝒜 h𝒜 p b fun t => appTop_eq_zero_of_notMem K V _ b (by
      rintro _ ⟨s, rfl⟩
      refine hb _ ?_
      change (TauCeti.translation V t).hom.left (p.left s) ∈ Z
      rw [hp]
      exact hZt t v hv)
    let := V.hom.hironaka_sectionsAlgebra ⊤
    obtain ⟨p₀, -, hne, hmem⟩ := exists_value_unitPoint K V (specMap_sectionsAlgebra_top K V) p
    exact (hmem v ⟨s₀, hp s₀⟩ _).mp hvb ((hne _).mp h1)
  have himage : q.left '' Z = ⋂ r : {r : Γ(Q.left, ⊤) // q.left.appTop r ∈ I},
      ((Q.left.basicOpen r.1 : Q.left.Opens) : Set Q.left)ᶜ := by
    ext y
    rw [Set.mem_iInter]
    constructor
    · rintro ⟨z, hz, rfl⟩ ⟨r, hr⟩ hy
      refine (hIm _).mp hr z hz ?_
      rw [← hpre]
      exact hy
    · intro hy
      obtain ⟨z₀, hz₀⟩ := (affineGoodQuotient_surjective 𝔾 V Q q hq hgood).surj y
      obtain ⟨P, hIP, hP⟩ := exists_prime_of_degree_zero 𝒜 h0 hI0 (hQ y)
        ⟨hV z₀, by rw [hcomm, hz₀]⟩ fun r hr => (hQm y r).mpr (hy ⟨r, hr⟩)
      obtain ⟨z, rfl⟩ := hV.surjective P
      refine ⟨z, ?_, hQ.injective (by rw [← hcomm, hP])⟩
      have h1 : hV z ∈ PrimeSpectrum.zeroLocus (I : Set Γ(V.left, ⊤)) := hIP
      rw [PrimeSpectrum.zeroLocus_vanishingIdeal_eq_closure,
        (hV.isClosed_image.mpr hZ).closure_eq] at h1
      obtain ⟨z', hz', h2⟩ := h1
      exact hV.injective h2 ▸ hz'
  rw [himage]
  exact isClosed_iInter fun r => (Q.left.basicOpen r.1).isOpen.isClosed_compl

/-- Let `V` be an affine scheme of finite type over an algebraically closed field of
characteristic zero with an action of `𝔾ₘ` and an affine good quotient `q : V → Q`. Two rational
points with closed orbits and the same image in `Q` are translates of each other. -/
theorem exists_translation_eq_of_affineGoodQuotient [IsAlgClosed K] [CharZero K] (V Q : Over 𝐒)
    [IsAffine V.left] [IsAffine Q.left] [LocallyOfFiniteType V.hom] [ModObj 𝔾 V] (q : V ⟶ Q)
    (hq : (γ[𝔾, V]).left ≫ q.left = (snd 𝔾 V).left ≫ q.left)
    (hgood : affineGoodQuotient 𝔾 V Q inferInstance q (by ext; exact hq))
    (p₁ p₂ : 𝟙_ (Over 𝐒) ⟶ V) (h₁ : IsClosed (Set.range (TauCeti.orbitMap 𝔾 p₁).left))
    (h₂ : IsClosed (Set.range (TauCeti.orbitMap 𝔾 p₂).left)) (h : p₁ ≫ q = p₂ ≫ q) :
    ∃ t : 𝟙_ (Over 𝐒) ⟶ 𝔾, p₁ ≫ (TauCeti.translation V t).hom = p₂ := by
  classical
  let : Algebra Γ(Q.left, ⊤) Γ(V.left, ⊤) := q.left.appTop.hom.toAlgebra
  obtain ⟨𝒜, _, h0, h𝒜⟩ := exists_weight_grading K V Q q hq hgood fun r => rfl
  have hJV : JacobsonSpace V.left := LocallyOfFiniteType.jacobsonSpace V.hom
  have hG : LocallyOfFiniteType (𝔾).hom := locallyOfFiniteType_groupScheme K _
  have hJG : JacobsonSpace (𝔾).left := LocallyOfFiniteType.jacobsonSpace (𝔾).hom
  have hS : Nonempty (𝟙_ (Over 𝐒)).left := inferInstanceAs (Nonempty (PrimeSpectrum K))
  obtain ⟨s₀⟩ := hS
  -- A closed point of the orbit of `p` is a translate of `p`.
  have horb : ∀ (p : 𝟙_ (Over 𝐒) ⟶ V) (v : V.left), v ∈ closedPoints V.left →
      v ∈ Set.range (TauCeti.orbitMap 𝔾 p).left →
      ∃ t : 𝟙_ (Over 𝐒) ⟶ 𝔾, ∀ s, (p ≫ (TauCeti.translation V t).hom).left s = v := by
    rintro p v hv ⟨g, hg⟩
    obtain ⟨g', hg', hgc⟩ := nonempty_inter_closedPoints
      (Z := (TauCeti.orbitMap 𝔾 p).left ⁻¹' {v}) ⟨g, hg⟩
      ((mem_closedPoints_iff.mp hv).preimage
        (TauCeti.orbitMap 𝔾 p).left.continuous).isLocallyClosed
    obtain ⟨t, ht⟩ := exists_unitPoint_of_mem_closedPoints K 𝔾 g' hgc
    refine ⟨t, fun s => ?_⟩
    have h1 : p ≫ (TauCeti.translation V t).hom = t ≫ TauCeti.orbitMap 𝔾 p := by
      rw [TauCeti.comp_translation_hom, TauCeti.comp_orbitMap, toUnit_unit, Category.id_comp,
        Category.id_comp]
    rw [h1]
    exact (congrArg (TauCeti.orbitMap 𝔾 p).left (ht s)).trans hg'
  by_cases hdis : Disjoint (Set.range (TauCeti.orbitMap 𝔾 p₁).left)
      (Set.range (TauCeti.orbitMap 𝔾 p₂).left)
  · exfalso
    obtain ⟨f, g, hfg, hf, hg⟩ := exists_add_eq_one_of_disjoint h₁ h₂ hdis
    have htr : ∀ (p : 𝟙_ (Over 𝐒) ⟶ V) (t : 𝟙_ (Over 𝐒) ⟶ 𝔾) (s : (𝟙_ (Over 𝐒)).left),
        (p ≫ (TauCeti.translation V t).hom).left s ∈ Set.range (TauCeti.orbitMap 𝔾 p).left := by
      intro p t s
      have h1 : p ≫ (TauCeti.translation V t).hom = t ≫ TauCeti.orbitMap 𝔾 p := by
        rw [TauCeti.comp_translation_hom, TauCeti.comp_orbitMap, toUnit_unit, Category.id_comp,
          Category.id_comp]
      rw [h1]
      exact ⟨t.left s, rfl⟩
    have h3 := appTop_decompose_zero K V 𝒜 h𝒜 p₁ f fun t => appTop_eq_zero_of_notMem K V _ f (by
      rintro _ ⟨s, rfl⟩
      exact hf _ (htr p₁ t s))
    have h4 := appTop_decompose_zero K V 𝒜 h𝒜 p₂ g fun t => appTop_eq_zero_of_notMem K V _ g (by
      rintro _ ⟨s, rfl⟩
      exact hg _ (htr p₂ t s))
    have h5 : (DirectSum.decompose 𝒜 f 0 : Γ(V.left, ⊤)) + DirectSum.decompose 𝒜 g 0 = 1 := by
      have h6 := DirectSum.decompose_of_mem_same 𝒜 (SetLike.GradedOne.one_mem (A := 𝒜))
      rw [← hfg, DirectSum.decompose_add, hfg] at h6
      exact h6
    obtain ⟨r, hr⟩ := (h0 _).mp (SetLike.coe_mem (DirectSum.decompose 𝒜 f 0))
    have h7 : p₂.left.appTop (DirectSum.decompose 𝒜 f 0 : Γ(V.left, ⊤)) = 0 := by
      have h8 := congrArg (fun k : 𝟙_ (Over 𝐒) ⟶ Q => k.left.appTop r) h
      simp only [Over.comp_left, Scheme.Hom.comp_appTop, CommRingCat.comp_apply] at h8
      rw [← hr, ← h8, hr, h3]
    have h9 := congrArg p₂.left.appTop h5
    rw [map_add, h7, h4, add_zero, map_one] at h9
    have : Nontrivial Γ((𝟙_ (Over 𝐒)).left, ⊤) :=
      (Scheme.ΓSpecIso (CommRingCat.of K)).commRingCatIsoToRingEquiv.toEquiv.nontrivial
    exact zero_ne_one h9
  · obtain ⟨v, hv₁, hv₂⟩ := Set.not_disjoint_iff.mp hdis
    obtain ⟨w, ⟨hw₁, hw₂⟩, hwc⟩ := nonempty_inter_closedPoints
      (Z := Set.range (TauCeti.orbitMap 𝔾 p₁).left ∩ Set.range (TauCeti.orbitMap 𝔾 p₂).left)
      ⟨v, hv₁, hv₂⟩ (h₁.inter h₂).isLocallyClosed
    obtain ⟨t₁, ht₁⟩ := horb p₁ w hwc hw₁
    obtain ⟨t₂, ht₂⟩ := horb p₂ w hwc hw₂
    have h3 : p₁ ≫ (TauCeti.translation V t₁).hom = p₂ ≫ (TauCeti.translation V t₂).hom := by
      apply (show Function.Injective (fun k : 𝟙_ (Over 𝐒) ⟶ V =>
          pointEquivClosedPoint V.hom ⟨k.left, Over.w k⟩) from fun k k' hk => by
        have h4 := (pointEquivClosedPoint V.hom).injective hk
        exact Over.OverMorphism.ext (congrArg Subtype.val h4))
      apply Subtype.ext
      rw [pointEquivClosedPoint_apply_coe, pointEquivClosedPoint_apply_coe]
      exact (ht₁ _).trans (ht₂ _).symm
    refine ⟨t₁ * t₂⁻¹, ?_⟩
    have h5 : ∀ (p : 𝟙_ (Over 𝐒) ⟶ V) (t : 𝟙_ (Over 𝐒) ⟶ 𝔾),
        p ≫ (TauCeti.translation V t).hom = t • p := by
      intro p t
      rw [TauCeti.comp_translation_hom, toUnit_unit, Category.id_comp]
    rw [h5, h5] at h3
    rw [h5, mul_comm, SemigroupAction.mul_smul, h3, ← SemigroupAction.mul_smul, inv_mul_cancel]
    exact MulAction.one_smul _

end HodgeAtoms
