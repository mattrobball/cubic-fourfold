module

public import TauCeti.AlgebraicGeometry.NormalCone.Basic
public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.smooth_ambient_cone_geometry.normal_cone_functorial_map.normal_cone_chart
import TauCeti.RingTheory.GradedAlgebra.Basic
import TauCeti.RingTheory.Ideal.AssociatedGraded
import TauCeti.RingTheory.Spectrum.Prime.Topology
import Mathlib.AlgebraicGeometry.PullbackCarrier

/-!
# Open and closed subsets of a normal cone

The coordinate ring of an affine chart of a normal cone is graded by the natural numbers, and its
idempotents lie in degree zero. Hence an open and closed subset of the cone which contains the image
of a section is the whole cone. Over an affine ambient scheme the cone has a section.
-/

public section

open CategoryTheory AlgebraicGeometry Limits

universe u

namespace HodgeAtoms

section Algebra

variable {A σ : Type*} [CommRing A] [SetLike σ A] [AddSubgroupClass σ A] (𝒜 : ℕ → σ)
  [GradedRing 𝒜]

/-- An idempotent of a commutative ring graded by the natural numbers is its component of degree
zero. -/
private theorem coe_decompose_zero_of_isIdempotentElem {e : A} (he : IsIdempotentElem e) :
    (DirectSum.decompose 𝒜 e 0 : A) = e := by
  have hp : IsIdempotentElem (GradedRing.projZeroRingHom 𝒜 e) := he.map _
  have hpp : GradedRing.projZeroRingHom 𝒜 (GradedRing.projZeroRingHom 𝒜 e) =
      GradedRing.projZeroRingHom 𝒜 e := by
    rw [GradedRing.projZeroRingHom_apply, GradedRing.projZeroRingHom_apply]
    exact DirectSum.decompose_of_mem_same 𝒜 (SetLike.coe_mem _)
  have key : ∀ f : A, IsIdempotentElem f → GradedRing.projZeroRingHom 𝒜 f = 0 → f = 0 :=
    fun f hf h0 => TauCeti.GradedAlgebra.eq_zero_of_isIdempotentElem_of_decompose_zero (𝒜 := 𝒜)
      (fun p hp => absurd (Nat.zero_le p) hp) hf h0
  have h1 := key (e * (1 - GradedRing.projZeroRingHom 𝒜 e)) (he.mul hp.one_sub) (by
    rw [map_mul, map_sub, map_one, hpp, mul_sub, mul_one, hp.eq, sub_self])
  have h2 := key ((1 - e) * GradedRing.projZeroRingHom 𝒜 e) (he.one_sub.mul hp) (by
    rw [map_mul, map_sub, map_one, hpp, sub_mul, one_mul, hp.eq, sub_self])
  rw [← GradedRing.projZeroRingHom_apply]
  linear_combination h2 - h1

variable {R : Type u} [CommRing R] (I : Ideal R)

/-- An element of degree zero of the associated graded ring comes from the ring. -/
private theorem exists_algebraMap_eq_of_zero (x : I.AssociatedGraded) :
    ∃ r : R, algebraMap R I.AssociatedGraded r =
      (DirectSum.decompose (Ideal.AssociatedGraded.grade I) x 0 : I.AssociatedGraded) := by
  obtain ⟨y, hy⟩ := Submodule.Quotient.mk_surjective _ (x 0)
  refine ⟨y, ?_⟩
  rw [Ideal.AssociatedGraded.coe_decompose_grade, ← hy, ← Ideal.AssociatedGraded.mk_apply,
    Ideal.AssociatedGraded.mk_zero]

/-- An idempotent of the associated graded ring comes from the ring. -/
private theorem exists_algebraMap_eq_of_isIdempotentElem {e : I.AssociatedGraded}
    (he : IsIdempotentElem e) : ∃ r : R, algebraMap R I.AssociatedGraded r = e := by
  obtain ⟨r, hr⟩ := exists_algebraMap_eq_of_zero I e
  exact ⟨r, hr.trans
    (coe_decompose_zero_of_isIdempotentElem (Ideal.AssociatedGraded.grade I) he)⟩

/-- A ring endomorphism with values in the range of an injective ring map `j` factors through
`j`. -/
private theorem exists_lift_of_mem_range {Q D : Type*} [CommRing Q] [CommRing D] (j : Q →+* D)
    (hj : Function.Injective j) (p : D →+* D) (hp : ∀ x, p x ∈ j.range) :
    ∃ τ : D →+* Q, ∀ x, j (τ x) = p x := by
  have hjb : Function.Bijective j.rangeRestrict :=
    ⟨fun a b h => hj (congrArg Subtype.val h), j.rangeRestrict_surjective⟩
  refine ⟨(RingEquiv.ofBijective j.rangeRestrict hjb).symm.toRingHom.comp
    (p.codRestrict j.range hp), fun x => ?_⟩
  exact congrArg Subtype.val ((RingEquiv.ofBijective j.rangeRestrict hjb).apply_symm_apply
    (p.codRestrict j.range hp x))

include 𝒜 in
/-- If the part of degree zero of a graded ring is the image of an injective ring map `j`, then `j`
has a retraction. -/
private theorem exists_retraction_of_degree_zero {Q : Type*} [CommRing Q] (j : Q →+* A)
    (hj : Function.Injective j) (h0 : ∀ q, j q ∈ 𝒜 0)
    (hr : ∀ x, (DirectSum.decompose 𝒜 x 0 : A) ∈ j.range) :
    ∃ τ : A →+* Q, ∀ q, τ (j q) = q := by
  obtain ⟨τ, hτ⟩ := exists_lift_of_mem_range j hj (GradedRing.projZeroRingHom 𝒜) hr
  exact ⟨τ, fun q => hj ((hτ _).trans (DirectSum.decompose_of_mem_same 𝒜 (h0 q)))⟩

/-- A map of commutative rings factors through a surjective map if its kernel is larger. -/
private theorem exists_factor {A B D : CommRingCat.{u}} (f : A ⟶ B)
    (hf : Function.Surjective f.hom) (g : A ⟶ D) (h : ∀ a, f.hom a = 0 → g.hom a = 0) :
    ∃ σ : B ⟶ D, ∀ a, σ.hom (f.hom a) = g.hom a := by
  have hle : RingHom.ker f.hom ≤ RingHom.ker g.hom := h
  exact ⟨CommRingCat.ofHom (f.hom.liftOfRightInverse (Function.surjInv hf)
      (Function.rightInverse_surjInv hf) ⟨g.hom, hle⟩),
    fun a => congrArg (fun k => k a) (f.hom.liftOfRightInverse_comp (Function.surjInv hf)
      (Function.rightInverse_surjInv hf) ⟨g.hom, hle⟩)⟩

/-- The projection of the associated graded ring to its part of degree zero. -/
private theorem exists_augmentation :
    ∃ τ : I.AssociatedGraded →+* R ⧸ I,
      ∀ r : R, τ (algebraMap R I.AssociatedGraded r) = Ideal.Quotient.mk I r := by
  have hjm : ∀ r : R, algebraMap (R ⧸ I) I.AssociatedGraded (Ideal.Quotient.mk I r) =
      algebraMap R I.AssociatedGraded r :=
    fun r => Ideal.AssociatedGraded.algebraMap_quotient_mk r
  obtain ⟨τ, hτ⟩ := exists_retraction_of_degree_zero (Ideal.AssociatedGraded.grade I)
    (algebraMap (R ⧸ I) I.AssociatedGraded)
    Ideal.AssociatedGraded.algebraMap_quotient_injective
    (fun q => by
      obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective q
      have h := Ideal.AssociatedGraded.of_mem_grade 0
        (Submodule.Quotient.mk (⟨r, I.mem_pow_zero r⟩ : ↥(I ^ 0)) : I.GradedPiece 0)
      rwa [← Ideal.AssociatedGraded.mk_apply, Ideal.AssociatedGraded.mk_zero, ← hjm] at h)
    (fun x => by
      obtain ⟨r, hr⟩ := exists_algebraMap_eq_of_zero I x
      exact ⟨Ideal.Quotient.mk I r, (hjm r).trans hr⟩)
  exact ⟨τ, fun r => (congrArg τ (hjm r)).symm.trans (hτ _)⟩

/-- The structure map of the associated graded ring of the kernel of a surjective ring map factors
through that map. -/
private theorem exists_factor_of_surjective {B : CommRingCat.{u}} (f : CommRingCat.of R ⟶ B)
    (hf : Function.Surjective f.hom) (hI : I = RingHom.ker f.hom) :
    ∃ σ : B ⟶ CommRingCat.of I.AssociatedGraded,
      ∀ r : R, σ.hom (f.hom r) = algebraMap R I.AssociatedGraded r := by
  obtain ⟨g, hg⟩ : ∃ g : CommRingCat.of R ⟶ CommRingCat.of I.AssociatedGraded,
      ∀ a : R, g.hom a = algebraMap R I.AssociatedGraded a :=
    ⟨CommRingCat.ofHom (algebraMap R I.AssociatedGraded), fun _ => rfl⟩
  obtain ⟨σ, hσ⟩ := exists_factor f hf g (fun a ha =>
    (hg a).trans ((Ideal.AssociatedGraded.algebraMap_eq_zero_iff (I := I) a).mpr (hI.ge ha)))
  exact ⟨σ, fun r => (hσ r).trans (hg r)⟩

/-- For a surjective ring map with kernel `I`, the projection of the associated graded ring of `I`
to degree zero is a retraction of every such factorization. -/
private theorem exists_retraction {B : CommRingCat.{u}} (f : CommRingCat.of R ⟶ B)
    (hf : Function.Surjective f.hom) (hI : I = RingHom.ker f.hom)
    (σ : B ⟶ CommRingCat.of I.AssociatedGraded)
    (hσ : ∀ r : R, σ.hom (f.hom r) = algebraMap R I.AssociatedGraded r) :
    ∃ ρ : CommRingCat.of I.AssociatedGraded ⟶ B, σ ≫ ρ = 𝟙 B := by
  obtain ⟨τ, hτ⟩ := exists_augmentation I
  have hle : ∀ a ∈ I, f.hom a = 0 := fun a ha => by
    rw [hI] at ha
    exact ha
  refine ⟨CommRingCat.ofHom ((Ideal.Quotient.lift I f.hom hle).comp τ), ?_⟩
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro b
  obtain ⟨a, rfl⟩ := hf b
  show Ideal.Quotient.lift I f.hom hle (τ (σ.hom (f.hom a))) = f.hom a
  rw [hσ, hτ, Ideal.Quotient.lift_mk]

end Algebra

/-- The affine chart of the normal cone of a closed immersion over an affine open subset of the
target. -/
private theorem exists_affine_chart {U T : Scheme.{u}} (i : U ⟶ T) [IsClosedImmersion i]
    (O : T.affineOpens) (hV : IsAffineOpen (i ⁻¹ᵁ O.1)) :
    ∃ (σ : Γ(U, i ⁻¹ᵁ O.1) ⟶ CommRingCat.of (i.ker.ideal O).AssociatedGraded)
      (κ : Spec (CommRingCat.of (i.ker.ideal O).AssociatedGraded) ⟶ i.normalCone),
      (∀ r, σ.hom ((i.app O.1).hom r) =
        algebraMap Γ(T, O.1) (i.ker.ideal O).AssociatedGraded r) ∧
        IsPullback κ (Spec.map σ) i.normalConeToBase hV.fromSpec := by
  obtain ⟨σ, hσ⟩ := exists_factor_of_surjective (i.ker.ideal O) (i.app O.1)
    (i.app_surjective O.1 O.2) (Scheme.Hom.ker_apply i O)
  obtain ⟨κ, -, hκ⟩ :=
    Stack.SmoothAmbientConeGeometry.exists_normalCone_chart i O hV σ.hom (RingHom.ext hσ)
  exact ⟨σ, κ, hσ, hκ⟩

/-- For an affine scheme the inclusion of the whole scheme is an isomorphism. -/
private theorem isIso_fromSpec_of_eq_top {U : Scheme.{u}} [IsAffine U] {V : U.Opens}
    (hV : IsAffineOpen V) (h : V = ⊤) : IsIso hV.fromSpec := by
  subst h
  rw [IsAffineOpen.fromSpec_top]
  infer_instance

/-- The normal cone of a closed subscheme of an affine scheme has a section. -/
theorem exists_section_normalConeToBase {U T : Scheme.{u}} [IsAffine T] (i : U ⟶ T)
    [IsClosedImmersion i] : ∃ s : U ⟶ i.normalCone, s ≫ i.normalConeToBase = 𝟙 U := by
  have hU : IsAffine U := isAffine_of_isAffineHom i
  have hV : IsAffineOpen (i ⁻¹ᵁ (⊤ : T.Opens)) := (isAffineOpen_top T).preimage i
  have hiso : IsIso hV.fromSpec := isIso_fromSpec_of_eq_top hV rfl
  obtain ⟨σ, κ, hσ, hκ⟩ := exists_affine_chart i ⟨⊤, isAffineOpen_top T⟩ hV
  obtain ⟨ρ, hρ⟩ := exists_retraction (i.ker.ideal ⟨⊤, isAffineOpen_top T⟩) (i.app ⊤)
    (i.app_surjective ⊤ (isAffineOpen_top T)) (Scheme.Hom.ker_apply i ⟨⊤, isAffineOpen_top T⟩) σ hσ
  have hsec : Spec.map ρ ≫ Spec.map σ = 𝟙 _ := by
    rw [← Spec.map_comp, hρ, Spec.map_id]
  refine ⟨inv hV.fromSpec ≫ Spec.map ρ ≫ κ, ?_⟩
  rw [Category.assoc, Category.assoc, hκ.w, reassoc_of% hsec, IsIso.inv_hom_id]

/-- An open and closed subset of the normal cone of a closed immersion which contains the image of a
section is the whole cone. -/
theorem eq_top_of_isClosed_of_range_subset {U T : Scheme.{u}} (i : U ⟶ T) [IsClosedImmersion i]
    (s : U ⟶ i.normalCone) (hs : s ≫ i.normalConeToBase = 𝟙 U) (O : i.normalCone.Opens)
    (hO : IsClosed (O : Set i.normalCone)) (h : Set.range s ⊆ O) : O = ⊤ := by
  rw [eq_top_iff]
  intro x _
  obtain ⟨W, hW, hxW, -⟩ := exists_isAffineOpen_mem_and_subset
    (x := i (i.normalConeToBase x)) (U := ⊤) trivial
  have hV : IsAffineOpen (i ⁻¹ᵁ W) := hW.preimage i
  obtain ⟨σ, κ, hσ, hκ⟩ := exists_affine_chart i ⟨W, hW⟩ hV
  -- the point lies in the chart
  have hx : i.normalConeToBase x ∈ Set.range hV.fromSpec := by
    rw [hV.range_fromSpec]
    exact hxW
  obtain ⟨z, rfl⟩ : x ∈ Set.range κ := by
    have h1 : x ∈ Set.range (pullback.fst i.normalConeToBase hV.fromSpec) := by
      rw [Scheme.Pullback.range_fst]
      exact hx
    obtain ⟨y, rfl⟩ := h1
    refine ⟨hκ.isoPullback.inv y, ?_⟩
    rw [← Scheme.Hom.comp_apply, hκ.isoPullback_inv_fst]
  -- the open subset is given by an idempotent of degree zero
  obtain ⟨e, he, hOe⟩ := PrimeSpectrum.isClopen_iff.mp
    (show IsClopen (κ ⁻¹' (O : Set i.normalCone)) from
      ⟨hO.preimage κ.continuous, O.isOpen.preimage κ.continuous⟩)
  obtain ⟨r, hr⟩ := exists_algebraMap_eq_of_isIdempotentElem _ he
  have hσr : σ.hom ((i.app W).hom r) = e := (hσ r).trans hr
  let s' : Spec Γ(U, i ⁻¹ᵁ W) ⟶
      Spec (CommRingCat.of (i.ker.ideal ⟨W, hW⟩).AssociatedGraded) :=
    hκ.lift (hV.fromSpec ≫ s) (𝟙 _) (by rw [Category.assoc, hs, Category.comp_id, Category.id_comp])
  have hs'κ : s' ≫ κ = hV.fromSpec ≫ s := hκ.lift_fst _ _ _
  have hs'σ : s' ≫ Spec.map σ = 𝟙 _ := hκ.lift_snd _ _ _
  have hunit : IsUnit ((i.app W).hom r) := by
    rw [← PrimeSpectrum.basicOpen_eq_top_iff, eq_top_iff]
    intro y _
    have h1 : s' y ∈ κ ⁻¹' (O : Set i.normalCone) := by
      show (s' ≫ κ) y ∈ (O : Set i.normalCone)
      rw [hs'κ]
      exact h ⟨hV.fromSpec y, rfl⟩
    rw [hOe] at h1
    have h2 : Spec.map σ (s' y) = y := by
      show (s' ≫ Spec.map σ) y = y
      rw [hs'σ]
      rfl
    have h3 : Spec.map σ (s' y) ∈
        PrimeSpectrum.basicOpen ((i.app W).hom r) := by
      show σ.hom ((i.app W).hom r) ∉ (s' y).asIdeal
      rw [hσr]
      exact h1
    rwa [h2] at h3
  have he1 : e = 1 := by
    have h1 : IsUnit e := hσr ▸ hunit.map σ.hom
    exact h1.mul_left_cancel (he.eq.trans (mul_one e).symm)
  have hz : z ∈ κ ⁻¹' (O : Set i.normalCone) := by
    rw [hOe, he1, PrimeSpectrum.basicOpen_one]
    trivial
  exact hz

end HodgeAtoms
