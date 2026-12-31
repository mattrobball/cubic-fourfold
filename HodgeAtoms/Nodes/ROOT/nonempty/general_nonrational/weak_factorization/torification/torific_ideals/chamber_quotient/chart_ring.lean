module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Category.Ring.Basic
public import Mathlib.Algebra.MonoidAlgebra.MapDomain
public import Mathlib.Basic.Complex.Basic
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic
public import Mathlib.RingTheory.GradedAlgebra.Basic
public import Mathlib.RingTheory.Localization.Away.Basic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.torification.torific_ideals.toroidal_chart.degree_zero_base_change
import Mathlib.Algebra.Category.Ring.Constructions
import Mathlib.Algebra.MonoidAlgebra.Grading
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.LocalAcyclicity.BaseChange
import TauCeti.Algebra.MonoidAlgebra.Localization

/-!
# The ring of a chart of a chamber quotient

Let a graded ring be the base change of a monoid algebra graded by a weight, along a ring over the
algebra of the monoid of weight zero. After inverting a monomial, the degree zero part is the base
change of the algebra of the characters of weight zero of the localized monoid.
-/

public section

open CategoryTheory

namespace HodgeAtoms

/-- A graded ring over `K` is graded over every algebra that maps into its degree zero part. -/
private theorem exists_gradedRing_over {K N₀ N : Type*} [CommRing K] [CommRing N₀] [CommRing N]
    [Algebra K N] [Algebra N₀ N] (𝒜 : ℤ → Submodule K N) [GradedRing 𝒜]
    (h : ∀ r, algebraMap N₀ N r ∈ 𝒜 0) :
    ∃ (𝒩 : ℤ → Submodule N₀ N) (_ : GradedRing 𝒩), ∀ d x, x ∈ 𝒩 d ↔ x ∈ 𝒜 d := by
  let 𝒩 : ℤ → Submodule N₀ N := fun d =>
    { (𝒜 d).toAddSubmonoid with
      smul_mem' := fun r x hx => by
        rw [Algebra.smul_def]
        have h1 := SetLike.mul_mem_graded (h r) hx
        rwa [zero_add] at h1 }
  have h1 : DirectSum.IsInternal 𝒩 := DirectSum.Decomposition.isInternal 𝒜
  let dec : DirectSum.Decomposition 𝒩 := h1.chooseDecomposition
  exact ⟨𝒩, { dec with
    one_mem := SetLike.GradedOne.one_mem (A := 𝒜)
    mul_mem := fun _ _ _ _ hx hy => SetLike.mul_mem_graded (A := 𝒜) hx hy }, fun _ _ => Iff.rfl⟩

/-- In a graded ring, if the product of `a` with a homogeneous unit is homogeneous, then so is
`a`. -/
private theorem mem_of_mul_unit_mem {R C : Type*} [CommRing R] [CommRing C] [Algebra R C]
    (𝒞 : ℤ → Submodule R C) [GradedRing 𝒞] {a u : C} (hu : IsUnit u) {d e : ℤ} (hud : u ∈ 𝒞 d)
    (h : a * u ∈ 𝒞 (e + d)) : a ∈ 𝒞 e := by
  have h1 : (DirectSum.decompose 𝒞 a e : C) = a := by
    refine hu.mul_left_injective ?_
    change (DirectSum.decompose 𝒞 a e : C) * u = a * u
    rw [← DirectSum.coe_decompose_mul_add_of_right_mem 𝒞 hud, DirectSum.decompose_of_mem_same 𝒞 h]
  exact h1 ▸ (DirectSum.decompose 𝒞 a e).2

/-- A ring homomorphism whose values lie in the image of an injective one factors through it. -/
private theorem exists_factor_of_mem_range {R C₀ C : Type*} [CommRing R] [CommRing C₀] [CommRing C]
    (f : R →+* C) (i : C₀ →+* C) (hi : Function.Injective i) (h : ∀ x, ∃ y, i y = f x) :
    ∃ g : R →+* C₀, i.comp g = f := by
  let e : C₀ ≃+* i.range := RingEquiv.ofBijective i.rangeRestrict
    ⟨fun x y hxy => hi (congrArg Subtype.val hxy), i.rangeRestrict_surjective⟩
  refine ⟨e.symm.toRingHom.comp (f.codRestrict i.range h), RingHom.ext fun x => ?_⟩
  exact congrArg Subtype.val (e.apply_symm_apply ⟨f x, h x⟩)

/-- A set of elements of a monoid algebra that is closed under addition and contains the monomials of
degree `d` contains all homogeneous elements of degree `d`. -/
private theorem mem_of_mem_gradeBy {K T : Type*} [CommRing K] (wt : T → ℤ) {d : ℤ}
    (M : AddSubmonoid (AddMonoidAlgebra K T))
    (h : ∀ m r, wt m = d → AddMonoidAlgebra.single m r ∈ M) {x : AddMonoidAlgebra K T}
    (hx : x ∈ AddMonoidAlgebra.gradeBy K wt d) : x ∈ M := by
  rw [← AddMonoidAlgebra.sum_coeff_single x]
  exact AddSubmonoid.sum_mem _ fun m hm => h m _ (hx m hm)

/-- The degree zero part of a cocartesian square of rings: if `C` is the base change of the graded
ring `N`, then the degree zero part of `C` is the base change of the degree zero part of `N`. -/
private theorem isPushout_degree_zero {R₀ A₀ N₀ N C₀ C : Type} [CommRing R₀] [CommRing A₀]
    [CommRing N₀] [CommRing N] [CommRing C₀] [CommRing C] (a : R₀ →+* A₀) (n : R₀ →+* N₀)
    (i : N₀ →+* N) (hi : Function.Injective i) (c : A₀ →+* C₀) [Algebra C₀ C]
    (hj : Function.Injective (algebraMap C₀ C)) (Ψ : N →+* C) (G : N₀ →+* C₀)
    (hG : ∀ x, algebraMap C₀ C (G x) = Ψ (i x))
    (h : IsPushout (CommRingCat.ofHom (i.comp n)) (CommRingCat.ofHom a) (CommRingCat.ofHom Ψ)
      (CommRingCat.ofHom ((algebraMap C₀ C).comp c)))
    (𝒩 : ℤ → AddSubmonoid N) (h𝒩 : ∀ [Algebra N₀ N], algebraMap N₀ N = i →
      ∃ (𝒩' : ℤ → Submodule N₀ N) (_ : GradedRing 𝒩'), ∀ d x, x ∈ 𝒩' d ↔ x ∈ 𝒩 d)
    (h𝒩₀ : ∀ x, x ∈ 𝒩 0 ↔ ∃ r, i r = x) (𝒞 : ℤ → Submodule C₀ C) [GradedRing 𝒞]
    (h𝒞₀ : ∀ x, x ∈ 𝒞 0 ↔ ∃ r, algebraMap C₀ C r = x) (hΨ : ∀ d, ∀ x ∈ 𝒩 d, Ψ x ∈ 𝒞 d) :
    IsPushout (CommRingCat.ofHom n) (CommRingCat.ofHom a) (CommRingCat.ofHom G)
      (CommRingCat.ofHom c) := by
  have hw : ((algebraMap C₀ C).comp c).comp a = Ψ.comp (i.comp n) := by
    refine RingHom.ext fun x => ?_
    exact (ConcreteCategory.congr_hom h.w x).symm
  have hcomm₀ : c.comp a = G.comp n := RingHom.ext fun x => hj
    ((RingHom.congr_fun hw x).trans (hG _).symm)
  let algRA : Algebra R₀ A₀ := a.toAlgebra
  let algRN₀ : Algebra R₀ N₀ := n.toAlgebra
  let algRN : Algebra R₀ N := (i.comp n).toAlgebra
  let algRC₀ : Algebra R₀ C₀ := (c.comp a).toAlgebra
  let algRC : Algebra R₀ C := (((algebraMap C₀ C).comp c).comp a).toAlgebra
  let algN₀N : Algebra N₀ N := i.toAlgebra
  let algAC₀ : Algebra A₀ C₀ := c.toAlgebra
  let algAC : Algebra A₀ C := ((algebraMap C₀ C).comp c).toAlgebra
  let algN₀C₀ : Algebra N₀ C₀ := G.toAlgebra
  let algNC : Algebra N C := Ψ.toAlgebra
  have t1 : IsScalarTower R₀ N₀ N := .of_algebraMap_eq' rfl
  have t2 : IsScalarTower R₀ A₀ C₀ := .of_algebraMap_eq' rfl
  have t3 : IsScalarTower R₀ N₀ C₀ := .of_algebraMap_eq' hcomm₀
  have t4 : IsScalarTower R₀ A₀ C := .of_algebraMap_eq' rfl
  have t5 : IsScalarTower R₀ N C := .of_algebraMap_eq' hw
  have t6 : IsScalarTower A₀ C₀ C := .of_algebraMap_eq' rfl
  have t7 : IsScalarTower R₀ C₀ C := .of_algebraMap_eq' rfl
  obtain ⟨𝒩', gr, hmem⟩ := h𝒩 rfl
  have hpush : Algebra.IsPushout R₀ A₀ N C := CommRingCat.isPushout_iff_isPushout.mp h.flip
  have hbij : Function.Bijective (Algebra.TensorProduct.productMap
      (IsScalarTower.toAlgHom R₀ A₀ C) (IsScalarTower.toAlgHom R₀ N C)) := by
    have h1 : ⇑(Algebra.TensorProduct.productMap (IsScalarTower.toAlgHom R₀ A₀ C)
        (IsScalarTower.toAlgHom R₀ N C)) = Algebra.IsPushout.equiv R₀ A₀ N C := by
      funext t
      induction t with
      | tmul a b =>
        rw [Algebra.TensorProduct.productMap_apply_tmul, Algebra.IsPushout.equiv_tmul]
        rfl
      | add s t hs ht => rw [map_add, map_add, hs, ht]
    rw [h1]
    exact (Algebra.IsPushout.equiv R₀ A₀ N C).bijective
  have hbij₀ := productMap_bijective_degree_zero (R₀ := R₀) (A₀ := A₀) (N₀ := N₀) (N := N)
    (C₀ := C₀) (C := C) (fun x => (hG x).symm) 𝒩' hi (fun x => (hmem 0 x).trans (h𝒩₀ x)) 𝒞 hj h𝒞₀
    (fun d x hx => hΨ d x ((hmem d x).mp hx)) hbij
  have hpush₀ : Algebra.IsPushout R₀ A₀ N₀ C₀ :=
    Stacks.Algebra.IsPushout.of_bijective_tensorProduct_lift hbij₀
  exact (CommRingCat.isPushout_iff_isPushout.mpr hpush₀).flip

/-- Let `S → T` invert the element `s` of a commutative monoid, let `Q` be the monoid of the
elements of weight zero of `T`, for a weight `wt` on `T`, and let `S₀ → S` have weight zero. Let the
ring `A` be the base change of `ℂ[S]` along a homomorphism `ℂ[S₀] → A₀`, and let `C` be the
localization of `A` at the monomial of `s`, graded such that monomials have degree their weight,
with degree zero part `C₀`. Then `C₀` is the base change of `ℂ[Q]` along `ℂ[S₀] → A₀`. -/
theorem exists_isPushout_chart_ring {S₀ S Q T : Type} [AddCommMonoid S₀] [AddCommMonoid S]
    [AddCommMonoid Q] [AddCommMonoid T] (j₀ : S₀ →+ S) (f : S →+ T) (hf : Function.Injective f)
    (s : S) (hs : IsAddUnit (f s)) (hsurj : ∀ y, ∃ k : ℕ, y + k • f s ∈ Set.range f) (j : Q →+ T)
    (hj : Function.Injective j) (f₀ : S₀ →+ Q) (hc : j.comp f₀ = f.comp j₀) (wt : T →+ ℤ)
    (hwt : ∀ x, wt x = 0 ↔ x ∈ Set.range j) {A₀ A C₀ C : Type} [CommRing A₀] [CommRing A]
    [CommRing C₀] [CommRing C] (π : A₀ →+* A) (g₀ : AddMonoidAlgebra ℂ S₀ →+* A₀)
    (ψ : AddMonoidAlgebra ℂ S →+* A)
    (hpush : IsPushout (CommRingCat.ofHom (AddMonoidAlgebra.mapDomainRingHom ℂ j₀))
      (CommRingCat.ofHom g₀) (CommRingCat.ofHom ψ) (CommRingCat.ofHom π))
    [Algebra A C] [IsLocalization.Away (ψ (AddMonoidAlgebra.single s 1)) C] [Algebra C₀ C]
    (hinj : Function.Injective (algebraMap C₀ C)) (c : A₀ →+* C₀)
    (hcπ : (algebraMap C₀ C).comp c = (algebraMap A C).comp π) (𝒞 : ℤ → Submodule C₀ C)
    [GradedRing 𝒞] (h𝒞₀ : ∀ x, x ∈ 𝒞 0 ↔ ∃ r, algebraMap C₀ C r = x)
    (hdeg : ∀ x, algebraMap A C (ψ (AddMonoidAlgebra.single x 1)) ∈ 𝒞 (wt (f x))) :
    ∃ G : AddMonoidAlgebra ℂ Q →+* C₀,
      (∀ (q : Q) (x : S) (k : ℕ), f x = j q + k • f s →
        algebraMap C₀ C (G (AddMonoidAlgebra.single q 1)) *
          algebraMap A C (ψ (AddMonoidAlgebra.single s 1)) ^ k =
            algebraMap A C (ψ (AddMonoidAlgebra.single x 1))) ∧
      IsPushout (CommRingCat.ofHom (AddMonoidAlgebra.mapDomainRingHom ℂ f₀)) (CommRingCat.ofHom g₀)
        (CommRingCat.ofHom G) (CommRingCat.ofHom c) := by
  -- the monoid algebra of `T` is a localization and maps to `C`
  let algST : Algebra (AddMonoidAlgebra ℂ S) (AddMonoidAlgebra ℂ T) :=
    (AddMonoidAlgebra.mapDomainRingHom ℂ f).toAlgebra
  have locT : IsLocalization.Away (AddMonoidAlgebra.single s (1 : ℂ)) (AddMonoidAlgebra ℂ T) :=
    TauCeti.AddMonoidAlgebra.isLocalization_away_mapDomainRingHom ℂ f hf s hs hsurj
  have hu : IsUnit (((algebraMap A C).comp ψ) (AddMonoidAlgebra.single s 1)) :=
    IsLocalization.Away.algebraMap_isUnit (ψ (AddMonoidAlgebra.single s 1))
  obtain ⟨Ψ, hΨ⟩ : ∃ Ψ : AddMonoidAlgebra ℂ T →+* C,
      Ψ.comp (algebraMap (AddMonoidAlgebra ℂ S) (AddMonoidAlgebra ℂ T)) = (algebraMap A C).comp ψ :=
    ⟨IsLocalization.Away.lift _ hu, IsLocalization.Away.lift_comp _ hu⟩
  have hΨf : ∀ (x : S) (r : ℂ), Ψ (AddMonoidAlgebra.single (f x) r) =
      algebraMap A C (ψ (AddMonoidAlgebra.single x r)) := fun x r => by
    rw [← AddMonoidAlgebra.mapDomain_single, ← AddMonoidAlgebra.mapDomainRingHom_apply]
    exact RingHom.congr_fun hΨ _
  have hmon : ∀ (y : T) (x : S) (k : ℕ), f x = y + k • f s →
      Ψ (AddMonoidAlgebra.single y 1) * algebraMap A C (ψ (AddMonoidAlgebra.single s 1)) ^ k =
        algebraMap A C (ψ (AddMonoidAlgebra.single x 1)) := fun y x k h => by
    rw [← hΨf, ← hΨf, ← map_pow, ← map_mul, AddMonoidAlgebra.single_pow,
      AddMonoidAlgebra.single_mul_single, one_pow, mul_one, h]
  -- it preserves degrees
  have hΨdeg : ∀ y, Ψ (AddMonoidAlgebra.single y 1) ∈ 𝒞 (wt y) := fun y => by
    obtain ⟨k, x, hx⟩ := hsurj y
    refine mem_of_mul_unit_mem 𝒞 (hu.pow k) (SetLike.pow_mem_graded k (hdeg s)) ?_
    have h1 : wt y + k • wt (f s) = wt (f x) := by rw [hx, map_add, map_nsmul]
    rw [h1]
    exact (hmon y x k hx).symm ▸ hdeg x
  have hconst : ∀ r : ℂ, ∃ y, algebraMap C₀ C y = Ψ (AddMonoidAlgebra.single 0 r) := fun r => by
    refine ⟨c (g₀ (AddMonoidAlgebra.single 0 r)), ?_⟩
    have h1 := ConcreteCategory.congr_hom hpush.w (AddMonoidAlgebra.single 0 r)
    have h2 : ψ (AddMonoidAlgebra.single (j₀ 0) r) = π (g₀ (AddMonoidAlgebra.single 0 r)) := by
      rw [← AddMonoidAlgebra.mapDomain_single, ← AddMonoidAlgebra.mapDomainRingHom_apply]
      exact h1
    rw [← map_zero f, hΨf, ← map_zero j₀, h2]
    exact RingHom.congr_fun hcπ _
  have hΨdeg' : ∀ y (r : ℂ), Ψ (AddMonoidAlgebra.single y r) ∈ 𝒞 (wt y) := fun y r => by
    have h1 : (AddMonoidAlgebra.single y r : AddMonoidAlgebra ℂ T) =
        AddMonoidAlgebra.single 0 r * AddMonoidAlgebra.single y 1 := by
      rw [AddMonoidAlgebra.single_mul_single, zero_add, mul_one]
    rw [h1, map_mul]
    have h2 := SetLike.mul_mem_graded ((h𝒞₀ _).mpr (hconst r)) (hΨdeg y)
    rwa [zero_add] at h2
  -- the homomorphism on the algebra of `Q`
  obtain ⟨G, hG⟩ := exists_factor_of_mem_range
    (Ψ.comp (AddMonoidAlgebra.mapDomainRingHom ℂ j)) (algebraMap C₀ C) hinj fun x => by
      refine (h𝒞₀ _).mp ?_
      induction x using AddMonoidAlgebra.induction_linear with
      | zero => rw [map_zero]; exact zero_mem _
      | add x y hx hy => rw [map_add]; exact add_mem hx hy
      | single m r =>
        rw [RingHom.comp_apply, AddMonoidAlgebra.mapDomainRingHom_apply,
          AddMonoidAlgebra.mapDomain_single, ← (hwt (j m)).mpr ⟨m, rfl⟩]
        exact hΨdeg' _ _
  have hG' : ∀ x, algebraMap C₀ C (G x) = Ψ (AddMonoidAlgebra.mapDomainRingHom ℂ j x) :=
    fun x => RingHom.congr_fun hG x
  refine ⟨G, fun q x k h => ?_, ?_⟩
  · rw [hG', AddMonoidAlgebra.mapDomainRingHom_apply, AddMonoidAlgebra.mapDomain_single]
    exact hmon _ _ _ h
  -- the pushout squares
  have hloc : IsLocalization (Submonoid.map ψ (.powers (AddMonoidAlgebra.single s 1))) C := by
    rw [Submonoid.map_powers]
    infer_instance
  have hP₁ := CommRingCat.isPushout_of_isLocalization ψ Ψ hΨ
    (.powers (AddMonoidAlgebra.single s 1))
  have hP₂ := hpush.paste_horiz hP₁.flip
  have hjf : (AddMonoidAlgebra.mapDomainRingHom ℂ j).comp (AddMonoidAlgebra.mapDomainRingHom ℂ f₀) =
      (AddMonoidAlgebra.mapDomainRingHom ℂ f).comp (AddMonoidAlgebra.mapDomainRingHom ℂ j₀) := by
    refine AddMonoidAlgebra.ringHom_ext (fun r => ?_) fun x => ?_ <;>
    · simp only [RingHom.comp_apply, AddMonoidAlgebra.mapDomainRingHom_apply,
        AddMonoidAlgebra.mapDomain_single]
      exact congrArg (AddMonoidAlgebra.single · _) (DFunLike.congr_fun hc _)
  have hP₃ : IsPushout (CommRingCat.ofHom ((AddMonoidAlgebra.mapDomainRingHom ℂ j).comp
      (AddMonoidAlgebra.mapDomainRingHom ℂ f₀))) (CommRingCat.ofHom g₀) (CommRingCat.ofHom Ψ)
      (CommRingCat.ofHom ((algebraMap C₀ C).comp c)) := by
    rw [hjf, hcπ]
    exact hP₂
  have hsingle : ∀ (q : Q) (r : ℂ), AddMonoidAlgebra.mapDomainRingHom ℂ j (.single q r) =
      AddMonoidAlgebra.single (j q) r := fun q r => by
    rw [AddMonoidAlgebra.mapDomainRingHom_apply, AddMonoidAlgebra.mapDomain_single]
  have hdeg₀ : ∀ r, AddMonoidAlgebra.mapDomainRingHom ℂ j r ∈
      AddMonoidAlgebra.gradeBy ℂ (wt : T → ℤ) 0 := fun r => by
    induction r using AddMonoidAlgebra.induction_linear with
    | zero => rw [map_zero]; exact zero_mem _
    | add x y hx hy => rw [map_add]; exact add_mem hx hy
    | single m r =>
      rw [hsingle, ← (hwt (j m)).mpr ⟨m, rfl⟩]
      exact AddMonoidAlgebra.single_mem_gradeBy _ _ _
  refine isPushout_degree_zero g₀ _ (AddMonoidAlgebra.mapDomainRingHom ℂ j) ?_ c hinj Ψ G hG' hP₃
    (fun d => (AddMonoidAlgebra.gradeBy ℂ (wt : T → ℤ) d).toAddSubmonoid) (fun halg => ?_)
    (fun x => ⟨fun hx => ?_, ?_⟩) 𝒞 h𝒞₀ fun d x hx => ?_
  · exact AddMonoidAlgebra.mapDomain_injective hj
  · exact exists_gradedRing_over (AddMonoidAlgebra.gradeBy ℂ (wt : T → ℤ)) fun r =>
      halg ▸ hdeg₀ r
  · refine mem_of_mem_gradeBy wt
      (AddMonoidHom.mrange (AddMonoidAlgebra.mapDomainRingHom ℂ j).toAddMonoidHom)
      (fun m r hm => ?_) hx
    obtain ⟨q, rfl⟩ := (hwt m).mp hm
    exact ⟨.single q r, hsingle q r⟩
  · rintro ⟨r, rfl⟩
    exact hdeg₀ r
  · refine mem_of_mem_gradeBy wt ((𝒞 d).toAddSubmonoid.comap Ψ.toAddMonoidHom)
      (fun m r hm => ?_) hx
    exact hm ▸ hΨdeg' m r

end HodgeAtoms
