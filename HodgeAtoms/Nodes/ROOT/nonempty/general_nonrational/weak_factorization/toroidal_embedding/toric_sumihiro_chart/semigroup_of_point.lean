module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_embedding.toric_sumihiro_chart.weight_support
public import Mathlib.AlgebraicGeometry.FunctionField
public import Mathlib.AlgebraicGeometry.Noetherian
public import Mathlib.AlgebraicGeometry.Stalk
public import TauCeti.AlgebraicGeometry.Scheme.Normal
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_embedding.toric_sumihiro_chart.maximal_points
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_embedding.toric_sumihiro_chart.boundary_twist
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_embedding.toric_sumihiro_chart.local_ring_eq
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_embedding.toric_sumihiro_chart.torus_point_local_ring
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_embedding.toric_sumihiro_chart.codim_one_local_rings
import TauCeti.Algebra.MonoidAlgebra.UniqueFactorization
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Algebra.MonoidAlgebra.Support
import Mathlib.RingTheory.LocalRing.Basic
import Mathlib.RingTheory.UniqueFactorizationDomain.Basic

/-!
# The semigroup of the monomials in the local ring of a toric variety at a point

Let a torus with coordinate ring `ℂ[M]` be an open subscheme of a normal integral noetherian scheme
`X` over `ℂ` to which its translations extend. The local ring of `X` at a point is a localization of
the ring of its monomials, and the monomials are cut out by finitely many linear forms.
-/

public section

open AlgebraicGeometry CategoryTheory TopologicalSpace

namespace HodgeAtoms

/-- A character group of finite rank has roots of its complex points. -/
theorem exists_pow_eq_of_free {M : Type*} [AddCommGroup M] [Module.Free ℤ M]
    (t : Multiplicative M →* ℂˣ) (k : ℕ) (hk : 0 < k) : ∃ s : Multiplicative M →* ℂˣ, s ^ k = t := by
  let b := Module.Free.chooseBasis ℤ M
  have hroot : ∀ u : ℂˣ, ∃ r : ℂˣ, r ^ k = u := by
    intro u
    obtain ⟨r, hr⟩ := IsAlgClosed.exists_pow_nat_eq (u : ℂ) hk
    have hr0 : r ≠ 0 := by
      rintro rfl
      rw [zero_pow hk.ne'] at hr
      exact u.ne_zero hr.symm
    exact ⟨Units.mk0 r hr0, Units.ext hr⟩
  choose r hr using hroot
  let t' : M →+ Additive ℂˣ := AddMonoidHom.toMultiplicativeLeft.symm t
  let s' : M →ₗ[ℤ] Additive ℂˣ := b.constr ℤ fun i =>
    Additive.ofMul (r (t (Multiplicative.ofAdd (b i))))
  have h1 : k • s' = t'.toIntLinearMap := by
    refine b.ext fun i => ?_
    rw [LinearMap.smul_apply, Module.Basis.constr_basis]
    exact congrArg Additive.ofMul (hr (t (Multiplicative.ofAdd (b i))))
  refine ⟨AddMonoidHom.toMultiplicativeLeft s'.toAddMonoidHom, MonoidHom.ext fun m => ?_⟩
  exact congrArg Additive.toMul (LinearMap.congr_fun h1 m.toAdd)

/-- The local rings of an integral scheme increase under generization. -/
private theorem mem_range_stalk_of_specializes {X : Scheme} [IsIntegral X] {x z : X} (h : z ⤳ x)
    {y : X.functionField} (hy : y ∈ (algebraMap (X.presheaf.stalk x) X.functionField).range) :
    y ∈ (algebraMap (X.presheaf.stalk z) X.functionField).range := by
  obtain ⟨u, rfl⟩ := hy
  exact ⟨(X.presheaf.stalkSpecializes h).hom u,
    congrArg (fun k : X.presheaf.stalk x ⟶ X.functionField => k.hom u)
      (X.presheaf.stalkSpecializes_comp ((genericPoint_spec X).specializes trivial) h)⟩

/-- Products of elements of a group algebra supported in a submonoid are supported in it. -/
private theorem coeff_mul_mem {G : Type*} [CommGroup G] (S : Submonoid G) {a b : MonoidAlgebra ℂ G}
    (ha : ∀ m, a.coeff m ≠ 0 → m ∈ S) (hb : ∀ m, b.coeff m ≠ 0 → m ∈ S) {m : G}
    (hm : (a * b).coeff m ≠ 0) : m ∈ S := by
  classical
  obtain ⟨m₁, h₁, m₂, h₂, rfl⟩ := Finset.mem_mul.1
    (MonoidAlgebra.support_coeff_mul_subset a b (Finsupp.mem_support_iff.2 hm))
  exact S.mul_mem (ha _ (Finsupp.mem_support_iff.1 h₁)) (hb _ (Finsupp.mem_support_iff.1 h₂))

/-- The coordinate ring of a torus is factorial. -/
private theorem uniqueFactorizationMonoid_monoidAlgebra (M : Type*) [AddCommGroup M]
    [Module.Free ℤ M] : UniqueFactorizationMonoid (MonoidAlgebra ℂ (Multiplicative M)) :=
  (AddMonoidAlgebra.toMultiplicative ℂ M).toMulEquiv.uniqueFactorizationMonoid inferInstance

/-- The coordinate ring of a torus is a domain. -/
theorem isDomain_monoidAlgebra_of_free (M : Type*) [AddCommGroup M] [Module.Free ℤ M] :
    IsDomain (MonoidAlgebra ℂ (Multiplicative M)) :=
  have := (uniqueFactorizationMonoid_monoidAlgebra M).toIsCancelMulZero
  { }

variable {X : Scheme.{0}} [IsIntegral X] [IsNoetherian X]
  [TauCeti.AlgebraicGeometry.IsNormalScheme X] {M : Type} [AddCommGroup M] [Module.Free ℤ M]
  [Module.Finite ℤ M] (sX : X ⟶ Spec (CommRingCat.of ℂ))
  (j : Spec (CommRingCat.of (MonoidAlgebra ℂ (Multiplicative M))) ⟶ X) [IsOpenImmersion j]
  (hj : j ≫ sX = Spec.map (CommRingCat.ofHom (algebraMap ℂ (MonoidAlgebra ℂ (Multiplicative M)))))
  (τ : (Multiplicative M →* ℂˣ) →* Aut X)
  (hτ : ∀ t, Spec.map (CommRingCat.ofHom (torusTwist t).toRingHom) ≫ j = j ≫ (τ t).asIso.hom)
  (ι : MonoidAlgebra ℂ (Multiplicative M) →+* X.functionField)
  (hι : Spec.map (CommRingCat.ofHom ι) ≫ j = X.fromSpecStalk (genericPoint X)) (q : X)

include hj hτ hι

/-- Every element of the local ring at a point of a normal scheme with an open torus and extending
translations is a quotient of two combinations of monomials of the local ring, the second one being a
unit of the local ring. -/
theorem exists_eq_mul_inv_of_mem_range_stalk {z : X.functionField}
    (hz : z ∈ (algebraMap (X.presheaf.stalk q) X.functionField).range) :
    ∃ a h : MonoidAlgebra ℂ (Multiplicative M),
      (∀ m, a.coeff m ≠ 0 → ι (MonoidAlgebra.single m 1) ∈
        (algebraMap (X.presheaf.stalk q) X.functionField).range) ∧
      (∀ m, h.coeff m ≠ 0 → ι (MonoidAlgebra.single m 1) ∈
        (algebraMap (X.presheaf.stalk q) X.functionField).range) ∧
      h ≠ 0 ∧ (ι h)⁻¹ ∈ (algebraMap (X.presheaf.stalk q) X.functionField).range ∧
      z = ι a * (ι h)⁻¹ := by
  have hdom : IsDomain (MonoidAlgebra ℂ (Multiplicative M)) :=
    isDomain_monoidAlgebra_of_free M
  have hufd : UniqueFactorizationMonoid (MonoidAlgebra ℂ (Multiplicative M)) :=
    uniqueFactorizationMonoid_monoidAlgebra M
  have hinj := injective_of_specMap_comp_eq_fromSpecStalk j ι hι
  let alg : Algebra ℂ X.functionField :=
    (ι.comp (algebraMap ℂ (MonoidAlgebra ℂ (Multiplicative M)))).toAlgebra
  let ι' : MonoidAlgebra ℂ (Multiplicative M) →ₐ[ℂ] X.functionField :=
    { ι with commutes' := fun _ => rfl }
  let L : X → Subalgebra ℂ X.functionField := fun x =>
    { (algebraMap (X.presheaf.stalk x) X.functionField).range with
      algebraMap_mem' := fun c => by
        obtain ⟨κ, -, h1⟩ := exists_const_stalk sX j hj ι hι x
        exact ⟨κ.hom c, h1 c⟩ }
  have hL : ∀ x y, y ∈ L x ↔ y ∈ (algebraMap (X.presheaf.stalk x) X.functionField).range :=
    fun _ _ => Iff.rfl
  have hfrac : ∀ y : X.functionField, ∃ a b, b ≠ 0 ∧ y = ι' a * (ι' b)⁻¹ := by
    intro y
    obtain ⟨Q, hQ, -, -, h1⟩ := exists_prime_stalk_eq_localization j ι hι (x := genericPoint X)
      (((genericPoint_spec X).mem_open_set_iff j.isOpenEmbedding.isOpen_range).2
        ⟨j (Classical.arbitrary _), trivial, Set.mem_range_self _⟩)
    obtain ⟨s, hs, c, hc⟩ := h1 y ⟨y, by
      show (X.presheaf.stalkSpecializes _).hom y = y
      rw [TopCat.Presheaf.stalkSpecializes_refl]
      rfl⟩
    have hs0 : s ≠ 0 := fun h => hs (h ▸ Q.zero_mem)
    refine ⟨c, s, hs0, ?_⟩
    show y = ι c * (ι s)⁻¹
    rw [← hc, mul_inv_cancel_right₀ ((map_ne_zero_iff ι hinj).2 hs0)]
  have hloc : IsLocalRing (L q) :=
    IsLocalRing.of_surjective' ((algebraMap (X.presheaf.stalk q) X.functionField).rangeRestrict)
      (RingHom.rangeRestrict_surjective _)
  exact exists_eq_div_of_mem_iInf (eq_of_forall_torusPoint_eq) ι' hinj hfrac
    (J := {x : X // x ⤳ q ∧ IsDiscreteValuationRing (X.presheaf.stalk x)}) (fun x => L x.1)
    (fun x => by
      by_cases hx : x.1 ∈ Set.range j
      · obtain ⟨Q, hQ, h1, h2, h3⟩ := exists_prime_stalk_eq_localization j ι hι hx
        exact Or.inl ⟨h1, Q, hQ, h2, h3⟩
      · have hd := x.2.2
        exact Or.inr fun b hb t => torusTwist_mul_inv_mem_range_stalk
          (fun t k hk => exists_pow_eq_of_free t k hk) j τ hτ ι hinj hι x.1 hx hb t)
    (L q) (fun y => ⟨fun h x => mem_range_stalk_of_specializes x.2.1 h, fun h =>
      mem_range_stalk_of_forall_isDiscreteValuationRing fun x hx hd => h ⟨x, hx, hd⟩⟩) hz

/-- The monomials of the local ring at a point of a normal scheme with an open torus and extending
translations generate the group of the monomials. -/
theorem exists_monomial_mem_range_stalk (m : Multiplicative M) :
    ∃ a : Multiplicative M,
      ι (MonoidAlgebra.single a 1) ∈ (algebraMap (X.presheaf.stalk q) X.functionField).range ∧
      ι (MonoidAlgebra.single (m * a) 1) ∈
        (algebraMap (X.presheaf.stalk q) X.functionField).range := by
  have hdom : IsDomain (MonoidAlgebra ℂ (Multiplicative M)) :=
    isDomain_monoidAlgebra_of_free M
  have hinj := injective_of_specMap_comp_eq_fromSpecStalk j ι hι
  let S : Submonoid (Multiplicative M) :=
    { carrier := {a | ι (MonoidAlgebra.single a 1) ∈
        (algebraMap (X.presheaf.stalk q) X.functionField).range}
      one_mem' := by
        show ι 1 ∈ (algebraMap (X.presheaf.stalk q) X.functionField).range
        rw [map_one]
        exact one_mem _
      mul_mem' := fun {a b} ha hb => by
        show ι (MonoidAlgebra.single (a * b) 1) ∈
          (algebraMap (X.presheaf.stalk q) X.functionField).range
        rw [← one_mul (1 : ℂ), ← MonoidAlgebra.single_mul_single, map_mul]
        exact mul_mem ha hb }
  obtain ⟨u, v, hv, huv⟩ := IsFractionRing.div_surjective (A := X.presheaf.stalk q)
    (ι (MonoidAlgebra.single m 1))
  obtain ⟨a, h, ha, hh, hh0, -, h1⟩ :=
    exists_eq_mul_inv_of_mem_range_stalk sX j hj τ hτ ι hι q ⟨u, rfl⟩
  obtain ⟨a', h', ha', hh', hh0', -, h1'⟩ :=
    exists_eq_mul_inv_of_mem_range_stalk sX j hj τ hτ ι hι q ⟨v, rfl⟩
  have hv0 : algebraMap (X.presheaf.stalk q) X.functionField v ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective _ _)).2 (nonZeroDivisors.ne_zero hv)
  have ha0 : a' ≠ 0 := by
    rintro rfl
    rw [map_zero, zero_mul] at h1'
    exact hv0 h1'
  have hιh : ι h ≠ 0 := (map_ne_zero_iff ι hinj).2 hh0
  have hιh' : ι h' ≠ 0 := (map_ne_zero_iff ι hinj).2 hh0'
  have hιa : ι a' ≠ 0 := (map_ne_zero_iff ι hinj).2 ha0
  have h2 : MonoidAlgebra.single m 1 * (a' * h) = a * h' := by
    apply hinj
    rw [map_mul, map_mul, map_mul, ← huv, h1, h1']
    field_simp
  obtain ⟨n, hn⟩ : ∃ n, (a' * h).coeff n ≠ 0 := by
    by_contra hcon
    push Not at hcon
    exact mul_ne_zero ha0 hh0 (MonoidAlgebra.ext (Finsupp.ext fun n => hcon n))
  refine ⟨n, coeff_mul_mem S ha' hh hn, coeff_mul_mem S ha hh' (m := m * n) ?_⟩
  rw [← h2, MonoidAlgebra.coeff_single_mul_mul, one_mul]
  exact hn

omit [Module.Free ℤ M] [Module.Finite ℤ M] hj hτ in
/-- The monomials of the local ring at a point of a normal scheme with an open torus are cut out by finitely many linear forms. -/
theorem exists_finset_mem_range_stalk_iff :
    ∃ Φ : Finset (M →+ ℤ), ∀ m : M,
      ι (MonoidAlgebra.single (Multiplicative.ofAdd m) 1) ∈
        (algebraMap (X.presheaf.stalk q) X.functionField).range ↔ ∀ φ ∈ Φ, 0 ≤ φ m := by
  classical
  have hη : genericPoint X ∈ Set.range j :=
    ((genericPoint_spec X).mem_open_set_iff j.isOpenEmbedding.isOpen_range).2
      ⟨j (Classical.arbitrary _), trivial, Set.mem_range_self _⟩
  let B : Set X := {x | x ∉ Set.range j ∧ x ⤳ q ∧ IsDiscreteValuationRing (X.presheaf.stalk x)}
  have hB : B.Finite := by
    refine (finite_setOf_forall_specializes_eq (Z := (Set.range j)ᶜ)
      j.isOpenEmbedding.isOpen_range.isClosed_compl).subset ?_
    rintro x ⟨hx, -, hd⟩
    exact ⟨hx, fun z hz hzx => (eq_or_eq_genericPoint_of_specializes hzx).resolve_right
      (fun h => hz (h ▸ hη))⟩
  have hφ : ∀ x : X, ∃ φ : M →+ ℤ, x ∈ B → ∀ m : M,
      ι (MonoidAlgebra.single (Multiplicative.ofAdd m) 1) ∈
        (algebraMap (X.presheaf.stalk x) X.functionField).range ↔ 0 ≤ φ m := by
    intro x
    by_cases hx : x ∈ B
    · have hd := hx.2.2
      obtain ⟨φ, h⟩ := exists_addMonoidHom_nonneg_iff (O := X.presheaf.stalk x)
        ((ι : MonoidAlgebra ℂ (Multiplicative M) →* X.functionField).comp
          (MonoidAlgebra.of ℂ (Multiplicative M)))
      exact ⟨φ, fun _ => h⟩
    · exact ⟨0, fun h => absurd h hx⟩
  choose φ hφ using hφ
  refine ⟨hB.toFinset.image φ, fun m => ⟨fun h ψ hψ => ?_, fun h => ?_⟩⟩
  · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hψ
    have hx' := hB.mem_toFinset.1 hx
    exact (hφ x hx' m).1 (mem_range_stalk_of_specializes hx'.2.1 h)
  · refine mem_range_stalk_of_forall_isDiscreteValuationRing fun x hxq hd => ?_
    by_cases hx : x ∈ Set.range j
    · obtain ⟨Q, -, h1, -⟩ := exists_prime_stalk_eq_localization j ι hι hx
      exact h1 _
    · exact (hφ x ⟨hx, hxq, hd⟩ m).2
        (h _ (Finset.mem_image_of_mem φ (hB.mem_toFinset.2 ⟨hx, hxq, hd⟩)))

end HodgeAtoms
