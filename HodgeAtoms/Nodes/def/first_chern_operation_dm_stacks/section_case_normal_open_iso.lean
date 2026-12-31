module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.Morphisms.Finite
public import Mathlib.AlgebraicGeometry.FunctionField
public import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
public import Mathlib.RingTheory.Localization.Away.Basic
public import Mathlib.RingTheory.Localization.AtPrime.Basic
public import TauCeti.AlgebraicGeometry.Morphisms.Dominant
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.normalization_datum
public import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
import Mathlib.AlgebraicGeometry.Properties
import Mathlib.AlgebraicGeometry.OpenImmersion
import Mathlib.RingTheory.Localization.FractionRing
import TauCeti.AlgebraicGeometry.Scheme.Normal
import StacksFrontier.AlgebraicGeometry.RelativeProjSituation.ChartProjBaseChange
import HodgeAtoms.Nodes.«def».stack_layer.space_rep_first_projection
import HodgeAtoms.Nodes.«def».stack_layer.space_rep_first_projection.precomp_equivalence
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.homOfEq
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.instSubsingletonHom_CategoryObjLocallyDiscreteOppositeCatPre
import HodgeAtoms.Nodes.«def».stack_layer.space_rep_comm_iso
import HodgeAtoms.Nodes.«def».chow.stack_point_of_scheme.api.ofScheme_precomp
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.section_case_unique_component_length_one
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.normalization_datum.finite_presheaf_iff
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.normalization_datum.normal_etale_chart
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.generic_stabilizer_order.map_ofObj
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.generic_stabilizer_order.range_isOpen
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.point_height_substack.etale_atlas_points_open
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.principal_divisor_pushforward.generically_finite_image.birational_alg_space_principal_divisor_pushforward.normalization_open.normalization_lift
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.principal_divisor_pushforward.generically_finite_image.birational_alg_space_principal_divisor_pushforward.normalization_open.codimension_one_open.atlas_base_change

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open HodgeAtoms.Stack.IntegralSubstack
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

attribute [local instance] CategoryTheory.uliftCategory

/-- A finite birational extension `A ↪ B` of integral domains becomes an isomorphism after
inverting some element `s ∉ p` whenever the localization `Ap` of `A` at a prime `p` is integrally
closed. -/
theorem finite_birational_away_bijective_of_integrallyClosed_atPrime
    {A B Ap : Type u} [CommRing A] [CommRing B] [CommRing Ap]
    [IsDomain A] [IsDomain B]
    [Algebra A B] [Module.Finite A B] [Algebra A Ap]
    (hinj : Function.Injective (algebraMap A B))
    (hbir : ∀ b : B, ∃ (a c : A), c ≠ 0 ∧ algebraMap A B c * b = algebraMap A B a)
    (p : Ideal A) [p.IsPrime]
    [IsLocalization.AtPrime Ap p] [IsIntegrallyClosed Ap] :
    ∃ s : A, s ∉ p ∧
      Function.Bijective
        (IsLocalization.map (M := Submonoid.powers s)
          (T := Submonoid.powers (algebraMap A B s))
          (S := Localization.Away s) (Localization.Away (algebraMap A B s))
          (algebraMap A B)
          (by rintro _ ⟨n, rfl⟩; exact ⟨n, (map_pow (algebraMap A B) s n).symm⟩)) := by
  classical
  have hle : p.primeCompl ≤ nonZeroDivisors A := fun x hx =>
    mem_nonZeroDivisors_iff_ne_zero.mpr (fun hx0 => hx (hx0 ▸ p.zero_mem))
  have : IsDomain Ap := IsLocalization.isDomain_of_le_nonZeroDivisors Ap hle
  let K := FractionRing Ap
  have : IsFractionRing Ap K := inferInstanceAs (IsFractionRing Ap (FractionRing Ap))
  let fAK : A →+* K := (algebraMap Ap K).comp (algebraMap A Ap)
  have hfAK_inj : Function.Injective fAK :=
    (IsFractionRing.injective Ap K).comp (IsLocalization.injective Ap hle)
  -- Step 1: Every `b : B` can be cleared into `A` by some denominator `t ∉ p`.
  have hclear : ∀ b : B, ∃ (r t : A), t ∉ p ∧ algebraMap A B t * b = algebraMap A B r := by
    intro b
    obtain ⟨a, c, hc0, hcb⟩ := hbir b
    have : Algebra.IsIntegral A B := Algebra.IsIntegral.of_finite A B
    obtain ⟨P, hPmonic, hPb⟩ := Algebra.IsIntegral.isIntegral (R := A) b
    have hcK0 : fAK c ≠ 0 := fun h0 => hc0 (hfAK_inj (h0.trans (map_zero _).symm))
    let x : K := fAK a / fAK c
    have hcx : fAK c * x = fAK a := mul_div_cancel₀ _ hcK0
    have heval_mul : ∀ {R : Type u} [CommRing R] (g : A →+* R) (z : R)
        (hcz : g c * z = g a),
        (g c) ^ P.natDegree * Polynomial.eval₂ g z P =
          g (∑ i ∈ Finset.range (P.natDegree + 1),
            P.coeff i * a ^ i * c ^ (P.natDegree - i)) := by
      intro R _ g z hcz
      rw [Polynomial.eval₂_eq_sum_range, Finset.mul_sum, map_sum]
      refine Finset.sum_congr rfl fun i hi => ?_
      have hi_le : i ≤ P.natDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      rw [map_mul, map_mul, map_pow, map_pow]
      have hpow : (g c) ^ P.natDegree = (g c) ^ i * (g c) ^ (P.natDegree - i) := by
        rw [← pow_add, Nat.add_sub_cancel' hi_le]
      calc (g c) ^ P.natDegree * (g (P.coeff i) * z ^ i)
          = g (P.coeff i) * ((g c) ^ i * z ^ i) * (g c) ^ (P.natDegree - i) := by
            rw [hpow]; ring
        _ = g (P.coeff i) * (g c * z) ^ i * (g c) ^ (P.natDegree - i) := by
            rw [mul_pow]
        _ = g (P.coeff i) * (g a) ^ i * (g c) ^ (P.natDegree - i) := by
            rw [hcz]
    have hsumB : algebraMap A B (∑ i ∈ Finset.range (P.natDegree + 1),
        P.coeff i * a ^ i * c ^ (P.natDegree - i)) = 0 := by
      rw [← heval_mul (algebraMap A B) b hcb]
      have hPb' : Polynomial.eval₂ (algebraMap A B) b P = 0 := hPb
      rw [hPb', mul_zero]
    have hsumA : ∑ i ∈ Finset.range (P.natDegree + 1),
        P.coeff i * a ^ i * c ^ (P.natDegree - i) = 0 :=
      hinj (hsumB.trans (map_zero _).symm)
    have hPx : Polynomial.eval₂ fAK x P = 0 := by
      have hmul0 : (fAK c) ^ P.natDegree * Polynomial.eval₂ fAK x P = 0 := by
        rw [heval_mul fAK x hcx, hsumA, map_zero]
      exact (mul_eq_zero.mp hmul0).resolve_left (pow_ne_zero P.natDegree hcK0)
    have hxIntAp : IsIntegral Ap x := by
      refine ⟨P.map (algebraMap A Ap), hPmonic.map _, ?_⟩
      rw [Polynomial.eval₂_map]
      exact hPx
    obtain ⟨y, hy⟩ := (isIntegrallyClosed_iff (R := Ap) (K := K)).mp inferInstance hxIntAp
    obtain ⟨⟨r, ⟨t, ht⟩⟩, hy_eq⟩ := IsLocalization.surj p.primeCompl y
    have hyt : algebraMap Ap K y * fAK t = fAK r := by
      have h1 := congrArg (algebraMap Ap K) hy_eq
      rw [map_mul] at h1
      exact h1
    rw [hy] at hyt
    have hKeq : fAK (a * t) = fAK (r * c) := by
      rw [map_mul, map_mul, ← hcx]
      calc fAK c * x * fAK t = (x * fAK t) * fAK c := by ring
        _ = fAK r * fAK c := by rw [hyt]
    have hAeq : a * t = r * c := hfAK_inj hKeq
    have hBeq : algebraMap A B t * b * algebraMap A B c =
        algebraMap A B r * algebraMap A B c := by
      calc algebraMap A B t * b * algebraMap A B c
          = (algebraMap A B c * b) * algebraMap A B t := by ring
        _ = algebraMap A B a * algebraMap A B t := by rw [hcb]
        _ = algebraMap A B (a * t) := (map_mul _ _ _).symm
        _ = algebraMap A B (r * c) := by rw [hAeq]
        _ = algebraMap A B r * algebraMap A B c := map_mul _ _ _
    have hcB0 : algebraMap A B c ≠ 0 := fun h0 =>
      hc0 (hinj (h0.trans (map_zero _).symm))
    exact ⟨r, t, ht, mul_right_cancel₀ hcB0 hBeq⟩
  -- Step 2: Take a finite generating set `S` of `B` over `A` and multiply their denominators.
  obtain ⟨S, hS⟩ := Module.Finite.fg_top (R := A) (M := B)
  choose rfn tfn htfn_not htfn_eq using hclear
  let s : A := ∏ b ∈ S, tfn b
  have hs_not : s ∉ p := by
    change ∏ b ∈ S, tfn b ∉ p
    refine Finset.induction_on S
      (fun h1 => (inferInstance : p.IsPrime).ne_top (Ideal.eq_top_of_isUnit_mem p h1 isUnit_one)) ?_
    intro b T hbT ih hmul
    rw [Finset.prod_insert hbT] at hmul
    rcases (inferInstance : p.IsPrime).mem_or_mem hmul with h1 | h2
    · exact htfn_not b h1
    · exact ih h2
  have hs0 : s ≠ 0 := fun h0 => hs_not (h0 ▸ p.zero_mem)
  have hsB0 : algebraMap A B s ≠ 0 := fun h0 => hs0 (hinj (h0.trans (map_zero _).symm))
  have hs_clear : ∀ y : B, ∃ a : A, algebraMap A B s * y = algebraMap A B a := by
    intro y
    have hy : y ∈ Submodule.span A (S : Set B) := hS.symm ▸ Submodule.mem_top
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hy
    · intro b hb
      have hdvd : tfn b ∣ s := Finset.dvd_prod_of_mem tfn hb
      obtain ⟨u, hu⟩ := hdvd
      refine ⟨u * rfn b, ?_⟩
      rw [hu, map_mul, mul_comm (algebraMap A B (tfn b)), mul_assoc, htfn_eq b, map_mul]
    · exact ⟨0, by simp⟩
    · rintro y₁ y₂ _ _ ⟨a₁, ha₁⟩ ⟨a₂, ha₂⟩
      exact ⟨a₁ + a₂, by rw [mul_add, ha₁, ha₂, map_add]⟩
    · rintro c y _ ⟨a, ha⟩
      refine ⟨c * a, ?_⟩
      rw [Algebra.smul_def, mul_left_comm, ha, map_mul]
  -- Step 3: Show `IsLocalization.map` at `s` is bijective.
  refine ⟨s, hs_not, ?_⟩
  constructor
  · intro x₁ x₂ hφ
    obtain ⟨a₁, ⟨_, n₁, rfl⟩, rfl⟩ := IsLocalization.exists_mk'_eq (Submonoid.powers s) x₁
    obtain ⟨a₂, ⟨_, n₂, rfl⟩, rfl⟩ := IsLocalization.exists_mk'_eq (Submonoid.powers s) x₂
    let sn₁ : Submonoid.powers s := ⟨s ^ n₁, ⟨n₁, rfl⟩⟩
    let sn₂ : Submonoid.powers s := ⟨s ^ n₂, ⟨n₂, rfl⟩⟩
    change IsLocalization.map (Localization.Away (algebraMap A B s)) (algebraMap A B) _
        (IsLocalization.mk' (Localization.Away s) a₁ sn₁) =
      IsLocalization.map (Localization.Away (algebraMap A B s)) (algebraMap A B) _
        (IsLocalization.mk' (Localization.Away s) a₂ sn₂) at hφ
    rw [IsLocalization.map_mk', IsLocalization.map_mk', IsLocalization.mk'_eq_iff_eq] at hφ
    obtain ⟨⟨_, k, hk⟩, hceq⟩ := (IsLocalization.eq_iff_exists
      (Submonoid.powers (algebraMap A B s)) (Localization.Away (algebraMap A B s))).mp hφ
    have hceq' : (algebraMap A B s) ^ k * (algebraMap A B (s ^ n₂) * algebraMap A B a₁) =
        (algebraMap A B s) ^ k * (algebraMap A B (s ^ n₁) * algebraMap A B a₂) := by
      simpa [hk, sn₁, sn₂, mul_comm, mul_left_comm, mul_assoc] using hceq
    have hcancel := mul_left_cancel₀ (pow_ne_zero k hsB0) hceq'
    rw [← map_mul, ← map_mul] at hcancel
    have hA : s ^ n₂ * a₁ = s ^ n₁ * a₂ := hinj hcancel
    rw [IsLocalization.mk'_eq_iff_eq]
    exact congrArg (algebraMap A (Localization.Away s)) hA
  · intro y
    obtain ⟨b, ⟨_, n, rfl⟩, rfl⟩ :=
      IsLocalization.exists_mk'_eq (Submonoid.powers (algebraMap A B s)) y
    obtain ⟨a, ha⟩ := hs_clear b
    let sn1 : Submonoid.powers s := ⟨s ^ (n + 1), ⟨n + 1, rfl⟩⟩
    refine ⟨IsLocalization.mk' (Localization.Away s) a sn1, ?_⟩
    rw [IsLocalization.map_mk', IsLocalization.mk'_eq_iff_eq]
    apply congrArg (algebraMap B (Localization.Away (algebraMap A B s)))
    change (algebraMap A B s) ^ n * algebraMap A B a =
      algebraMap A B (s ^ (n + 1)) * b
    rw [← ha, map_pow, pow_succ]
    ring

/-- A finite birational morphism `f : Y ⟶ X` of integral schemes is an isomorphism over an open
neighbourhood of every point `x : X` whose local ring `𝒪_{X, x}` is integrally closed. -/
theorem finite_birational_isIso_over_open_of_integrallyClosed_stalk
    {Y X : Scheme.{u}} (f : Y ⟶ X) [IsFinite f] [IsIntegral Y] [IsIntegral X] [IsDominant f]
    (hbir : Function.Bijective (Scheme.Hom.functionFieldMap f).hom)
    (x : X) [IsIntegrallyClosed (X.presheaf.stalk x)] :
    ∃ (U : X.Opens), x ∈ U ∧ IsIso (f ∣_ U) := by
  classical
  obtain ⟨_, ⟨Wop, hWaff, rfl⟩, hxW, -⟩ :=
    X.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ x) isOpen_univ
  have hpreW : IsAffineOpen (f ⁻¹ᵁ Wop) := hWaff.preimage f
  have : Nonempty Wop := ⟨⟨x, hxW⟩⟩
  have hηX : genericPoint X ∈ Wop :=
    ((genericPoint_spec X).mem_open_set_iff Wop.isOpen).mpr ⟨x, trivial, hxW⟩
  have hηY : genericPoint Y ∈ f ⁻¹ᵁ Wop := by
    change f (genericPoint Y) ∈ Wop
    rw [f.genericPoint_eq_of_isDominant]
    exact hηX
  have : Nonempty (f ⁻¹ᵁ Wop) := ⟨⟨genericPoint Y, hηY⟩⟩
  let A := Γ(X, Wop)
  let B := Γ(Y, f ⁻¹ᵁ Wop)
  have : IsDomain A := IsIntegral.component_integral (X := X) Wop
  have : IsDomain B := IsIntegral.component_integral (X := Y) (f ⁻¹ᵁ Wop)
  let : Algebra A B := (f.app Wop).hom.toAlgebra
  have : Module.Finite A B := IsFinite.finite_app f Wop hWaff
  have hinj : Function.Injective (algebraMap A B) := by
    intro a₁ a₂ h
    have hg := congrArg (Y.germToFunctionField (f ⁻¹ᵁ Wop)).hom h
    have h1 := congrArg (fun g : A ⟶ Y.functionField => g.hom a₁)
      (f.germToFunctionField_functionFieldMap Wop)
    have h2 := congrArg (fun g : A ⟶ Y.functionField => g.hom a₂)
      (f.germToFunctionField_functionFieldMap Wop)
    change (f.functionFieldMap).hom ((X.germToFunctionField Wop).hom a₁) =
      (Y.germToFunctionField (f ⁻¹ᵁ Wop)).hom ((f.app Wop).hom a₁) at h1
    change (f.functionFieldMap).hom ((X.germToFunctionField Wop).hom a₂) =
      (Y.germToFunctionField (f ⁻¹ᵁ Wop)).hom ((f.app Wop).hom a₂) at h2
    have hff : (X.germToFunctionField Wop).hom a₁ = (X.germToFunctionField Wop).hom a₂ :=
      hbir.1 (h1.trans (hg.trans h2.symm))
    exact X.germToFunctionField_injective Wop hff
  have hbirAB : ∀ b : B, ∃ (a c : A), c ≠ 0 ∧ algebraMap A B c * b = algebraMap A B a := by
    intro b
    have : IsFractionRing A X.functionField :=
      AlgebraicGeometry.functionField_isFractionRing_of_isAffineOpen X Wop hWaff
    obtain ⟨kX, hkX⟩ := hbir.2 ((Y.germToFunctionField (f ⁻¹ᵁ Wop)).hom b)
    obtain ⟨⟨a, ⟨c, hc⟩⟩, hkc⟩ := IsLocalization.surj (nonZeroDivisors A) kX
    have hc0 : c ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp hc
    refine ⟨a, c, hc0, ?_⟩
    apply Y.germToFunctionField_injective (f ⁻¹ᵁ Wop)
    have h1 : (f.functionFieldMap).hom ((X.germToFunctionField Wop).hom c) =
        (Y.germToFunctionField (f ⁻¹ᵁ Wop)).hom ((f.app Wop).hom c) :=
      congrArg (fun g : A ⟶ Y.functionField => g.hom c)
        (f.germToFunctionField_functionFieldMap Wop)
    have h2 : (f.functionFieldMap).hom ((X.germToFunctionField Wop).hom a) =
        (Y.germToFunctionField (f ⁻¹ᵁ Wop)).hom ((f.app Wop).hom a) :=
      congrArg (fun g : A ⟶ Y.functionField => g.hom a)
        (f.germToFunctionField_functionFieldMap Wop)
    have hkc' := congrArg (f.functionFieldMap).hom hkc
    change (f.functionFieldMap).hom (kX * (X.germToFunctionField Wop).hom c) =
      (f.functionFieldMap).hom ((X.germToFunctionField Wop).hom a) at hkc'
    rw [map_mul, hkX, h1, h2] at hkc'
    rw [map_mul, mul_comm]
    exact hkc'
  let p : Ideal A := (hWaff.primeIdealOf ⟨x, hxW⟩).asIdeal
  have : p.IsPrime := (hWaff.primeIdealOf ⟨x, hxW⟩).isPrime
  let : Algebra A (X.presheaf.stalk x) := (X.presheaf.germ Wop x hxW).hom.toAlgebra
  have : IsLocalization.AtPrime (X.presheaf.stalk x) p :=
    hWaff.isLocalization_stalk ⟨x, hxW⟩
  obtain ⟨s, hs_not, hbij_away⟩ :=
    finite_birational_away_bijective_of_integrallyClosed_atPrime
      (Ap := X.presheaf.stalk x) hinj hbirAB p
  let U : X.Opens := X.basicOpen s
  have hxU : x ∈ U := (hWaff.mem_basicOpen_iff_notMem_primeIdealOf ⟨x, hxW⟩ s).mpr hs_not
  refine ⟨U, hxU, ?_⟩
  have hUaff : IsAffineOpen U := hWaff.basicOpen s
  have hpreU : f ⁻¹ᵁ U = Y.basicOpen ((f.app Wop).hom s) := f.preimage_basicOpen s
  have hpreUaff : IsAffineOpen (f ⁻¹ᵁ U) := hpreU ▸ hpreW.basicOpen ((f.app Wop).hom s)
  -- Show `(f.app U).hom` is bijective via the away-localization identifications.
  let : Algebra A Γ(X, U) := (X.presheaf.map (homOfLE (X.basicOpen_le s)).op).hom.toAlgebra
  have : IsLocalization.Away s Γ(X, U) := hWaff.isLocalization_basicOpen s
  let sB : B := (f.app Wop).hom s
  let : Algebra B Γ(Y, Y.basicOpen sB) :=
    (Y.presheaf.map (homOfLE (Y.basicOpen_le sB)).op).hom.toAlgebra
  have : IsLocalization.Away sB Γ(Y, Y.basicOpen sB) := hpreW.isLocalization_basicOpen sB
  let eXAlg := IsLocalization.algEquiv (Submonoid.powers s) (Localization.Away s) Γ(X, U)
  let eYAlg := IsLocalization.algEquiv (Submonoid.powers sB) (Localization.Away sB)
    Γ(Y, Y.basicOpen sB)
  let eX : Localization.Away s ≃+* Γ(X, U) := eXAlg.toRingEquiv
  let eY : Localization.Away sB ≃+* Γ(Y, Y.basicOpen sB) := eYAlg.toRingEquiv
  let ePre : Γ(Y, Y.basicOpen sB) ≃+* Γ(Y, f ⁻¹ᵁ U) :=
    (Y.presheaf.mapIso (eqToIso hpreU).op).commRingCatIsoToRingEquiv
  have hbase : ∀ r : A, (f.app U).hom (eX (algebraMap A (Localization.Away s) r)) =
      ePre (eY (algebraMap B (Localization.Away sB) (algebraMap A B r))) := by
    intro r
    have heX : eX (algebraMap A (Localization.Away s) r) =
        (X.presheaf.map (homOfLE (X.basicOpen_le s)).op).hom r :=
      eXAlg.commutes r
    have heY : eY (algebraMap B (Localization.Away sB) (algebraMap A B r)) =
        (Y.presheaf.map (homOfLE (Y.basicOpen_le sB)).op).hom ((f.app Wop).hom r) :=
      eYAlg.commutes ((f.app Wop).hom r)
    rw [heX, heY]
    have hnat := congrArg (fun g : Γ(X, Wop) ⟶ Γ(Y, f ⁻¹ᵁ U) => g.hom r)
      (f.naturality (homOfLE (X.basicOpen_le s)).op)
    change (f.app U).hom ((X.presheaf.map (homOfLE (X.basicOpen_le s)).op).hom r) =
      (Y.presheaf.map ((TopologicalSpace.Opens.map f.base).map
        (homOfLE (X.basicOpen_le s))).op).hom ((f.app Wop).hom r) at hnat
    rw [hnat]
    change _ = (Y.presheaf.map (homOfLE (Y.basicOpen_le sB)).op ≫
      Y.presheaf.map (eqToHom hpreU).op).hom ((f.app Wop).hom r)
    rw [← Y.presheaf.map_comp]
    congr 2
  have hcomm_away : ∀ z : Localization.Away s,
      (f.app U).hom (eX z) =
        ePre (eY (IsLocalization.map (M := Submonoid.powers s)
          (T := Submonoid.powers sB)
          (S := Localization.Away s) (Localization.Away sB)
          (algebraMap A B)
          (by rintro _ ⟨n, rfl⟩; exact ⟨n, (map_pow (algebraMap A B) s n).symm⟩) z)) := by
    intro z
    obtain ⟨a, ⟨_, n, rfl⟩, rfl⟩ := IsLocalization.exists_mk'_eq (Submonoid.powers s) z
    let sn : Submonoid.powers s := ⟨s ^ n, ⟨n, rfl⟩⟩
    have hmap_sn : IsUnit ((f.app U).hom (eX (algebraMap A (Localization.Away s) sn.1))) := by
      have hu : IsUnit (eX (algebraMap A (Localization.Away s) sn.1)) :=
        (IsLocalization.map_units (M := Submonoid.powers s) (Localization.Away s) sn).map
          eX.toRingHom
      exact hu.map (f.app U).hom
    apply hmap_sn.mul_right_cancel
    have hL : (f.app U).hom (eX (IsLocalization.mk' (Localization.Away s) a sn)) *
        (f.app U).hom (eX (algebraMap A (Localization.Away s) sn.1)) =
        (f.app U).hom (eX (algebraMap A (Localization.Away s) a)) := by
      rw [← map_mul, ← map_mul, IsLocalization.mk'_spec]
    have hR : ePre (eY (IsLocalization.map (M := Submonoid.powers s)
          (T := Submonoid.powers sB) (S := Localization.Away s) (Localization.Away sB)
          (algebraMap A B)
          (by rintro _ ⟨k, rfl⟩; exact ⟨k, (map_pow (algebraMap A B) s k).symm⟩)
          (IsLocalization.mk' (Localization.Away s) a sn))) *
        (f.app U).hom (eX (algebraMap A (Localization.Away s) sn.1)) =
        (f.app U).hom (eX (algebraMap A (Localization.Away s) a)) := by
      rw [hbase sn.1, hbase a, ← map_mul, ← map_mul, IsLocalization.map_mk']
      let snB : Submonoid.powers sB :=
        ⟨algebraMap A B sn.1, ⟨n, (map_pow (algebraMap A B) s n).symm⟩⟩
      change ePre (eY (IsLocalization.mk' (M := Submonoid.powers sB)
          (Localization.Away sB) (algebraMap A B a) snB *
        algebraMap B (Localization.Away sB) snB.1)) = _
      rw [IsLocalization.mk'_spec (M := Submonoid.powers sB)]
    exact hL.trans hR.symm
  have hAppBij : Function.Bijective (f.app U).hom := by
    have hcomp_eq : (f.app U).hom ∘ eX = ePre ∘ eY ∘
        IsLocalization.map (M := Submonoid.powers s) (T := Submonoid.powers sB)
          (S := Localization.Away s) (Localization.Away sB) (algebraMap A B)
          (by rintro _ ⟨n, rfl⟩; exact ⟨n, (map_pow (algebraMap A B) s n).symm⟩) :=
      funext hcomm_away
    have hcomp_bij : Function.Bijective ((f.app U).hom ∘ eX) := by
      rw [hcomp_eq]
      exact ePre.bijective.comp (eY.bijective.comp hbij_away)
    exact (Function.Bijective.of_comp_iff (f.app U).hom eX.bijective).mp hcomp_bij
  have hAppIso : IsIso (f.app U) :=
    (ConcreteCategory.isIso_iff_bijective (f.app U)).mpr hAppBij
  have hcompat := Stacks.RelativeProj.isoSpec_inv_resLE (g := f) (W := U) (W' := f ⁻¹ᵁ U)
    hUaff hpreUaff le_rfl
  rw [Scheme.Hom.resLE_eq_morphismRestrict, Scheme.Hom.appLE_eq_app] at hcompat
  have hEq : f ∣_ U = hpreUaff.isoSpec.hom ≫ Spec.map (f.app U) ≫ hUaff.isoSpec.inv :=
    (Iso.inv_comp_eq hpreUaff.isoSpec).mp hcompat
  rw [hEq]
  exact @IsIso.comp_isIso _ _ _ _ _ _ _ inferInstance
    (@IsIso.comp_isIso _ _ _ _ _ _ _
      (Scheme.Spec.mapIso (@asIso _ _ _ _ (f.app U) hAppIso).op).isIso_hom inferInstance)

/-- Pulling back a normalization datum `a : normalizationDatum X V₀` along an integral locally
Noetherian étale scheme chart `q : h_{U_int} ⟶ V₀` produces an integral locally Noetherian étale
scheme chart `q̃ : h_{Ũ} ⟶ a.source` finite over `U_int` in a 2-Cartesian square, which is an
isomorphism over an open neighbourhood of every point `u_s : U_int` whose local ring is integrally
closed (in particular, any DVR point). -/
theorem normalization_baseChange_isIso_around_integrallyClosed_point
    {B : Scheme.{u}} [B.IsSeparated] [CompactSpace B] [IsLocallyNoetherian B]
    (X : StackOver B) (V₀ : IntegralClosedSubstack X)
    (a : normalizationDatum X V₀)
    (U_int : Scheme.{u}) [IsIntegral U_int] [IsLocallyNoetherian U_int]
    (q : StackInGroupoids.Hom (schemeStack U_int) V₀.W.toStack)
    (hq : IsRepresentableWith (HoldsViaSome @Etale) q)
    (u_s : U_int) [IsIntegrallyClosed (U_int.presheaf.stalk u_s)] :
    ∃ (U_tilde : Scheme.{u}) (_ : IsIntegral U_tilde) (_ : IsLocallyNoetherian U_tilde)
      (π : U_tilde ⟶ U_int) (_ : IsFinite π)
      (q_tilde : StackInGroupoids.Hom (schemeStack U_tilde) a.source.X)
      (_ : IsRepresentableWith (HoldsViaSome @Etale) q_tilde)
      (U_s : U_int.Opens),
      IsTwoCartesian q_tilde (HodgeAtoms.schemeStackMap π) a.nu.left q ∧
      u_s ∈ U_s ∧ IsIso (π ∣_ U_s) := by
  classical
  -- 1. Extract the finite scheme pullback `π : U_tilde ⟶ U_int` of `a.nu.left` along `q`.
  obtain ⟨R, hRfin⟩ := a.finite.2.2 U_int q
  obtain ⟨U_tilde, eU, hπ_fin⟩ := (finite_presheaf_iff R.toBase).mp hRfin
  let π : U_tilde ⟶ U_int := yoneda.preimage (eU.hom ≫ R.toBase)
  have : IsFinite π := hπ_fin
  have hπ_eq : yoneda.map π = eU.hom ≫ R.toBase := yoneda.map_preimage _
  have : IsLocallyNoetherian U_tilde :=
    LocallyOfFiniteType.isLocallyNoetherian π
  -- 2. Build the étale chart `q_tilde : h_{U_tilde} ⟶ a.source.X` and the 2-Cartesian square.
  let mU : (schemeStack U_tilde).toSchPseudofunctor ⟶
      CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} R.space :=
    HodgeAtoms.Stack.ofPresheafHom eU.hom
  have hmU_eqv : ∀ c : LocallyDiscrete Scheme.{u}ᵒᵖ, (mU.app c).toFunctor.IsEquivalence := by
    intro ⟨b⟩
    let e_b : (yoneda.obj U_tilde).obj b ≃ R.space.obj b := (eU.app b).toEquiv
    exact
      { faithful := ⟨fun {x y} k₁ k₂ _ => by
          obtain ⟨⟨px⟩⟩ := x; obtain ⟨⟨py⟩⟩ := y
          rcases k₁ with ⟨⟨_⟩⟩; rcases k₂ with ⟨⟨_⟩⟩; rfl⟩
        full := ⟨fun {x y} k => by
          obtain ⟨⟨px⟩⟩ := x; obtain ⟨⟨py⟩⟩ := y
          have hpxy : px = py := e_b.injective (hom_eq R.space (T := b.unop) k)
          subst hpxy; exact ⟨𝟙 _, Discrete.hom_eq⟩⟩
        essSurj := ⟨fun y => by
          obtain ⟨⟨py⟩⟩ := y
          refine ⟨⟨⟨e_b.symm py⟩⟩, ⟨eqToIso ?_⟩⟩
          exact congrArg (fun z => (⟨⟨z⟩⟩ : ULift.{u + 1} (Discrete (R.space.obj b))))
            (e_b.apply_symm_apply py)⟩ }
  let eB : Bicategory.Equivalence (schemeStack U_tilde).toSchPseudofunctor
      (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} R.space) :=
    Pseudofunctor.StrongTrans.equivalenceOfIsEquivalence mU
  have hfstEt : IsRepresentableWith (HoldsViaSome @Etale)
      (R.bicategoricalEquivalence.hom.vcomp
        (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} a.nu.left q)) :=
    R.firstProjection_isRepresentableWith a.source.X.isGroupoid hq
  let q_tilde : StackInGroupoids.Hom (schemeStack U_tilde) a.source.X :=
    mU ≫ R.bicategoricalEquivalence.hom ≫
      TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} a.nu.left q
  have hq_tilde_eq : q_tilde =
      eB.hom.vcomp (R.bicategoricalEquivalence.hom.vcomp
        (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} a.nu.left q)) := by
    have heB : eB.hom = mU := Pseudofunctor.StrongTrans.equivalenceOfIsEquivalence_hom (η := mU)
    rw [heB]; rfl
  have hq_tilde : IsRepresentableWith (HoldsViaSome @Etale) q_tilde :=
    hq_tilde_eq ▸ IsRepresentableWith.comp_equivalence eB hfstEt
  have hCart : IsTwoCartesian q_tilde (HodgeAtoms.schemeStackMap π) a.nu.left q :=
    spaceRep_isTwoCartesian a.nu.left q R eU
  have hNorm : IsNormalScheme U_tilde := a.normal_etale_chart U_tilde q_tilde hq_tilde
  have : IsReduced U_tilde := by
    have : ∀ x : U_tilde, _root_.IsReduced (U_tilde.presheaf.stalk x) := fun x => by
      have := hNorm.isDomain_stalk x
      infer_instance
    exact isReduced_of_isReduced_stalk U_tilde
  -- 3. Pull back the birational open `O ⊆ U_int`.
  obtain ⟨V₀_bir, ι, hι_open, hkey, hIsoO⟩ :=
    normalization_base_change_birational_open a q R eU π hπ_eq
  let : IsOpenImmersion ι := hι_open
  let O : U_int.Opens := ι.opensRange
  let f_dense := Classical.choose (points_map_continuous (Y := V₀.W.toStack) a.birationalOpenMap.left)
  have hf_pt := (Classical.choose_spec (points_map_continuous (Y := V₀.W.toStack)
    a.birationalOpenMap.left)).2
  have hrepFL : ∀ {Z : StackInGroupoids.{u}} {T : Scheme.{u}}
      (p : StackInGroupoids.Hom (schemeStack T) Z),
      IsRepresentableWith (HoldsViaSome @Etale) p →
      IsRepresentableWith (HoldsViaSome (fun {V W : Scheme.{u}} (g : V ⟶ W) =>
        Flat g ∧ LocallyOfFinitePresentation g)) p := by
    intro Z T p hp
    refine ⟨hp.1, hp.2.1, fun S s => ?_⟩
    obtain ⟨Rs, πs, hπs⟩ := hp.2.2 S s
    have : Etale (yoneda.preimage (πs.a ≫ Rs.toBase)) := hπs
    exact ⟨Rs, πs, ⟨inferInstance, inferInstance⟩⟩
  have hDenseO : Dense (O : Set U_int) := by
    let _ : TopologicalSpace (dmFiniteTypeProperStacks.points V₀.W.toStack) :=
      dmFiniteTypeProperStacks.pointsTopology V₀.W.toStack
    have hq_open : IsOpenMap (StackPoints.ofScheme q) :=
      etaleAtlas_isOpenMap q (hrepFL q hq)
    rw [dense_iff_inter_open]
    intro A hA hAne
    obtain ⟨_, ⟨x, hxA, hxEq⟩, ⟨v, hvEq⟩⟩ :=
      a.birationalDense.inter_open_nonempty _ (hq_open A hA) (hAne.image _)
    have hxO : x ∈ (O : Set U_int) := by
      change x ∈ Set.range ι
      rw [← hkey]
      exact ⟨v, hvEq.trans hxEq.symm⟩
    exact ⟨x, hxA, hxO⟩
  have hOne : (O : Set U_int).Nonempty := hDenseO.nonempty
  -- 4. Show `π ⁻¹ᵁ O` is dense in `U_tilde`, hence `U_tilde` is integral and `π` is birational.
  have hDensePre : Dense (π ⁻¹ᵁ O : Set U_tilde) := by
    let _ : TopologicalSpace (dmFiniteTypeProperStacks.points V₀.W.toStack) :=
      dmFiniteTypeProperStacks.pointsTopology V₀.W.toStack
    let _ : TopologicalSpace (dmFiniteTypeProperStacks.points a.source.X) :=
      dmFiniteTypeProperStacks.pointsTopology a.source.X
    let nuL : StackInGroupoids.Hom a.source.X V₀.W.toStack := a.nu.left
    obtain ⟨g_ν, hg_cont, hg_pt⟩ := points_map_continuous nuL
    have hgq : ∀ v : U_tilde,
        g_ν (dmFiniteTypeProperStacks.pointOfScheme a.source.X U_tilde q_tilde v) =
          dmFiniteTypeProperStacks.pointOfScheme V₀.W.toStack U_int q (π v) := by
      intro v
      rw [hg_pt U_tilde q_tilde v]
      let eComm : (show (schemeStack U_tilde).toSchPseudofunctor ⟶
            V₀.W.toStack.toSchPseudofunctor from q_tilde.vcomp nuL) ≅
          (HodgeAtoms.schemeStackMap π).vcomp q :=
        spaceRep_commIso a.nu.left q R eU
      have h1 := pointOfScheme_eq_of_iso eComm v
      exact h1.trans (StackPoints.ofScheme_precomp q π v)
    have hOpenRange : IsOpen (Set.range f_dense) :=
      representableOpenImmersion_points_range_isOpen a.birationalOpenMap.left
        a.birationalOpenImmersion.2.2.2.2.2.2 f_dense hf_pt
    have hOpenPre : IsOpen (g_ν ⁻¹' Set.range f_dense) := hOpenRange.preimage hg_cont
    have hPreNe : (g_ν ⁻¹' Set.range f_dense).Nonempty := by
      obtain ⟨wpt⟩ := V₀.irreducible.toNonempty
      obtain ⟨_, -, ⟨vpt, rfl⟩⟩ :=
        a.birationalDense.inter_open_nonempty Set.univ isOpen_univ ⟨wpt, trivial⟩
      induction vpt using Quot.ind with
      | _ b =>
        let Snd := ((TauCeti.Stack.twoFiberProduct.snd.{u + 1, u}
          a.nu.left a.birationalOpenMap.left).app ⟨op b.S⟩).toFunctor
        have : Snd.IsEquivalence :=
          (StackInGroupoids.Hom.isFiberwiseEquiv_iff _).mp
            a.birationalProjectionEquivalence b.S
        let c := Snd.objPreimage b.x
        have hcIso : c.snd ≅ b.x := Snd.objObjPreimageIso b.x
        refine ⟨Quot.mk _ ⟨b.S, b.isSpecOfField, c.fst⟩, Quot.mk _ b, ?_⟩
        obtain ⟨L, hL, ⟨eL⟩⟩ := b.isSpecOfField
        let _ : Field L := hL.toField
        let ptS : b.S := eL.inv (IsLocalRing.closedPoint L)
        have hptS_eq : ∀ {Z : StackInGroupoids.{u}}
            (z : Z.toSchPseudofunctor.obj ⟨op b.S⟩),
            StackPoints.ofObj z ptS = Quot.mk _ ⟨b.S, ⟨L, hL, ⟨eL⟩⟩, z⟩ := by
          intro Z z
          apply Quot.sound
          refine ⟨Spec (b.S.residueField ptS),
            ⟨b.S.residueField ptS, Field.toIsField _, ⟨Iso.refl _⟩⟩,
            𝟙 _, b.S.fromSpecResidueField ptS, ⟨?_⟩⟩
          exact (Cat.Hom.toNatIso (Z.toSchPseudofunctor.mapId _)).app _
        have hgen1 := points_map_ofObj a.birationalOpenMap.left f_dense hf_pt b.S b.x ptS
        have hgen2 := points_map_ofObj nuL g_ν hg_pt b.S c.fst ptS
        erw [← hptS_eq c.fst, ← hptS_eq b.x, hgen1, hgen2]
        apply Quot.sound
        refine ⟨Spec (b.S.residueField ptS),
          ⟨b.S.residueField ptS, Field.toIsField _, ⟨Iso.refl _⟩⟩, 𝟙 _, 𝟙 _, ⟨?_⟩⟩
        exact (V₀.W.toStack.toSchPseudofunctor.map
            (𝟙 (Spec (b.S.residueField ptS))).op.toLoc).toFunctor.mapIso
          ((V₀.W.toStack.toSchPseudofunctor.map
            (b.S.fromSpecResidueField ptS).op.toLoc).toFunctor.mapIso
            (c.iso ≪≫ (a.birationalOpenMap.left.app ⟨op b.S⟩).toFunctor.mapIso hcIso).symm)
    have hPreIrred : PreirreducibleSpace (dmFiniteTypeProperStacks.points a.source.X) := by
      let incWhole : StackInGroupoids.Hom a.sourceWhole.W.toStack a.source.X :=
        (ClosedSubstack.inclusionOver a.source a.sourceWhole.W).left
      obtain ⟨h_inc, h_inc_cont, h_inc_pt⟩ := points_map_continuous incWhole
      have hSurj : Function.Surjective h_inc := by
        refine Quot.ind fun b => ?_
        have hmem : a.sourceWhole.W.objects.prop ⟨op b.S⟩ b.x := by
          rw [a.source_is_whole]; trivial
        let bW : a.sourceWhole.W.toStack.toSchPseudofunctor.obj ⟨op b.S⟩ := ⟨b.x, hmem⟩
        refine ⟨Quot.mk _ ⟨b.S, b.isSpecOfField, bW⟩, ?_⟩
        obtain ⟨L, hL, ⟨eL⟩⟩ := b.isSpecOfField
        let _ : Field L := hL.toField
        let ptS : b.S := eL.inv (IsLocalRing.closedPoint L)
        have hptS_eq : ∀ {Z : StackInGroupoids.{u}}
            (z : Z.toSchPseudofunctor.obj ⟨op b.S⟩),
            StackPoints.ofObj z ptS = Quot.mk _ ⟨b.S, b.isSpecOfField, z⟩ := by
          intro Z z
          apply Quot.sound
          refine ⟨Spec (b.S.residueField ptS),
            ⟨b.S.residueField ptS, Field.toIsField _, ⟨Iso.refl _⟩⟩,
            𝟙 _, b.S.fromSpecResidueField ptS, ⟨?_⟩⟩
          exact (Cat.Hom.toNatIso (Z.toSchPseudofunctor.mapId _)).app _
        rw [← hptS_eq (Z := a.sourceWhole.W.toStack) bW,
          points_map_ofObj incWhole h_inc h_inc_pt]
        exact hptS_eq (Z := a.source.X) b.x
      let _ : TopologicalSpace (dmFiniteTypeProperStacks.points a.sourceWhole.W.toStack) :=
        dmFiniteTypeProperStacks.pointsTopology a.sourceWhole.W.toStack
      have : IrreducibleSpace (dmFiniteTypeProperStacks.points a.sourceWhole.W.toStack) :=
        a.sourceWhole.irreducible
      exact ⟨by
        rw [← hSurj.range_eq, ← Set.image_univ]
        exact IsPreirreducible.image PreirreducibleSpace.isPreirreducible_univ
          h_inc h_inc_cont.continuousOn⟩
    have hqV_open : IsOpenMap (StackPoints.ofScheme q_tilde) :=
      etaleAtlas_isOpenMap q_tilde (hrepFL q_tilde hq_tilde)
    rw [dense_iff_inter_open]
    intro A hA hAne
    obtain ⟨wPt, -, ⟨v, hvA, hvEq⟩, hvPre⟩ :=
      hPreIrred.isPreirreducible_univ (StackPoints.ofScheme q_tilde '' A)
        (g_ν ⁻¹' Set.range f_dense) (hqV_open A hA) hOpenPre
        (by rw [Set.univ_inter]; exact hAne.image _)
        (by rw [Set.univ_inter]; exact hPreNe)
    refine ⟨v, hvA, ?_⟩
    change π v ∈ Set.range ι
    rw [← hkey]
    have hvEq' : dmFiniteTypeProperStacks.pointOfScheme a.source.X U_tilde q_tilde v = wPt := hvEq
    have hmem : g_ν (dmFiniteTypeProperStacks.pointOfScheme a.source.X U_tilde q_tilde v) ∈
        Set.range f_dense := hvEq'.symm ▸ hvPre
    show dmFiniteTypeProperStacks.pointOfScheme V₀.W.toStack U_int q (π v) ∈ Set.range f_dense
    rw [← hgq v]
    exact hmem
  have hO_irred : IsIrreducible (O : Set U_int) :=
    ⟨hOne, fun U₁ U₂ hU₁ hU₂ ⟨x₁, hx₁O, hx₁U₁⟩ ⟨x₂, hx₂O, hx₂U₂⟩ => by
      obtain ⟨z, -, hz1, hz2⟩ := PreirreducibleSpace.isPreirreducible_univ (O ∩ U₁) (O ∩ U₂)
        (O.isOpen.inter hU₁) (O.isOpen.inter hU₂) ⟨x₁, trivial, hx₁O, hx₁U₁⟩
        ⟨x₂, trivial, hx₂O, hx₂U₂⟩
      exact ⟨z, hz1.1, hz1.2, hz2.2⟩⟩
  have : IrreducibleSpace O.toScheme := isIrreducible_iff_irreducibleSpace.mp hO_irred
  let eHomeoO : (π ⁻¹ᵁ O).toScheme ≃ₜ O.toScheme :=
    { toFun := (π ∣_ O).base
      invFun := (inv (π ∣_ O)).base
      left_inv := fun y => by
        change ((π ∣_ O) ≫ inv (π ∣_ O)) y = y
        rw [IsIso.hom_inv_id]; rfl
      right_inv := fun y => by
        change (inv (π ∣_ O) ≫ (π ∣_ O)) y = y
        rw [IsIso.inv_hom_id]; rfl
      continuous_toFun := (π ∣_ O).continuous
      continuous_invFun := (inv (π ∣_ O)).continuous }
  have hirr_preO : IsIrreducible (Set.univ : Set (π ⁻¹ᵁ O).toScheme) := by
    have hsurj : eHomeoO.symm '' (Set.univ : Set O.toScheme) = Set.univ := by
      rw [Set.image_univ, eHomeoO.symm.surjective.range_eq]
    rw [← hsurj]
    exact (IrreducibleSpace.isIrreducible_univ O.toScheme).image _
      eHomeoO.symm.continuous.continuousOn
  have : IrreducibleSpace U_tilde := by
    have hirr_sub : IsIrreducible (π ⁻¹ᵁ O : Set U_tilde) := by
      have hImg : (π ⁻¹ᵁ O).ι '' (Set.univ : Set (π ⁻¹ᵁ O).toScheme) = (π ⁻¹ᵁ O : Set U_tilde) := by
        ext z; simp
      rw [← hImg]
      exact hirr_preO.image _ (π ⁻¹ᵁ O).ι.continuous.continuousOn
    have hcl := hirr_sub.closure
    rw [hDensePre.closure_eq] at hcl
    exact { toPreirreducibleSpace := ⟨hcl.2⟩, toNonempty := ⟨hcl.1.some⟩ }
  have : IsIntegral U_tilde := isIntegral_of_irreducibleSpace_of_isReduced U_tilde
  have : IsDominant π := by
    refine ⟨?_⟩
    have hsub : (O : Set U_int) ⊆ Set.range π := by
      intro x hx
      let y : (π ⁻¹ᵁ O).toScheme := (inv (π ∣_ O)) ⟨x, hx⟩
      refine ⟨y.1, ?_⟩
      have hy : (π ∣_ O) y = ⟨x, hx⟩ := by
        change (inv (π ∣_ O) ≫ (π ∣_ O)) ⟨x, hx⟩ = ⟨x, hx⟩
        rw [IsIso.inv_hom_id]
        rfl
      have hfac := congrArg (fun g : (π ⁻¹ᵁ O).toScheme ⟶ U_int => g y) (morphismRestrict_ι π O)
      exact hfac.symm.trans (congrArg Subtype.val hy)
    exact hDenseO.mono hsub
  -- 5. Show `π.functionFieldMap` is bijective (using `IsIso (π ∣_ O)` at the generic point).
  have hbir : Function.Bijective (Scheme.Hom.functionFieldMap π).hom := by
    have hη_O : genericPoint U_int ∈ O :=
      ((genericPoint_spec U_int).mem_open_set_iff O.isOpen).mpr ⟨hOne.choose, trivial, hOne.choose_spec⟩
    have hη_preO : genericPoint U_tilde ∈ π ⁻¹ᵁ O := by
      change π (genericPoint U_tilde) ∈ O
      rw [π.genericPoint_eq_of_isDominant]
      exact hη_O
    have hstalk : IsIso (π.stalkMap (genericPoint U_tilde)) := by
      let y : (π ⁻¹ᵁ O).toScheme := ⟨genericPoint U_tilde, hη_preO⟩
      have hOι : IsIso (O.ι.stalkMap ((π ∣_ O) y)) :=
        ((IsOpenImmersion.iff_isIso_stalkMap (f := O.ι)).mp inferInstance).2 ((π ∣_ O) y)
      have hπO : IsIso ((π ∣_ O).stalkMap y) :=
        ((AlgebraicGeometry.isIso_iff_isIso_stalkMap (π ∣_ O)).mp hIsoO).2 y
      have hpreOι : IsIso ((π ⁻¹ᵁ O).ι.stalkMap y) :=
        ((IsOpenImmersion.iff_isIso_stalkMap (f := (π ⁻¹ᵁ O).ι)).mp inferInstance).2 y
      have hfac : (π ∣_ O) ≫ O.ι = (π ⁻¹ᵁ O).ι ≫ π := morphismRestrict_ι π O
      have h1 : IsIso (((π ∣_ O) ≫ O.ι).stalkMap y) := by
        rw [Scheme.Hom.stalkMap_comp]
        exact @IsIso.comp_isIso _ _ _ _ _ _ _ hOι hπO
      rw [hfac, Scheme.Hom.stalkMap_comp] at h1
      have : IsIso ((π ⁻¹ᵁ O).ι.stalkMap y) := hpreOι
      have : IsIso (π.stalkMap ((π ⁻¹ᵁ O).ι y) ≫ (π ⁻¹ᵁ O).ι.stalkMap y) := h1
      exact IsIso.of_isIso_comp_right (π.stalkMap ((π ⁻¹ᵁ O).ι y)) ((π ⁻¹ᵁ O).ι.stalkMap y)
    have hIso_ff : IsIso (Scheme.Hom.functionFieldMap π) :=
      @Scheme.Hom.isIso_functionFieldMap _ _ _ _ π _ hstalk
    exact (ConcreteCategory.isIso_iff_bijective (Scheme.Hom.functionFieldMap π)).mp hIso_ff
  -- 6. Apply the scheme lemma at `u_s`.
  obtain ⟨U_s, hu_s, hIsoUs⟩ :=
    finite_birational_isIso_over_open_of_integrallyClosed_stalk π hbir u_s
  exact ⟨U_tilde, inferInstance, inferInstance, π, inferInstance, q_tilde, hq_tilde, U_s,
    hCart, hu_s, hIsoUs⟩

end HodgeAtoms.Stack
