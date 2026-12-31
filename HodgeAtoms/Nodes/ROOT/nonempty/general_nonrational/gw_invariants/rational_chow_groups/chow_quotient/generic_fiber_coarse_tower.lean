module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.Noetherian
public import Mathlib.CategoryTheory.Abelian.FunctorCategory
public import Mathlib.CategoryTheory.Abelian.Opposite
public import Mathlib.CategoryTheory.Countable
public import Mathlib.CategoryTheory.Limits.Shapes.Opposites.Filtered
public import Mathlib.CategoryTheory.Monoidal.Braided.Opposite
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Mod
import Mathlib.AlgebraicGeometry.FunctionField
import Mathlib.Data.Fintype.Order
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.RingTheory.IntegralClosure.IsIntegral.Basic
import Mathlib.AlgebraicGeometry.PullbackCarrier
import Hironaka.Scheme.Smooth.LocalBlowUp
import TauCeti.AlgebraicGeometry.Scheme.LocalSpectrum
import HodgeAtoms.Nodes.def.chow.generic_fibre_degree_zero
public import TauCeti.AlgebraicGeometry.Morphisms.Dominant
import TauCeti.AlgebraicGeometry.Stack.Basic
public import TauCeti.CategoryTheory.EquivalenceRelation

public section

open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- The specialization map from the local ring at any point of an integral scheme to its
function field is injective: local rings of an integral scheme embed in the function field. -/
private theorem stalkSpecializes_genericPoint_injective (A : Scheme.{u}) [AlgebraicGeometry.IsIntegral A] (a : A) :
    Function.Injective (algebraMap (A.presheaf.stalk a) A.functionField) := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  obtain ⟨U, haU, s, hs⟩ := A.presheaf.exists_germ_eq x
  have hηU : genericPoint A ∈ U :=
    ((genericPoint_spec A).specializes trivial).mem_open U.isOpen haU
  haveI : Nonempty U := ⟨⟨a, haU⟩⟩
  have h0 : A.germToFunctionField U s = 0 := by
    have h1 : algebraMap (A.presheaf.stalk a) A.functionField x =
        A.presheaf.germ U (genericPoint A) hηU s := by
      rw [← hs]
      exact TopCat.Presheaf.germ_stalkSpecializes_apply A.presheaf haU
        ((genericPoint_spec A).specializes trivial) s
    rw [h1] at hx
    exact hx
  have hs0 : s = 0 :=
    (A.germToFunctionField_injective U (by simpa using h0))
  rw [← hs, hs0]
  simp

/-- If `g : A -> B` is dominant between integral schemes, `K(A)` is integral over `K(B)`
through `g`, and `a` maps to the generic point of `B`, then `a` is the generic point of `A`:
the local ring at `a` is a domain integral over the field `K(B)`, hence a field. -/
private theorem eq_genericPoint_of_map_eq_genericPoint (A B : Scheme.{u}) [AlgebraicGeometry.IsIntegral A]
    [AlgebraicGeometry.IsIntegral B] (g : A ⟶ B) [IsDominant g]
    (halg : (letI : Algebra B.functionField A.functionField :=
        (AlgebraicGeometry.Scheme.Hom.functionFieldMap g).hom.toAlgebra;
      Algebra.IsAlgebraic B.functionField A.functionField))
    (a : A) (ha : g a = genericPoint B) : a = genericPoint A := by
  by_contra hne
  have hmax : IsLocalRing.maximalIdeal (A.presheaf.stalk a) ≠ ⊥ := by
    intro hbot
    apply hne
    have hsub : Subsingleton (PrimeSpectrum (A.presheaf.stalk a)) := by
      refine ⟨fun p q => ?_⟩
      have hp : p.asIdeal ≤ IsLocalRing.maximalIdeal (A.presheaf.stalk a) :=
        IsLocalRing.le_maximalIdeal p.isPrime.ne_top
      have hq : q.asIdeal ≤ IsLocalRing.maximalIdeal (A.presheaf.stalk a) :=
        IsLocalRing.le_maximalIdeal q.isPrime.ne_top
      rw [hbot] at hp hq
      exact PrimeSpectrum.ext (le_antisymm (hp.trans bot_le) (hq.trans bot_le))
    have hmem : genericPoint A ∈ Set.range (A.fromSpecStalk a) := by
      rw [Scheme.range_fromSpecStalk]
      exact (genericPoint_spec A).specializes trivial
    obtain ⟨p, hp⟩ := hmem
    have hpeq : p = IsLocalRing.closedPoint (A.presheaf.stalk a) :=
      @Subsingleton.elim _ hsub _ _
    rw [hpeq] at hp
    rw [Scheme.fromSpecStalk_closedPoint] at hp
    exact hp
  obtain ⟨t, htmem, ht0⟩ :
      ∃ t ∈ IsLocalRing.maximalIdeal (A.presheaf.stalk a), t ≠ 0 := by
    by_contra h
    push_neg at h
    apply hmax
    ext x
    simp only [Ideal.mem_bot]
    exact ⟨fun hx => h x hx, fun hx => hx.symm ▸ Ideal.zero_mem _⟩
  have hψinj := stalkSpecializes_genericPoint_injective A a
  have hune : algebraMap (A.presheaf.stalk a) A.functionField t ≠ 0 := by
    intro h0
    exact ht0 (hψinj (by rw [h0]; simp))
  letI : Algebra B.functionField A.functionField :=
    (AlgebraicGeometry.Scheme.Hom.functionFieldMap g).hom.toAlgebra
  haveI : Algebra.IsAlgebraic B.functionField A.functionField := halg
  have hint : _root_.IsIntegral ↥B.functionField
      (algebraMap (A.presheaf.stalk a) A.functionField t)⁻¹ :=
    Algebra.IsIntegral.isIntegral _
  obtain ⟨p, hpmonic, hpeval⟩ := hint
  have hsurj : ∀ c : B.functionField, ∃ c0 : B.presheaf.stalk (g a),
      algebraMap (B.presheaf.stalk (g a)) B.functionField c0 = c := by
    intro c
    obtain ⟨U, hηU, s, hs⟩ := B.presheaf.exists_germ_eq c
    refine ⟨B.presheaf.germ U (g a) (ha.symm ▸ hηU) s, ?_⟩
    rw [← hs]
    exact TopCat.Presheaf.germ_stalkSpecializes_apply B.presheaf (ha.symm ▸ hηU)
      ((genericPoint_spec B).specializes trivial) s
  choose c0 hc0 using fun i => hsurj (p.coeff i)
  have hcompat : ∀ i, algebraMap (A.presheaf.stalk a) A.functionField
        ((g.stalkMap a).hom (c0 i)) =
      algebraMap B.functionField A.functionField (p.coeff i) := by
    intro i
    have h := Scheme.Hom.functionFieldMap_algebraMap_stalk g a (c0 i)
    rw [hc0 i] at h
    exact h.symm
  -- The integral equation for the inverse of `algebraMap t`, multiplied through by a power.
  set u : A.functionField := algebraMap (A.presheaf.stalk a) A.functionField t with hu
  set n := p.natDegree with hn
  have heq : ∑ i ∈ Finset.range (n + 1),
      algebraMap B.functionField A.functionField (p.coeff i) * u⁻¹ ^ i = 0 := by
    have h := hpeval
    rw [Polynomial.eval₂_eq_sum_range] at h
    exact h
  have hmain : (1 : A.functionField) + ∑ i ∈ Finset.range n,
      algebraMap B.functionField A.functionField (p.coeff i) * u ^ (n - i) = 0 := by
    have hmul := congrArg (fun z : A.functionField => u ^ n * z) heq
    rw [Finset.mul_sum, mul_zero, Finset.sum_range_succ] at hmul
    have hterm : ∀ i ∈ Finset.range n,
        u ^ n * (algebraMap B.functionField A.functionField (p.coeff i) * u⁻¹ ^ i) =
          algebraMap B.functionField A.functionField (p.coeff i) * u ^ (n - i) := by
      intro i hi
      have hi' : i ≤ n := Nat.le_of_lt (Finset.mem_range.mp hi)
      have h1 : u ^ i * u⁻¹ ^ i = 1 := by
        rw [← mul_pow, mul_inv_cancel₀ hune, one_pow]
      have hpow : u ^ n = u ^ (n - i) * u ^ i := by
        rw [← pow_add, Nat.sub_add_cancel hi']
      calc u ^ n * (algebraMap B.functionField A.functionField (p.coeff i) * u⁻¹ ^ i)
          = algebraMap B.functionField A.functionField (p.coeff i) * (u ^ (n - i) * (u ^ i * u⁻¹ ^ i)) := by
            rw [hpow]; ring
        _ = _ := by rw [h1, mul_one]
    rw [Finset.sum_congr rfl hterm] at hmul
    have htop : u ^ n * (algebraMap B.functionField A.functionField (p.coeff n) * u⁻¹ ^ n) = 1 := by
      have hc : p.coeff n = 1 := hpmonic.coeff_natDegree
      rw [hc]
      simp only [map_one, one_mul]
      rw [← mul_pow, mul_inv_cancel₀ hune, one_pow]
    rw [htop, add_comm] at hmul
    exact hmul
  -- Assemble the inverse of `t` inside the stalk at `a`.
  set w : A.presheaf.stalk a :=
    -∑ i ∈ Finset.range n, (g.stalkMap a).hom (c0 i) * t ^ (n - 1 - i) with hw
  have hψw : algebraMap (A.presheaf.stalk a) A.functionField (t * w) = 1 := by
    have hψ1 : algebraMap (A.presheaf.stalk a) A.functionField w =
        -∑ i ∈ Finset.range n,
          algebraMap B.functionField A.functionField (p.coeff i) * u ^ (n - 1 - i) := by
      rw [hw, map_neg, map_sum]
      congr 1
      apply Finset.sum_congr rfl
      intro i _
      rw [map_mul, map_pow, hcompat i]
    rw [map_mul, hψ1, ← hu, mul_neg, Finset.mul_sum]
    have hterm : ∀ i ∈ Finset.range n,
        u * (algebraMap B.functionField A.functionField (p.coeff i) * u ^ (n - 1 - i)) =
          algebraMap B.functionField A.functionField (p.coeff i) * u ^ (n - i) := by
      intro i hi
      have hi' : i < n := Finset.mem_range.mp hi
      rw [show n - i = (n - 1 - i) + 1 by omega, pow_succ]
      ring
    rw [Finset.sum_congr rfl hterm]
    linear_combination -hmain
  have htw : t * w = 1 := hψinj (by rw [hψw]; simp)
  exact (IsLocalRing.mem_maximalIdeal t).mp htmem ⟨Units.mkOfMulEqOne t w htw, rfl⟩

/-- For `g : A -> B` dominant between integral schemes with `K(A)` integral over `K(B)`, the
square from `Spec K(A)` to `A` and `B` over `Spec K(B) -> B` is a pullback: the generic fibre
of `g` is `Spec K(A)`. -/
private theorem isPullback_fromSpecStalk_genericPoint (A B : Scheme.{u}) [AlgebraicGeometry.IsIntegral A]
    [AlgebraicGeometry.IsIntegral B] (g : A ⟶ B) [IsDominant g]
    (halg : (letI : Algebra B.functionField A.functionField :=
        (AlgebraicGeometry.Scheme.Hom.functionFieldMap g).hom.toAlgebra;
      Algebra.IsAlgebraic B.functionField A.functionField)) :
    IsPullback (A.fromSpecStalk (genericPoint A))
      (Spec.map (AlgebraicGeometry.Scheme.Hom.functionFieldMap g)) g
      (B.fromSpecStalk (genericPoint B)) := by
  set hB : Spec B.functionField ⟶ B := B.fromSpecStalk (genericPoint B) with hhB
  set φ := AlgebraicGeometry.Scheme.Hom.functionFieldMap g with hφ
  have hw : A.fromSpecStalk (genericPoint A) ≫ g = Spec.map φ ≫ hB := by
    rw [hhB, hφ]
    exact (Scheme.Hom.SpecMap_functionFieldMap_fromSpecStalk g).symm
  set ψ : Spec A.functionField ⟶ pullback g hB :=
    pullback.lift (A.fromSpecStalk (genericPoint A)) (Spec.map φ) hw with hψdef
  have hψfst : ψ ≫ pullback.fst g hB = A.fromSpecStalk (genericPoint A) :=
    pullback.lift_fst _ _ _
  have hψsnd : ψ ≫ pullback.snd g hB = Spec.map φ := pullback.lift_snd _ _ _
  haveI : Flat hB := AlgebraicGeometry.flat_fromSpecStalk _
  have hstalkfst : ∀ z : ↥(pullback g hB), IsIso ((pullback.fst g hB).stalkMap z) :=
    fun z => HodgeAtoms.AlgebraicCycle.isIso_stalkMap_of_flat_of_surjectiveOnStalks _ z
  have hstalkψ : ∀ q : Spec A.functionField, IsIso (ψ.stalkMap q) := by
    intro q
    haveI := hstalkfst (ψ q)
    have hcomp : IsIso ((ψ ≫ pullback.fst g hB).stalkMap q) := by
      rw [hψfst]
      infer_instance
    rw [Scheme.Hom.stalkMap_comp] at hcomp
    haveI : IsIso ((pullback.fst g hB).stalkMap (ψ q) ≫ ψ.stalkMap q) := hcomp
    exact IsIso.of_isIso_comp_left ((pullback.fst g hB).stalkMap (ψ q)) (ψ.stalkMap q)
  have hfstψ : ∀ q : Spec A.functionField, (pullback.fst g hB) (ψ q) = genericPoint A := by
    intro q
    have h1 : (ψ ≫ pullback.fst g hB) q = (pullback.fst g hB) (ψ q) :=
      Scheme.Hom.comp_apply _ _ _
    rw [hψfst] at h1
    rw [← h1]
    exact eq_genericPoint_of_mem_range_fromSpecStalk ⟨q, rfl⟩
  have hfstz : ∀ z : ↥(pullback g hB), (pullback.fst g hB) z = genericPoint A := by
    intro z
    apply eq_genericPoint_of_map_eq_genericPoint A B g halg
    have hcond : g ((pullback.fst g hB) z) = hB ((pullback.snd g hB) z) := by
      have h : ((pullback.fst g hB ≫ g) z) = ((pullback.snd g hB ≫ hB) z) := by
        rw [pullback.condition]
      simpa [Scheme.Hom.comp_apply] using h
    rw [hcond]
    exact eq_genericPoint_of_mem_range_fromSpecStalk ⟨(pullback.snd g hB) z, rfl⟩
  set p0 : Spec A.functionField := genericPoint (Spec A.functionField) with hp0
  have hpoints : Function.Bijective ψ.base := by
    constructor
    · intro q1 q2 _
      exact Subsingleton.elim _ _
    · intro z
      refine ⟨p0, ?_⟩
      show ψ p0 = z
      apply Scheme.Pullback.carrierEquiv.injective
      rw [Scheme.Pullback.carrierEquiv_eq_iff]
      refine ⟨?_, ?_⟩
      · apply Scheme.Pullback.Triplet.ext
        · exact (hfstψ p0).trans (hfstz z).symm
        · exact Subsingleton.elim _ _
      · -- Both primes lie over the field `κ(η_A)`: the tensor leg from `κ(η_A)` is an iso.
        haveI : SurjectiveOnStalks hB :=
          inferInstanceAs (SurjectiveOnStalks (B.fromSpecStalk (genericPoint B)))
        have hleg2 : IsIso ((B.residueFieldCongr
            (Scheme.Pullback.Triplet.ofPoint z).hy).inv ≫
            hB.residueFieldMap (Scheme.Pullback.Triplet.ofPoint z).y) := by
          infer_instance
        haveI : IsIso (Scheme.Pullback.Triplet.tensorInl
            (Scheme.Pullback.Triplet.ofPoint z)) :=
          IsPushout.isIso_inl_of_isIso (IsPushout.of_hasPushout _ _) hleg2
        have hinj : Function.Injective
            (Spec.map (Scheme.Pullback.Triplet.tensorInl
              (Scheme.Pullback.Triplet.ofPoint z))) := by
          haveI : IsIso (Spec.map (Scheme.Pullback.Triplet.tensorInl
              (Scheme.Pullback.Triplet.ofPoint z))) := inferInstance
          intro q1 q2 hq
          set e := asIso (Spec.map (Scheme.Pullback.Triplet.tensorInl
            (Scheme.Pullback.Triplet.ofPoint z))) with he
          have key : ∀ q, e.inv (e.hom q) = q := by
            intro q
            rw [← Scheme.Hom.comp_apply, Iso.hom_inv_id]
            rfl
          exact (key q1).symm.trans ((congrArg (fun r => e.inv r) hq).trans (key q2))
        apply hinj
        exact Subsingleton.elim _ _
  have hψbase : IsIso ψ.base := by
    apply TopCat.isIso_of_bijective_of_isOpenMap _ hpoints
    intro U hU
    by_cases hU0 : U = ∅
    · rw [hU0]
      simp
    · have hUuniv : U = Set.univ := by
        ext q
        constructor
        · intro _
          trivial
        · intro _
          obtain ⟨q0, hq0⟩ : ∃ q, q ∈ U := by
            by_contra h
            apply hU0
            ext q
            simp only [Set.mem_empty_iff_false, iff_false]
            intro hq
            exact h ⟨q, hq⟩
          have hqq0 : q = q0 := Subsingleton.elim _ _
          rwa [hqq0]
      rw [hUuniv, Set.image_univ, hpoints.2.range_eq]
      exact isOpen_univ
  haveI : IsIso ψ :=
    (AlgebraicGeometry.isIso_iff_isIso_stalkMap ψ).mpr ⟨hψbase, hstalkψ⟩
  refine IsPullback.of_iso_pullback ⟨hw⟩ (asIso ψ) hψfst hψsnd

/-- Tower law for dimensions transported along a ring isomorphism compatible with the
scalar actions: if `e : R_B ≃+* R_A` intertwines `α_B : K -> R_B` with
`α_A ∘ φ : K -> R_A`, then `dim_K R_B = dim_L R_A * dim_K L`. -/
private theorem finrank_eq_of_ringEquiv_tower {K L R_B R_A : Type*} [Field K] [Field L]
    [CommRing R_B] [CommRing R_A] (φ : K →+* L) (αB : K →+* R_B) (αA : L →+* R_A)
    (e : R_B ≃+* R_A) (he : ∀ x, e (αB x) = αA (φ x)) :
    (letI : Algebra K R_B := αB.toAlgebra; Module.finrank K R_B) =
    (letI : Algebra L R_A := αA.toAlgebra; Module.finrank L R_A) *
    (letI : Algebra K L := φ.toAlgebra; Module.finrank K L) := by
  letI : Algebra K R_B := αB.toAlgebra
  letI : Algebra L R_A := αA.toAlgebra
  letI : Algebra K L := φ.toAlgebra
  letI : Algebra K R_A := (αA.comp φ).toAlgebra
  have htow : IsScalarTower K L R_A :=
    IsScalarTower.of_algebraMap_eq (fun x => rfl)
  have hfin1 : Module.finrank K R_B = Module.finrank K R_A := by
    let ealg : R_B ≃ₐ[K] R_A := AlgEquiv.ofCommutes e (fun x => he x)
    exact LinearEquiv.finrank_eq ealg.toLinearEquiv
  have hfin2 := Module.finrank_mul_finrank K L R_A
  rw [hfin1, ← hfin2, mul_comm]

/-- Tower identity for generic ranks: for a scheme `U_W` over an integral scheme `A`
and a dominant `g : A ⟶ B` of integral schemes with `K(A)` finite over `K(B)`, the generic rank
of `sW ≫ g` over `B` is the generic rank of `sW` over `A` times `[K(A) : K(B)]`. The generic rank
of `f : U ⟶ B` is the dimension over `K(B)` of the global functions on the generic fibre
`U ×_B Spec K(B)`. -/
@[blueprint "stack_generic_fiber_coarse_tower"]
theorem genericFibreCoarseTower
    (U_W A B : Scheme.{u}) (sW : U_W ⟶ A) (g : A ⟶ B)
    (hA : AlgebraicGeometry.IsIntegral A) (hB : AlgebraicGeometry.IsIntegral B)
    (hdsW : IsDominant sW) (hdg : IsDominant g)
    (hfinAB : (letI : Algebra B.functionField A.functionField := (AlgebraicGeometry.Scheme.Hom.functionFieldMap g).hom.toAlgebra;
        Module.Finite B.functionField A.functionField)) :
    (letI : Algebra B.functionField
            ((Limits.pullback (sW ≫ g) (B.fromSpecStalk (genericPoint B))).presheaf.obj (op ⊤)) :=
            ((Scheme.ΓSpecIso B.functionField).inv ≫
              (Limits.pullback.snd (sW ≫ g) (B.fromSpecStalk (genericPoint B))).appTop).hom.toAlgebra;
      Module.finrank B.functionField
        ((Limits.pullback (sW ≫ g) (B.fromSpecStalk (genericPoint B))).presheaf.obj (op ⊤))) =
    (letI : Algebra A.functionField
            ((Limits.pullback (sW) (A.fromSpecStalk (genericPoint A))).presheaf.obj (op ⊤)) :=
            ((Scheme.ΓSpecIso A.functionField).inv ≫
              (Limits.pullback.snd (sW) (A.fromSpecStalk (genericPoint A))).appTop).hom.toAlgebra;
      Module.finrank A.functionField
        ((Limits.pullback (sW) (A.fromSpecStalk (genericPoint A))).presheaf.obj (op ⊤))) *
    (letI : Algebra B.functionField A.functionField := (AlgebraicGeometry.Scheme.Hom.functionFieldMap g).hom.toAlgebra;
        Module.finrank B.functionField A.functionField) := by
  haveI := hA
  haveI := hB
  letI : Algebra B.functionField A.functionField :=
    (AlgebraicGeometry.Scheme.Hom.functionFieldMap g).hom.toAlgebra
  haveI : Module.Finite B.functionField A.functionField := hfinAB
  haveI : Algebra.IsAlgebraic B.functionField A.functionField := inferInstance
  set hBs : Spec B.functionField ⟶ B := B.fromSpecStalk (genericPoint B) with hhBs
  set hAs : Spec A.functionField ⟶ A := A.fromSpecStalk (genericPoint A) with hhAs
  set φ := AlgebraicGeometry.Scheme.Hom.functionFieldMap g with hφ
  have hright : IsPullback hAs (Spec.map φ) g hBs :=
    isPullback_fromSpecStalk_genericPoint A B g inferInstance
  have hleft : IsPullback (pullback.fst sW hAs) (pullback.snd sW hAs) sW hAs :=
    IsPullback.of_isLimit' (CommSq.mk pullback.condition) (pullbackIsPullback sW hAs)
  have hpaste : IsPullback (pullback.fst sW hAs) (pullback.snd sW hAs ≫ Spec.map φ)
      (sW ≫ g) hBs :=
    hleft.paste_vert hright
  set i := hpaste.isoPullback with hi
  have hi_snd : i.hom ≫ pullback.snd (sW ≫ g) hBs =
      pullback.snd sW hAs ≫ Spec.map φ := hpaste.isoPullback_hom_snd
  set αB : B.functionField ⟶ ((pullback (sW ≫ g) hBs).presheaf.obj (op ⊤)) :=
    (Scheme.ΓSpecIso B.functionField).inv ≫ (pullback.snd (sW ≫ g) hBs).appTop with hαB
  set αA : A.functionField ⟶ ((pullback sW hAs).presheaf.obj (op ⊤)) :=
    (Scheme.ΓSpecIso A.functionField).inv ≫ (pullback.snd sW hAs).appTop with hαA
  have hnat : (Scheme.ΓSpecIso B.functionField).inv ≫ (Spec.map φ).appTop =
      φ ≫ (Scheme.ΓSpecIso A.functionField).inv := by
    have h := Scheme.ΓSpecIso_naturality φ
    calc (Scheme.ΓSpecIso B.functionField).inv ≫ (Spec.map φ).appTop
        = ((Scheme.ΓSpecIso B.functionField).inv ≫ (Spec.map φ).appTop ≫
            (Scheme.ΓSpecIso A.functionField).hom) ≫
            (Scheme.ΓSpecIso A.functionField).inv := by simp [Category.assoc]
      _ = (Scheme.ΓSpecIso B.functionField).inv ≫ ((Spec.map φ).appTop ≫
            (Scheme.ΓSpecIso A.functionField).hom) ≫
            (Scheme.ΓSpecIso A.functionField).inv := by simp [Category.assoc]
      _ = ((Scheme.ΓSpecIso B.functionField).inv ≫
            ((Scheme.ΓSpecIso B.functionField).hom ≫ φ)) ≫
            (Scheme.ΓSpecIso A.functionField).inv := by rw [h]; simp [Category.assoc]
      _ = φ ≫ (Scheme.ΓSpecIso A.functionField).inv := by simp [Category.assoc]
  have hhom : αB ≫ i.hom.appTop = φ ≫ αA := by
    rw [hαB, hαA, Category.assoc, ← Scheme.Hom.comp_appTop, hi_snd,
      Scheme.Hom.comp_appTop, ← Category.assoc, hnat, Category.assoc]
  haveI : IsIso i.hom.appTop :=
    ⟨⟨i.inv.appTop, by rw [← Scheme.Hom.comp_appTop, i.inv_hom_id]; rfl,
      by rw [← Scheme.Hom.comp_appTop, i.hom_inv_id]; rfl⟩⟩
  set e : ((pullback (sW ≫ g) hBs).presheaf.obj (op ⊤)) ≃+*
      ((pullback sW hAs).presheaf.obj (op ⊤)) :=
    (asIso i.hom.appTop).commRingCatIsoToRingEquiv with hedef
  have he : ∀ x : B.functionField, e (αB.hom x) = αA.hom (φ.hom x) := by
    intro x
    have h := DFunLike.congr_fun (congrArg
      (fun f : B.functionField ⟶ ((pullback sW hAs).presheaf.obj (op ⊤)) => f.hom) hhom) x
    exact h
  exact finrank_eq_of_ringEquiv_tower φ.hom αB.hom αA.hom e he

end HodgeAtoms.Stack
