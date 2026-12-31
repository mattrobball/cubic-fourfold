module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».gm_weight_function
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.torification.local_toric_action.coordinate_chart.toric_target_points
public import Mathlib.Algebra.MonoidAlgebra.Basic
import HodgeAtoms.Nodes.«def».gm_weight_function.api
import HodgeAtoms.Nodes.«def».gm_weight_function.equivariant_on_points

/-!
# Schemes with coordinates given by a monoid of exponents

The spectrum of the algebra of the monoid of integral vectors that are nonnegative outside a set `I`
of indices is the universal affine scheme with functions `z i` that are invertible for `i ∈ I`.
Morphisms to the spectrum of a monoid algebra are determined by the pullbacks of the monomials, and
are equivariant if these have the right weights.
-/

public section

open AlgebraicGeometry CategoryTheory MonoidalCategory CartesianMonoidalCategory
open TauCeti.DiagonalizableGroup
open scoped CategoryTheory.MonObj

namespace HodgeAtoms

local notation "𝐒" => Spec (CommRingCat.of ℂ)
local notation "𝔾" => Grp.X (multiplicativeGroupScheme ℂ)

/-- Morphisms over `Spec ℂ` to the spectrum of a monoid algebra agree if the pullbacks of the
monomials agree. -/
theorem hom_ext_monoidAlgebra {S : Type} [AddCommMonoid S] {V : Over 𝐒}
    {f g : V ⟶ Over.mk (Spec.map (CommRingCat.ofHom (algebraMap ℂ (AddMonoidAlgebra ℂ S))))}
    (h : ∀ x : S, weightedSpecPullback (R := CommRingCat.of (AddMonoidAlgebra ℂ S)) f.left
        (AddMonoidAlgebra.single x 1) =
      weightedSpecPullback (R := CommRingCat.of (AddMonoidAlgebra ℂ S)) g.left
        (AddMonoidAlgebra.single x 1)) : f = g := by
  let R := CommRingCat.of (AddMonoidAlgebra ℂ S)
  let H : (V.left ⟶ Spec R) → (AddMonoidAlgebra ℂ S →+* Γ(V.left, ⊤)) := fun f =>
    f.appTop.hom.comp (Scheme.ΓSpecIso R).inv.hom
  have hH : ∀ f r, weightedSpecPullback (R := R) f r = H f r := fun f r =>
    weightedSpecPullback_apply f r
  refine Over.OverMorphism.ext (hom_ext_weightedSpecPullback (R := R) fun r => ?_)
  refine (hH f.left r).trans ((RingHom.congr_fun ?_ r).trans (hH g.left r).symm)
  refine AddMonoidAlgebra.ringHom_ext (fun c => ?_) fun x => ?_
  · have h1 : ∀ f : V ⟶ Over.mk (Spec.map (CommRingCat.ofHom (algebraMap ℂ (AddMonoidAlgebra ℂ S)))),
        H f.left (AddMonoidAlgebra.single 0 c) =
          weightedSpecPullback (R := CommRingCat.of ℂ) V.hom c := fun f => by
      refine (hH f.left _).symm.trans ?_
      refine (congrArg (weightedSpecPullback (R := R) f.left)
        (congrFun AddMonoidAlgebra.coe_algebraMap c).symm).trans ?_
      refine (weightedSpecPullback_comp (R := CommRingCat.of ℂ) (S := R) f.left
        (CommRingCat.ofHom (algebraMap ℂ (AddMonoidAlgebra ℂ S))) c).symm.trans ?_
      exact congrArg (fun k : V.left ⟶ Spec (CommRingCat.of ℂ) => weightedSpecPullback k c)
        (Over.w f)
    exact (h1 f).trans (h1 g).symm
  · exact (hH _ _).symm.trans ((h x).trans (hH _ _))

/-- Let `X` be isomorphic to the spectrum of a monoid algebra, with monomials of weights `w x`. A
morphism `V ⟶ X` from an affine scheme is equivariant if the pullbacks of the monomials have the
weights `w x`. -/
theorem isModHom_of_weight_monomials {S : Type} [AddCommMonoid S] (V X : Over 𝐒) [IsAffine V.left]
    [ModObj 𝔾 V] [ModObj 𝔾 X] (κ : X.left ⟶ Spec (CommRingCat.of (AddMonoidAlgebra ℂ S)))
    [IsIso κ] (hκ : κ ≫ Spec.map (CommRingCat.ofHom (algebraMap ℂ (AddMonoidAlgebra ℂ S))) = X.hom)
    (w : S → ℤ)
    (hX : ∀ x, IsWeightFunction ℂ X (w x) (weightedSpecPullback κ (AddMonoidAlgebra.single x 1)))
    (f : V ⟶ X)
    (hV : ∀ x, IsWeightFunction ℂ V (w x)
      (f.left.appTop (weightedSpecPullback κ (AddMonoidAlgebra.single x 1)))) :
    IsModHom 𝔾 f := by
  refine isModHom_of_algebra_points ℂ V X f fun C _ _ t v => ?_
  let κ' : X ⟶ Over.mk (Spec.map (CommRingCat.ofHom (algebraMap ℂ (AddMonoidAlgebra ℂ S)))) :=
    Over.homMk κ hκ
  have hκm : Mono κ'.left := inferInstanceAs (Mono κ)
  have hκ'm : Mono κ' := Over.mono_of_mono_left κ'
  rw [← cancel_mono κ']
  refine hom_ext_monoidAlgebra fun x => ?_
  have key : ∀ k : (Spec (CommRingCat.of C)).asOver 𝐒 ⟶ X,
      weightedSpecPullback (R := CommRingCat.of (AddMonoidAlgebra ℂ S)) (k ≫ κ').left
        (AddMonoidAlgebra.single x 1) =
      k.left.appTop (weightedSpecPullback κ (AddMonoidAlgebra.single x 1)) := fun k =>
    weightedSpecPullback_precomp k.left κ _
  have hcomp : ∀ (k : (Spec (CommRingCat.of C)).asOver 𝐒 ⟶ V) (a : Γ(X.left, ⊤)),
      (k ≫ f).left.appTop a = k.left.appTop (f.left.appTop a) := fun k a => by
    rw [Over.comp_left, Scheme.Hom.comp_appTop, CommRingCat.comp_apply]
  obtain ⟨c, hc⟩ : ∃ c, v.left.appTop (f.left.appTop (weightedSpecPullback κ
      (AddMonoidAlgebra.single x 1))) = (Scheme.ΓSpecIso (CommRingCat.of C)).inv c :=
    ⟨(Scheme.ΓSpecIso (CommRingCat.of C)).hom _,
      (ConcreteCategory.congr_hom (Scheme.ΓSpecIso (CommRingCat.of C)).hom_inv_id _).symm⟩
  refine (key _).trans (Eq.trans ?_ (key _).symm)
  refine (hcomp _ _).trans ((isWeightFunction_iff.mp (hV x) C t v c hc).trans ?_)
  exact (isWeightFunction_iff.mp (hX x) C t (v ≫ f) c ((hcomp _ _).trans hc)).symm

variable {n : ℕ} {I : Set (Fin n)} {E : AddSubmonoid (Fin n → ℤ)}

/-- Homomorphisms from the monoid of the exponents that are nonnegative outside `I` to a commutative
monoid agree if they agree on the unit vectors. -/
theorem monoidHom_ext_of_single {B : Type*} [CommMonoid B]
    (hE : ∀ x, x ∈ E ↔ ∀ i, i ∉ I → 0 ≤ x i) {f g : Multiplicative E →* B}
    (h : ∀ i (hi : Pi.single i 1 ∈ E), f (Multiplicative.ofAdd ⟨Pi.single i 1, hi⟩) =
      g (Multiplicative.ofAdd ⟨Pi.single i 1, hi⟩)) : f = g := by
  have he : ∀ i, Pi.single i (1 : ℤ) ∈ E := fun i => (hE _).mpr fun k _ => by
    rw [Pi.single_apply]
    split <;> norm_num
  have hnat : ∀ (f : Multiplicative E →* B) (x : E) (k : Fin n → ℕ), (∀ i, (x : Fin n → ℤ) i = k i) →
      f (Multiplicative.ofAdd x) =
        ∏ i, f (Multiplicative.ofAdd ⟨Pi.single i 1, he i⟩) ^ k i := by
    intro f x k hx
    have h1 : x = ∑ i, k i • (⟨Pi.single i 1, he i⟩ : E) := by
      refine Subtype.ext (funext fun j => ?_)
      rw [hx, AddSubmonoid.coe_finsetSum, Finset.sum_apply, Finset.sum_eq_single j]
      · rw [AddSubmonoidClass.coe_nsmul, Pi.smul_apply]
        change (k j : ℤ) = k j • (Pi.single j (1 : ℤ) : Fin n → ℤ) j
        rw [Pi.single_eq_same, nsmul_eq_mul, mul_one]
      · intro i _ hi
        rw [AddSubmonoidClass.coe_nsmul, Pi.smul_apply]
        change k i • (Pi.single i (1 : ℤ) : Fin n → ℤ) j = 0
        rw [Pi.single_eq_of_ne (Ne.symm hi), smul_zero]
      · exact fun hj => absurd (Finset.mem_univ j) hj
    rw [h1, ofAdd_sum, map_prod]
    exact Finset.prod_congr rfl fun i _ => by rw [ofAdd_nsmul, map_pow]
  have hpos : ∀ (x : E) (k : Fin n → ℕ), (∀ i, (x : Fin n → ℤ) i = k i) →
      f (Multiplicative.ofAdd x) = g (Multiplicative.ofAdd x) := fun x k hx => by
    rw [hnat f x k hx, hnat g x k hx]
    exact Finset.prod_congr rfl fun i _ => by rw [h i (he i)]
  refine MonoidHom.ext fun x => ?_
  obtain ⟨x, rfl⟩ := Multiplicative.ofAdd.surjective x
  let m : E := ⟨fun i => ((-(x : Fin n → ℤ) i).toNat : ℤ), (hE _).mpr fun i _ => Int.natCast_nonneg _⟩
  let m' : E := ⟨fun i => -((-(x : Fin n → ℤ) i).toNat : ℤ), (hE _).mpr fun i hi => by
    have h1 := (hE _).mp x.2 i hi
    lia⟩
  let y : E := ⟨fun i => (((x : Fin n → ℤ) i).toNat : ℤ), (hE _).mpr fun i _ => Int.natCast_nonneg _⟩
  have hx : x = y + m' := Subtype.ext (funext fun i => by
    change (x : Fin n → ℤ) i = ((x : Fin n → ℤ) i).toNat + -((-(x : Fin n → ℤ) i).toNat : ℤ)
    lia)
  have hm : m + m' = 0 := Subtype.ext (funext fun i => add_neg_cancel _)
  have hinv : ∀ f : Multiplicative E →* B,
      f (Multiplicative.ofAdd m) * f (Multiplicative.ofAdd m') = 1 := fun f => by
    rw [← map_mul, ← ofAdd_add, hm, ofAdd_zero, map_one]
  have h1 : f (Multiplicative.ofAdd m') = g (Multiplicative.ofAdd m') := by
    calc f (Multiplicative.ofAdd m') =
        f (Multiplicative.ofAdd m') * (g (Multiplicative.ofAdd m) * g (Multiplicative.ofAdd m')) := by
          rw [hinv, mul_one]
      _ = (f (Multiplicative.ofAdd m) * f (Multiplicative.ofAdd m')) * g (Multiplicative.ofAdd m') := by
          rw [← hpos m _ fun i => rfl, ← mul_assoc, mul_comm (f (Multiplicative.ofAdd m'))]
      _ = _ := by rw [hinv, one_mul]
  rw [hx, ofAdd_add, map_mul, map_mul, h1, hpos y _ fun i => rfl]

/-- Elements `z i` of a commutative monoid, invertible for `i ∈ I`, are the values on the unit
vectors of a homomorphism from the monoid of the exponents that are nonnegative outside `I`. -/
theorem exists_monoidHom_single_eq {B : Type*} [CommMonoid B]
    (hE : ∀ x, x ∈ E ↔ ∀ i, i ∉ I → 0 ≤ x i) (z : Fin n → B) (hz : ∀ i ∈ I, IsUnit (z i)) :
    ∃ g : Multiplicative E →* B, ∀ i (hi : Pi.single i 1 ∈ E),
      g (Multiplicative.ofAdd ⟨Pi.single i 1, hi⟩) = z i := by
  classical
  choose u hu using hz
  let t : Fin n → ℤ → B := fun i m =>
    if h : i ∈ I then ((u i h ^ m : Bˣ) : B) else z i ^ m.toNat
  have t0 : ∀ i, t i 0 = 1 := fun i => by by_cases h : i ∈ I <;> simp [t, h]
  have t1 : ∀ i, t i 1 = z i := fun i => by by_cases h : i ∈ I <;> simp [t, h, hu]
  have tadd : ∀ i a b, (i ∉ I → 0 ≤ a ∧ 0 ≤ b) → t i (a + b) = t i a * t i b := by
    intro i a b hab
    by_cases h : i ∈ I
    · simp [t, h, zpow_add]
    · simp [t, h, Int.toNat_add (hab h).1 (hab h).2, pow_add]
  refine ⟨{ toFun := fun x => ∏ i, t i ((x.toAdd : Fin n → ℤ) i)
            map_one' := Finset.prod_eq_one fun i _ => t0 i
            map_mul' := fun x y => ?_ }, fun i h => ?_⟩
  · rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun i _ => tadd i _ _ fun hi =>
      ⟨(hE _).mp x.toAdd.2 i hi, (hE _).mp y.toAdd.2 i hi⟩
  · change ∏ k, t k ((Pi.single i 1 : Fin n → ℤ) k) = z i
    rw [Finset.prod_eq_single i, Pi.single_eq_same, t1]
    · intro k _ hk
      rw [Pi.single_eq_of_ne hk, t0]
    · exact fun h => absurd (Finset.mem_univ i) h

/-- If the unit vectors are sent to functions of weights `wt e_i`, then every exponent `x` is sent to
a function of weight `wt x`. -/
theorem isWeightFunction_of_single (hE : ∀ x, x ∈ E ↔ ∀ i, i ∉ I → 0 ≤ x i) (V : Over 𝐒)
    [ModObj 𝔾 V] (wt : (Fin n → ℤ) →+ ℤ) (g : Multiplicative E →* Γ(V.left, ⊤))
    (hg : ∀ i (hi : Pi.single i 1 ∈ E), IsWeightFunction ℂ V (wt (Pi.single i 1))
      (g (Multiplicative.ofAdd ⟨Pi.single i 1, hi⟩))) (x : E) :
    IsWeightFunction ℂ V (wt x) (g (Multiplicative.ofAdd x)) := by
  refine isWeightFunction_iff.mpr fun C _ _ t v c hc => ?_
  let F : Multiplicative E →* Γ(((Spec (CommRingCat.of C)).asOver 𝐒).left, ⊤) :=
    (t • v).left.appTop.hom.toMonoidHom.comp g
  let G₁ : Multiplicative E →* Γ(((Spec (CommRingCat.of C)).asOver 𝐒).left, ⊤) :=
    ((Scheme.ΓSpecIso (CommRingCat.of C)).inv.hom :
      C →+* Γ(Spec (CommRingCat.of C), ⊤)).toMonoidHom.comp ((Units.coeHom C).comp
        ((zpowersHom Cˣ (multiplicativeGroupSchemePointsMulEquiv (R := ℂ) (A := C) t)).comp
          (AddMonoidHom.toMultiplicative (wt.comp E.subtype))))
  let G₂ : Multiplicative E →* Γ(((Spec (CommRingCat.of C)).asOver 𝐒).left, ⊤) :=
    v.left.appTop.hom.toMonoidHom.comp g
  have hG₁ : ∀ x : E, G₁ (Multiplicative.ofAdd x) = (Scheme.ΓSpecIso (CommRingCat.of C)).inv
      ((multiplicativeGroupSchemePointsMulEquiv (R := ℂ) (A := C) t ^ wt x : Cˣ) : C) :=
    fun _ => rfl
  have h1 : F = G₁ * G₂ := by
    refine monoidHom_ext_of_single hE fun i hi => ?_
    obtain ⟨c, hc⟩ : ∃ c, v.left.appTop (g (Multiplicative.ofAdd ⟨Pi.single i 1, hi⟩)) =
        (Scheme.ΓSpecIso (CommRingCat.of C)).inv c :=
      ⟨(Scheme.ΓSpecIso (CommRingCat.of C)).hom _,
        (ConcreteCategory.congr_hom (Scheme.ΓSpecIso (CommRingCat.of C)).hom_inv_id _).symm⟩
    refine (isWeightFunction_iff.mp (hg i hi) C t v c hc).trans ?_
    refine (map_mul (Scheme.ΓSpecIso (CommRingCat.of C)).inv.hom _ _).trans ?_
    exact congrArg₂ (· * ·) (hG₁ ⟨_, hi⟩).symm hc.symm
  refine (DFunLike.congr_fun h1 (Multiplicative.ofAdd x)).trans ?_
  refine (congrArg₂ (· * ·) (hG₁ x) hc).trans ?_
  exact (map_mul (Scheme.ΓSpecIso (CommRingCat.of C)).inv.hom _ _).symm

/-- An affine scheme with functions `z i`, invertible for `i ∈ I`, that is universal with this
property is the spectrum of the algebra of the monoid of the exponents nonnegative outside `I`, with
`z i` the monomial of the unit vector `e_i`. -/
theorem exists_iso_monoidAlgebra (hE : ∀ x, x ∈ E ↔ ∀ i, i ∉ I → 0 ≤ x i) (Y : Over 𝐒)
    [IsAffine Y.left] (z : Fin n → Γ(Y.left, ⊤)) (hz : ∀ i ∈ I, IsUnit (z i))
    (hlift : ∀ (V : Over 𝐒) [IsAffine V.left] (c : Fin n → Γ(V.left, ⊤)),
      (∀ i ∈ I, IsUnit (c i)) → ∃ f : V ⟶ Y, ∀ i, f.left.appTop (z i) = c i)
    (huniq : ∀ (V : Over 𝐒) [IsAffine V.left] (f g : V ⟶ Y),
      (∀ i, f.left.appTop (z i) = g.left.appTop (z i)) → f = g) :
    ∃ κ : Y.left ⟶ Spec (CommRingCat.of (AddMonoidAlgebra ℂ E)), IsIso κ ∧
      κ ≫ Spec.map (CommRingCat.ofHom (algebraMap ℂ (AddMonoidAlgebra ℂ E))) = Y.hom ∧
      ∀ i (hi : Pi.single i 1 ∈ E),
        weightedSpecPullback κ (AddMonoidAlgebra.single ⟨Pi.single i 1, hi⟩ 1) = z i := by
  let R := CommRingCat.of (AddMonoidAlgebra ℂ E)
  have he : ∀ i, Pi.single i (1 : ℤ) ∈ E := fun i => (hE _).mpr fun k _ => by
    rw [Pi.single_apply]
    split <;> norm_num
  obtain ⟨g, hg⟩ := exists_monoidHom_single_eq hE z hz
  let cst : ℂ →+* Γ(Y.left, ⊤) := (Scheme.Hom.appTop (Y := Spec (CommRingCat.of ℂ)) Y.hom).hom.comp
    (Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv.hom
  let alg : Algebra ℂ Γ(Y.left, ⊤) := cst.toAlgebra
  let F : AddMonoidAlgebra ℂ E →ₐ[ℂ] Γ(Y.left, ⊤) := AddMonoidAlgebra.lift ℂ Γ(Y.left, ⊤) E g
  have hF : ∀ x : E, F (AddMonoidAlgebra.single x 1) = g (Multiplicative.ofAdd x) := fun x =>
    AddMonoidAlgebra.lift_of g (Multiplicative.ofAdd x)
  let κ : Y.left ⟶ Spec R := Y.left.toSpecΓ ≫ Spec.map (CommRingCat.ofHom F.toRingHom)
  have hκ : ∀ r, weightedSpecPullback κ r = F r := fun r =>
    (weightedSpecPullback_comp _ _ _).trans (weightedSpecPullback_toSpecΓ _)
  have hκS : κ ≫ Spec.map (CommRingCat.ofHom (algebraMap ℂ (AddMonoidAlgebra ℂ E))) = Y.hom := by
    refine hom_ext_weightedSpecPullback (R := CommRingCat.of ℂ) fun c => ?_
    refine (weightedSpecPullback_comp (R := CommRingCat.of ℂ) (S := R) κ _ c).trans ?_
    refine (hκ _).trans ((F.commutes c).trans ?_)
    exact (weightedSpecPullback_apply (R := CommRingCat.of ℂ) Y.hom c).symm
  let SR : Over 𝐒 := Over.mk (Spec.map (CommRingCat.ofHom (algebraMap ℂ (AddMonoidAlgebra ℂ E))))
  have hSR : IsAffine SR.left := inferInstanceAs (IsAffine (Spec R))
  let κ' : Y ⟶ SR := Over.homMk κ hκS
  obtain ⟨α, hα⟩ := hlift SR (fun i => (Scheme.ΓSpecIso R).inv
      (AddMonoidAlgebra.single ⟨Pi.single i 1, he i⟩ 1)) fun i hi => by
    have h1 : -(Pi.single i (1 : ℤ) : Fin n → ℤ) ∈ E := (hE _).mpr fun k hk => by
      rw [Pi.neg_apply, Pi.single_eq_of_ne (fun h : k = i => hk (h ▸ hi)), neg_zero]
    refine IsUnit.map (Scheme.ΓSpecIso R).inv.hom (IsUnit.of_mul_eq_one
      (AddMonoidAlgebra.single (⟨_, h1⟩ : E) (1 : ℂ)) ?_)
    rw [AddMonoidAlgebra.single_mul_single, one_mul]
    exact congrArg (fun x : E => AddMonoidAlgebra.single x (1 : ℂ))
      (Subtype.ext (add_neg_cancel (Pi.single i (1 : ℤ) : Fin n → ℤ)))
  have h1 : α ≫ κ' = 𝟙 SR := by
    refine hom_ext_monoidAlgebra fun x => ?_
    let H : (Spec R ⟶ Spec R) → (Multiplicative E →* Γ(Spec R, ⊤)) := fun f =>
      (f.appTop.hom.comp (Scheme.ΓSpecIso R).inv.hom).toMonoidHom.comp (AddMonoidAlgebra.of ℂ E)
    have hH : ∀ f (x : E), weightedSpecPullback (R := R) f (AddMonoidAlgebra.single x 1) =
        H f (Multiplicative.ofAdd x) := fun f x => weightedSpecPullback_apply f _
    refine (hH _ x).trans ((DFunLike.congr_fun ?_ (Multiplicative.ofAdd x)).trans (hH _ x).symm)
    refine monoidHom_ext_of_single hE fun i hi => ?_
    refine (hH _ _).symm.trans (Eq.trans ?_ (hH _ _))
    refine (weightedSpecPullback_precomp (R := R) α.left κ _).trans ?_
    refine (congrArg α.left.appTop ((hκ _).trans ((hF _).trans (hg i hi)))).trans ((hα i).trans ?_)
    refine Eq.trans ?_ (weightedSpecPullback_apply (R := R) (𝟙 (Spec R)) _).symm
    rw [Scheme.Hom.id_appTop]
    rfl
  have h2 : κ' ≫ α = 𝟙 Y := by
    refine huniq _ _ _ fun i => ?_
    rw [Over.comp_left, Scheme.Hom.comp_appTop, CommRingCat.comp_apply, hα]
    refine (weightedSpecPullback_apply (R := R) κ _).symm.trans ?_
    refine (hκ _).trans ((hF _).trans ((hg i (he i)).trans ?_))
    rw [Over.id_left, Scheme.Hom.id_appTop]
    rfl
  have hiso : IsIso κ' := ⟨α, h2, h1⟩
  refine ⟨κ, ((Over.forget 𝐒).mapIso (asIso κ')).isIso_hom, hκS, fun i hi => ?_⟩
  exact (hκ _).trans ((hF _).trans (hg i hi))

end HodgeAtoms
