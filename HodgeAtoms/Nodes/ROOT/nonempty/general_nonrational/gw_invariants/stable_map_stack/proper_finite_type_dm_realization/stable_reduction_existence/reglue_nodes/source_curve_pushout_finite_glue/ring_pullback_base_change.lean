module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Category.Ring.Constructions
public import Mathlib.RingTheory.RingHom.Flat

import Mathlib.RingTheory.Flat.Equalizer

import Mathlib.Algebra.Category.Ring.Limits
import Mathlib.RingTheory.TensorProduct.Maps
import Mathlib.LinearAlgebra.TensorProduct.Prod
import Mathlib.CategoryTheory.Limits.Types.Pullbacks

public section

open CategoryTheory Limits TensorProduct

universe u

namespace HodgeAtoms.Stack

/-- A cartesian square of commutative rings over `R`, with one leg surjective and flat corner
over `R`, stays cartesian after any base change `R ⟶ T`. -/
@[blueprint "glue_ring_pullback_base_change"]
theorem isPullback_of_isPushout_of_flat {R T D A B C DT AT BT CT : CommRingCat.{u}}
    {r : R ⟶ D} {h : R ⟶ T} {p : D ⟶ A} {q : D ⟶ B} {f : A ⟶ C} {g : B ⟶ C}
    (sq : IsPullback p q f g) (hf : Function.Surjective f.hom) (hflat : (r ≫ p ≫ f).hom.Flat)
    {jD : D ⟶ DT} {kD : T ⟶ DT} (hD : IsPushout r h jD kD)
    {jA : A ⟶ AT} {kA : T ⟶ AT} (hA : IsPushout (r ≫ p) h jA kA)
    {jB : B ⟶ BT} {kB : T ⟶ BT} (hB : IsPushout (r ≫ q) h jB kB)
    {jC : C ⟶ CT} {kC : T ⟶ CT} (hC : IsPushout (r ≫ p ≫ f) h jC kC)
    {pT : DT ⟶ AT} {qT : DT ⟶ BT} {fT : AT ⟶ CT} {gT : BT ⟶ CT}
    (hpj : jD ≫ pT = p ≫ jA) (hpk : kD ≫ pT = kA)
    (hqj : jD ≫ qT = q ≫ jB) (hqk : kD ≫ qT = kB)
    (hfj : jA ≫ fT = f ≫ jC) (hfk : kA ≫ fT = kC)
    (hgj : jB ≫ gT = g ≫ jC) (hgk : kB ≫ gT = kC) :
    IsPullback pT qT fT gT := by
  letI : Algebra R D := r.hom.toAlgebra
  letI : Algebra R A := (r ≫ p).hom.toAlgebra
  letI : Algebra R B := (r ≫ q).hom.toAlgebra
  letI : Algebra R C := (r ≫ p ≫ f).hom.toAlgebra
  letI : Algebra R T := h.hom.toAlgebra
  haveI : Module.Flat R C := hflat
  have hcomm : ∀ d : D, f.hom (p.hom d) = g.hom (q.hom d) := fun d =>
    ConcreteCategory.congr_hom sq.w d
  let pa : D →ₐ[R] A := { p.hom with commutes' := fun _ => rfl }
  let qa : D →ₐ[R] B :=
    { q.hom with
      commutes' := fun _ => rfl }
  let fa : A →ₐ[R] C := { f.hom with commutes' := fun _ => rfl }
  let ga : B →ₐ[R] C :=
    { g.hom with
      commutes' := fun x => (hcomm (r.hom x)).symm }
  -- the exact sequence `0 → D → A × B → C → 0`
  let i : D →ₗ[R] A × B := pa.toLinearMap.prod qa.toLinearMap
  let d : A × B →ₗ[R] C := fa.toLinearMap.coprod (-ga.toLinearMap)
  have hsqT := (Types.isPullback_iff _ _ _ _).1 (sq.map (forget CommRingCat))
  have hi : Function.Injective i := fun x y hxy =>
    hsqT.2.1 x y ⟨congrArg Prod.fst hxy, congrArg Prod.snd hxy⟩
  have hd : Function.Surjective d := fun c => by
    obtain ⟨a, ha⟩ := hf c
    refine ⟨(a, 0), ?_⟩
    change f.hom a + -(g.hom 0) = c
    rw [map_zero, neg_zero, add_zero, ha]
  have hex : Function.Exact i d := fun z => by
    obtain ⟨a, b⟩ := z
    constructor
    · intro hz
      change f.hom a + -(g.hom b) = 0 at hz
      obtain ⟨x, hx1, hx2⟩ := hsqT.2.2 a b (by
        rw [← sub_eq_add_neg, sub_eq_zero] at hz
        exact hz)
      exact ⟨x, Prod.ext hx1 hx2⟩
    · rintro ⟨x, hx⟩
      rw [← hx]
      change f.hom (p.hom x) + -(g.hom (q.hom x)) = 0
      rw [hcomm, add_neg_cancel]
  have hiT : Function.Injective (i.lTensor T) :=
    LinearMap.lTensor_injective_of_exact_of_flat d hd i hi hex T
  have hexT : Function.Exact (i.lTensor T) (d.lTensor T) := lTensor_exact T hex hd
  have hfst : ∀ x : T ⊗[R] D, (TensorProduct.prodRight R R T A B (i.lTensor T x)).1 =
      Algebra.TensorProduct.map (AlgHom.id R T) pa x := fun x => by
    induction x using TensorProduct.induction_on with
    | zero => simp
    | tmul t x => simp [i]
    | add x y hx hy => simp only [map_add, Prod.fst_add, hx, hy]
  have hsnd : ∀ x : T ⊗[R] D, (TensorProduct.prodRight R R T A B (i.lTensor T x)).2 =
      Algebra.TensorProduct.map (AlgHom.id R T) qa x := fun x => by
    induction x using TensorProduct.induction_on with
    | zero => simp
    | tmul t x => simp [i]
    | add x y hx hy => simp only [map_add, Prod.snd_add, hx, hy]
  have hdT : ∀ z : T ⊗[R] (A × B), d.lTensor T z =
      Algebra.TensorProduct.map (AlgHom.id R T) fa (TensorProduct.prodRight R R T A B z).1 -
        Algebra.TensorProduct.map (AlgHom.id R T) ga (TensorProduct.prodRight R R T A B z).2 :=
    fun z => by
    induction z using TensorProduct.induction_on with
    | zero => simp
    | tmul t x =>
      obtain ⟨a, b⟩ := x
      simp [d, TensorProduct.tmul_add, TensorProduct.tmul_neg, sub_eq_add_neg]
    | add x y hx hy =>
      simp only [map_add, Prod.fst_add, Prod.snd_add, hx, hy]
      abel
  -- identify the given pushouts with tensor products
  have hten : ∀ (X : Type u) [CommRing X] [Algebra R X],
      IsPushout (CommRingCat.ofHom (algebraMap R X)) h
        (CommRingCat.ofHom (S := T ⊗[R] X)
          (Algebra.TensorProduct.includeRight (R := R) (A := T) (B := X)).toRingHom)
        (CommRingCat.ofHom (Algebra.TensorProduct.includeLeftRingHom (R := R) (A := T) (B := X))) :=
    fun X _ _ => (CommRingCat.isPushout_tensorProduct R T X).flip
  have hD' : IsPushout r h (CommRingCat.ofHom (S := T ⊗[R] D)
      (Algebra.TensorProduct.includeRight (R := R) (A := T) (B := D)).toRingHom)
      (CommRingCat.ofHom (Algebra.TensorProduct.includeLeftRingHom (R := R) (A := T) (B := D))) :=
    hten D
  have hA' : IsPushout (r ≫ p) h (CommRingCat.ofHom (S := T ⊗[R] A)
      (Algebra.TensorProduct.includeRight (R := R) (A := T) (B := A)).toRingHom)
      (CommRingCat.ofHom (Algebra.TensorProduct.includeLeftRingHom (R := R) (A := T) (B := A))) :=
    hten A
  have hB' : IsPushout (r ≫ q) h (CommRingCat.ofHom (S := T ⊗[R] B)
      (Algebra.TensorProduct.includeRight (R := R) (A := T) (B := B)).toRingHom)
      (CommRingCat.ofHom (Algebra.TensorProduct.includeLeftRingHom (R := R) (A := T) (B := B))) :=
    hten B
  have hC' : IsPushout (r ≫ p ≫ f) h (CommRingCat.ofHom (S := T ⊗[R] C)
      (Algebra.TensorProduct.includeRight (R := R) (A := T) (B := C)).toRingHom)
      (CommRingCat.ofHom (Algebra.TensorProduct.includeLeftRingHom (R := R) (A := T) (B := C))) :=
    hten C
  let eD := hD'.isoIsPushout _ _ hD
  let eA := hA'.isoIsPushout _ _ hA
  let eB := hB'.isoIsPushout _ _ hB
  let eC := hC'.isoIsPushout _ _ hC
  refine IsPullback.of_iso (P := CommRingCat.of (T ⊗[R] D)) (X := CommRingCat.of (T ⊗[R] A))
    (Y := CommRingCat.of (T ⊗[R] B)) (Z := CommRingCat.of (T ⊗[R] C))
    (fst := CommRingCat.ofHom (Algebra.TensorProduct.map (AlgHom.id R T) pa).toRingHom)
    (snd := CommRingCat.ofHom (Algebra.TensorProduct.map (AlgHom.id R T) qa).toRingHom)
    (f := CommRingCat.ofHom (Algebra.TensorProduct.map (AlgHom.id R T) fa).toRingHom)
    (g := CommRingCat.ofHom (Algebra.TensorProduct.map (AlgHom.id R T) ga).toRingHom)
    ?_ eD eA eB eC ?_ ?_ ?_ ?_
  · haveI : ReflectsLimitsOfShape WalkingCospan (forget CommRingCat.{u}) :=
      reflectsLimitsOfShape_of_reflectsIsomorphisms
    refine IsPullback.of_map (forget CommRingCat) ?_ ((Types.isPullback_iff _ _ _ _).2 ⟨?_, ?_, ?_⟩)
    · refine CommRingCat.hom_ext (RingHom.ext fun x => ?_)
      change Algebra.TensorProduct.map (AlgHom.id R T) fa
          (Algebra.TensorProduct.map (AlgHom.id R T) pa x) =
        Algebra.TensorProduct.map (AlgHom.id R T) ga
          (Algebra.TensorProduct.map (AlgHom.id R T) qa x)
      have h0 := hdT (i.lTensor T x)
      rw [hexT.apply_apply_eq_zero, hfst, hsnd] at h0
      exact sub_eq_zero.1 h0.symm
    · refine ConcreteCategory.hom_ext _ _ fun x => ?_
      change Algebra.TensorProduct.map (AlgHom.id R T) fa
          (Algebra.TensorProduct.map (AlgHom.id R T) pa x) =
        Algebra.TensorProduct.map (AlgHom.id R T) ga
          (Algebra.TensorProduct.map (AlgHom.id R T) qa x)
      have h0 := hdT (i.lTensor T x)
      rw [hexT.apply_apply_eq_zero, hfst, hsnd] at h0
      exact sub_eq_zero.1 h0.symm
    · rintro x y ⟨h1, h2⟩
      apply hiT
      apply (TensorProduct.prodRight R R T A B).injective
      refine Prod.ext ?_ ?_
      · rw [hfst, hfst]; exact h1
      · rw [hsnd, hsnd]; exact h2
    · intro a b hab
      set z := (TensorProduct.prodRight R R T A B).symm (a, b) with hz
      have hz' : TensorProduct.prodRight R R T A B z = (a, b) := by
        rw [hz, LinearEquiv.apply_symm_apply]
      have h0 : d.lTensor T z = 0 := by
        rw [hdT, hz']
        exact sub_eq_zero.2 hab
      obtain ⟨x, hx⟩ := (hexT z).1 h0
      refine ⟨x, ?_, ?_⟩
      · change Algebra.TensorProduct.map (AlgHom.id R T) pa x = a
        rw [← hfst, hx, hz']
      · change Algebra.TensorProduct.map (AlgHom.id R T) qa x = b
        rw [← hsnd, hx, hz']
  · apply hD'.hom_ext
    · rw [← Category.assoc, show CommRingCat.ofHom (S := T ⊗[R] D) (Algebra.TensorProduct.includeRight (R := R)
          (A := T) (B := D)).toRingHom ≫ CommRingCat.ofHom
            (Algebra.TensorProduct.map (AlgHom.id R T) pa).toRingHom =
          p ≫ CommRingCat.ofHom (S := T ⊗[R] A) (Algebra.TensorProduct.includeRight (R := R)
            (A := T) (B := A)).toRingHom from by
        ext x
        change Algebra.TensorProduct.map (AlgHom.id R T) pa (1 ⊗ₜ x) = 1 ⊗ₜ pa x
        simp, Category.assoc,
        hA'.inl_isoIsPushout_hom _ _ hA, ← Category.assoc, hD'.inl_isoIsPushout_hom _ _ hD, hpj]
    · rw [← Category.assoc, show CommRingCat.ofHom (Algebra.TensorProduct.includeLeftRingHom (R := R) (A := T)
          (B := D)) ≫ CommRingCat.ofHom
            (Algebra.TensorProduct.map (AlgHom.id R T) pa).toRingHom =
          CommRingCat.ofHom (Algebra.TensorProduct.includeLeftRingHom (R := R) (A := T)
            (B := A)) from by
        ext x
        change Algebra.TensorProduct.map (AlgHom.id R T) pa (x ⊗ₜ 1) = x ⊗ₜ 1
        simp, hA'.inr_isoIsPushout_hom _ _ hA, ← Category.assoc,
        hD'.inr_isoIsPushout_hom _ _ hD, hpk]
  · apply hD'.hom_ext
    · rw [← Category.assoc, show CommRingCat.ofHom (S := T ⊗[R] D) (Algebra.TensorProduct.includeRight (R := R)
          (A := T) (B := D)).toRingHom ≫ CommRingCat.ofHom
            (Algebra.TensorProduct.map (AlgHom.id R T) qa).toRingHom =
          q ≫ CommRingCat.ofHom (S := T ⊗[R] B) (Algebra.TensorProduct.includeRight (R := R)
            (A := T) (B := B)).toRingHom from by
        ext x
        change Algebra.TensorProduct.map (AlgHom.id R T) qa (1 ⊗ₜ x) = 1 ⊗ₜ qa x
        simp, Category.assoc,
        hB'.inl_isoIsPushout_hom _ _ hB, ← Category.assoc, hD'.inl_isoIsPushout_hom _ _ hD, hqj]
    · rw [← Category.assoc, show CommRingCat.ofHom (Algebra.TensorProduct.includeLeftRingHom (R := R) (A := T)
          (B := D)) ≫ CommRingCat.ofHom
            (Algebra.TensorProduct.map (AlgHom.id R T) qa).toRingHom =
          CommRingCat.ofHom (Algebra.TensorProduct.includeLeftRingHom (R := R) (A := T)
            (B := B)) from by
        ext x
        change Algebra.TensorProduct.map (AlgHom.id R T) qa (x ⊗ₜ 1) = x ⊗ₜ 1
        simp, hB'.inr_isoIsPushout_hom _ _ hB, ← Category.assoc,
        hD'.inr_isoIsPushout_hom _ _ hD, hqk]
  · apply hA'.hom_ext
    · rw [← Category.assoc, show CommRingCat.ofHom (S := T ⊗[R] A) (Algebra.TensorProduct.includeRight (R := R)
          (A := T) (B := A)).toRingHom ≫ CommRingCat.ofHom
            (Algebra.TensorProduct.map (AlgHom.id R T) fa).toRingHom =
          f ≫ CommRingCat.ofHom (S := T ⊗[R] C) (Algebra.TensorProduct.includeRight (R := R)
            (A := T) (B := C)).toRingHom from by
        ext x
        change Algebra.TensorProduct.map (AlgHom.id R T) fa (1 ⊗ₜ x) = 1 ⊗ₜ fa x
        simp, Category.assoc,
        hC'.inl_isoIsPushout_hom _ _ hC, ← Category.assoc, hA'.inl_isoIsPushout_hom _ _ hA, hfj]
    · rw [← Category.assoc, show CommRingCat.ofHom (Algebra.TensorProduct.includeLeftRingHom (R := R) (A := T)
          (B := A)) ≫ CommRingCat.ofHom
            (Algebra.TensorProduct.map (AlgHom.id R T) fa).toRingHom =
          CommRingCat.ofHom (Algebra.TensorProduct.includeLeftRingHom (R := R) (A := T)
            (B := C)) from by
        ext x
        change Algebra.TensorProduct.map (AlgHom.id R T) fa (x ⊗ₜ 1) = x ⊗ₜ 1
        simp, hC'.inr_isoIsPushout_hom _ _ hC, ← Category.assoc,
        hA'.inr_isoIsPushout_hom _ _ hA, hfk]
  · apply hB'.hom_ext
    · rw [← Category.assoc, show CommRingCat.ofHom (S := T ⊗[R] B) (Algebra.TensorProduct.includeRight (R := R)
          (A := T) (B := B)).toRingHom ≫ CommRingCat.ofHom
            (Algebra.TensorProduct.map (AlgHom.id R T) ga).toRingHom =
          g ≫ CommRingCat.ofHom (S := T ⊗[R] C) (Algebra.TensorProduct.includeRight (R := R)
            (A := T) (B := C)).toRingHom from by
        ext x
        change Algebra.TensorProduct.map (AlgHom.id R T) ga (1 ⊗ₜ x) = 1 ⊗ₜ ga x
        simp, Category.assoc,
        hC'.inl_isoIsPushout_hom _ _ hC, ← Category.assoc, hB'.inl_isoIsPushout_hom _ _ hB, hgj]
    · rw [← Category.assoc, show CommRingCat.ofHom (Algebra.TensorProduct.includeLeftRingHom (R := R) (A := T)
          (B := B)) ≫ CommRingCat.ofHom
            (Algebra.TensorProduct.map (AlgHom.id R T) ga).toRingHom =
          CommRingCat.ofHom (Algebra.TensorProduct.includeLeftRingHom (R := R) (A := T)
            (B := C)) from by
        ext x
        change Algebra.TensorProduct.map (AlgHom.id R T) ga (x ⊗ₜ 1) = x ⊗ₜ 1
        simp, hC'.inr_isoIsPushout_hom _ _ hC, ← Category.assoc,
        hB'.inr_isoIsPushout_hom _ _ hB, hgk]

end HodgeAtoms.Stack
