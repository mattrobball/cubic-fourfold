module

public import Mathlib.AlgebraicGeometry.AffineScheme
import Mathlib.AlgebraicGeometry.Gluing
import Mathlib.AlgebraicGeometry.Pullbacks
import Mathlib.RingTheory.Ideal.Quotient.Operations

public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

namespace HodgeAtoms

/-- A condition on schemes over an affine scheme which is stable under restriction and which
descends along every jointly injective family of algebras defines a closed subscheme. -/
theorem exists_closedLocus_of_descent {A₀ : Type u} [CommRing A₀]
    (E : ∀ V : Scheme.{u}, (V ⟶ Spec (CommRingCat.of A₀)) → Prop)
    (Emap : ∀ {V V' : Scheme.{u}} (r : V' ⟶ V) (a : V ⟶ Spec (CommRingCat.of A₀)),
      E V a → E V' (r ≫ a))
    (desc : ∀ {R : Type u} [CommRing R] (h : A₀ →+* R) {κ : Type u} (B : κ → Type u)
      [∀ k, CommRing (B k)] (f : ∀ k, R →+* B k), (∀ a, (∀ k, f k a = 0) → a = 0) →
      (∀ k, E _ (Spec.map (CommRingCat.ofHom ((f k).comp h)))) →
        E _ (Spec.map (CommRingCat.ofHom h))) :
    ∃ I : Ideal A₀, ∀ (V : Scheme.{u}) (a : V ⟶ Spec (CommRingCat.of A₀)),
      E V a ↔ ∃ w : V ⟶ Spec (CommRingCat.of (A₀ ⧸ I)),
        w ≫ Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I)) = a := by
  let P := {J : Ideal A₀ // E _ (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk J)))}
  let I : Ideal A₀ := ⨅ J : P, J.val
  have hI : E _ (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I))) := by
    refine desc (Ideal.Quotient.mk I) (fun J : P => A₀ ⧸ J.val)
      (fun J => Ideal.Quotient.factor (iInf_le _ J)) (fun a ha => ?_) fun J => ?_
    · obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective a
      refine Ideal.Quotient.eq_zero_iff_mem.mpr ((Submodule.mem_iInf _).mpr fun J => ?_)
      have := ha J
      rwa [Ideal.Quotient.factor_mk, Ideal.Quotient.eq_zero_iff_mem] at this
    · have h : (Ideal.Quotient.factor (iInf_le (fun J : P => J.val) J)).comp
          (Ideal.Quotient.mk I) = Ideal.Quotient.mk J.val :=
        Ideal.Quotient.factor_comp_mk _
      rw [h]
      exact J.property
  have aff {R : Type u} [CommRing R] (h : A₀ →+* R) (hE : E _ (Spec.map (CommRingCat.ofHom h))) :
      I ≤ RingHom.ker h := by
    have hker : E _ (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (RingHom.ker h)))) := by
      refine desc (Ideal.Quotient.mk (RingHom.ker h)) (fun _ : PUnit.{u + 1} => R)
        (fun _ => RingHom.kerLift h) (fun a ha => ?_) fun _ => ?_
      · exact (injective_iff_map_eq_zero _).mp (RingHom.kerLift_injective h) a (ha ⟨⟩)
      · have hk : (RingHom.kerLift h).comp (Ideal.Quotient.mk (RingHom.ker h)) = h :=
          RingHom.ext fun r => RingHom.kerLift_mk h r
        rw [hk]
        exact hE
    exact iInf_le (fun J : P => J.val) ⟨RingHom.ker h, hker⟩
  let z : Spec (CommRingCat.of (A₀ ⧸ I)) ⟶ Spec (CommRingCat.of A₀) :=
    Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I))
  have hz : Mono z := by
    have : Epi (CommRingCat.ofHom (Ideal.Quotient.mk I)) :=
      ConcreteCategory.epi_of_surjective _ Ideal.Quotient.mk_surjective
    change Mono (Scheme.Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I)).op)
    infer_instance
  refine ⟨I, fun V a => ⟨fun hE => ?_, ?_⟩⟩
  · have loc (R : CommRingCat.{u}) (j : Spec R ⟶ V) :
        ∃ w : Spec R ⟶ Spec (CommRingCat.of (A₀ ⧸ I)), w ≫ z = j ≫ a := by
      let h : A₀ →+* R := (Spec.preimage (j ≫ a)).hom
      have hh : Spec.map (CommRingCat.ofHom h) = j ≫ a := Spec.map_preimage _
      have hk : I ≤ RingHom.ker h := aff h (hh.symm ▸ Emap j a hE)
      refine ⟨Spec.map (CommRingCat.ofHom (Ideal.Quotient.lift I h fun _ ha => hk ha)), ?_⟩
      have hl : (Ideal.Quotient.lift I h fun _ ha => hk ha).comp (Ideal.Quotient.mk I) = h :=
        RingHom.ext fun r => Ideal.Quotient.lift_mk I h fun _ ha => hk ha
      rw [← hh, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
      exact congrArg (fun q => Spec.map (CommRingCat.ofHom q)) hl
    choose w hw using fun k => loc _ (V.affineCover.f k)
    refine ⟨V.affineCover.glueMorphisms w fun k l => ?_, ?_⟩
    · refine (cancel_mono z).mp ?_
      exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (hw k)).trans
        ((pullback.condition_assoc a).trans
          ((congrArg (_ ≫ ·) (hw l)).symm.trans (Category.assoc _ _ _).symm)))
    · refine V.affineCover.hom_ext _ _ fun k => ?_
      exact (Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ z) (Scheme.Cover.ι_glueMorphisms V.affineCover w _ k)).trans (hw k))
  · rintro ⟨w, rfl⟩
    exact Emap w _ hI

end HodgeAtoms
