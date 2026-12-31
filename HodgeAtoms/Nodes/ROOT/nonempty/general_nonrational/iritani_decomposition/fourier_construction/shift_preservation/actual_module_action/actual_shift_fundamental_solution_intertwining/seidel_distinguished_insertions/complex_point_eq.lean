module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.Basic
public import Mathlib.AlgebraicGeometry.Stalk
public import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
public import Mathlib.RingTheory.LocalRing.MaximalIdeal.Basic

public noncomputable section

open CategoryTheory AlgebraicGeometry

namespace HodgeAtoms

local notation "B" => Spec (CommRingCat.of ℂ)

set_option linter.style.haveILetI false in
/-- Two complex points of a scheme over `Spec ℂ` that is locally of finite type over `ℂ` and
has the same underlying point are equal: their stalk homomorphisms are both the unique local
`ℂ`-algebra retraction of the stalk at that point (the residue field is `ℂ`, the scheme being
locally of finite type over `ℂ`). -/
theorem complexPoint_eq_of_underlying_eq {S : Over B} [AlgebraicGeometry.LocallyOfFiniteType S.hom]
    {z w : Point ℂ S} (h : z.underlying = w.underlying) : z = w := by
  classical
  have hcomp : ∀ u : Point ℂ S, u.stalkHom.hom.comp
        (S.hom.stalkMap u.underlying).hom =
      (AlgebraicGeometry.Scheme.stalkClosedPointTo (u.left ≫ S.hom)).hom := by
    intro u
    have h1 := AlgebraicGeometry.Scheme.stalkClosedPointTo_comp u.left S.hom
    have h2 := congrArg CommRingCat.Hom.hom h1.symm
    simp only [CommRingCat.hom_comp] at h2
    exact h2
  have hθw : Function.Bijective
      (AlgebraicGeometry.Scheme.stalkClosedPointTo (w.left ≫ S.hom)).hom := by
    have hw : w.left ≫ S.hom = 𝟙 (Spec (CommRingCat.of ℂ)) :=
      w.w
    rw [hw]
    have h1 : AlgebraicGeometry.Scheme.stalkClosedPointTo (𝟙 (Spec (CommRingCat.of ℂ))) =
        (AlgebraicGeometry.stalkClosedPointIso (CommRingCat.of ℂ)).hom := by
      show AlgebraicGeometry.Scheme.Hom.stalkMap (𝟙 (Spec (CommRingCat.of ℂ))) _ ≫
          (AlgebraicGeometry.stalkClosedPointIso (CommRingCat.of ℂ)).hom = _
      rw [show AlgebraicGeometry.Scheme.Hom.stalkMap (𝟙 (Spec (CommRingCat.of ℂ)))
          (IsLocalRing.closedPoint (CommRingCat.of ℂ)) = 𝟙 _ from
        AlgebraicGeometry.Scheme.Hom.stalkMap_id _ _]
      exact Category.id_comp (AlgebraicGeometry.stalkClosedPointIso (CommRingCat.of ℂ)).hom
    rw [h1]
    exact ConcreteCategory.bijective_of_isIso (AlgebraicGeometry.stalkClosedPointIso (CommRingCat.of ℂ)).hom
  have hcastcomp : (cast (congrArg (fun x => S.left.presheaf.stalk x →+* ℂ) h)
        z.stalkHom.hom).comp (S.hom.stalkMap w.underlying).hom =
      (AlgebraicGeometry.Scheme.stalkClosedPointTo (w.left ≫ S.hom)).hom := by
    have hσ : (S.hom.stalkMap w.underlying).hom =
        cast (congrArg (fun x => (Spec (CommRingCat.of ℂ)).presheaf.stalk (S.hom x) →+*
          S.left.presheaf.stalk x) h) (S.hom.stalkMap z.underlying).hom := by
      rw [eq_comm, cast_eq_iff_heq]
      congr 1
      · exact congrArg _ (congrArg (fun x => S.hom x) h)
      · exact congrArg _ h
      · congr
    have hcompcast : (cast (congrArg (fun x => S.left.presheaf.stalk x →+* ℂ) h)
          z.stalkHom.hom).comp
        (cast (congrArg (fun x => (Spec (CommRingCat.of ℂ)).presheaf.stalk (S.hom x) →+*
          S.left.presheaf.stalk x) h) (S.hom.stalkMap z.underlying).hom) =
        cast (congrArg (fun x => (Spec (CommRingCat.of ℂ)).presheaf.stalk (S.hom x) →+* ℂ) h)
          (z.stalkHom.hom.comp (S.hom.stalkMap z.underlying).hom) := by
      rw [eq_comm, cast_eq_iff_heq]
      congr 1
      · exact congrArg (fun o : CommRingCat => ↥o)
          (congrArg ((Spec (CommRingCat.of ℂ)).presheaf.stalk) (congrArg (fun x => S.hom x) h))
      · exact congrArg (fun o : CommRingCat => ↥o) (congrArg (S.left.presheaf.stalk) h)
      · congr 1
        · exact congrArg (fun o : CommRingCat => ↥o)
            (congrArg ((Spec (CommRingCat.of ℂ)).presheaf.stalk) (congrArg (fun x => S.hom x) h))
        · congr 1
          · exact congrArg (fun o : CommRingCat => ↥o)
              (congrArg ((Spec (CommRingCat.of ℂ)).presheaf.stalk) (congrArg (fun x => S.hom x) h))
          · congr 1
            · exact congrArg (fun o : CommRingCat => ↥o)
                (congrArg ((Spec (CommRingCat.of ℂ)).presheaf.stalk) (congrArg (fun x => S.hom x) h))
            · congr 1
              exact congrArg ((Spec (CommRingCat.of ℂ)).presheaf.stalk) (congrArg (fun x => S.hom x) h)
      · congr 1
        · exact congrArg (fun o : CommRingCat => ↥o) (congrArg (S.left.presheaf.stalk) h)
        · congr 1
          · exact congrArg (fun o : CommRingCat => ↥o) (congrArg (S.left.presheaf.stalk) h)
          · congr
      · exact (cast_heq _ _).symm
      · exact (cast_heq _ _).symm
    have hwz : z.left ≫ S.hom = 𝟙 (Spec (CommRingCat.of ℂ)) := z.w
    have hww : w.left ≫ S.hom = 𝟙 (Spec (CommRingCat.of ℂ)) := w.w
    rw [hσ, hcompcast, hcomp z]
    apply cast_eq_iff_heq.mpr
    congr 2
    · exact congrArg (fun x => S.hom x) h
    · exact hwz.trans hww.symm
  have huniq : (cast (congrArg (fun x => S.left.presheaf.stalk x →+* ℂ) h)
      z.stalkHom.hom) = w.stalkHom.hom := by
    set ψ₁ := cast (congrArg (fun x => S.left.presheaf.stalk x →+* ℂ) h) z.stalkHom.hom with hψ₁def
    set ψ₂ := w.stalkHom.hom with hψ₂def
    set σw := (S.hom.stalkMap w.underlying).hom with hσdef
    set θw := (AlgebraicGeometry.Scheme.stalkClosedPointTo (w.left ≫ S.hom)).hom with hθdef
    have hsurj : ∀ ψ : S.left.presheaf.stalk w.underlying →+* ℂ,
        ψ.comp σw = θw → Function.Surjective ψ := by
      intro ψ hψ
      have hsurjθ : Function.Surjective (ψ.comp σw) := by
        rw [hψ]
        exact hθw.2
      exact Function.Surjective.of_comp hsurjθ
    have hker : RingHom.ker ψ₁ = IsLocalRing.maximalIdeal
        (S.left.presheaf.stalk w.underlying) :=
      IsLocalRing.ker_eq_maximalIdeal ψ₁ (hsurj ψ₁ hcastcomp)
    have hker2 : RingHom.ker ψ₂ = IsLocalRing.maximalIdeal
        (S.left.presheaf.stalk w.underlying) :=
      IsLocalRing.ker_eq_maximalIdeal ψ₂ (hsurj ψ₂ (hcomp w))
    set ψq₁ := Ideal.Quotient.lift _ ψ₁ (le_of_eq hker.symm) with hψq₁def
    set ψq₂ := Ideal.Quotient.lift _ ψ₂ (le_of_eq hker2.symm) with hψq₂def
    have hinj1 : Function.Injective ψq₁ :=
      RingHom.lift_injective_of_ker_le_ideal _
        (fun a ha => le_of_eq hker.symm ha) (le_of_eq hker)
    have hret : ∀ ψ : S.left.presheaf.stalk w.underlying →+* ℂ, ψ.comp σw = θw →
        ψ.comp (σw.comp (RingEquiv.ofBijective θw hθw).symm.toRingHom) = RingHom.id ℂ := by
      intro ψ hψ
      ext c
      show (ψ.comp σw) ((RingEquiv.ofBijective θw hθw).symm c) = c
      rw [hψ]
      exact (RingEquiv.ofBijective θw hθw).apply_symm_apply c
    letI : Algebra ℂ (S.left.presheaf.stalk w.underlying) :=
      (σw.comp (RingEquiv.ofBijective θw hθw).symm.toRingHom).toAlgebra
    have hψq₁ : ∀ c : ℂ, ψq₁ (algebraMap ℂ _ c) = c := by
      intro c
      exact congrFun (congrArg DFunLike.coe (hret ψ₁ hcastcomp)) c
    have hψq₂ : ∀ c : ℂ, ψq₂ (algebraMap ℂ _ c) = c := by
      intro c
      exact congrFun (congrArg DFunLike.coe (hret ψ₂ (hcomp w))) c
    have halg1 : ∀ t, algebraMap ℂ _ (ψq₁ t) = t := by
      intro t
      apply hinj1
      exact hψq₁ (ψq₁ t)
    ext t
    have e1 : ψq₁ (Ideal.Quotient.mk _ t) = ψ₂ t := by
      have h := congrArg ψq₂ (halg1 (Ideal.Quotient.mk _ t))
      rw [hψq₂] at h
      exact h
    rw [← e1]
    rfl
  have hcastmorphism : (cast (congrArg (fun x => S.left.presheaf.stalk x ⟶ CommRingCat.of ℂ) h)
      z.stalkHom) = w.stalkHom := by
    have hheqhom : HEq z.stalkHom.hom w.stalkHom.hom :=
      (cast_heq _ _).symm.trans (heq_of_eq huniq)
    have hheq : HEq z.stalkHom w.stalkHom := by
      rw [← CommRingCat.ofHom_hom z.stalkHom, ← CommRingCat.ofHom_hom w.stalkHom]
      congr 1
      · exact congrArg (fun o : CommRingCat => ↥o) (congrArg (S.left.presheaf.stalk) h)
      · congr
    exact cast_eq_iff_heq.mpr hheq
  have hsd : z.stalkData = w.stalkData := by
    refine Sigma.ext h ((cast_heq (congrArg (fun x => {f : S.left.presheaf.stalk x ⟶ CommRingCat.of ℂ // IsLocalHom f.hom}) h) z.stalkData.2).symm.trans (heq_of_eq ?_))
    apply Subtype.ext
    have hval : (cast (congrArg (fun x => {f : S.left.presheaf.stalk x ⟶ CommRingCat.of ℂ // IsLocalHom f.hom}) h)
        z.stalkData.2).1 =
        cast (congrArg (fun x => S.left.presheaf.stalk x ⟶ CommRingCat.of ℂ) h) z.stalkData.2.1 := by
      exact @Eq.rec (↥S.left) z.underlying
        (fun y (hy : z.underlying = y) =>
          (cast (congrArg (fun x => {f : S.left.presheaf.stalk x ⟶ CommRingCat.of ℂ //
            IsLocalHom f.hom}) hy) z.stalkData.2).1 =
          cast (congrArg (fun x => S.left.presheaf.stalk x ⟶ CommRingCat.of ℂ) hy)
            z.stalkData.2.1) rfl w.underlying h
    rw [hval]
    exact hcastmorphism
  have hleft : z.left = w.left := (AlgebraicGeometry.SpecToEquivOfLocalRing S.left (CommRingCat.of ℂ)).injective hsd
  exact Over.OverMorphism.ext hleft

end HodgeAtoms
