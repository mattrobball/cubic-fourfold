module
public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.IdealSheaf.OfIdealTop
public import TauCeti.RingTheory.MvPolynomial.Ideal
public section
open CategoryTheory AlgebraicGeometry
namespace HodgeAtoms.Stack

/-- If the base functions cut out the smaller centre and all vertical
coordinates vanish, the centre ideal is the sum of the two ideals. -/
theorem coneSpecialization_firstIdeal {R σ : Type} [CommRing R] (I J : Ideal R)
    {U : Scheme.{0}} (e : R ⧸ J ≃+* Γ(U, ⊤))
    (a : U ⟶ Spec (.of (MvPolynomial σ (R ⧸ I)))) :
    let P := CommRingCat.of (MvPolynomial σ (R ⧸ I))
    let c := (MvPolynomial.C (σ := σ)).comp (Ideal.Quotient.mk I)
    ∀ (_ : ∀ x, a.appTop ((Scheme.ΓSpecIso P).inv (c x)) = e (Ideal.Quotient.mk J x))
      (_ : ∀ i : σ, a.appTop ((Scheme.ΓSpecIso P).inv (MvPolynomial.X i)) = 0),
      (a.ker.ideal ⟨⊤,isAffineOpen_top _⟩).map (Scheme.ΓSpecIso P).hom.hom =
        J.map c ⊔ Ideal.span (Set.range MvPolynomial.X) := by
  intro P c hc hx
  let ε := MvPolynomial.eval (fun _ : σ => (0 : R ⧸ I))
  let f := ((Scheme.ΓSpecIso P).inv ≫ a.appTop).hom
  have h : f = (f.comp MvPolynomial.C).comp ε := by
    apply MvPolynomial.ringHom_ext
    · intro x
      simp [ε]
    · intro i
      rw [RingHom.comp_apply,MvPolynomial.eval_X,map_zero]
      exact hx i
  have he : RingHom.ker (f.comp MvPolynomial.C) = J.map (Ideal.Quotient.mk I) := by
    ext x
    obtain ⟨r,rfl⟩ := Ideal.Quotient.mk_surjective x
    rw [RingHom.mem_ker,show (f.comp MvPolynomial.C) (Ideal.Quotient.mk I r) =
      e (Ideal.Quotient.mk J r) from hc r, map_eq_zero_iff e e.injective,
      Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective]
    refine ⟨fun hr => ⟨r,hr,rfl⟩, ?_⟩
    rintro ⟨s,hs,h⟩
    apply (Ideal.Quotient.eq_zero_iff_mem).mp
    apply e.injective
    rw [← hc, map_zero]
    change f (MvPolynomial.C (Ideal.Quotient.mk I r)) = _
    rw [← h]
    exact (hc s).trans (by rw [Ideal.Quotient.eq_zero_iff_mem.mpr hs,map_zero])
  have hk : (a.ker.ideal ⟨⊤,isAffineOpen_top _⟩).map (Scheme.ΓSpecIso P).hom.hom = RingHom.ker f := by
    rw [← Scheme.Hom.ker_appTop_eq_ideal_ker]
    ext x
    let k := Scheme.ΓSpecIso P
    have sur : Function.Surjective k.hom.hom := fun y => ⟨k.inv y,ConcreteCategory.congr_hom k.inv_hom_id y⟩
    rw [Ideal.mem_map_iff_of_surjective _ sur]
    exact ⟨fun ⟨y,hy,h⟩ => by
      subst x
      change a.appTop (k.inv (k.hom y)) = 0
      rw [show k.inv (k.hom y) = y from ConcreteCategory.congr_hom k.hom_inv_id y]
      exact hy, fun hy => ⟨k.inv x,hy,ConcreteCategory.congr_hom k.inv_hom_id x⟩⟩
  have hj : J.map c = (J.map (Ideal.Quotient.mk I)).map (MvPolynomial.C (σ := σ)) :=
    (Ideal.map_map _ _).symm
  rw [hk,hj,← he]
  ext x
  rw [sup_comm,← show RingHom.ker ε = Ideal.span (Set.range MvPolynomial.X) by
    unfold ε; rw [MvPolynomial.ker_eval]; simp, MvPolynomial.mem_ker_eval_sup_map_C_iff]
  exact (congrArg (fun l => x ∈ RingHom.ker l) h).to_iff
end HodgeAtoms.Stack
