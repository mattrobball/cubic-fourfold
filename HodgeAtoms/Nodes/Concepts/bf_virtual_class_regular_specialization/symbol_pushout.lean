module

public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.flat_graded_point
public import Mathlib.AlgebraicGeometry.Pullbacks
import HodgeAtoms.Nodes.Concepts.normal_cone_base_change_surjective
import HodgeAtoms.Nodes.Concepts.normal_cone_base_change_algebra

public section
open CategoryTheory AlgebraicGeometry
open scoped TensorProduct
namespace HodgeAtoms.Stack

open MvPolynomial Ideal.AssociatedGraded

/-- Polynomial normal coordinates upstairs suffice for arbitrary base change. -/
theorem regularSpecialization_symbolPushout {R A : Type} [CommRing R] [CommRing A]
    (I : Ideal R) (J : Ideal A) (f : R →+* A)
    (he : J = I.map f) (h : I ≤ J.comap f)
    {ι : Type} (v : ι → R) (hv : ∀ i, v i ∈ I) (gen : I ≤ Ideal.span (Set.range v))
    (inj : Function.Injective (mvPolynomialHom J (a := f ∘ v)
      (fun i => Ideal.mem_comap.mp (h (hv i))))) :
    IsPushout (CommRingCat.ofHom (algebraMap R I.AssociatedGraded) : CommRingCat.of R ⟶ CommRingCat.of I.AssociatedGraded) (CommRingCat.ofHom f)
      (CommRingCat.ofHom (Ideal.AssociatedGraded.map f h))
      (CommRingCat.ofHom (algebraMap A J.AssociatedGraded) : CommRingCat.of A ⟶ CommRingCat.of J.AssociatedGraded) := by
  subst J
  let _ := f.toAlgebra
  refine IsPushout.mk' ?_ ?_ ?_
  · exact CommRingCat.hom_ext (RingHom.ext (Ideal.AssociatedGraded.map_algebraMap f h))
  · intro M a b ha hb
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro z
    obtain ⟨y, rfl⟩ := normalConeBaseChangeSurjective A I z
    induction y using TensorProduct.inductionOn with
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul r x =>
      have eq : normalConeBaseChangeAlgebra A I (r ⊗ₜ[R] x) =
          r • Ideal.AssociatedGraded.map f h x := by rfl
      rw [eq, Algebra.smul_def, map_mul, map_mul]
      exact congrArg₂ (· * ·) (ConcreteCategory.congr_hom hb r) (ConcreteCategory.congr_hom ha x)
  · intro M a b eq
    let J := I.map f
    have kill : J ≤ RingHom.ker b.hom := by
      apply Ideal.map_le_iff_le_comap.mpr
      intro r hr
      change b.hom (f r) = 0
      have e : a.hom (algebraMap R I.AssociatedGraded r) = b.hom (f r) :=
        ConcreteCategory.congr_hom eq r
      rw [← e, (algebraMap_eq_zero_iff r).mpr hr, map_zero]
    let k := Ideal.Quotient.lift J b.hom kill
    have hv' : ∀ i, (f ∘ v) i ∈ J := fun i => Ideal.mem_comap.mp (h (hv i))
    have gen' : J ≤ Ideal.span (Set.range (f ∘ v)) := by
      rw [Set.range_comp, ← Ideal.map_span]
      exact Ideal.map_mono gen
    let l := mvPolynomialHom I hv
    let e := AlgEquiv.ofBijective (mvPolynomialHom J hv')
      ⟨inj, mvPolynomialHom_surjective hv' gen'⟩
    let w := eval₂Hom k (fun i => a.hom (l (X i)))
    let c := w.comp e.symm.toRingEquiv.toRingHom
    have cw (p : MvPolynomial ι (A ⧸ J)) : c (mvPolynomialHom J hv' p) = w p := by
      change w (e.symm (e p)) = _
      rw [e.symm_apply_apply]
    have cb (r : A) : c (algebraMap A J.AssociatedGraded r) = b.hom r := by
      have ce := cw (C (Ideal.Quotient.mk J r))
      simp [mvPolynomialHom_def, w] at ce
      exact ce
    refine ⟨CommRingCat.ofHom c, CommRingCat.hom_ext (RingHom.ext ?_),
      CommRingCat.hom_ext (RingHom.ext cb)⟩
    intro z
    change c (Ideal.AssociatedGraded.map f h z) = a.hom z
    obtain ⟨p, rfl⟩ := mvPolynomialHom_surjective hv gen z
    rw [map_mvPolynomialHom, cw]
    suffices w.comp (MvPolynomial.map (Ideal.quotientMap J f h)) =
        a.hom.comp l.toRingHom from DFunLike.congr_fun this p
    apply MvPolynomial.ringHom_ext
    · intro q
      obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective q
      have er : a.hom (algebraMap R I.AssociatedGraded r) = b.hom (f r) :=
        ConcreteCategory.congr_hom eq r
      simp [w, l, mvPolynomialHom_def]
      exact er.symm
    · intro i
      simp [w]

end HodgeAtoms.Stack
