module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_zero_section_gysin_commutes.rees_surjective
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_zero_section_gysin_commutes.rees_injective

public section
namespace HodgeAtoms
open Ideal.extendedReesAlgebra LaurentPolynomial

private theorem towerFactor {A B D E : Type} [CommRing A] [CommRing B] [CommRing D]
    [CommRing E] (f : B →+* D) (hf : Function.Bijective f) (g : B →+* A)
    (r : D →+* E) (hr : Function.Surjective r) (t : B)
    (ht : RingHom.ker r = Ideal.span {f t}) (hg : g t = 0) :
    ∃ q : E →+* A, ∀ x, q (r (f x)) = g x := by
  let e := RingEquiv.ofBijective f hf
  let k := g.comp e.symm.toRingHom
  have kf (x) : k (f x) = g x := congrArg g (e.symm_apply_apply x)
  have hk : RingHom.ker r ≤ RingHom.ker k := by
    rw [ht, Ideal.span_singleton_le_iff_mem, RingHom.mem_ker, kf, hg]
  exact ⟨r.liftOfSurjective hr ⟨k,hk⟩, fun x =>
    (RingHom.liftOfSurjective_comp_apply r hr ⟨k,hk⟩ (f x)).trans (kf x)⟩

set_option backward.isDefEq.respectTransparency false in
private theorem towerPoint {R A ι : Type} [CommRing R] [CommRing A] [Fintype ι]
    (I : Ideal R) (p : I.AssociatedGraded →+* A) (v : ι → A) :
    let J := reesTowerIdeal I ι
  let f : MvPolynomial ι I.extendedReesAlgebra →+* J.extendedReesAlgebra :=
    (reesTowerGlobal I ι).codRestrict _ (fun _ => reesTowerGlobal_mem I ι)
  ∃ q : J.AssociatedGraded →+* A, ∀ x, q (toAssociatedGraded J (f x)) =
      MvPolynomial.eval₂Hom (p.comp (toAssociatedGraded I).toRingHom) v x := by
  intro J f
  have hf : Function.Bijective f := by
    constructor
    · exact fun _ _ h => reesTowerGlobal_injective I ι (congrArg Subtype.val h)
    · intro x
      obtain ⟨y, hy⟩ := reesTowerGlobal_surjective I ι _ x.property
      exact ⟨y, Subtype.ext hy⟩
  refine towerFactor (E := J.AssociatedGraded) (D := ↥J.extendedReesAlgebra) f hf (MvPolynomial.eval₂Hom (p.comp (toAssociatedGraded I).toRingHom) v) (toAssociatedGraded J).toRingHom
    ?_ (MvPolynomial.C (tInv I)) ?_ ?_
  · exact toAssociatedGraded_surjective J
  · have ht : tInv J = f (MvPolynomial.C (tInv I)) :=
      Subtype.ext ((coe_tInv J).trans (reesTowerGlobal_tInv I ι).symm)
    rw [← ht]
    exact ker_toAssociatedGraded J
  · rw [MvPolynomial.eval₂Hom_C, RingHom.comp_apply]
    exact (congrArg p (toAssociatedGraded_tInv I)).trans (map_zero p)

/-- A point of the graded cone extends to the cone in polynomial space with
arbitrary prescribed degree-one values on the new coordinates. -/
theorem coneSpecialization_zeroGraded {R A ι : Type} [CommRing R] [CommRing A] [Fintype ι]
    (I : Ideal R) (p : I.AssociatedGraded →+* A) (v : ι → A) :
    let J := reesTowerIdeal I ι
    ∃ q : J.AssociatedGraded →+* A,
      (∀ h : I ≤ J.comap MvPolynomial.C,
        q.comp (Ideal.AssociatedGraded.map MvPolynomial.C h) = p) ∧
      ∀ i : ι, ∀ h : MvPolynomial.X i ∈ J ^ 1,
        q (Ideal.AssociatedGraded.mk J 1 ⟨MvPolynomial.X i,h⟩) = v i := by
  intro J
  let f : MvPolynomial ι I.extendedReesAlgebra →+* J.extendedReesAlgebra :=
    (reesTowerGlobal I ι).codRestrict _ (fun _ => reesTowerGlobal_mem I ι)
  obtain ⟨q,qf⟩ := towerPoint I p v
  refine ⟨q, fun h => ?_, fun i hi => ?_⟩
  · apply Ideal.AssociatedGraded.ringHom_ext
    intro n x
    let y : I.extendedReesAlgebra := ⟨C (x : R) * T n,
      Ideal.C_mul_T_mem_extendedReesAlgebra_iff.mpr (by simp)⟩
    have eq := qf (MvPolynomial.C y)
    rw [MvPolynomial.eval₂Hom_C, RingHom.comp_apply] at eq
    rw [RingHom.comp_apply, Ideal.AssociatedGraded.map_mk,
      ← toAssociatedGraded_C_mul_T_natCast, ← toAssociatedGraded_C_mul_T_natCast]
    refine Eq.trans (congrArg (fun u => q (toAssociatedGraded J u)) ?_) eq
    exact Subtype.ext ((reesTowerGlobal_C I ι y).trans
      (reesTowerLaurentHom_C_mul_T ι (x : R) n)).symm
  · rw [← toAssociatedGraded_C_mul_T_natCast]
    have eq := qf (MvPolynomial.X i)
    rw [MvPolynomial.eval₂Hom_X'] at eq
    refine Eq.trans (congrArg (fun u => q (toAssociatedGraded J u)) ?_) eq
    exact Subtype.ext (reesTowerGlobal_X I ι i).symm

end HodgeAtoms
