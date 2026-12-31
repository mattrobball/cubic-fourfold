module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
import StacksFrontier.AlgebraicGeometry.Spaces.Thickenings.ChartNerveClosed

public section
open CategoryTheory AlgebraicGeometry
namespace HodgeAtoms.Stack

/-- On the second embedding chart the ambient square only commutes. Its reduction
is étale, and carries the inner ideal to the prescribed ideal modulo the outer one. -/
theorem coneSpecialization_chartIdeals {P U Z P' U' Z' : Scheme.{0}}
    [IsAffine P] [IsAffine P'] [IsAffine U] [IsAffine U'] [IsAffine Z]
    (i : U ⟶ P) [IsClosedImmersion i] (j : Z ⟶ U) [IsClosedImmersion j]
    (i' : U' ⟶ P') [IsClosedImmersion i'] (j' : Z' ⟶ U')
    (g : P' ⟶ P) (h : U' ⟶ U) [Etale h] (l : Z' ⟶ Z)
    (comm : i' ≫ g = h ≫ i) (sq : IsPullback l j' j h) :
    let I := RingHom.ker i.appTop.hom
    let J := RingHom.ker (j ≫ i).appTop.hom
    let I' := RingHom.ker i'.appTop.hom
    let J' := RingHom.ker (j' ≫ i').appTop.hom
    ∃ (e : (Γ(P', ⊤) ⧸ I') ≃+* Γ(U', ⊤))
      (c : Γ(P, ⊤) ⧸ I →+* Γ(P', ⊤) ⧸ I'),
      (∀ x, e (Ideal.Quotient.mk I' x) = i'.appTop x) ∧
      Etale (Spec.map (CommRingCat.ofHom c)) ∧
      (∀ x, Ideal.Quotient.mk I' (g.appTop x) = c (Ideal.Quotient.mk I x)) ∧
      J.map ((Ideal.Quotient.mk I').comp g.appTop.hom) = J'.map (Ideal.Quotient.mk I') := by
  intro I J I' J'
  have si := (IsClosedImmersion.isAffine_surjective_of_isAffine i).2
  have si' := (IsClosedImmersion.isAffine_surjective_of_isAffine i').2
  let e := RingHom.quotientKerEquivOfSurjective si'
  let t := RingHom.quotientKerEquivOfSurjective si
  let c := e.symm.toRingHom.comp (h.appTop.hom.comp t.toRingHom)
  have eq : i'.appTop.hom.comp g.appTop.hom = h.appTop.hom.comp i.appTop.hom := by
    have hh := congrArg (fun f => f.appTop) comm
    rw [Scheme.Hom.comp_appTop, Scheme.Hom.comp_appTop] at hh
    exact congrArg CommRingCat.Hom.hom hh
  have red : (Ideal.Quotient.mk I').comp g.appTop.hom =
      e.symm.toRingHom.comp (h.appTop.hom.comp i.appTop.hom) := by
    rw [← eq]
    ext x
    exact (e.symm_apply_apply (Ideal.Quotient.mk I' (g.appTop x))).symm
  refine ⟨e, c, fun _ => rfl, ?_, fun x => DFunLike.congr_fun red x, ?_⟩
  · have : IsIso (CommRingCat.ofHom t.toRingHom) :=
      (ConcreteCategory.isIso_iff_bijective _).mpr t.bijective
    have : IsIso (CommRingCat.ofHom e.symm.toRingHom) :=
      (ConcreteCategory.isIso_iff_bijective _).mpr e.symm.bijective
    have ht : Spec.map h.appTop = U'.isoSpec.inv ≫ h ≫ U.isoSpec.hom := by
      rw [← Category.assoc, ← Scheme.isoSpec_inv_naturality, Category.assoc, Iso.inv_hom_id, Category.comp_id]
    change Etale (Spec.map ((CommRingCat.ofHom t.toRingHom ≫ h.appTop) ≫ CommRingCat.ofHom e.symm.toRingHom))
    rw [Spec.map_comp, Spec.map_comp, ht]
    infer_instance
  · have hJ : J.map i.appTop.hom = RingHom.ker j.appTop.hom := by
      unfold J
      rw [Scheme.Hom.comp_appTop]
      exact Ideal.map_comap_of_surjective i.appTop.hom si (RingHom.ker j.appTop.hom)
    have hJ' : J'.map i'.appTop.hom = RingHom.ker j'.appTop.hom := by
      unfold J'
      rw [Scheme.Hom.comp_appTop]
      exact Ideal.map_comap_of_surjective i'.appTop.hom si' (RingHom.ker j'.appTop.hom)
    have he : e.symm.toRingHom.comp i'.appTop.hom = Ideal.Quotient.mk I' :=
      RingHom.ext fun x => e.symm_apply_apply (Ideal.Quotient.mk I' x)
    have hj := (Stacks.AlgebraicGeometry.surjective_and_ker_appTop_of_isPullback sq.flip).2
    rw [red, ← he, ← Ideal.map_map, ← Ideal.map_map, ← Ideal.map_map, hJ, hJ', hj]

end HodgeAtoms.Stack
