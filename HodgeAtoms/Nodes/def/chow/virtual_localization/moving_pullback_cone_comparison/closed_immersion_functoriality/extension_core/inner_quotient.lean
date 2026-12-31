module

public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.conormal_sections
import TauCeti.AlgebraicGeometry.IdealSheaf.OfIdealTop

public section
open AlgebraicGeometry CategoryTheory
open scoped AlgebraicGeometry
namespace HodgeAtoms.Stack

set_option backward.isDefEq.respectTransparency false in
/-- The inner conormal maps to the ambient quotient by the outer ideal
and the square of the composite ideal, by taking any ambient lift. -/
theorem coneSpecialization_innerQuotient {Z U P : Scheme.{0}} [IsAffine Z] [IsAffine U] [IsAffine P]
    (j : Z ⟶ U) (i : U ⟶ P) [AlgebraicGeometry.IsClosedImmersion j]
    [AlgebraicGeometry.IsClosedImmersion i] :
  let I := RingHom.ker i.appTop.hom
  let J := RingHom.ker (j ≫ i).appTop.hom
  let M := Γ(j.conormal.obj, ⊤)
  letI : Module Γ(P, ⊤) M := Module.compHom M (j ≫ i).appTop.hom
  ∃ q : M →ₛₗ[Ideal.Quotient.mk (I ⊔ J ^ 2)] (Γ(P, ⊤) ⧸ (I ⊔ J ^ 2)),
    ∀ (d : Γ(j.ker.sheaf, ⊤)) (a : Γ(P, ⊤)), j.ker.sheafι.app ⊤ d = i.appTop a →
      q (Scheme.Modules.Hom.app j.conormalObjIsoPullbackKer.inv ⊤
        (j.pullbackSections j.ker.sheaf ⊤ d)) = Ideal.Quotient.mk _ a := by
  intro I J M
  let K := j.ker.ideal ⟨⊤, isAffineOpen_top U⟩
  let f := i.appTop.hom
  have hf : Function.Surjective f := i.app_surjective ⊤ (isAffineOpen_top P)
  have hJ : J.map f = K := by
    unfold K
    rw [← j.ker_appTop_eq_ideal_ker]
    have hj : J = Ideal.comap f (RingHom.ker j.appTop.hom) := by
      ext x
      change (j ≫ i).appTop x = 0 ↔ j.appTop (i.appTop x) = 0
      simp only [Scheme.Hom.comp_appTop, CommRingCat.comp_apply]
    rw [hj, Ideal.map_comap_of_surjective f hf]
  let L := I ⊔ J ^ 2
  let g := Ideal.Quotient.mk L
  have hg : RingHom.ker f ≤ RingHom.ker g :=
    fun _ ha => Ideal.Quotient.eq_zero_iff_mem.mpr ((show I ≤ L from le_sup_left) ha)
  let h := f.liftOfSurjective hf ⟨g, hg⟩
  have hh (x) : h (f x) = g x := f.liftOfSurjective_comp_apply hf ⟨g, hg⟩ x
  have hk : K ^ 2 ≤ RingHom.ker h := by
    rw [← hJ, ← Ideal.map_pow, Ideal.map_le_iff_le_comap]
    intro x hx
    change h (f x) = 0
    rw [hh]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr ((show J ^ 2 ≤ L from le_sup_right) hx)
  let H := Ideal.Quotient.lift (K ^ 2) h (fun _ hx => hk hx)
  obtain ⟨e, he, hd⟩ := regularSpecialization_conormalSections j
  let : Module Γ(P, ⊤) M := Module.compHom M (j ≫ i).appTop.hom
  refine ⟨{ toFun := fun x => H (K.cotangentToQuotientSquare (e.symm x))
            map_add' := fun x y => by rw [map_add, map_add, map_add]
            map_smul' := ?_ }, ?_⟩
  · intro r x
    have hs : e.symm (r • x) = f r • e.symm x := by
      apply e.injective
      rw [e.apply_symm_apply, he, e.apply_symm_apply]
      rfl
    rw [hs, map_smul]
    change H (Ideal.Quotient.mk _ (f r) * _) = g r * _
    rw [map_mul, Ideal.Quotient.lift_mk, hh]
  · intro d a ha
    let x : K := ⟨j.ker.sheafι.app ⊤ d,
      (j.ker.sections_eq_ideal ⟨⊤, isAffineOpen_top U⟩).le (j.ker.sheafι_app_mem ⊤ d)⟩
    have hx := hd x
    change e (K.toCotangent x) = Scheme.Modules.Hom.app j.conormalObjIsoPullbackKer.inv ⊤
      (j.pullbackSections j.ker.sheaf ⊤ (j.ker.sectionMk _ (j.ker.sheafι_app_mem ⊤ d))) at hx
    rw [j.ker.sectionMk_sheafι_app] at hx
    rw [← hx]
    change H (K.cotangentToQuotientSquare (e.symm (e _))) = g a
    rw [e.symm_apply_apply]
    change h (j.ker.sheafι.app ⊤ d) = g a
    rw [ha]
    exact hh a

end HodgeAtoms.Stack
