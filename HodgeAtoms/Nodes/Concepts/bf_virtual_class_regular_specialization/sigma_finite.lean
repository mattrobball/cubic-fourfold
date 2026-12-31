module

public import TauCeti.AlgebraicGeometry.Limits.Coproduct
public import Mathlib.AlgebraicGeometry.ResidueField

public section
open CategoryTheory Limits AlgebraicGeometry TauCeti.AlgebraicGeometry
namespace HodgeAtoms.Stack

/-- A finite set of marked points with residue units on each summand
determines one finite set with the prescribed units on the coproduct. -/
theorem regularSpecialization_sigmaFinite {I : Type} [Fintype I] (U : I → Scheme.{0})
    (S : ∀ i, Finset (U i)) (s : ∀ i (z : S i), ((U i).residueField z.val)ˣ) :
    let H : Scheme.{0} := ∐ U
    ∃ (A : Set H) (_ : Fintype A) (u : ∀ x : A, (H.residueField x.val)ˣ)
      (e : (Σ i, ↥(S i)) ≃ A)
      (he : ∀ i (z : S i), (e ⟨i,z⟩).val = Sigma.ι U i z.val),
      ∀ i (z : S i), (Sigma.ι U i).residueFieldMap z.val
        ((H.residueFieldCongr (he i z)).hom (u (e ⟨i,z⟩)).val) = (s i z).val := by
  classical
  intro H
  let f : (Σ i, ↥(S i)) → H := fun a => Sigma.ι U a.1 a.2.val
  have hf : Function.Injective f := by
    rintro ⟨i,x⟩ ⟨j,y⟩ h
    have hij : i = j := (sigmaι_apply_mem_range_sigmaι_iff x.val).mp ⟨y.val,h.symm⟩
    subst j
    have hxy : x = y := Subtype.ext ((Sigma.ι U i).isOpenEmbedding.injective h)
    rw [hxy]
  let A := Set.range f
  let e := Equiv.ofInjective f hf
  let P := fun x : A => (H.residueField x.val)ˣ
  let v : ∀ a, P (e a) := fun a =>
    Units.map (inv ((Sigma.ι U a.1).residueFieldMap a.2.val)).hom.toMonoidHom (s a.1 a.2)
  let u := Equiv.piCongrLeft P e v
  refine ⟨A, (Set.finite_range f).fintype, u, e, fun _ _ => rfl, ?_⟩
  intro i z
  unfold u
  rw [Equiv.piCongrLeft_apply_apply]
  change (Sigma.ι U i).residueFieldMap z.val
    ((inv ((Sigma.ι U i).residueFieldMap z.val)) (s i z).val) = _
  exact ConcreteCategory.congr_hom (IsIso.inv_hom_id ((Sigma.ι U i).residueFieldMap z.val)) (s i z).val

end HodgeAtoms.Stack
