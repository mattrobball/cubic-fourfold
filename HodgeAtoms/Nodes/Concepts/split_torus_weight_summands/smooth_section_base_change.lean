module

public meta import HodgeAtoms.Blueprint.Attr
public import StacksFrontier.AlgebraicGeometry.TwistBaseChange.DegreewiseIso
import TauCeti.RingTheory.TensorProduct.IsBaseChange

public section

namespace HodgeAtoms.Stack

universe u

/-- Compare a universal scalar extension with a second one given in different coordinates. -/
theorem bijective_of_section_base_change
    {R S R' S' A B C A' C' : Type u}
    [CommRing R] [CommRing S] [CommRing R'] [CommRing S']
    [Algebra R S] [Algebra R' S']
    [AddCommGroup A] [Module R A] [AddCommGroup B] [Module S B]
    [AddCommGroup C] [Module S C] [AddCommGroup A'] [Module R' A']
    [AddCommGroup C'] [Module R' C'] [Module S' C'] [IsScalarTower R' S' C']
    (f : A → B) (hf : ∀ x y, f (x + y) = f x + f y)
    (hs : ∀ (r : R) x, f (r • x) = algebraMap R S r • f x)
    (hu : ∀ (Q : Type u) [AddCommGroup Q] [Module S Q] (g : A → Q),
      (∀ x y, g (x + y) = g x + g y) →
      (∀ (r : R) x, g (r • x) = algebraMap R S r • g x) →
      ∃! l : B → Q, (∀ x y, l (x + y) = l x + l y) ∧
        (∀ (s : S) y, l (s • y) = s • l y) ∧ ∀ x, l (f x) = g x)
    (eR : R ≃+* R') (eS : S ≃+* S')
    (he : ∀ r, algebraMap R' S' (eR r) = eS (algebraMap R S r))
    (a : A ≃ A') (c : C ≃ C')
    (ha : ∀ x y, a (x + y) = a x + a y) (hc : ∀ x y, c (x + y) = c x + c y)
    (har : ∀ (r : R) x, a (r • x) = eR r • a x)
    (hcs : ∀ (s : S) x, c (s • x) = eS s • c x)
    (g : A' →ₗ[R'] C') (hg : IsBaseChange S' g)
    (t : B → C) (ht : ∀ x y, t (x + y) = t x + t y)
    (hts : ∀ (s : S) y, t (s • y) = s • t y)
    (h : ∀ x, c (t (f x)) = g (a x)) : Function.Bijective t := by
  letI : Module R B := Module.compHom B (algebraMap R S)
  letI : Module R C := Module.compHom C (algebraMap R S)
  letI : IsScalarTower R S B := ⟨fun r s b => by rw [Algebra.smul_def]; exact mul_smul _ _ _⟩
  letI : IsScalarTower R S C := ⟨fun r s b => by rw [Algebra.smul_def]; exact mul_smul _ _ _⟩
  let F : A →ₗ[R] B := { toFun := f, map_add' := hf, map_smul' := hs }
  let T : B →ₗ[S] C := { toFun := t, map_add' := ht, map_smul' := hts }
  have hF : IsBaseChange S F := by
    apply IsBaseChange.of_lift_unique
    intro Q _ _ _ _ k
    letI : AddCommGroup Q := Module.addCommMonoidToAddCommGroup S
    obtain ⟨l, hl, huniq⟩ := hu Q k (map_add k) (fun r x => by
      rw [map_smul, IsScalarTower.algebraMap_smul S])
    let L : B →ₗ[S] Q := { toFun := l, map_add' := hl.1, map_smul' := hl.2.1 }
    refine ⟨L, LinearMap.ext hl.2.2, fun m hm => ?_⟩
    have hm' : ⇑m = l := huniq m ⟨map_add m, map_smul m, fun x => DFunLike.congr_fun hm x⟩
    exact LinearMap.ext (congrFun hm')
  let E : A ≃+ A' := { a with map_add' := ha }
  let D : C ≃+ C' := { c with map_add' := hc }
  let G := (T.restrictScalars R).comp F
  have hG : IsBaseChange S G := by
    refine Stacks.AlgebraicGeometry.TwistBaseChange.isBaseChange_of_ringEquiv
      eR.symm eS.symm ?_ E.symm ?_ D.symm ?_ ?_ hg
    · intro r
      apply eS.injective
      rw [← he, RingEquiv.apply_symm_apply, RingEquiv.apply_symm_apply]
    · intro r x
      apply E.injective
      rw [AddEquiv.apply_symm_apply, show ∀ r x, E (r • x) = eR r • E x from har,
        RingEquiv.apply_symm_apply, AddEquiv.apply_symm_apply]
    · intro s x
      apply D.injective
      rw [AddEquiv.apply_symm_apply, show ∀ s x, D (s • x) = eS s • D x from hcs,
        RingEquiv.apply_symm_apply, AddEquiv.apply_symm_apply]
    · intro x
      apply D.injective
      rw [AddEquiv.apply_symm_apply]
      exact (h (a.symm x)).trans (congrArg g (a.apply_symm_apply x))
  exact hF.bijective_of_comp_eq hG T (fun _ => rfl)

end HodgeAtoms.Stack
