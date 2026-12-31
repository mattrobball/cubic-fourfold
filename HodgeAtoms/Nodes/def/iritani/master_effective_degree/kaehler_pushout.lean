module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.RingTheory.Kaehler.TensorProduct
import TauCeti.RingTheory.Kaehler.BaseChange

public section

open scoped TensorProduct

namespace HodgeAtoms

/-- Two maps into one module whose composites with two quotient maps are bijective, the second
being onto the kernel of the first quotient map, give a direct sum decomposition. -/
theorem bijective_add_of_split {M N P P₁ P₂ : Type*} [AddCommGroup M] [AddCommGroup N]
    [AddCommGroup P] [AddCommGroup P₁] [AddCommGroup P₂] (f : M →+ P) (g : N →+ P)
    (p : P →+ P₁) (q : P →+ P₂) (hpf : Function.Bijective fun m => p (f m))
    (hqg : Function.Injective fun n => q (g n)) (hp : ∀ y, p y = 0 → ∃ n, g n = y)
    (hpg : ∀ n, p (g n) = 0) :
    Function.Bijective fun x : M × N => f x.1 + g x.2 := by
  constructor
  · rintro ⟨m, n⟩ ⟨m', n'⟩ h
    have h' : f m + g n = f m' + g n' := h
    have h1 : p (f m) = p (f m') := by
      have h2 := congrArg p h'
      rwa [map_add, map_add, hpg, hpg, add_zero, add_zero] at h2
    have hm : m = m' := hpf.1 h1
    subst hm
    have hn : n = n' := hqg (congrArg q (add_left_cancel h'))
    rw [hn]
  · intro y
    obtain ⟨m, hm⟩ := hpf.2 (p y)
    obtain ⟨n, hn⟩ := hp (y - f m) (by rw [map_sub, sub_eq_zero]; exact hm.symm)
    refine ⟨(m, n), ?_⟩
    change f m + g n = y
    rw [hn]
    exact add_sub_cancel _ _

/-- The differentials of a pushout of two algebras are the direct sum of the base changes of the
differentials of the two factors. -/
theorem kaehlerPushout_bijective (R A B D : Type*) [CommRing R] [CommRing A] [CommRing B]
    [CommRing D] [Algebra R A] [Algebra R B] [Algebra R D] [Algebra A D] [Algebra B D]
    [IsScalarTower R A D] [IsScalarTower R B D] [Algebra.IsPushout R B A D] :
    Function.Bijective fun x : (D ⊗[A] Ω[A⁄R]) × (D ⊗[B] Ω[B⁄R]) =>
      KaehlerDifferential.mapBaseChange R A D x.1 +
        KaehlerDifferential.mapBaseChange R B D x.2 := by
  haveI : Algebra.IsPushout R A B D := Algebra.IsPushout.symm inferInstance
  have h1 : ∀ x, KaehlerDifferential.map R B D D (KaehlerDifferential.mapBaseChange R A D x) =
      KaehlerDifferential.tensorKaehlerEquiv R B A D x := fun x =>
    LinearMap.congr_fun (TauCeti.map_comp_mapBaseChange_eq_tensorKaehlerEquiv R A D B) x
  have h2 : ∀ x, KaehlerDifferential.map R A D D (KaehlerDifferential.mapBaseChange R B D x) =
      KaehlerDifferential.tensorKaehlerEquiv R A B D x := fun x =>
    LinearMap.congr_fun (TauCeti.map_comp_mapBaseChange_eq_tensorKaehlerEquiv R B D A) x
  have hex := KaehlerDifferential.exact_mapBaseChange_map R B D
  refine bijective_add_of_split (KaehlerDifferential.mapBaseChange R A D).toAddMonoidHom
    (KaehlerDifferential.mapBaseChange R B D).toAddMonoidHom
    (KaehlerDifferential.map R B D D).toAddMonoidHom
    (KaehlerDifferential.map R A D D).toAddMonoidHom ?_ ?_ ?_ ?_
  · exact (funext h1 : (fun x => KaehlerDifferential.map R B D D
      (KaehlerDifferential.mapBaseChange R A D x)) = _) ▸
        (KaehlerDifferential.tensorKaehlerEquiv R B A D).bijective
  · exact (funext h2 : (fun x => KaehlerDifferential.map R A D D
      (KaehlerDifferential.mapBaseChange R B D x)) = _) ▸
        (KaehlerDifferential.tensorKaehlerEquiv R A B D).injective
  · exact fun y hy => (hex y).1 hy
  · exact fun n => (hex _).2 ⟨n, rfl⟩

/-- A map out of a direct sum is bijective if, through identifications of the summands and of the
target, it is the sum of two maps that together are bijective. -/
theorem bijective_of_direct_sum {M N P Q M' N' P' : Type*} [AddCommGroup M] [AddCommGroup N]
    [AddCommGroup P] [AddCommGroup Q] [AddCommGroup M'] [AddCommGroup N'] [AddCommGroup P']
    (Φ : Q →+ P') (i₁ : M' →+ Q) (i₂ : N' →+ Q) (π₁ : Q →+ M') (π₂ : Q →+ N')
    (h : ∀ ω, i₁ (π₁ ω) + i₂ (π₂ ω) = ω) (h₁₁ : ∀ a, π₁ (i₁ a) = a) (h₂₁ : ∀ b, π₁ (i₂ b) = 0)
    (h₁₂ : ∀ a, π₂ (i₁ a) = 0) (h₂₂ : ∀ b, π₂ (i₂ b) = b) (e₁ : M ≃+ M') (e₂ : N ≃+ N')
    (e₃ : P ≃+ P') (f : M →+ P) (g : N →+ P) (hf : ∀ m, Φ (i₁ (e₁ m)) = e₃ (f m))
    (hg : ∀ n, Φ (i₂ (e₂ n)) = e₃ (g n))
    (hfg : Function.Bijective fun x : M × N => f x.1 + g x.2) : Function.Bijective Φ := by
  have key : ∀ m n, Φ (i₁ (e₁ m) + i₂ (e₂ n)) = e₃ (f m + g n) := fun m n => by
    rw [map_add, map_add, hf, hg]
  constructor
  · intro ω ω' hω
    have h1 : ∀ ω, Φ ω = e₃ (f (e₁.symm (π₁ ω)) + g (e₂.symm (π₂ ω))) := fun ω => by
      rw [← key, AddEquiv.apply_symm_apply, AddEquiv.apply_symm_apply, h]
    rw [h1, h1] at hω
    have h2 := hfg.1 (a₁ := (e₁.symm (π₁ ω), e₂.symm (π₂ ω)))
      (a₂ := (e₁.symm (π₁ ω'), e₂.symm (π₂ ω'))) (e₃.injective hω)
    rw [← h ω, ← h ω', e₁.symm.injective (congrArg Prod.fst h2),
      e₂.symm.injective (congrArg Prod.snd h2)]
  · intro y
    obtain ⟨⟨m, n⟩, hmn⟩ := hfg.2 (e₃.symm y)
    refine ⟨i₁ (e₁ m) + i₂ (e₂ n), ?_⟩
    rw [key, show f m + g n = e₃.symm y from hmn, AddEquiv.apply_symm_apply]

end HodgeAtoms
