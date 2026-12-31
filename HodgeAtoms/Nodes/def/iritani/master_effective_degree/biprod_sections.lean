module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.Modules.Sheaf
import HodgeAtoms.Nodes.«def».iritani.master_effective_degree.kaehler_pushout

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

namespace HodgeAtoms

/-- A map out of a direct sum of two sheaves of modules is bijective on the sections over an open
set if, through descriptions of the sections of the two summands and of the target, it is the sum
of two maps that together are bijective. -/
theorem bijective_biprodDesc_app {Z : Scheme.{u}} {P Q T : Z.Modules} (c₁ : P ⟶ T) (c₂ : Q ⟶ T)
    (U : Z.Opens) {M N K : Type*} [AddCommGroup M] [AddCommGroup N] [AddCommGroup K]
    (e₁ : M ≃+ Γ(P, U)) (e₂ : N ≃+ Γ(Q, U)) (e₃ : K ≃+ Γ(T, U)) (f : M →+ K) (g : N →+ K)
    (hf : ∀ m, c₁.app U (e₁ m) = e₃ (f m)) (hg : ∀ n, c₂.app U (e₂ n) = e₃ (g n))
    (hfg : Function.Bijective fun x : M × N => f x.1 + g x.2) :
    Function.Bijective ((biprod.desc c₁ c₂).app U) :=
  bijective_of_direct_sum ((biprod.desc c₁ c₂).app U).hom ((biprod.inl : P ⟶ P ⊞ Q).app U).hom
    ((biprod.inr : Q ⟶ P ⊞ Q).app U).hom ((biprod.fst : P ⊞ Q ⟶ P).app U).hom
    ((biprod.snd : P ⊞ Q ⟶ Q).app U).hom
    (fun ω => congrArg (fun φ : P ⊞ Q ⟶ P ⊞ Q => (φ.app U).hom ω) (biprod.total (X := P) (Y := Q)))
    (fun a => congrArg (fun φ : P ⟶ P => (φ.app U).hom a) (biprod.inl_fst (X := P) (Y := Q)))
    (fun b => congrArg (fun φ : Q ⟶ P => (φ.app U).hom b) (biprod.inr_fst (X := P) (Y := Q)))
    (fun a => congrArg (fun φ : P ⟶ Q => (φ.app U).hom a) (biprod.inl_snd (X := P) (Y := Q)))
    (fun b => congrArg (fun φ : Q ⟶ Q => (φ.app U).hom b) (biprod.inr_snd (X := P) (Y := Q)))
    e₁ e₂ e₃ f g
    (fun m => (congrArg (fun φ : P ⟶ T => (φ.app U).hom (e₁ m)) (biprod.inl_desc c₁ c₂)).trans
      (hf m))
    (fun n => (congrArg (fun φ : Q ⟶ T => (φ.app U).hom (e₂ n)) (biprod.inr_desc c₁ c₂)).trans
      (hg n)) hfg

end HodgeAtoms
