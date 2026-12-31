module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.GroupTheory.QuotientGroup.Basic

public section

namespace HodgeAtoms

/-- Existence of an additive homomorphism to `B ⧸ F.ker` lifting `Ψ` through `F`,
given preimages of the generators of `S` under `F`. -/
@[blueprint "additive_extension_through_kernel_quotient"]
theorem exists_quotient_addMonoidHom_of_generators_range
    {H B T : Type*} [AddCommGroup H] [AddCommGroup B] [AddCommGroup T]
    (S : Set H) (F : B →+ T) (Ψ : ↥(AddSubmonoid.closure S) →+ T)
    (hgen : ∀ (β : H) (hβ : β ∈ S),
      ∃ b : B, F b = Ψ ⟨β, AddSubmonoid.subset_closure hβ⟩) :
    ∃ φ : ↥(AddSubmonoid.closure S) →+ B ⧸ F.ker,
      ∀ (a : ↥(AddSubmonoid.closure S)) (b : B), F b = Ψ a →
        φ a = QuotientAddGroup.mk' F.ker b := by
  classical
  have key : ∀ (x : H) (hx : x ∈ AddSubmonoid.closure S),
      ∃ b : B, F b = Ψ ⟨x, hx⟩ := by
    intro x hx
    induction hx using AddSubmonoid.closure_induction with
    | mem y hy => exact hgen y hy
    | zero =>
      refine ⟨0, ?_⟩
      show F 0 = Ψ (0 : ↥(AddSubmonoid.closure S))
      simp
    | add y z hy hz ihy ihz =>
      obtain ⟨by_, hby⟩ := ihy
      obtain ⟨bz, hbz⟩ := ihz
      refine ⟨by_ + bz, ?_⟩
      rw [map_add F, hby, hbz]
      show Ψ ⟨y, hy⟩ + Ψ ⟨z, hz⟩ = Ψ (⟨y, hy⟩ + ⟨z, hz⟩)
      rw [map_add]
  choose b hb using fun a : ↥(AddSubmonoid.closure S) => key a.1 a.2
  have hmk : ∀ (x y : B), F x = F y →
      QuotientAddGroup.mk' F.ker x = QuotientAddGroup.mk' F.ker y := by
    intro x y hxy
    apply QuotientAddGroup.rangeKerLift_injective F
    show (⟨F x, ⟨x, rfl⟩⟩ : ↥F.range) = ⟨F y, ⟨y, rfl⟩⟩
    exact Subtype.ext hxy
  refine ⟨{ toFun := fun a => QuotientAddGroup.mk' F.ker (b a)
            map_zero' := ?_
            map_add' := ?_ }, ?_⟩
  · have h0 : QuotientAddGroup.mk' F.ker (b 0) =
        QuotientAddGroup.mk' F.ker 0 := by
      apply hmk
      rw [map_zero F, hb 0]
      exact map_zero Ψ
    rw [h0, map_zero]
  · intro a₁ a₂
    show QuotientAddGroup.mk' F.ker (b (a₁ + a₂)) =
      QuotientAddGroup.mk' F.ker (b a₁) + QuotientAddGroup.mk' F.ker (b a₂)
    rw [← map_add (QuotientAddGroup.mk' F.ker)]
    apply hmk
    rw [map_add F, hb (a₁ + a₂), hb a₁, hb a₂]
    exact map_add Ψ a₁ a₂
  · intro a b' hb'
    show QuotientAddGroup.mk' F.ker (b a) = QuotientAddGroup.mk' F.ker b'
    apply hmk
    exact (hb a).trans hb'.symm

end HodgeAtoms
