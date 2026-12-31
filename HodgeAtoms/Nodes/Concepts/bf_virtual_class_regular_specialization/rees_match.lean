module
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.rees_ext
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.rees_fixed

public section
namespace HodgeAtoms.Stack
open HodgeAtoms.doubleExtRees

/-- A vertical correction on the second centre suffices to match both
points, since the first ideal is extended from the first chart. -/
theorem regularSpecialization_reesMatch {R S H F : Type}
    [CommRing R] [CommRing S] [CommRing H] [CommRing F]
    (I C : Ideal R) (J B : Ideal S) (M L : Ideal H)
    (f : R →+* H) (g : S →+* H) (hf : I.map f = M) (hg : J.map g = M)
    (hl : B ≤ L.comap g)
    (φ : doubleExtRees I C →+* doubleExtRees M L)
    (ψ : doubleExtRees J B →+* doubleExtRees M L)
    (hu : φ (u I C) = ψ (u J B)) (hv : φ (v I C) = ψ (v J B))
    (hφ : ∀ a d, (φ a).val.coeff d = f (a.val.coeff d))
    (hψ : ∀ a d, (ψ a).val.coeff d = g (a.val.coeff d))
    (t : doubleExtRees I C →+* F) (s : doubleExtRees J B →+* F)
    (eu : t (u I C) = s (u J B)) (ev : t (v I C) = s (v J B))
    (y : H →+* F) (x : doubleExtRees M L →+* F)
    (hx : x.comp φ = t) (hy : x.comp (algebraMap H _) = y)
    (corr : ∀ D : H →+ F, (∀ a r, r ∈ L → D (a*r) = y a * D r) →
      (∀ a ∈ C, D (f a) = 0) →
      ∃ w : doubleExtRees M L →+* F, w.comp φ = t ∧ w.comp (algebraMap H _) = y ∧
        ∀ r ∈ L, ∀ z : doubleExtRees M L,
          z.val = AddMonoidAlgebra.single (0,1) r → w z - x z = D r)
    (hs : s.comp (algebraMap S _) = y.comp g)
    (hi : ∀ r ∈ J, ∀ z : doubleExtRees J B,
      z.val = AddMonoidAlgebra.single (1,0) r → x (ψ z) = s z)
    (D : H →+ F) (dL : ∀ a r, r ∈ L → D (a*r) = y a * D r)
    (dc : ∀ a ∈ C, D (f a) = 0)
    (db : ∀ r ∈ B, ∀ z : doubleExtRees J B,
      z.val = AddMonoidAlgebra.single (0,1) r → s z - x (ψ z) = D (g r)) :
    ∃ w : doubleExtRees M L →+* F, w.comp φ = t ∧ w.comp ψ = s := by
  obtain ⟨w, hw, he, hd⟩ := corr D dL dc
  have monoψ (z : doubleExtRees J B) (d : ℤ × ℤ) (r : S)
      (h : z.val = AddMonoidAlgebra.single d r) :
      (ψ z).val = AddMonoidAlgebra.single d (g r) := by
    ext i
    rw [hψ, h]
    by_cases e : d = i <;> simp [AddMonoidAlgebra.coeff_single, e]
  refine ⟨w, hw, regularSpecialization_reesExt J B _ _ ?_ ?_ ?_ ?_ ?_⟩
  · rw [hs]
    apply RingHom.ext
    intro a
    have ea : ψ (algebraMap S _ a) = algebraMap H _ (g a) :=
      Subtype.ext (monoψ _ 0 a rfl)
    rw [RingHom.comp_apply, RingHom.comp_apply, ea]
    exact DFunLike.congr_fun he _
  · rw [RingHom.comp_apply, ← hu, ← eu]
    exact DFunLike.congr_fun hw _
  · rw [RingHom.comp_apply, ← hv, ← ev]
    exact DFunLike.congr_fun hw _
  · intro r hr z hz
    have hm : g r ∈ M := hg ▸ Ideal.mem_map_of_mem g hr
    exact (regularSpecialization_reesFixed I C M L f hf φ hφ w x
      (he.trans hy.symm) (hw.trans hx.symm) _ hm _ (monoψ z _ _ hz)).trans (hi r hr z hz)
  · intro r hr z hz
    exact sub_left_inj.mp ((hd (g r) (hl hr) _ (monoψ z _ _ hz)).trans (db r hr z hz).symm)

end HodgeAtoms.Stack
