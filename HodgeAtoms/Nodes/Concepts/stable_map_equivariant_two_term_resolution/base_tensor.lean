module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Category.ModuleCat.Basic
public import Mathlib.RingTheory.IsTensorProduct

public noncomputable section
open CategoryTheory TensorProduct
namespace HodgeAtoms
universe v

/-- A map on a tensor product is bijective when, after additive identifications,
it sends pure tensors to scalar multiples of a universal semilinear map. -/
theorem bijectiveOfExtensionTensor {R S M P A N : Type v} [CommRing R] [CommRing S]
    [AddCommGroup M] [Module R M] [AddCommGroup P] [Module S P]
    [AddCommGroup A] [Module R A] [AddCommGroup N]
    (c : R →+* S) (j : M → P)
    (hjadd : ∀ x y, j (x + y) = j x + j y) (hjsmul : ∀ (r : R) (x : M), j (r • x) = c r • j x)
    (h : ∀ (Q : ModuleCat.{v} S) (g : M → Q), (∀ x y, g (x + y) = g x + g y) →
      (∀ (r : R) (x : M), g (r • x) = c r • g x) →
        ∃! g' : ModuleCat.of S P ⟶ Q, ∀ m, g'.hom (j m) = g m)
    (e : A ≃+ S) (he : ∀ (r : R) a, e (r • a) = c r * e a) (v : N ≃+ P)
    (m : A ⊗[R] M → N) (hm : ∀ x y, m (x + y) = m x + m y)
    (ht : ∀ a x, v (m (a ⊗ₜ[R] x)) = e a • j x) :
    Function.Bijective m := by
  let _ : Algebra R S := c.toAlgebra
  let _ : Module R P := Module.compHom P c
  have : IsScalarTower R S P := ⟨fun r s p => mul_smul (c r) s p⟩
  let jl : M →ₗ[R] P := { toFun := j, map_add' := hjadd, map_smul' := hjsmul }
  have hB : IsBaseChange S jl := by
    refine IsBaseChange.of_lift_unique jl fun Q _ _ _ _ g => ?_
    let _ : AddCommGroup Q := Module.addCommMonoidToAddCommGroup S
    obtain ⟨g', h1, h2⟩ := h (ModuleCat.of S Q) g g.map_add (fun r x =>
      (g.map_smul r x).trans (algebraMap_smul S r (g x)).symm)
    refine ⟨g'.hom, LinearMap.ext h1, fun g'' h'' => ?_⟩
    have h3 := h2 (ModuleCat.ofHom g'') fun m => LinearMap.congr_fun h'' m
    exact congrArg ModuleCat.Hom.hom h3
  let l : A ≃ₗ[R] S := { e with map_smul' := fun r a => (he r a).trans (Algebra.smul_def r (e a)).symm }
  let t := TensorProduct.congr l (LinearEquiv.refl R M)
  have eq : v ∘ m = hB.equiv ∘ t := by
    funext z
    simp only [Function.comp_apply]
    induction z using TensorProduct.inductionOn with
    | tmul a x => rw [ht, show t (a ⊗ₜ[R] x) = (e a) ⊗ₜ[R] x from rfl, hB.equiv_tmul]; rfl
    | add x y hx hy => rw [hm, map_add, hx, hy, map_add, map_add]
  apply (v.bijective.of_comp_iff' m).mp
  rw [eq]
  exact hB.equiv.bijective.comp t.bijective

end HodgeAtoms
