module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Category.Ring.Basic
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic
public import Mathlib.RingTheory.IsTensorProduct
import StacksFrontier.CategoryTheory.Sites.Point.CommRingPushout

public noncomputable section
open CategoryTheory
open scoped TensorProduct
namespace HodgeAtoms

set_option backward.isDefEq.respectTransparency false in
/-- When a chart restriction exhibits extension of scalars, an identification of its source with an algebra identifies the target with the corresponding pushout ring as a module, carrying pulled sections to the ring map. -/
theorem framePushoutSectionEquiv
    {R B A P : CommRingCat.{0}} {f : R ⟶ B} {g : R ⟶ A} {h : B ⟶ P} {k : A ⟶ P}
    (H : IsPushout f g h k)
    {M N : Type 1} [AddCommGroup M] [AddCommGroup N] [Module R M] [Module B N]
    (p : M → N) (pa : ∀ x y, p (x + y) = p x + p y)
    (ps : ∀ (r : R) x, p (r • x) = f.hom r • p x)
    (pu : ∀ (Q : Type 1) [AddCommGroup Q] [Module B Q] (l : M → Q),
      (∀ x y, l (x + y) = l x + l y) → (∀ (r : R) x, l (r • x) = f.hom r • l x) →
      ∃! l' : N → Q, (∀ x y, l' (x + y) = l' x + l' y) ∧
      (∀ (b : B) y, l' (b • y) = b • l' y) ∧ ∀ x, l' (p x) = l x)
    (E : M ≃+ A) (hs : ∀ (r : R) x, E (r • x) = g.hom r * E x) :
    ∃ e : N ≃+ P, (∀ (b : B) y, e (b • y) = h.hom b * e y) ∧
      ∀ x, e (p x) = k.hom (E x) := by
  let _ : Algebra R B := f.hom.toAlgebra
  let _ : Algebra R A := g.hom.toAlgebra
  let _ : Module R N := Module.compHom N f.hom
  have : IsScalarTower R B N := ⟨fun r b x => by
    change (f.hom r * b) • x = f.hom r • b • x
    rw [mul_smul]⟩
  let e : M ≃ₗ[R] A := { E with map_smul' := hs }
  let q : M →ₗ[R] N := { toFun := p, map_add' := pa, map_smul' := ps }
  let t := q.comp e.symm.toLinearMap
  have ht : IsBaseChange B t := by
    apply IsBaseChange.of_lift_unique
    intro Q _ _ _ _ l
    let _ : AddCommGroup Q := Module.addCommMonoidToAddCommGroup B
    obtain ⟨l',⟨ha,hb,hp⟩,hu⟩ := pu Q (fun x => l (e x))
      (fun x y => by rw [map_add,map_add]) (fun r x => by
        rw [map_smul,map_smul]
        exact (IsScalarTower.algebraMap_smul B r _).symm)
    let m : N →ₗ[B] Q := { toFun := l', map_add' := ha, map_smul' := hb }
    refine ⟨m,?_,?_⟩
    · ext x
      change l' (p (e.symm x)) = l x
      rw [hp,e.apply_symm_apply]
    · intro n hn
      have hn' (x : M) : n (p x) = l (e x) := by
        have h₀ := LinearMap.congr_fun hn (e x)
        change n (p (e.symm (e x))) = l (e x) at h₀
        rwa [e.symm_apply_apply] at h₀
      have eq := hu (fun x => n x) ⟨map_add n,map_smul n,hn'⟩
      exact LinearMap.ext (fun x => congrFun eq x)
  obtain ⟨a,ha⟩ := Stacks.Sites.CommRingPushout.exists_ringEquiv_tensorProduct_of_isPushout H
  refine ⟨ht.equiv.symm.toAddEquiv.trans a.toAddEquiv,?_,?_⟩
  · intro b y
    change a (ht.equiv.symm (b • y)) = h.hom b * a (ht.equiv.symm y)
    rw [map_smul]
    suffices ∀ w : B ⊗[R] A, a (b • w) = h.hom b * a w from this _
    intro w
    refine TensorProduct.inductionOn w ?_ ?_
    · intro c x
      rw [TensorProduct.smul_tmul',ha,ha]
      change h.hom (b * c) * _ = _
      rw [map_mul,mul_assoc]
    · intro x z hx hz
      rw [smul_add,map_add,map_add,hx,hz,mul_add]
  · intro x
    have hy : ht.equiv (1 ⊗ₜ[R] e x) = p x := by
      rw [IsBaseChange.equiv_tmul,one_smul]
      change p (e.symm (e x)) = p x
      rw [e.symm_apply_apply]
    change a (ht.equiv.symm (p x)) = k.hom (e x)
    rw [← hy,ht.equiv.symm_apply_apply,ha,map_one,one_mul]

end HodgeAtoms
