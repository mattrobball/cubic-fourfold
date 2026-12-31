module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_finite_locally_free_module
public import Mathlib.RingTheory.Ideal.Cotangent
public import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.TensorProduct.Tower
import StacksFrontier.Algebra.Homology.FibreEulerCharacteristicFiniteProjective
public import Mathlib.RingTheory.Spectrum.Prime.FreeLocus
public import TauCeti.AlgebraicGeometry.VectorBundle.Rank
import TauCeti.LinearAlgebra.Dual.Rank
import TauCeti.AlgebraicGeometry.VectorBundle.Stalk

public section
open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Opposite
open scoped TensorProduct
namespace HodgeAtoms.Stack

variable {R B D L : Type} [CommRing R] [Field L]
  [AddCommGroup B] [Module R B] [Module.Finite R B] [Module.Projective R B]
  [AddCommGroup D] [Module R D] [Module.Finite R D] [Module.Projective R D]

theorem coneSpecialization_excessFunctional (f : R →+* L) (v : B →ₗ[R] D)
    (bad : ∀ p : PrimeSpectrum R, Module.rankAtStalk B p < Module.rankAtStalk D p) :
    ∃ φ : D →ₛₗ[f] L, (∀ x, φ (v x) = 0) ∧ ∃ z, φ z ≠ 0 := by
  let := f.toAlgebra
  let V := v.baseChange L
  have hlt : Module.finrank L (L ⊗[R] B) < Module.finrank L (L ⊗[R] D) := by
    rw [Stacks.Module.finrank_tensorProduct_eq_rankAtStalk_ker B,
      Stacks.Module.finrank_tensorProduct_eq_rankAtStalk_ker D]
    exact bad _
  obtain ⟨z,hz⟩ : ∃ z, z ∉ LinearMap.range V := by
    by_contra! h
    exact (not_lt_of_ge (LinearMap.finrank_le_finrank_of_surjective
      (show Function.Surjective V from fun z => h z))) hlt
  obtain ⟨l,hl,hzero⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hz (by infer_instance)
  let φ : D →ₛₗ[f] L :=
    { toFun := fun d => l ((1 : L) ⊗ₜ[R] d)
      map_add' := by intros; rw [TensorProduct.tmul_add, map_add]
      map_smul' := by
        intro r x
        change l ((1 : L) ⊗ₜ[R] (r • x)) = (algebraMap R L r) • l ((1 : L) ⊗ₜ[R] x)
        rw [TensorProduct.tmul_smul, TensorProduct.smul_tmul', Algebra.smul_def r (1 : L), mul_one, ← map_smul,
          TensorProduct.smul_tmul', smul_eq_mul, mul_one] }
  refine ⟨φ, ?_, ?_⟩
  · intro x
    have h : l ((1 : L) ⊗ₜ[R] v x) ∈ (LinearMap.range V).map l :=
      ⟨_, ⟨(1 : L) ⊗ₜ[R] x, by simp [V]⟩, rfl⟩
    rw [hzero] at h
    exact h
  · by_contra! h
    suffices ∀ t, l t = 0 from hl (this z)
    intro t
    induction t using TensorProduct.inductionOn with
    | add x y hx hy => rw [map_add, hx, hy, add_zero]
    | tmul a d =>
      have he : l ((1 : L) ⊗ₜ[R] d) = 0 := h d
      have ha := l.map_smul a ((1 : L) ⊗ₜ[R] d)
      rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one, he, smul_zero] at ha
      exact ha

theorem coneSpecialization_excessLinear {P : Type} [CommRing P] (I : Ideal P)
    (k : (P ⧸ I) ≃+* R) (f : R →+* L)
    (bad : ∀ p : PrimeSpectrum R, Module.rankAtStalk B p < Module.rankAtStalk D p) :
    letI := Module.compHom B k.toRingHom
    letI := Module.compHom D k.toRingHom
    ∀ g : B × I.Cotangent →ₗ[P ⧸ I] D, Function.Surjective g →
      ∃ (φ : D →ₛₗ[f] L) (F : I), φ (g (0,I.toCotangent F)) ≠ 0 := by
  let := Module.compHom B k.toRingHom
  let := Module.compHom D k.toRingHom
  intro g hg
  let v : B →ₗ[R] D :=
    { toFun := fun x => g (x,0)
      map_add' := by intro x y; rw [← map_add]; simp
      map_smul' := by
        intro r x
        obtain ⟨c,rfl⟩ := k.surjective r
        have h := g.map_smul c (x,0)
        rw [Prod.smul_mk, smul_zero] at h
        exact h }
  obtain ⟨φ,hφ,z,hz⟩ := coneSpecialization_excessFunctional f v bad
  obtain ⟨⟨x,t⟩,rfl⟩ := hg z
  obtain ⟨F,rfl⟩ := I.toCotangent_surjective t
  refine ⟨φ,F,?_⟩
  have hv : φ (g (x,0)) = 0 := hφ x
  rw [show (x, I.toCotangent F) = (x,0) + (0,I.toCotangent F) by simp,
    map_add, map_add, hv, zero_add] at hz
  exact hz

set_option backward.isDefEq.respectTransparency false in
theorem coneSpecialization_excessRank {X : StackInGroupoids.{0}}
    (M : StackFiniteLocallyFreeModule X) (x : X.toSchPseudofunctor.CoGrothendieck)
    [IsAffine x.base] {r : ℕ} (hr : ∀ t, (M.pullback x).rank t = r)
    {A : Type} [AddCommGroup A] [Module Γ(x.base, ⊤) A] [Module.Finite Γ(x.base, ⊤) A]
    [Module.Projective Γ(x.base, ⊤) A]
    (j : M.carrier.val.obj (op x) ≃ₗ[Γ(x.base, ⊤)] Module.Dual Γ(x.base, ⊤) A)
    (p : PrimeSpectrum Γ(x.base, ⊤)) : Module.rankAtStalk A p = r := by
  let V := (FiniteLocallyFreeSheaf.pullback (𝟙 x.base)).obj (M.pullback x)
  let e := (PresheafOfModules.evaluation _ (op (Over.mk (𝟙 x)))).mapIso (M.pullbackIso x)
  let T := (Scheme.Modules.pullback (𝟙 x.base)).obj (M.pullback x).obj
  let l : Γ(T, ⊤) ≃ₗ[Γ(x.base, ⊤)] M.carrier.val.obj (op x) :=
    LinearEquiv.ofBijective e.inv.hom (ConcreteCategory.bijective_of_isIso e.inv)
  have hv := V.rankAtStalk_sections (isAffineOpen_top x.base) p
  unfold V at hv
  rw [FiniteLocallyFreeSheaf.pullback_obj_obj] at hv
  rw [← TauCeti.Module.rankAtStalk_dual Γ(x.base, ⊤) A,
    ← Module.rankAtStalk_eq_of_equiv (l.trans j), hv]
  exact (FiniteLocallyFreeSheaf.rank_pullback_apply _ _ _).trans (hr _)

end HodgeAtoms.Stack
