module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.LinearAlgebra.Basis.Prod
public import Mathlib.Algebra.Exact.Basic
public import HodgeAtoms.Nodes.def.locally_free_section_zero_substack.stack_tautological_line_subbundle.stackFiniteLocallyFree_pullback.api
import HodgeAtoms.Nodes.Concepts.prestable_marked_cotangent_representation.unique
import StacksFrontier.AlgebraicGeometry.Stacks.Quasicoherent.BigSiteColimits.AffineGeneratedRelations
public section

namespace HodgeAtoms

theorem coneSpecialization_splitBasis
    {R U A Q : Type*} [CommRing R] [AddCommGroup U] [Module R U]
    [AddCommGroup A] [Module R A] [AddCommGroup Q] [Module R Q]
    {σ δ : Type*} (j : U →ₗ[R] A) (p : A →ₗ[R] Q)
    (hj : Function.Injective j) (hp : Function.Surjective p)
    (he : Function.Exact j p)
    (b : Module.Basis σ R Q) (c : Module.Basis δ R U) :
    ∃ a : Module.Basis (σ ⊕ δ) R A,
      (∀ i, p (a (.inl i)) = b i) ∧ (∀ i, a (.inr i) = j (c i)) := by
  classical
  choose l hl using fun i => hp (b i)
  have hs : p.comp (b.constr R l) = LinearMap.id := by
    apply b.ext
    intro i
    rw [LinearMap.comp_apply, Module.Basis.constr_basis, hl, LinearMap.id_apply]
  have hh : ∃ l : Q →ₗ[R] A, p.comp l = LinearMap.id := ⟨_, hs⟩
  obtain ⟨e, h₁, h₂⟩ := ((he.split_tfae hj hp).out 1 3).mp hh
  refine ⟨(b.prod c).map ((LinearEquiv.prodComm R Q U).trans e.symm), ?_, ?_⟩
  · intro i
    rw [h₂, Module.Basis.map_apply, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
      LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply]
    exact Module.Basis.prod_apply_inl_fst b c i
  · intro i
    rw [h₁, Module.Basis.map_apply, LinearEquiv.trans_apply, LinearMap.comp_apply,
      LinearEquiv.coe_toLinearMap, Module.Basis.prod_apply]
    rfl

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack Opposite
open Pseudofunctor.CoGrothendieck (map)
open scoped Pseudofunctor.StrongTrans

set_option backward.isDefEq.respectTransparency false in
@[blueprint "HodgeAtoms.coneSpecialization_dualFrame"]
theorem coneSpecialization_dualFrame
    {W M : StackInGroupoids.{0}} (w : StackInGroupoids.Hom W M)
    (B : StackFiniteLocallyFreeModule M) (U A : StackFiniteLocallyFreeModule W)
    (j : U.carrier ⟶ A.carrier) (p : A.carrier ⟶ (stackFiniteLocallyFree_pullback w B).carrier)
    (h : j ≫ p = 0) (hk : Nonempty (Limits.IsLimit (Limits.KernelFork.ofι j h)))
    (hp : ∀ y : W.toSchPseudofunctor.CoGrothendieck, IsAffine y.base →
      Function.Surjective (p.val.app (op y)))
    {x : M.toSchPseudofunctor.CoGrothendieck} {y : W.toSchPseudofunctor.CoGrothendieck}
    (φ : (map w).obj y ⟶ x) [IsAffine x.base] [IsAffine y.base]
    {σ δ : Type*} (b : Module.Basis σ Γ(x.base, ⊤) (B.carrier.val.obj (op x)))
    (c : Module.Basis δ Γ(y.base, ⊤) (U.carrier.val.obj (op y))) :
    let q := p.val ≫ eqToHom (stackFiniteLocallyFree_pullback_carrier_val w B)
    ∃ a : Module.Basis (σ ⊕ δ) Γ(y.base, ⊤) (A.carrier.val.obj (op y)),
      (∀ i, q.app (op y) (a (.inl i)) = B.carrier.val.map φ.op (b i)) ∧
      (∀ i, a (.inr i) = j.val.app (op y) (c i)) ∧
      ∀ {z : W.toSchPseudofunctor.CoGrothendieck} (t : z ⟶ y),
        (∀ i, q.app (op z) (A.carrier.val.map t.op (a (.inl i))) =
          B.carrier.val.map ((map w).map t ≫ φ).op (b i)) ∧
        (∀ i, A.carrier.val.map t.op (a (.inr i)) = j.val.app (op z) (U.carrier.val.map t.op (c i))) := by
  intro q
  have : IsAffine ((map w).obj y).base := inferInstanceAs (IsAffine y.base)
  obtain ⟨b',hb⟩ := stackFiniteLocallyFree_affineBasis B φ b
  let e := (eqToHom (stackFiniteLocallyFree_pullback_carrier_val w B)).app (op y)
  have : IsIso e := by
    dsimp [e]
    exact inferInstanceAs (IsIso (𝟙 ((stackFiniteLocallyFree_pullback w B).carrier.val.obj (op y))))
  have hj := Stacks.SheafOfModules.injective_val_app_of_isLimit_kernelFork hk.some (op y)
  have hq : Function.Surjective (q.app (op y)) := by
    exact ((ModuleCat.epi_iff_surjective e).mp inferInstance).comp (hp y inferInstance)
  have he : Function.Exact (j.val.app (op y)).hom (q.app (op y)).hom := by
    intro v
    have hi := (ModuleCat.mono_iff_injective e).mp inferInstance
    constructor
    · intro hv
      apply Stacks.SheafOfModules.mem_range_val_app_of_isLimit_kernelFork hk.some (op y)
      apply hi
      rw [map_zero]
      exact hv
    · rintro ⟨u,rfl⟩
      have hz : p.val.app (op y) (j.val.app (op y) u) = 0 := by
        have hh := congrArg (fun m => (SheafOfModules.Hom.val m).app (op y) u) h
        exact hh
      change e (p.val.app (op y) (j.val.app (op y) u)) = 0
      rw [hz, map_zero]
  obtain ⟨a,ha,hc⟩ := coneSpecialization_splitBasis (R := Γ(y.base, ⊤))
    (j.val.app (op y)).hom (q.app (op y)).hom hj hq he b' c
  have hleft : ∀ i, q.app (op y) (a (.inl i)) = B.carrier.val.map φ.op (b i) :=
    fun i => (ha i).trans (hb i)
  refine ⟨a,hleft,hc,?_⟩
  intro z t
  constructor
  · intro i
    rw [PresheafOfModules.naturality_apply, hleft, op_comp, PresheafOfModules.map_comp_apply]
    rfl
  · intro i
    rw [hc, PresheafOfModules.naturality_apply]

end HodgeAtoms
