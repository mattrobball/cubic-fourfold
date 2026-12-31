module
public import Mathlib.LinearAlgebra.Basis.Prod
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_bundle_stack_splitting.section_product_fibre

public section
open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
namespace HodgeAtoms.Stack

set_option backward.isDefEq.respectTransparency false in
/-- The sum basis splits the universal polynomial combination into the
two given coordinate families, after arbitrary restriction on the big site. -/
theorem coneSpecialization_sumBasis {X : StackInGroupoids.{0}}
    (Q U : StackFiniteLocallyFreeModule X)
    (y : X.toSchPseudofunctor.CoGrothendieck) {σ δ : Type} [Fintype σ] [Fintype δ]
    (b : Module.Basis σ Γ(y.base, ⊤) (Q.carrier.val.obj (op y)))
    (c : Module.Basis δ Γ(y.base, ⊤) (U.carrier.val.obj (op y))) :
    let L := stackFiniteLocallyFree_biprod Q U
    let p := stackFiniteLocallyFree_biprod_fst Q U
    let q := stackFiniteLocallyFree_biprod_snd Q U
    ∃ a : Module.Basis (σ ⊕ δ) Γ(y.base, ⊤) (L.carrier.val.obj (op y)),
      (∀ i, p.val.app (op y) (a (.inl i)) = b i ∧ q.val.app (op y) (a (.inl i)) = 0) ∧
      (∀ i, p.val.app (op y) (a (.inr i)) = 0 ∧ q.val.app (op y) (a (.inr i)) = c i) ∧
      ∀ {x : X.toSchPseudofunctor.CoGrothendieck} (f : x ⟶ y) (r : σ ⊕ δ → Γ(x.base, ⊤)),
        let v := -(∑ i, r i • (show L.carrier.val.obj (op x) from L.carrier.val.map f.op (a i)))
        p.val.app (op x) v =
          -(∑ i, r (.inl i) • (show Q.carrier.val.obj (op x) from Q.carrier.val.map f.op (b i))) ∧
        q.val.app (op x) v =
          -(∑ i, r (.inr i) • (show U.carrier.val.obj (op x) from U.carrier.val.map f.op (c i))) := by
  intro L p q
  obtain ⟨e, hp, hq, nat, _⟩ := stackFiniteLocallyFree_biprod_sections_equiv Q U
  let F := (p.val.app (op y)).hom.prod (q.val.app (op y)).hom
  have hf : Function.Bijective F := by
    have h : ⇑F = ⇑(e (op y)) := funext fun v => Prod.ext (hp _ v).symm (hq _ v).symm
    rw [h]
    exact (e _).bijective
  let g := LinearEquiv.ofBijective F hf
  let a := (b.prod c).map g.symm
  have ha (i) : e (op y) (a i) = (b.prod c) i := by
    have he : e (op y) (a i) = g (a i) := Prod.ext (hp _ _) (hq _ _)
    rw [he, show a i = g.symm ((b.prod c) i) from Module.Basis.map_apply .., g.apply_symm_apply]
  refine ⟨a, fun i => ?_, fun i => ?_, ?_⟩
  · rw [← hp, ← hq, ha, Module.Basis.prod_apply]
    exact ⟨rfl, rfl⟩
  · rw [← hp, ← hq, ha, Module.Basis.prod_apply]
    exact ⟨rfl, rfl⟩
  · intro x f r v
    dsimp only [v, p, q, L]
    simp only [map_neg, map_sum, map_smul]
    simp only [Fintype.sum_sum_type, ← hp, ← hq, nat, ha,
      Module.Basis.prod_apply, Sum.elim_inl, Sum.elim_inr,
      Function.comp_apply, LinearMap.inl_apply, LinearMap.inr_apply, map_zero, smul_zero, Finset.sum_const_zero, zero_add, add_zero, and_self]
end HodgeAtoms.Stack
