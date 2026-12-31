module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.def.chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.field_values
import HodgeAtoms.Nodes.def.chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.affine_hom
import HodgeAtoms.Nodes.def.chow.virtual_localization.moving_pullback_cone_comparison.obstruction_bundle_summand.etale_dual.carrier_pairing
import HodgeAtoms.Nodes.def.chow.virtual_localization.descended_moving_bundle.vertical_value
import TauCeti.AlgebraicGeometry.Modules.Pullback.BaseChange

public section
open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Opposite MonoidalCategory
open scoped Classical Pseudofunctor.StrongTrans TensorProduct
namespace HodgeAtoms.Stack

set_option backward.isDefEq.respectTransparency false in
theorem coneSpecialization_innerSpan {F : StackInGroupoids.{0}}
    (N : StackFiniteLocallyFreeModule F)
    {z t : F.toSchPseudofunctor.CoGrothendieck} [IsAffine z.base] [IsAffine t.base]
    (l : z ⟶ t) {m : ℕ}
    (b : Module.Basis (Fin m) Γ(t.base, ⊤) (N.carrier.val.obj (op t)))
    (θ : Fin m → Γ((N.pullback t).dual.obj, ⊤))
    (hθ : ∀ i h,
        let s := ((Scheme.Modules.pullbackId t.base).hom.app (N.pullback t).obj).app ⊤
            ((N.pullbackIso t).hom.app (op (Over.mk (𝟙 t))) (b h))
        (verticalEvaluation (N.pullback t) s).app ⊤ (θ i) =
                if i = h then (1 : Γ(t.base, ⊤)) else 0) :
    Submodule.span Γ(z.base, ⊤) (Set.range (fun i =>
      (dualPullbackIsoOfIso l.base _ _ (stackFiniteLocallyFree_trans N l)).hom.app ⊤
        (l.base.pullbackSections (N.pullback t).dual.obj ⊤ (θ i)))) = ⊤ := by
  let V := N.pullback t
  obtain ⟨τ, hτ, ha, hs, _⟩ := exists_carrier_section_hom_equiv_eval N
  let e : N.carrier.val.obj (op t) ≃ₗ[Γ(t.base, ⊤)] Γ(V.obj, ⊤) :=
    { (τ t).trans V.obj.unitHomEquivTop with
      map_add' := ha t
      map_smul' := hs t }
  let B := b.map e
  have hd (i j : Fin m) : (verticalEvaluation V (B j)).app ⊤ (θ i) =
      if i = j then (1 : Γ(t.base, ⊤)) else 0 := by
    change (verticalEvaluation V (V.obj.unitHomEquivTop (τ t (b j)))).app ⊤ _ = _
    rw [hτ, Equiv.apply_symm_apply]
    exact hθ i j
  have expand (x : Γ(V.dual.obj, ⊤)) :
      x = ∑ i, (show Γ(t.base, ⊤) from (verticalEvaluation V (B i)).app ⊤ x) • θ i := by
    obtain ⟨q,hq⟩ := coneSpecialization_affineHom V.obj (𝟙_ t.base.Modules)
    apply V.dual.obj.unitHomEquivTop.symm.injective
    apply MonoidalClosed.uncurry_injective (A := V.obj) (X := 𝟙_ t.base.Modules)
    apply (cancel_epi (ρ_ V.obj).inv).mp
    apply q.injective
    apply B.ext
    intro j
    rw [hq, hq, ← verticalEvaluation_apply, ← verticalEvaluation_apply, map_sum]
    simp only [Scheme.Modules.Hom.app_smul, hd, smul_ite, smul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    exact (mul_one (show Γ(t.base, ⊤) from (verticalEvaluation V (B j)).app ⊤ x)).symm
  let p := dualPullbackIsoOfIso l.base _ _ (stackFiniteLocallyFree_trans N l)
  let u := l.base.pullbackSections V.dual.obj ⊤
  let D := Submodule.span Γ(z.base, ⊤) (Set.range fun i => p.hom.app ⊤ (u (θ i)))
  have mem (x : Γ(V.dual.obj, ⊤)) : p.hom.app ⊤ (u x) ∈ D := by
    rw [expand x, map_sum, map_sum]
    apply Submodule.sum_mem
    intro i _
    rw [map_smulₛₗ]
    change p.hom.app ⊤ (l.base.appTop _ •
      (show Γ((Scheme.Modules.pullback l.base).obj V.dual.obj, ⊤) from u (θ i))) ∈ D
    rw [Scheme.Modules.Hom.app_smul]
    exact D.smul_mem _ (Submodule.subset_span (Set.mem_range_self i))
  refine eq_top_iff.mpr fun y _ => ?_
  have hy : p.hom.app ⊤ (p.inv.app ⊤ y) = y := by
    change (p.inv ≫ p.hom).app ⊤ y = y
    rw [p.inv_hom_id]
    rfl
  rw [← hy]
  let : Algebra Γ(t.base, ⊤) Γ(z.base, ⊤) := l.base.appTop.hom.toAlgebra
  let r := l.base.pullbackSectionsEquiv V.dual.obj (isAffineOpen_top t.base)
    (show IsAffineOpen (l.base ⁻¹ᵁ ⊤) from isAffineOpen_top z.base)
  obtain ⟨x,hx⟩ := r.surjective (p.inv.app ⊤ y)
  rw [← hx]
  change p.hom.app ⊤ (r x) ∈ D
  change Γ(z.base, ⊤) ⊗[Γ(t.base, ⊤)] Γ(V.dual.obj, ⊤) at x
  clear hx
  induction x using TensorProduct.inductionOn with
  | add _ _ ih jh => rw [map_add, map_add]; exact D.add_mem ih jh
  | tmul a x =>
    have h : a ⊗ₜ[Γ(t.base, ⊤)] x = a • ((1 : Γ(z.base, ⊤)) ⊗ₜ[Γ(t.base, ⊤)] x) := by
      rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    have he : r (a ⊗ₜ[Γ(t.base, ⊤)] x) = a •
        (show Γ((Scheme.Modules.pullback l.base).obj V.dual.obj, ⊤) from u x) := by
      rw [h]
      exact (r.map_smul a _).trans (congrArg (fun v : Γ((Scheme.Modules.pullback l.base).obj V.dual.obj, ⊤) => a • v)
        (l.base.pullbackSectionsEquiv_one_tmul V.dual.obj (isAffineOpen_top t.base)
          (show IsAffineOpen (l.base ⁻¹ᵁ ⊤) from isAffineOpen_top z.base) x))
    rw [he, Scheme.Modules.Hom.app_smul]
    exact D.smul_mem a (mem x)

end HodgeAtoms.Stack
