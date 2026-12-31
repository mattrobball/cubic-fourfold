module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.pairing_extension.required_data.degreewise_completion_canonical_map
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.quotient_completion_lift_public.liftQuotientCompletionMap

public section

namespace HodgeAtoms

open scoped DirectSum

@[blueprint "lift_quotient_completion_map_extends"]
theorem liftQuotientCompletionMap_extends
    {R : Type*} [CommRing R] {P : Type*} [Ring P] [Algebra R P]
    {G : ℤ → Submodule R P}
    {K : ∀ w : ℤ, ℕ → Submodule R (G w)} {J : ℕ → Ideal P}
    {alg_mem : ∀ a : R, algebraMap R P a ∈ G 0}
    {hmul : ∀ a b (x : G a) (y : G b), (x : P) * (y : P) ∈ G (a + b)}
    (qdata : QuotientComponentProductData G K J alg_mem hmul)
    (hK_eq : ∀ w n, K w n = ((J n).restrictScalars R).comap (G w).subtype)
    (f : P →ₗ[R] P)
    (hf_grad : ∀ w x, x ∈ G w → f x ∈ G w)
    (hf_J : ∀ n x, x ∈ J n → f x ∈ J n)
    (x : P) :
    liftQuotientCompletionMap qdata hK_eq f hf_grad hf_J
        (degreewiseCompletionCanonicalMap qdata x) =
      degreewiseCompletionCanonicalMap qdata (f x) := by
  classical
  let eG : (⨁ w : ℤ, ↥(G w)) ≃ₗ[R] P :=
    LinearEquiv.ofBijective (DirectSum.coeLinearMap G) qdata.internal
  let fr (w : ℤ) : G w →ₗ[R] G w := f.restrict (hf_grad w)
  let hf (w : ℤ) : ∀ n, ∃ m, K w m ≤ (K w n).comap (fr w) := fun n =>
    ⟨n, fun y hy => by
      rw [hK_eq w n] at hy ⊢
      exact hf_J n y.1 hy⟩
  have hsingle : ∀ (w : ℤ) (g : G w),
      liftQuotientCompletionMap qdata hK_eq f hf_grad hf_J
          (degreewiseCompletionCanonicalMap qdata (g : P)) =
        degreewiseCompletionCanonicalMap qdata (f g) := by
    intro w g
    have heG : eG.symm (g : P) = DirectSum.lof R ℤ (fun u => ↥(G u)) w g := by
      apply eG.injective
      rw [eG.apply_symm_apply]
      change (g : P) = DirectSum.coeLinearMap G
        (DirectSum.lof R ℤ (fun u => ↥(G u)) w g)
      rw [DirectSum.lof_eq_of, DirectSum.coeLinearMap_of]
    let hfg : f (g : P) ∈ G w := hf_grad w g g.2
    have heGf : eG.symm (f (g : P)) =
        DirectSum.lof R ℤ (fun u => ↥(G u)) w ⟨f (g : P), hfg⟩ := by
      apply eG.injective
      rw [eG.apply_symm_apply]
      change f (g : P) = DirectSum.coeLinearMap G
        (DirectSum.lof R ℤ (fun u => ↥(G u)) w ⟨f (g : P), hfg⟩)
      rw [DirectSum.lof_eq_of, DirectSum.coeLinearMap_of]
    change DirectSum.lmap
        (fun u => TauCeti.ModuleTower.limQuotientsMap
          (qdata.kernel_antitone u) (qdata.kernel_antitone u)
          (fr u) (hf u))
        (DirectSum.lmap
          (fun u => TauCeti.ModuleTower.toLimQuotients (K u)
            (qdata.kernel_antitone u)) (eG.symm (g : P))) =
      DirectSum.lmap
        (fun u => TauCeti.ModuleTower.toLimQuotients (K u)
          (qdata.kernel_antitone u)) (eG.symm (f (g : P)))
    rw [heG, heGf, DirectSum.lof_eq_of, DirectSum.lof_eq_of,
      DirectSum.lmap_of, DirectSum.lmap_of, DirectSum.lmap_of]
    exact congrArg
      (DirectSum.of (fun u => ↥((qdata.quotientTower u).lim)) w)
      (TauCeti.ModuleTower.limQuotientsMap_toLimQuotients
        (qdata.kernel_antitone w) (qdata.kernel_antitone w)
        (fr w) (hf w) g)
  have hx : x = ∑ w ∈ (eG.symm x).support, ((eG.symm x w : G w) : P) := by
    conv_lhs => rw [← eG.apply_symm_apply x]
    change DirectSum.coeLinearMap G (eG.symm x) = _
    rw [DirectSum.coeLinearMap_eq_dfinsuppSum, DFinsupp.sum]
  conv_lhs => rw [hx]
  rw [map_sum]
  conv_rhs => rw [hx, map_sum, map_sum]
  rw [map_sum]
  refine Finset.sum_congr rfl ?_
  intro w hw
  exact hsingle w (eG.symm x w)

end HodgeAtoms
