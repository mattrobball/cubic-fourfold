module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.quotient_completion_lift
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.quotient_completion_lift_public.algCatEqTransportLinearMap
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.quotient_completion_lift_public.liftQuotientCompletionMap

public section

namespace HodgeAtoms

/-- The quotient-completion lift of a filtration-preserving involution is an involution. -/
@[blueprint "lift_quotient_completion_map_involutive"]
theorem liftQuotientCompletionMap_involutive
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
    (hff : f.comp f = LinearMap.id) :
    Function.Involutive (liftQuotientCompletionMap qdata hK_eq f hf_grad hf_J) := by
  classical
  let fr (w : ℤ) := f.restrict (hf_grad w)
  let hf (w : ℤ) : ∀ n, ∃ m, K w m ≤ (K w n).comap (fr w) := fun n =>
    ⟨n, fun x hx => by
      rw [hK_eq w n] at hx ⊢
      exact hf_J n x.1 hx⟩
  let L (w : ℤ) :=
    TauCeti.ModuleTower.limQuotientsMap
      (qdata.kernel_antitone w) (qdata.kernel_antitone w) (fr w) (hf w)
  have hL (w : ℤ) : (L w).comp (L w) = LinearMap.id := by
    have hfr : (fr w).comp (fr w) = LinearMap.id := by
      ext x
      exact congrArg (fun g : P →ₗ[R] P => g x.1) hff
    let hgf : ∀ n, ∃ m, K w m ≤ (K w n).comap ((fr w).comp (fr w)) := fun n =>
      ⟨n, by intro x hx; simpa [hfr] using hx⟩
    let hid : ∀ n, ∃ m, K w m ≤ (K w n).comap (LinearMap.id : G w →ₗ[R] G w) := fun n =>
      ⟨n, by intro x hx; exact hx⟩
    have hcomp :
        TauCeti.ModuleTower.limQuotientsMap
          (qdata.kernel_antitone w) (qdata.kernel_antitone w)
          ((fr w).comp (fr w)) hgf = (L w).comp (L w) := by
      exact TauCeti.ModuleTower.limQuotientsMap_comp
        (hJ := qdata.kernel_antitone w) (hJ' := qdata.kernel_antitone w)
        (f := fr w) (hf := hf w)
        (hJ'' := qdata.kernel_antitone w) (g := fr w) (hg := hf w) (hgf := hgf)
    have hmap_id := TauCeti.ModuleTower.limQuotientsMap.congr_simp
      (qdata.kernel_antitone w) (qdata.kernel_antitone w)
      ((fr w).comp (fr w)) LinearMap.id hfr hgf
    calc
      (L w).comp (L w) =
          TauCeti.ModuleTower.limQuotientsMap
            (qdata.kernel_antitone w) (qdata.kernel_antitone w)
            ((fr w).comp (fr w)) hgf := hcomp.symm
      _ =
          TauCeti.ModuleTower.limQuotientsMap
            (qdata.kernel_antitone w) (qdata.kernel_antitone w)
            (LinearMap.id : G w →ₗ[R] G w) hid := by simpa using hmap_id
      _ = LinearMap.id :=
        TauCeti.ModuleTower.limQuotientsMap_id (qdata.kernel_antitone w) hid
  have hLift : Function.Involutive (liftQuotientCompletionMap qdata hK_eq f hf_grad hf_J) := by
    intro x
    let xDS : DirectSum ℤ (fun w => ↥((qdata.quotientTower w).lim)) := x
    change (DirectSum.lmap L (DirectSum.lmap L xDS)) = xDS
    apply DirectSum.ext
    intro w
    simp only [DirectSum.lmap_apply]
    exact congrArg (fun g => g (xDS w)) (hL w)
  exact hLift

/-- Conjugating the lifted map across an equality of algebra objects preserves its
involutivity. -/
theorem liftQuotientCompletionMap_conjugate_involutive
    {R : Type*} [CommRing R] {P : Type*} [Ring P] [Algebra R P]
    {G : ℤ → Submodule R P}
    {K : ∀ w : ℤ, ℕ → Submodule R (G w)} {J : ℕ → Ideal P}
    {alg_mem : ∀ a : R, algebraMap R P a ∈ G 0}
    {hmul : ∀ a b (x : G a) (y : G b), (x : P) * (y : P) ∈ G (a + b)}
    (qdata : QuotientComponentProductData G K J alg_mem hmul)
    (hK_eq : ∀ w n, K w n = ((J n).restrictScalars R).comap (G w).subtype)
    {A : AlgCat R} (hA : A = degreewiseBulkCoordinateCompletion qdata)
    (f : P →ₗ[R] P)
    (hf_grad : ∀ w x, x ∈ G w → f x ∈ G w)
    (hf_J : ∀ n x, x ∈ J n → f x ∈ J n)
    (hff : f.comp f = LinearMap.id) :
    Function.Involutive
      (algCatEqTransportLinearMap hA
        (liftQuotientCompletionMap qdata hK_eq f hf_grad hf_J)) := by
  exact algCatEqTransportLinearMap_involutive hA
    (liftQuotientCompletionMap qdata hK_eq f hf_grad hf_J)
    (liftQuotientCompletionMap_involutive qdata hK_eq f hf_grad hf_J hff)

end HodgeAtoms
