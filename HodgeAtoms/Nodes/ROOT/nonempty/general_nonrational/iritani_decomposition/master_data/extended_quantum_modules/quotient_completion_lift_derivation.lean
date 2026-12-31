module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.bulk_coordinate_completion.degreewise_bulk_coordinate_completion.degreewise_inverse_limits
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.quotient_completion_lift_public.liftQuotientCompletionMap

public section

namespace HodgeAtoms

open scoped DirectSum

@[blueprint "lift_quotient_completion_map_derivation"]
theorem liftQuotientCompletionMap_derivation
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
    (hf_mul : ∀ x y : P, f (x * y) = f x * y + x * f y) :
    ∀ (x y : degreewiseBulkCoordinateCompletion qdata),
      liftQuotientCompletionMap qdata hK_eq f hf_grad hf_J (x * y) =
        liftQuotientCompletionMap qdata hK_eq f hf_grad hf_J x * y +
        x * liftQuotientCompletionMap qdata hK_eq f hf_grad hf_J y := by
  let fr (w : ℤ) : G w →ₗ[R] G w := f.restrict (hf_grad w)
  letI : ∀ w : ℤ, AddCommGroup ↥((qdata.quotientTower w).lim) :=
    fun _ => Module.addCommMonoidToAddCommGroup R
  letI : DirectSum.GRing (fun w => ↥((qdata.quotientTower w).lim)) :=
    qdata.sequenceGRing
  have hfr_ker : ∀ w n, K w n ≤ (K w n).comap (fr w) := by
    intro w n y hy
    rw [hK_eq w n] at hy ⊢
    exact hf_J n y.1 hy
  let hf (w : ℤ) : ∀ n, ∃ m, K w m ≤ (K w n).comap (fr w) := fun n =>
    ⟨n, fun y hy => by
      rw [hK_eq w n] at hy ⊢
      exact hf_J n y.1 hy⟩
  let L (w : ℤ) : (qdata.quotientTower w).lim →ₗ[R] (qdata.quotientTower w).lim :=
    TauCeti.ModuleTower.limQuotientsMap
      (qdata.kernel_antitone w) (qdata.kernel_antitone w) (fr w) (hf w)
  have hpair : ∀ (u v : ℤ)
      (x : (qdata.quotientTower u).lim) (y : (qdata.quotientTower v).lim),
      L (u + v) (qdata.coordinatewiseProduct u v x y) =
        qdata.coordinatewiseProduct u v (L u x) y +
        qdata.coordinatewiseProduct u v x (L v y) := by
    intro u v x y
    apply Subtype.ext
    funext n
    let ex (w : ℤ) :
        (qdata.quotientTower w).obj (Opposite.op n) ≃ₗ[R] (G w ⧸ K w n) :=
      TauCeti.ModuleTower.quotientsObjEquiv (K w) (qdata.kernel_antitone w) n
    obtain ⟨a, ha⟩ := TauCeti.ModuleTower.quotientsπ_surjective
      (K u) (qdata.kernel_antitone u) n ((qdata.quotientTower u).limπ n x)
    obtain ⟨b, hb⟩ := TauCeti.ModuleTower.quotientsπ_surjective
      (K v) (qdata.kernel_antitone v) n ((qdata.quotientTower v).limπ n y)
    have hxa : ex u (x.val n) = Submodule.Quotient.mk a := by
      rw [← TauCeti.ModuleTower.limπ_apply, ← ha]
      exact TauCeti.ModuleTower.quotientsObjEquiv_quotientsπ
        (K u) (qdata.kernel_antitone u) n a
    have hyb : ex v (y.val n) = Submodule.Quotient.mk b := by
      rw [← TauCeti.ModuleTower.limπ_apply, ← hb]
      exact TauCeti.ModuleTower.quotientsObjEquiv_quotientsπ
        (K v) (qdata.kernel_antitone v) n b
    let ab : G (u + v) :=
      ⟨(a : P) * b, hmul u v a b⟩
    have hcoord : ∀
        (x' : (qdata.quotientTower u).lim) (y' : (qdata.quotientTower v).lim),
        ex (u + v) ((qdata.coordinatewiseProduct u v x' y').val n) =
          qdata.product u v n (ex u (x'.val n)) (ex v (y'.val n)) := by
      intro x' y'
      exact (QuotientComponentProductData.degreewise_inverse_limits qdata).2.1
        u v x' y' n
    have hab : TauCeti.ModuleTower.quotientsπ (K (u + v))
        (qdata.kernel_antitone (u + v)) n ab =
          (qdata.quotientTower (u + v)).limπ n
            (qdata.coordinatewiseProduct u v x y) := by
      apply (ex (u + v)).injective
      have heab : ex (u + v)
          (TauCeti.ModuleTower.quotientsπ (K (u + v))
            (qdata.kernel_antitone (u + v)) n ab) =
          Submodule.Quotient.mk ab :=
        TauCeti.ModuleTower.quotientsObjEquiv_quotientsπ
          (K (u + v)) (qdata.kernel_antitone (u + v)) n ab
      rw [heab, TauCeti.ModuleTower.limπ_apply]
      rw [hcoord x y, hxa, hyb, qdata.product_mk]
    have hL : ∀ (w : ℤ) (z : (qdata.quotientTower w).lim) (c : G w),
        TauCeti.ModuleTower.quotientsπ (K w) (qdata.kernel_antitone w) n c =
          (qdata.quotientTower w).limπ n z →
        ex w ((L w z).val n) = Submodule.Quotient.mk (fr w c) := by
      intro w z c hc
      have hmap := TauCeti.ModuleTower.limπ_limQuotientsMap
        (qdata.kernel_antitone w) (qdata.kernel_antitone w) (fr w) (hf w)
        (hfr_ker w n)
        (b := c) hc
      calc
        ex w ((L w z).val n) =
            ex w ((qdata.quotientTower w).limπ n (L w z)) := by
              rw [TauCeti.ModuleTower.limπ_apply]
        _ = ex w (TauCeti.ModuleTower.quotientsπ (K w)
              (qdata.kernel_antitone w) n (fr w c)) := congrArg (ex w) hmap
        _ = Submodule.Quotient.mk (fr w c) :=
          TauCeti.ModuleTower.quotientsObjEquiv_quotientsπ
            (K w) (qdata.kernel_antitone w) n (fr w c)
    apply (ex (u + v)).injective
    rw [hL (u + v) (qdata.coordinatewiseProduct u v x y) ab hab]
    have hsum :
        ex (u + v)
            ((qdata.coordinatewiseProduct u v (L u x) y +
              qdata.coordinatewiseProduct u v x (L v y)).val n) =
          ex (u + v) ((qdata.coordinatewiseProduct u v (L u x) y).val n) +
          ex (u + v) ((qdata.coordinatewiseProduct u v x (L v y)).val n) := by
      exact map_add _ _ _
    rw [hsum]
    rw [hcoord (L u x) y, hcoord x (L v y)]
    rw [hL u x a ha, hL v y b hb, hxa, hyb,
      qdata.product_mk, qdata.product_mk]
    rw [← Submodule.Quotient.mk_add]
    congr 1
    apply Subtype.ext
    change f ((a : P) * b) = f a * b + a * f b
    exact hf_mul a b
  let Z : (⨁ w : ℤ, ↥((qdata.quotientTower w).lim)) →ₗ[R]
      ⨁ w : ℤ, ↥((qdata.quotientTower w).lim) := DirectSum.lmap L
  change ∀ (x y : ⨁ w : ℤ, ↥((qdata.quotientTower w).lim)),
    Z (x * y) = Z x * y + x * Z y
  intro x
  induction x using DirectSum.induction_on with
  | zero =>
      intro y
      simp
  | of u a =>
      intro y
      induction y using DirectSum.induction_on with
      | zero => simp
      | of v b =>
          simp only [DirectSum.of_mul_of, Z, DirectSum.lmap_of]
          change
            DirectSum.of (fun w => ↥((qdata.quotientTower w).lim)) (u + v)
                (L (u + v) (qdata.coordinatewiseProduct u v a b)) =
              DirectSum.of (fun w => ↥((qdata.quotientTower w).lim)) (u + v)
                  (qdata.coordinatewiseProduct u v (L u a) b) +
                DirectSum.of (fun w => ↥((qdata.quotientTower w).lim)) (u + v)
                  (qdata.coordinatewiseProduct u v a (L v b))
          rw [hpair, map_add]
      | add y₁ y₂ ih₁ ih₂ =>
          rw [mul_add, map_add, ih₁, ih₂, map_add Z]
          rw [mul_add, mul_add]
          abel
  | add x₁ x₂ ih₁ ih₂ =>
      intro y
      rw [add_mul, map_add, ih₁, ih₂, map_add Z]
      rw [add_mul, add_mul]
      abel

end HodgeAtoms
