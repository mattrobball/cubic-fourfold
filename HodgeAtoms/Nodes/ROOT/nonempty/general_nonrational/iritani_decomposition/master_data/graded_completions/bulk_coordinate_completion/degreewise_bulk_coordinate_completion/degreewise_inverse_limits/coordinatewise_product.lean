module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.bulk_coordinate_completion.degreewise_bulk_coordinate_completion.degreewise_inverse_limits.quotient_tower_public.quotientTower
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.bulk_coordinate_completion.degreewise_bulk_coordinate_completion.degreewise_inverse_limits.quotient_tower_public.transition_eq_factor

@[expose] public section

universe u v

variable {R : Type v} [CommRing R]

namespace HodgeAtoms.QuotientComponentProductData

variable {P : Type u} [Ring P] [Algebra R P]
  {G : ℤ → Submodule R P}
  {K : ∀ w : ℤ, ℕ → Submodule R (G w)}
  {J : ℕ → Ideal P}
  {alg_mem : ∀ a : R, algebraMap R P a ∈ G 0}
  {hmul : ∀ u v (x : G u) (y : G v), (x : P) * y ∈ G (u + v)}

/-- Multiply compatible quotient sequences coordinatewise. -/
@[blueprint "ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.bulk_coordinate_completion.degreewise_bulk_coordinate_completion.degreewise_inverse_limits.coordinatewise_product"]
noncomputable def coordinatewiseProduct
    (D : HodgeAtoms.QuotientComponentProductData G K J alg_mem hmul)
    (a b : ℤ) :
    (D.quotientTower a).lim →ₗ[R] (D.quotientTower b).lim →ₗ[R]
      (D.quotientTower (a + b)).lim := by
  refine
    { toFun := fun x =>
        { toFun := fun y =>
            ⟨fun n =>
                (TauCeti.ModuleTower.quotientsObjEquiv (K (a + b)) (D.kernel_antitone (a + b)) n).symm
                  (D.product a b n
                    (TauCeti.ModuleTower.quotientsObjEquiv (K a) (D.kernel_antitone a) n (x.1 n))
                    (TauCeti.ModuleTower.quotientsObjEquiv (K b) (D.kernel_antitone b) n (y.1 n))),
              (TauCeti.ModuleTower.mem_lim _).2 ?_⟩
          map_add' := ?_
          map_smul' := ?_ }
      map_add' := ?_
      map_smul' := ?_ }
  · intro n
    refine (TauCeti.ModuleTower.transition_quotientsObjEquiv_symm (K (a + b))
      (D.kernel_antitone (a + b)) n _).trans <|
      congrArg (TauCeti.ModuleTower.quotientsObjEquiv (K (a + b)) (D.kernel_antitone (a + b)) n).symm ?_
    rw [← D.transition_eq_factor (a + b) (Nat.le_succ n),
      D.transition_product a b (n + 1) n (Nat.le_succ n)]
    have hx := (TauCeti.ModuleTower.mem_lim _).1 x.property n
    have hy := (TauCeti.ModuleTower.mem_lim _).1 y.property n
    have hx' : D.transition a (n + 1) n (Nat.le_succ n)
        (TauCeti.ModuleTower.quotientsObjEquiv (K a) (D.kernel_antitone a) (n + 1) (x.1 (n + 1))) =
        TauCeti.ModuleTower.quotientsObjEquiv (K a) (D.kernel_antitone a) n (x.1 n) := by
      rw [D.transition_eq_factor a (Nat.le_succ n)]
      exact (TauCeti.ModuleTower.quotientsObjEquiv_transition (K a) (D.kernel_antitone a) n
        (x.1 (n + 1))).symm.trans
        (congrArg (TauCeti.ModuleTower.quotientsObjEquiv (K a) (D.kernel_antitone a) n) hx)
    have hy' : D.transition b (n + 1) n (Nat.le_succ n)
        (TauCeti.ModuleTower.quotientsObjEquiv (K b) (D.kernel_antitone b) (n + 1) (y.1 (n + 1))) =
        TauCeti.ModuleTower.quotientsObjEquiv (K b) (D.kernel_antitone b) n (y.1 n) := by
      rw [D.transition_eq_factor b (Nat.le_succ n)]
      exact (TauCeti.ModuleTower.quotientsObjEquiv_transition (K b) (D.kernel_antitone b) n
        (y.1 (n + 1))).symm.trans
        (congrArg (TauCeti.ModuleTower.quotientsObjEquiv (K b) (D.kernel_antitone b) n) hy)
    rw [hx', hy']
  · intro y z
    apply Subtype.ext
    funext n
    exact (congrArg (fun t =>
        (TauCeti.ModuleTower.quotientsObjEquiv (K (a + b)) (D.kernel_antitone (a + b)) n).symm
          (D.product a b n
            (TauCeti.ModuleTower.quotientsObjEquiv (K a) (D.kernel_antitone a) n (x.1 n)) t))
        (map_add (TauCeti.ModuleTower.quotientsObjEquiv (K b) (D.kernel_antitone b) n)
          (y.1 n) (z.1 n))).trans <|
      (congrArg (TauCeti.ModuleTower.quotientsObjEquiv (K (a + b)) (D.kernel_antitone (a + b)) n).symm
        (map_add (D.product a b n
          (TauCeti.ModuleTower.quotientsObjEquiv (K a) (D.kernel_antitone a) n (x.1 n))) _ _)).trans <|
      map_add (TauCeti.ModuleTower.quotientsObjEquiv (K (a + b)) (D.kernel_antitone (a + b)) n).symm _ _
  · intro c y
    dsimp only [RingHom.id_apply]
    apply Subtype.ext
    funext n
    exact (congrArg (fun t =>
        (TauCeti.ModuleTower.quotientsObjEquiv (K (a + b)) (D.kernel_antitone (a + b)) n).symm
          (D.product a b n
            (TauCeti.ModuleTower.quotientsObjEquiv (K a) (D.kernel_antitone a) n (x.1 n)) t))
        (map_smul (TauCeti.ModuleTower.quotientsObjEquiv (K b) (D.kernel_antitone b) n)
          c (y.1 n))).trans <|
      (congrArg (TauCeti.ModuleTower.quotientsObjEquiv (K (a + b)) (D.kernel_antitone (a + b)) n).symm
        (map_smul (D.product a b n
          (TauCeti.ModuleTower.quotientsObjEquiv (K a) (D.kernel_antitone a) n (x.1 n))) c _)).trans <|
      map_smul (TauCeti.ModuleTower.quotientsObjEquiv (K (a + b)) (D.kernel_antitone (a + b)) n).symm c _
  · intro x x'
    apply LinearMap.ext
    intro y
    apply Subtype.ext
    funext n
    exact (congrArg (fun t =>
        (TauCeti.ModuleTower.quotientsObjEquiv (K (a + b)) (D.kernel_antitone (a + b)) n).symm
          (D.product a b n t
            (TauCeti.ModuleTower.quotientsObjEquiv (K b) (D.kernel_antitone b) n (y.1 n))))
        (map_add (TauCeti.ModuleTower.quotientsObjEquiv (K a) (D.kernel_antitone a) n)
          (x.1 n) (x'.1 n))).trans <|
      (congrArg (TauCeti.ModuleTower.quotientsObjEquiv (K (a + b)) (D.kernel_antitone (a + b)) n).symm
        (LinearMap.congr_fun (map_add (D.product a b n) _ _) _)).trans <|
      map_add (TauCeti.ModuleTower.quotientsObjEquiv (K (a + b)) (D.kernel_antitone (a + b)) n).symm _ _
  · intro c x
    dsimp only [RingHom.id_apply]
    apply LinearMap.ext
    intro y
    apply Subtype.ext
    funext n
    exact (congrArg (fun t =>
        (TauCeti.ModuleTower.quotientsObjEquiv (K (a + b)) (D.kernel_antitone (a + b)) n).symm
          (D.product a b n t
            (TauCeti.ModuleTower.quotientsObjEquiv (K b) (D.kernel_antitone b) n (y.1 n))))
        (map_smul (TauCeti.ModuleTower.quotientsObjEquiv (K a) (D.kernel_antitone a) n)
          c (x.1 n))).trans <|
      (congrArg (TauCeti.ModuleTower.quotientsObjEquiv (K (a + b)) (D.kernel_antitone (a + b)) n).symm
        (LinearMap.congr_fun (map_smul (D.product a b n) c _) _)).trans <|
      map_smul (TauCeti.ModuleTower.quotientsObjEquiv (K (a + b)) (D.kernel_antitone (a + b)) n).symm c _

end HodgeAtoms.QuotientComponentProductData
