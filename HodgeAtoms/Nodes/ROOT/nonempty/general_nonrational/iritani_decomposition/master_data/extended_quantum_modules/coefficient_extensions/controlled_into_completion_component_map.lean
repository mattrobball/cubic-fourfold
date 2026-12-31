module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.Algebra.Category.ModuleCat.Tower.Filtration
public import TauCeti.Algebra.Category.ModuleCat.Tower.Quotient
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.pairing_extension.required_data.degreewise_completion_component
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.bulk_coordinate_completion.degreewise_bulk_coordinate_completion.degreewise_inverse_limits.coordinatewise_product
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.bulk_coordinate_completion.degreewise_bulk_coordinate_completion.degreewise_inverse_limits.scalar_sequence
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.bulk_coordinate_completion.degreewise_bulk_coordinate_completion.degreewise_inverse_limits.scalar_sequence.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.bulk_coordinate_completion.degreewise_bulk_coordinate_completion.representative_compatibility

public section
namespace HodgeAtoms
open CategoryTheory
open scoped DirectSum

/-- A graded algebra map into an already completed target, with cofinal truncation control,
induces scalar- and product-preserving maps on the towers of homogeneous quotients. -/
@[blueprint "controlled_into_completion_component_map"]
theorem controlledIntoCompletionComponentMap
    {R : Type} [CommRing R]
    {P Q : Type} [Ring P] [Ring Q]
    [Algebra R P] [Algebra R Q]
    {GP : ℤ → Submodule R P} {GQ : ℤ → Submodule R Q}
    {KP : ∀ w : ℤ, ℕ → Submodule R (GP w)}
    {KQ : ∀ w : ℤ, ℕ → Submodule R (GQ w)}
    {JP : ℕ → Ideal P} {JQ : ℕ → Ideal Q}
    {algP : ∀ a : R, algebraMap R P a ∈ GP 0}
    {algQ : ∀ a : R, algebraMap R Q a ∈ GQ 0}
    {mulP : ∀ u v (x : GP u) (y : GP v), (x : P) * y ∈ GP (u + v)}
    {mulQ : ∀ u v (x : GQ u) (y : GQ v), (x : Q) * y ∈ GQ (u + v)}
    (sQ : QuotientComponentProductData GP KP JP algP mulP)
    (tQ : QuotientComponentProductData GQ KQ JQ algQ mulQ)
    (φ : P →ₐ[R] degreewiseBulkCoordinateCompletion tQ)
    (hgraded : ∀ (w : ℤ) (p : GP w) (u : ℤ), u ≠ w →
      degreewiseCompletionComponent tQ (φ p.val) u = 0)
    (hcontrol : ∀ n : ℕ, ∃ m : ℕ, ∀ x ∈ JP m, ∀ w : ℤ,
      (tQ.quotientTower w).limπ n (degreewiseCompletionComponent tQ (φ x) w) = 0) :
    ∃ G : ∀ w : ℤ, (sQ.quotientTower w).lim →ₗ[R] (tQ.quotientTower w).lim,
      (∀ a : R, G 0 (sQ.scalarSequence a) = tQ.scalarSequence a) ∧
      (∀ (u v : ℤ) x y,
        G (u + v) (sQ.coordinatewiseProduct u v x y) =
          tQ.coordinatewiseProduct u v (G u x) (G v y)) ∧
      (∀ n : ℕ, ∃ m : ℕ, ∀ (w : ℤ) (x : (sQ.quotientTower w).lim),
        (sQ.quotientTower w).limπ m x = 0 →
          (tQ.quotientTower w).limπ n (G w x) = 0) ∧
      (∀ (w : ℤ) (p : GP w),
        G w (TauCeti.ModuleTower.toLimQuotients (KP w) (sQ.kernel_antitone w) p) =
          degreewiseCompletionComponent tQ (φ p.val) w) := by
  let : ∀ w : ℤ, AddCommGroup ↥((tQ.quotientTower w).lim) :=
    fun _ => Module.addCommMonoidToAddCommGroup R
  let : ∀ w : ℤ, AddCommGroup ↥((sQ.quotientTower w).lim) :=
    fun _ => Module.addCommMonoidToAddCommGroup R
  let : DirectSum.GRing (fun w => ↥((tQ.quotientTower w).lim)) := tQ.sequenceGRing
  let : DirectSum.GAlgebra R (fun w => ↥((tQ.quotientTower w).lim)) := tQ.sequenceGAlgebra
  -- Grade maps into the target lim by reading the matching completion component.
  let f : ∀ w : ℤ, GP w →ₗ[R] (tQ.quotientTower w).lim := fun w =>
    { toFun := fun p => degreewiseCompletionComponent tQ (φ p.val) w
      map_add' := fun p q => by
        change degreewiseCompletionComponent tQ (φ (p.val + q.val)) w =
          degreewiseCompletionComponent tQ (φ p.val) w +
            degreewiseCompletionComponent tQ (φ q.val) w
        rw [map_add]
        exact map_add (DirectSum.component R ℤ (fun i => ↥((tQ.quotientTower i).lim)) w)
          (φ p.val) (φ q.val)
      map_smul' := fun r p => by
        change degreewiseCompletionComponent tQ (φ (r • p.val)) w =
          r • degreewiseCompletionComponent tQ (φ p.val) w
        rw [map_smul]
        exact map_smul (DirectSum.component R ℤ (fun i => ↥((tQ.quotientTower i).lim)) w)
          r (φ p.val) }
  -- Single controlling source level function (independent of degree).
  let ctrl : ℕ → ℕ := fun n => Classical.choose (hcontrol n)
  have hctrl : ∀ n x, x ∈ JP (ctrl n) → ∀ w,
      (tQ.quotientTower w).limπ n (degreewiseCompletionComponent tQ (φ x) w) = 0 :=
    fun n => Classical.choose_spec (hcontrol n)
  have hf : ∀ w n, KP w (ctrl n) ≤ LinearMap.ker ((tQ.quotientTower w).limπ n ∘ₗ f w) := by
    intro w n p hp
    simp only [LinearMap.mem_ker, LinearMap.comp_apply]
    exact hctrl n p.val ((sQ.kernel_iff w (ctrl n) p).mp hp) w
  -- For any degree w, the level map factors through the quotient at ctrl n.
  let qmap (w : ℤ) (n : ℕ) :
      (sQ.quotientTower w).obj (Opposite.op (ctrl n)) →ₗ[R]
        (tQ.quotientTower w).obj (Opposite.op n) :=
    TauCeti.ModuleTower.quotientsLift (KP w) (sQ.kernel_antitone w) (ctrl n)
      ((tQ.quotientTower w).limπ n ∘ₗ f w) (hf w n)
  let level (w : ℤ) (n : ℕ) :
      (sQ.quotientTower w).lim →ₗ[R] (tQ.quotientTower w).obj (Opposite.op n) :=
    qmap w n ∘ₗ (sQ.quotientTower w).limπ (ctrl n)
  -- Helper: evaluate level w n on any representative b at any m ≥ ctrl n.
  have hlevel_rep : ∀ (w : ℤ) (n m : ℕ) (hm : ctrl n ≤ m) (x : (sQ.quotientTower w).lim)
      (b : GP w),
      TauCeti.ModuleTower.quotientsπ (KP w) (sQ.kernel_antitone w) m b =
        (sQ.quotientTower w).limπ m x →
      level w n x = (tQ.quotientTower w).limπ n (f w b) := by
    intro w n m hm x b hb
    obtain ⟨c, hc⟩ := TauCeti.ModuleTower.quotientsπ_surjective (KP w) (sQ.kernel_antitone w)
      (ctrl n) ((sQ.quotientTower w).limπ (ctrl n) x)
    have hlevel_c : level w n x = (tQ.quotientTower w).limπ n (f w c) := by
      change (qmap w n) ((sQ.quotientTower w).limπ (ctrl n) x) = _
      rw [← hc]
      exact TauCeti.ModuleTower.quotientsLift_quotientsπ (KP w) (sQ.kernel_antitone w)
        (ctrl n) ((tQ.quotientTower w).limπ n ∘ₗ f w) (hf w n) c
    rw [hlevel_c]
    have hb' : TauCeti.ModuleTower.quotientsπ (KP w) (sQ.kernel_antitone w) (ctrl n) b =
        (sQ.quotientTower w).limπ (ctrl n) x := by
      rw [← TauCeti.ModuleTower.transitionOfLE_quotientsπ (KP w) (sQ.kernel_antitone w) hm b,
        hb]
      exact LinearMap.congr_fun
        ((sQ.quotientTower w).transitionOfLE_comp_limπ hm) x
    have hdiff : c - b ∈ KP w (ctrl n) := by
      apply (TauCeti.ModuleTower.quotientsπ_eq_zero_iff (KP w) (sQ.kernel_antitone w)).mp
      rw [map_sub, hc, hb']
      exact sub_self _
    have hzero := hf w n hdiff
    simp only [LinearMap.mem_ker, LinearMap.comp_apply, map_sub] at hzero
    exact sub_eq_zero.mp hzero
  -- Compatibility between target levels n + 1 and n using a common finer source level.
  have hlevel_compat : ∀ (w : ℤ) (n : ℕ),
      (tQ.quotientTower w).transition n ∘ₗ level w (n + 1) = level w n := by
    intro w n
    apply LinearMap.ext
    intro x
    let m := max (ctrl n) (ctrl (n + 1))
    obtain ⟨b, hb⟩ := TauCeti.ModuleTower.quotientsπ_surjective (KP w) (sQ.kernel_antitone w)
      m ((sQ.quotientTower w).limπ m x)
    rw [LinearMap.comp_apply,
      hlevel_rep w (n + 1) m (le_max_right _ _) x b hb,
      hlevel_rep w n m (le_max_left _ _) x b hb,
      TauCeti.ModuleTower.limπ_apply, TauCeti.ModuleTower.limπ_apply]
    exact (tQ.quotientTower w).mem_lim.mp (f w b).2 n
  let G : ∀ w : ℤ, (sQ.quotientTower w).lim →ₗ[R] (tQ.quotientTower w).lim := fun w =>
    (tQ.quotientTower w).limLift (level w) (hlevel_compat w)
  -- Helper: evaluate G w x at target level n from any source representative at ctrl n.
  have hG_rep : ∀ (w : ℤ) (n m : ℕ) (hm : ctrl n ≤ m) (x : (sQ.quotientTower w).lim) (b : GP w),
      TauCeti.ModuleTower.quotientsπ (KP w) (sQ.kernel_antitone w) m b =
        (sQ.quotientTower w).limπ m x →
      (tQ.quotientTower w).limπ n (G w x) = (tQ.quotientTower w).limπ n (f w b) := by
    intro w n m hm x b hb
    rw [TauCeti.ModuleTower.limπ_apply, TauCeti.ModuleTower.coe_limLift_apply]
    exact hlevel_rep w n m hm x b hb
  -- Helper: φ of a homogeneous element equals DirectSum.of w (f w p).
  have hφ_of : ∀ (w : ℤ) (p : GP w),
      (show ⨁ i : ℤ, ↥((tQ.quotientTower i).lim) from φ p.val) =
        DirectSum.of (fun i => ↥((tQ.quotientTower i).lim)) w (f w p) := by
    intro w p
    apply DFinsupp.ext
    intro u
    by_cases hu : u = w
    · subst hu
      rw [DirectSum.of_eq_same]
      rfl
    · rw [DirectSum.of_eq_of_ne w u _ hu]
      exact hgraded w p u hu
  refine ⟨G, ?_, ?_, ?_, ?_⟩
  · -- scalars
    intro a
    apply TauCeti.ModuleTower.lim_ext
    intro n
    let g : GP 0 := ⟨algebraMap R P a, algP a⟩
    have hg : TauCeti.ModuleTower.quotientsπ (KP 0) (sQ.kernel_antitone 0) (ctrl n) g =
        (sQ.quotientTower 0).limπ (ctrl n) (sQ.scalarSequence a) := by
      apply (TauCeti.ModuleTower.quotientsObjEquiv (KP 0) (sQ.kernel_antitone 0) (ctrl n)).injective
      rw [TauCeti.ModuleTower.quotientsObjEquiv_quotientsπ, TauCeti.ModuleTower.limπ_apply,
        sQ.scalarSequence_apply, sQ.scalar_mk]
    rw [hG_rep 0 n (ctrl n) le_rfl (sQ.scalarSequence a) g hg]
    have hφg : φ g.val = algebraMap R (degreewiseBulkCoordinateCompletion tQ) a := φ.commutes a
    have hfg : f 0 g = tQ.scalarSequence a := by
      change degreewiseCompletionComponent tQ (φ g.val) 0 = tQ.scalarSequence a
      rw [hφg]
      exact DirectSum.of_eq_same (β := fun i => ↥((tQ.quotientTower i).lim)) 0 (tQ.scalarSequence a)
    rw [hfg]
  · -- coordinatewise products
    intro u v x y
    apply TauCeti.ModuleTower.lim_ext
    intro n
    let m := ctrl n
    obtain ⟨a, ha⟩ := TauCeti.ModuleTower.quotientsπ_surjective (KP u) (sQ.kernel_antitone u)
      m ((sQ.quotientTower u).limπ m x)
    obtain ⟨b, hb⟩ := TauCeti.ModuleTower.quotientsπ_surjective (KP v) (sQ.kernel_antitone v)
      m ((sQ.quotientTower v).limπ m y)
    let ab : GP (u + v) := ⟨(a : P) * (b : P), mulP u v a b⟩
    have hab : TauCeti.ModuleTower.quotientsπ (KP (u + v)) (sQ.kernel_antitone (u + v)) m ab =
        (sQ.quotientTower (u + v)).limπ m (sQ.coordinatewiseProduct u v x y) := by
      apply (TauCeti.ModuleTower.quotientsObjEquiv (KP (u + v))
        (sQ.kernel_antitone (u + v)) m).injective
      rw [TauCeti.ModuleTower.quotientsObjEquiv_quotientsπ, TauCeti.ModuleTower.limπ_apply]
      have ha' : TauCeti.ModuleTower.quotientsObjEquiv (KP u) (sQ.kernel_antitone u) m (x.1 m) =
          Submodule.Quotient.mk a := by
        rw [← TauCeti.ModuleTower.limπ_apply, ← ha,
          TauCeti.ModuleTower.quotientsObjEquiv_quotientsπ]
      have hb' : TauCeti.ModuleTower.quotientsObjEquiv (KP v) (sQ.kernel_antitone v) m (y.1 m) =
          Submodule.Quotient.mk b := by
        rw [← TauCeti.ModuleTower.limπ_apply, ← hb,
          TauCeti.ModuleTower.quotientsObjEquiv_quotientsπ]
      change Submodule.Quotient.mk ab =
        TauCeti.ModuleTower.quotientsObjEquiv (KP (u + v)) (sQ.kernel_antitone (u + v)) m
          ((TauCeti.ModuleTower.quotientsObjEquiv (KP (u + v))
            (sQ.kernel_antitone (u + v)) m).symm
            (sQ.product u v m _ _))
      rw [LinearEquiv.apply_symm_apply, ha', hb', sQ.product_mk]
    have hGx := hG_rep u n m le_rfl x a ha
    have hGy := hG_rep v n m le_rfl y b hb
    rw [hG_rep (u + v) n m le_rfl _ ab hab]
    -- Show f (u + v) ab = tQ.coordinatewiseProduct u v (f u a) (f v b)
    have hfab : f (u + v) ab = tQ.coordinatewiseProduct u v (f u a) (f v b) := by
      change (show ⨁ i : ℤ, ↥((tQ.quotientTower i).lim) from φ ab.val) (u + v) = _
      have hmulφ : φ ab.val = φ a.val * φ b.val := map_mul φ a.val b.val
      have hmulDS : (show ⨁ i : ℤ, ↥((tQ.quotientTower i).lim) from φ ab.val) =
          DirectSum.of (fun i => ↥((tQ.quotientTower i).lim)) u (f u a) *
            DirectSum.of (fun i => ↥((tQ.quotientTower i).lim)) v (f v b) := by
        rw [hmulφ]
        change (show ⨁ i : ℤ, ↥((tQ.quotientTower i).lim) from φ a.val) *
          (show ⨁ i : ℤ, ↥((tQ.quotientTower i).lim) from φ b.val) = _
        rw [hφ_of u a, hφ_of v b]
      rw [hmulDS, DirectSum.of_mul_of, DirectSum.of_eq_same]
      rfl
    rw [hfab]
    apply (TauCeti.ModuleTower.quotientsObjEquiv (KQ (u + v))
      (tQ.kernel_antitone (u + v)) n).injective
    rw [TauCeti.ModuleTower.limπ_apply, TauCeti.ModuleTower.limπ_apply]
    change TauCeti.ModuleTower.quotientsObjEquiv (KQ (u + v)) (tQ.kernel_antitone (u + v)) n
        ((TauCeti.ModuleTower.quotientsObjEquiv (KQ (u + v))
          (tQ.kernel_antitone (u + v)) n).symm
          (tQ.product u v n _ _)) =
      TauCeti.ModuleTower.quotientsObjEquiv (KQ (u + v)) (tQ.kernel_antitone (u + v)) n
        ((TauCeti.ModuleTower.quotientsObjEquiv (KQ (u + v))
          (tQ.kernel_antitone (u + v)) n).symm
          (tQ.product u v n _ _))
    rw [LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]
    congr 1
    · rw [← TauCeti.ModuleTower.limπ_apply, ← TauCeti.ModuleTower.limπ_apply, hGx]
    · rw [← TauCeti.ModuleTower.limπ_apply, ← TauCeti.ModuleTower.limπ_apply, hGy]
  · -- uniform truncation continuity
    intro n
    refine ⟨ctrl n, fun w x hx => ?_⟩
    rw [hG_rep w n (ctrl n) le_rfl x 0 (by rw [map_zero]; exact hx.symm), map_zero, map_zero]
  · -- agreement on homogeneous elements
    intro w p
    apply TauCeti.ModuleTower.lim_ext
    intro n
    exact hG_rep w n (ctrl n) le_rfl _ p (by
      exact (LinearMap.congr_fun
        (TauCeti.ModuleTower.limπ_comp_toLimQuotients (KP w) (sQ.kernel_antitone w) (ctrl n))
        p).symm)

end HodgeAtoms
