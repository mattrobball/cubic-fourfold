module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.separating_approximation.frames
import HodgeAtoms.Nodes.«def».chow.virtual_localization.localized_top_chern_cap_biprod
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_bundle_stack_splitting.section_product_fibre
import Mathlib.Data.Fin.Tuple.Basic
public noncomputable section
open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
local notation "S₀" => Spec (CommRingCat.of ℂ)

/-- A positive finite power of a constant rank bundle has the expected rank and its sections are naturally tuples. -/
theorem exists_frameTupleModule {X : StackInGroupoids.{0}} (E : StackFiniteLocallyFreeModule X)
    {r : ℕ} (hr : 0 < r) (hE : ∀ x, ∀ t : x.base, (E.pullback x).rank t = r) :
    ∃ F : StackFiniteLocallyFreeModule X,
      (∀ x, ∀ t : x.base, (F.pullback x).rank t = r * r) ∧
      ∃ e : ∀ x : X.toSchPseudofunctor.CoGrothendieck,
        F.carrier.val.obj (op x) ≃ (Fin r → E.carrier.val.obj (op x)),
      ∀ {x y} (f : y ⟶ x) (s : F.carrier.val.obj (op x)) (i : Fin r),
        e y ((F.carrier.val.map f.op).hom s) i = (E.carrier.val.map f.op).hom (e x s i) := by
  suffices h : ∀ k : ℕ, 1 ≤ k →
      ∃ F : StackFiniteLocallyFreeModule X,
        (∀ x, ∀ t : x.base, (F.pullback x).rank t = k * r) ∧
        ∃ e : ∀ x : X.toSchPseudofunctor.CoGrothendieck,
          F.carrier.val.obj (op x) ≃ (Fin k → E.carrier.val.obj (op x)),
        ∀ {x y} (f : y ⟶ x) (s : F.carrier.val.obj (op x)) (i : Fin k),
          e y ((F.carrier.val.map f.op).hom s) i = (E.carrier.val.map f.op).hom (e x s i) from h r hr
  intro k hk
  induction k, hk using Nat.le_induction with
  | base =>
    refine ⟨E, ?_, fun x => (Equiv.funUnique (Fin 1) (E.carrier.val.obj (op x))).symm, ?_⟩
    · simpa only [one_mul] using hE
    · intro x y f s i
      rfl
  | succ k _ ih =>
    obtain ⟨G, hG, e, he⟩ := ih
    obtain ⟨a, _, _, ha, _⟩ := stackFiniteLocallyFree_biprod_sections_equiv E G
    refine ⟨stackFiniteLocallyFree_biprod E G, ?_, fun x =>
      (a (op x)).trans ((Equiv.prodCongr (Equiv.refl _) (e x)).trans
        (Fin.consEquiv (fun _ : Fin (k + 1) => E.carrier.val.obj (op x)))), ?_⟩
    · intro x t
      rw [stackFiniteLocallyFree_biprod_rank E G r (k * r) hE hG x t, Nat.succ_mul, Nat.add_comm]
    · intro x y f s i
      simp only [Equiv.trans_apply, Equiv.prodCongr_apply, Fin.consEquiv_apply]
      rw [ha f.op s]
      cases i using Fin.cases with
      | zero => rfl
      | succ i =>
        simp only [Fin.cons_succ]
        exact he f _ i

end HodgeAtoms.Stack
