module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.borel_marking_symmetry.value_perm.api
import all HodgeAtoms.Nodes.«def».iritani.borel_marking_symmetry.value_perm.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.empty_and_degree_zero.chow_pushforward_comp_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.scheme_stack_chow_proper_pushforward
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.scheme_stack_chow_proper_pushforward_public.schemeStackOver_isProper
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting_private.helpers_0
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.primary_correlator.proper_dm_stack_hom_is_proper
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.proper_composition.dm_stack_proper_composition
import Mathlib.Data.List.FinRange

public noncomputable section

open CategoryTheory AlgebraicGeometry AlgebraicTopology.Singular
open HodgeAtoms.Stack
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms

variable {C : Type*} {n a b : ℕ} {Y B : TopCat}
  (D : FiniteBorelDescendantStage C n a b Y B) (c : C)

/-- A proper relabelling preserving the virtual class and intertwining the commuting
cotangent operators sends each capped cycle to the cycle with exchanged powers. -/
theorem stageCappedCycle_swap_pushforward
    (i j : Fin n) (r : StackOver.Hom (D.M c) (D.M c))
    (hr : IsProperMorphismDMStacks (D.hM c) (D.hM c) r)
    (hv : chowProperPushforward ℂ (D.v c + a) (D.hM c) (D.hM c) r hr
        ((Equiv.ofBijective _ (D.homotopy c)).symm (D.cone c)) =
      (Equiv.ofBijective _ (D.homotopy c)).symm (D.cone c))
    (hψ : ∀ u d z, chowProperPushforward ℂ (d-1) (D.hM c) (D.hM c) r hr (D.psi c u d z) =
      D.psi c (Equiv.swap i j u) d (chowProperPushforward ℂ d (D.hM c) (D.hM c) r hr z))
    (hcomm : ∀ u v d z, D.psi c v (d-1) (D.psi c u d z) = D.psi c u (d-1) (D.psi c v d z))
    (k : Fin n → ℕ) (t : ℤ)
    (h : (stageCappedCycle D c k).1 = t)
    (h' : (stageCappedCycle D c (k ∘ Equiv.swap i j)).1 = t) :
    chowProperPushforward ℂ t (D.hM c) (D.hM c) r hr
      (h ▸ (stageCappedCycle D c k).2) =
      (h' ▸ (stageCappedCycle D c (k ∘ Equiv.swap i j)).2) := by
  let V := Σ d : ℤ, rationalChowGroup (D.M c).X d
  let F : V → V := fun z =>
    ⟨z.1, chowProperPushforward ℂ z.1 (D.hM c) (D.hM c) r hr z.2⟩
  let cap : V → Fin n → V := fun z u => ⟨z.1 - 1, D.psi c u z.1 z.2⟩
  let vir : V := ⟨D.v c + a, (Equiv.ofBijective _ (D.homotopy c)).symm (D.cone c)⟩
  let word (p : Fin n → ℕ) := (List.ofFn fun u => List.replicate (p u) u).flatten
  let σ := Equiv.swap i j
  have hv' : F vir = vir := congrArg (Sigma.mk (β := fun d => rationalChowGroup (D.M c).X d)
    (D.v c + a)) hv
  have fold : ∀ (l : List (Fin n)) (z : V),
      F (l.foldl cap z) = (l.map σ).foldl cap (F z) := by
    intro l
    induction l with
    | nil => intro z; rfl
    | cons u l ih =>
      intro z
      have step : F (cap z u) = cap (F z) (σ u) :=
        congrArg (Sigma.mk (β := fun d => rationalChowGroup (D.M c).X d) (z.1 - 1))
          (hψ u z.1 z.2)
      simp only [List.foldl_cons, List.map_cons, ih, step]
  have perm : ((word k).map σ).Perm (word (k ∘ σ)) := by
    unfold word
    rw [List.map_flatten, List.map_ofFn]
    apply List.Perm.flatten
    have e : (List.map σ ∘ fun u => List.replicate (k u) u) =
        ((fun u => List.replicate ((k ∘ σ) u) u) ∘ σ) := by
      funext u
      simp [σ]
    rw [e]
    exact σ.ofFn_comp_perm _
  have total : F (stageCappedCycle D c k) = stageCappedCycle D c (k ∘ σ) := by
    change F ((word k).foldl cap vir) = (word (k ∘ σ)).foldl cap vir
    rw [fold, hv']
    apply perm.foldl_eq'
    intro u _ v _ z
    exact congrArg (Sigma.mk (β := fun d => rationalChowGroup (D.M c).X d) (z.1 - 1 - 1))
      (hcomm u v z.1 z.2)
  have transport : ∀ (z w : V), F z = w → ∀ (hz : z.1 = t) (hw : w.1 = t),
      chowProperPushforward ℂ t (D.hM c) (D.hM c) r hr (hz ▸ z.2) = (hw ▸ w.2) := by
    intro z w e hz hw
    subst w
    subst hz
    rfl
  exact transport _ _ total h h'

local notation "Rep" P => (StackOver.mk (schemeStack (Over.left P))
  (HodgeAtoms.Stack.ofPresheafHom (yoneda.map (Over.hom P))) : StackOver (Spec (CommRingCat.of ℂ)))

/-- A proper map of the stage stack acting on two capped cycles and covering
a target map up to 2-isomorphism induces the same action on evaluation homology. -/
theorem stageEvaluationCycle_pushforward
    (p : D.P ⟶ D.P) (q : StackOver.Hom (Rep D.P) (Rep D.P))
    (hq : q.left = schemeStackMap p.left)
    (r : StackOver.Hom (D.M c) (D.M c))
    (hr : IsProperMorphismDMStacks (D.hM c) (D.hM c) r)
    (he : Nonempty (((show (D.M c).X.toSchPseudofunctor ⟶ (D.M c).X.toSchPseudofunctor
        from r.left) ≫ (show (D.M c).X.toSchPseudofunctor ⟶ (Rep D.P).X.toSchPseudofunctor
        from (D.ev c).left)) ≅ (show (D.M c).X.toSchPseudofunctor ⟶
          (Rep D.P).X.toSchPseudofunctor from (show (D.M c).toOver ⟶ (Rep D.P).toOver from D.ev c ≫ q).left)))
    (k k' : Fin n → ℕ) (t : ℕ) (h : (stageCappedCycle D c k).1 = (t : ℤ))
    (h' : (stageCappedCycle D c k').1 = (t : ℤ))
    (hcap : chowProperPushforward ℂ (t : ℤ) (D.hM c) (D.hM c) r hr
      (h ▸ (stageCappedCycle D c k).2) = (h' ▸ (stageCappedCycle D c k').2)) :
    homologyMap ℚ (2*t) (complexAnalytification.map p) (stageEvaluationCycle D c k t h) =
      stageEvaluationCycle D c k' t h' := by
  let := D.integral
  let := D.noetherian
  let := D.projective
  let := D.finiteType
  let : LocallyOfFiniteType D.P.hom := D.finiteType
  let : IsProper (p.left ≫ D.P.hom) := by rw [Over.w p]; infer_instance
  let : IsProper p.left := IsProper.of_comp p.left D.P.hom
  let : p.left.IsOver (Spec (.of ℂ)) := ⟨Over.w p⟩
  have hproper := properDMStack_hom_isProper D.hP D.hP (schemeStackOver_isProper D.P) q
  let z : rationalChowGroup (D.M c).X (t : ℤ) := h ▸ (stageCappedCycle D c k).2
  let w : rationalChowGroup (D.M c).X (t : ℤ) := h' ▸ (stageCappedCycle D c k').2
  let ev := chowProperPushforward ℂ (t : ℤ) (D.hM c) D.hP (D.ev c) (D.proper c)
  have push : chowProperPushforward ℂ (t : ℤ) D.hP D.hP q hproper (ev z) = ev w := by
    have e₁ := (chowProperPushforward_comp ℂ (t : ℤ) (D.hM c) D.hP D.hP
      (D.ev c) q (D.proper c) hproper).2
    have e₂ := chowProperPushforward_comp_eq_of_iso (D.hM c) (D.hM c) D.hP r (D.ev c)
      (show (D.M c).toOver ⟶ (Rep D.P).toOver from D.ev c ≫ q) hr (D.proper c)
      (dmStackProperComposition (D.hM c) D.hP D.hP (D.ev c) q (D.proper c) hproper) he (t : ℤ)
    exact (congrArg (fun f => f z) (e₁.symm.trans e₂)).trans (congrArg ev hcap)
  have agree := schemeStack_chowProperPushforward ℂ D.P D.P p (t : ℤ)
    D.hP D.hP q hq hproper (ev z)
  let e := (exists_addEquiv_chowGroup_schemeStack ℂ D.P.left (t : ℤ)).choose
  let φ := LinearMap.lTensor ℚ e.toAddMonoidHom.toIntLinearMap
  have hφ := agree.symm.trans (congrArg φ push)
  exact (projectiveCycleClass_proper_pushforward D.P D.P p t (φ (ev z))).symm.trans
    (congrArg (projectiveCycleClass D.P (t : ℤ)) hφ)

end HodgeAtoms
