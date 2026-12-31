module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Topology.Category.TopCat.Monoidal
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_tilde.finite_model_inclusion
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_tilde.finite_model_projection
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_public.borelApproximationMap
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_public.borelApproximationMap.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_tilde.finite_model_inclusion.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_tilde.finite_model_projection_public.finiteModelProjectiveProjection

@[expose] public noncomputable section

open CategoryTheory MonoidalCategory

universe u

namespace HodgeAtoms

/-- The quotients of a space with trivial action form a product tower over the finite
Borel quotients of a point. Both projections commute with the transition maps. -/
@[blueprint "finite_borel_trivial_action_product"]
theorem finiteBorelTrivialActionProduct (F : Type u) [TopologicalSpace F]
    [MulAction ℂˣ F] [ContinuousSMul ℂˣ F]
    (htriv : ∀ (t : ℂˣ) (x : F), t • x = x) :
    let B := borelApproximation (PUnit.{u + 1})
    let M := borelApproximation F
    let p := finiteModelProjection F htriv
    ∃ q : ∀ n, M n ⟶ B n,
      (∀ n, IsIso (CartesianMonoidalCategory.lift (p n) (q n))) ∧
      (∀ n, (finiteModelProjectiveProjection (PUnit.{u + 1}) n).comp
        (q n).hom = finiteModelProjectiveProjection F n) ∧
      (∀ n m (h : n ≤ m), finiteModelInclusion F n m h ≫ p m = p n) ∧
      (∀ n m (h : n ≤ m),
        finiteModelInclusion F n m h ≫ q m =
          q n ≫ finiteModelInclusion (PUnit.{u + 1}) n m h) := by
  classical
  intro B M p
  let f : C(F, PUnit.{u + 1}) :=
    { toFun := fun _ => PUnit.unit
      continuous_toFun := continuous_const }
  have hf : ∀ (t : ℂˣ) (x : F), f (t • x) = t • f x := by
    intro t x
    exact Subsingleton.elim _ _
  let q : ∀ n, M n ⟶ B n := fun n => borelApproximationMap f hf n
  refine ⟨q, ?_, ?_, ?_, ?_⟩
  · intro n
    let V := Units.nonZeroSubMul ℂ (Fin (n + 1) → ℂ)
    let qB : V × PUnit.{u + 1} → B n := fun z =>
      TauCeti.BalancedProduct.mk ℂˣ z.1 z.2
    have hqB : IsOpenQuotientMap qB := by
      change IsOpenQuotientMap
        (Quotient.mk (MulAction.orbitRel ℂˣ (V × PUnit.{u + 1})))
      exact MulAction.isOpenQuotientMap_quotientMk
    let ι : V × F ≃ₜ (V × PUnit.{u + 1}) × F :=
      { toFun := fun z => ((z.1, PUnit.unit), z.2)
        invFun := fun z => (z.1.1, z.2)
        left_inv := by rintro ⟨v, x⟩; rfl
        right_inv := by rintro ⟨⟨v, y⟩, x⟩; cases y; rfl
        continuous_toFun := by fun_prop
        continuous_invFun := by fun_prop }
    have hι : IsOpenQuotientMap ι := ⟨ι.surjective, ι.continuous, ι.isOpenMap⟩
    let Q : V × F → B n × F := (Prod.map qB id) ∘ ι
    have hQ : IsOpenQuotientMap Q := by
      exact (hqB.prodMap IsOpenQuotientMap.id).comp hι
    let g : B n × F → M n := fun z =>
      TauCeti.BalancedProduct.mapRight (fun _ : PUnit.{u + 1} => z.2)
        (fun t _ => (htriv t z.2).symm) z.1
    have hgQ : g ∘ Q = fun z : V × F =>
        TauCeti.BalancedProduct.mk ℂˣ z.1 z.2 := by
      funext z
      rcases z with ⟨v, x⟩
      change TauCeti.BalancedProduct.mapRight (fun _ : PUnit.{u + 1} => x)
        (fun t _ => (htriv t x).symm)
        (TauCeti.BalancedProduct.mk ℂˣ v PUnit.unit) = _
      rw [TauCeti.BalancedProduct.mapRight_mk]
    have hgcont : Continuous g := by
      apply hQ.isQuotientMap.continuous_iff.mpr
      rw [hgQ]
      exact continuous_quotient_mk'
    let gInv : F × B n → M n := fun z => g (z.2, z.1)
    have hp_mk (v : V) (x : F) :
        p n (TauCeti.BalancedProduct.mk ℂˣ v x) = x := by
      change TauCeti.MulAction.orbitRelQuotientLift Prod.snd
        (fun t z => htriv t z.2) (TauCeti.BalancedProduct.mk ℂˣ v x) = x
      exact TauCeti.MulAction.orbitRelQuotientLift_mk (v, x)
    have hq_mk (v : V) (x : F) :
        q n (TauCeti.BalancedProduct.mk ℂˣ v x) =
          TauCeti.BalancedProduct.mk ℂˣ v PUnit.unit := by
      show borelApproximationMap f hf n (TauCeti.BalancedProduct.mk ℂˣ v x) = _
      rw [borelApproximationMap_mk]
    have hg_mk (v : V) (x : F) :
        g (TauCeti.BalancedProduct.mk ℂˣ v PUnit.unit, x) =
          TauCeti.BalancedProduct.mk ℂˣ v x := by
      change TauCeti.BalancedProduct.mapRight (fun _ : PUnit.{u + 1} => x)
        (fun t _ => (htriv t x).symm) (TauCeti.BalancedProduct.mk ℂˣ v PUnit.unit) = _
      rw [TauCeti.BalancedProduct.mapRight_mk]
    let e : M n ≃ₜ (TopCat.of F × B n) :=
      { toFun := fun z => (p n z, q n z)
        invFun := gInv
        left_inv := by
          intro z
          refine Quotient.inductionOn z ?_
          rintro ⟨v, x⟩
          change g (q n (TauCeti.BalancedProduct.mk ℂˣ v x),
            p n (TauCeti.BalancedProduct.mk ℂˣ v x)) =
              TauCeti.BalancedProduct.mk ℂˣ v x
          rw [hq_mk, hp_mk]
          exact hg_mk v x
        right_inv := by
          rintro ⟨x, b⟩
          refine Quotient.inductionOn b ?_
          rintro ⟨v, y⟩
          cases y
          change (p n (g (TauCeti.BalancedProduct.mk ℂˣ v PUnit.unit, x)),
              q n (g (TauCeti.BalancedProduct.mk ℂˣ v PUnit.unit, x))) =
            (x, TauCeti.BalancedProduct.mk ℂˣ v PUnit.unit)
          rw [hg_mk, hp_mk, hq_mk]
          rfl
        continuous_toFun := by fun_prop
        continuous_invFun := hgcont.comp (by fun_prop) }
    have hLift : CartesianMonoidalCategory.lift (p n) (q n) =
        (TopCat.isoOfHomeo e).hom := by
      apply ConcreteCategory.hom_injective
      apply ContinuousMap.ext
      intro z
      rfl
    rw [hLift]
    infer_instance
  · intro n
    ext z
    refine Quotient.inductionOn z ?_
    rintro ⟨v, x⟩
    change finiteModelProjectiveProjection (PUnit.{u + 1}) n
        (borelApproximationMap f hf n (TauCeti.BalancedProduct.mk ℂˣ v x)) =
      finiteModelProjectiveProjection F n (TauCeti.BalancedProduct.mk ℂˣ v x)
    rw [borelApproximationMap_mk]
    simp only [f]
    simp only [finiteModelProjectiveProjection, TauCeti.BalancedProduct.mk,
      Quotient.lift_mk]
    apply congrArg (TauCeti.ComplexProjectiveSpace.mk n)
    apply Subtype.ext
    simp only [TauCeti.coe_normalizeToSphere_apply]
  · intro n m h
    ext z
    refine Quotient.inductionOn z ?_
    rintro ⟨v, x⟩
    change TauCeti.MulAction.orbitRelQuotientLift Prod.snd
        (fun t p => htriv t p.2)
        (finiteModelInclusion F n m h (TauCeti.BalancedProduct.mk ℂˣ v x)) =
      TauCeti.MulAction.orbitRelQuotientLift Prod.snd
        (fun t p => htriv t p.2) (TauCeti.BalancedProduct.mk ℂˣ v x)
    rw [finiteModelInclusion_mk]
    simp only [TauCeti.MulAction.orbitRelQuotientLift_mk]
  · intro n m h
    ext z
    refine Quotient.inductionOn z ?_
    rintro ⟨v, x⟩
    change borelApproximationMap f hf m
        (finiteModelInclusion F n m h (TauCeti.BalancedProduct.mk ℂˣ v x)) =
      finiteModelInclusion (PUnit.{u + 1}) n m h
        (borelApproximationMap f hf n (TauCeti.BalancedProduct.mk ℂˣ v x))
    simp [finiteModelInclusion_mk, borelApproximationMap_mk, f]
    exact rfl

end HodgeAtoms
