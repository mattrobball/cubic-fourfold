module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.stack_ratequiv
import HodgeAtoms.Nodes.«def».chow.stack_points_scheme
import HodgeAtoms.Nodes.«def».chow.stack_chow_scheme.div_forward_cycle_component
import HodgeAtoms.Nodes.«def».chow.stack_chow_scheme.div_backward.coefficient_formula
import HodgeConjecture.Lemmas.AlgebraicGeometry.Cycle.Support
import Other.AlgebraicGeometry.Cycle.Component.GenericPoint
import TauCeti.AlgebraicGeometry.Morphisms.ClosedImmersion.Basic
public import TauCeti.AlgebraicGeometry.Chow.Basic

/-! # Rational equivalence on the stack of a scheme

Step of `def.chow.stack_chow_scheme`: for a scheme `U` locally of finite type over a field,
any isomorphism of cycle groups `Z_n(h_U) ≃+ Z_n(U)` compatible with the identification of
points sends `R_n(h_U)` onto `RatEquiv U n`, by the forward and backward principal-divisor
correspondences for the stack of a scheme.
-/

@[expose] public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry Order
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- For a field `k`, a scheme `U` locally of finite type over `k` and an integer `n`, any
additive equivalence `e` from `Z_n(h_U)` onto TauCeti's `Z_n(U)` with
`(e α) y = α (φ y)` identifies membership in the rational-equivalence subgroups
`RatEquiv (schemeStack U) n` and `Chow.RatEquiv U n`. -/
@[blueprint "def.chow.stack_chow_scheme.ratequiv"]
theorem stack_chow_scheme_ratequiv (k : Type u) [Field k] (U : Scheme.{u})
    [U.Over (Spec (.of k))] [LocallyOfFiniteType (U ↘ Spec (.of k))] [IsLocallyNoetherian U]
    (n : ℤ) (e : cyclesOfDimension (schemeStack U) n ≃+ Chow.cyclesOfDimension U n)
    (he : ∀ (α : cyclesOfDimension (schemeStack U) n) (y : U),
      (e α : AlgebraicCycle U ℤ) y =
        (α : Function.locallyFinsuppWithin (Set.univ : Set (StackPoints (schemeStack U))) ℤ)
          (StackPoints.ofScheme
            (Pseudofunctor.StrongTrans.id (schemeStack U).toSchPseudofunctor) y)) :
    ∀ α : cyclesOfDimension (schemeStack U) n,
      α ∈ RatEquiv (schemeStack U) n ↔ e α ∈ Chow.RatEquiv U n := by
  classical
  let φ : U → StackPoints (schemeStack U) :=
    StackPoints.ofScheme (Pseudofunctor.StrongTrans.id (schemeStack U).toSchPseudofunctor)
  let H : U ≃ₜ StackPoints (schemeStack U) :=
    (isHomeomorph_stackPointsOfScheme_id U).homeomorph
  have hH : ∀ y : U, H y = φ y := fun _ => rfl
  let : Preorder (StackPoints (schemeStack U)) :=
    specializationPreorder (StackPoints (schemeStack U))
  let o : U ≃o StackPoints (schemeStack U) :=
    { toEquiv := H.toEquiv
      map_rel_iff' := fun {x y} => H.isInducing.specializes_iff (x := y) (y := x) }
  have hheight : ∀ y : U,
      @height _ (specializationPreorder (StackPoints (schemeStack U))) (H y) =
        @height _ (specializationPreorder U) y :=
    fun y => Order.height_orderIso o y
  intro α
  constructor
  · -- Forward direction: every generator of `RatEquiv (schemeStack U) n` maps into `Chow.RatEquiv U n`.
    intro hα
    have hgen : ∀ s : cyclesOfDimension (schemeStack U) n,
        (∃ (ι : Type (u + 1)) (ξ : ι → StackPoints (schemeStack U))
          (f : ∀ t, (functionField (schemeStack U) (ξ t))ˣ),
          (∀ t, ∃ m : ℕ,
            @height _ (specializationPreorder (StackPoints (schemeStack U))) (ξ t) = m ∧
              (m : ℤ) = n + 1) ∧
          LocallyFinite (fun t => closure {ξ t}) ∧
          ∀ η, (s : Function.locallyFinsuppWithin (Set.univ : Set (StackPoints (schemeStack U))) ℤ) η =
            ∑ᶠ t, div (schemeStack U) (ξ t) (f t) η) →
        e s ∈ Chow.RatEquiv U n := by
      rintro s ⟨ι, ξ, f, hξ, hlf, hfin⟩
      have hterm : ∀ t : ι, ∃ (W : Scheme.{u}) (i : W ⟶ U)
          (_ : AlgebraicGeometry.IsClosedImmersion i) (_ : IsIntegral W)
          (_ : IsLocallyNoetherian W),
          genericPoint W ∈ Chow.pointsOfDimension W (n + 1) ∧
          ∃ r : W.functionFieldˣ,
            closure {ξ t} = φ '' Set.range i ∧
            ∀ y : U, AlgebraicCycle.map i height height (AlgebraicCycle.div r) y =
              div (schemeStack U) (ξ t) (f t) (φ y) := by
        intro t
        let x : U := H.symm (ξ t)
        have hx_eq : φ x = ξ t := H.apply_symm_apply (ξ t)
        have hx_dim : x ∈ Chow.pointsOfDimension U (n + 1) := by
          obtain ⟨m, hm, hmn⟩ := hξ t
          rw [Chow.mem_pointsOfDimension]
          refine ⟨m, ?_, hmn⟩
          have hh := hheight x
          rw [hH x, hx_eq] at hh
          exact hh.symm.trans hm
        let f' : (functionField (schemeStack U) (φ x))ˣ :=
          hx_eq.symm ▸ f t
        have : IsLocallyNoetherian (cycleComponent U x) :=
          LocallyOfFiniteType.isLocallyNoetherian (cycleComponentι U x)
        obtain ⟨r, hr⟩ :=
          stack_chow_scheme_div_forward_cycle_component k U n x hx_dim f'
        refine ⟨cycleComponent U x, cycleComponentι U x, inferInstance, inferInstance,
          inferInstance, ?_, r, ?_, ?_⟩
        · rw [← cycleComponentGenericPoint_eq_genericPoint, Chow.mem_pointsOfDimension,
            height_cycleComponentGenericPoint]
          exact Chow.mem_pointsOfDimension.mp hx_dim
        · rw [range_cycleComponentι, show φ '' closure {x} = H '' closure {x} from rfl,
            H.image_closure, Set.image_singleton, hH x, hx_eq]
        · intro y
          have hdiv_eq : ∀ {ξ₁ ξ₂ : StackPoints (schemeStack U)} (h : ξ₁ = ξ₂)
              (g : (functionField (schemeStack U) ξ₂)ˣ),
              div (schemeStack U) ξ₁ (h.symm ▸ g) (φ y) = div (schemeStack U) ξ₂ g (φ y) := by
            rintro _ _ rfl _
            rfl
          exact (hr y).trans (hdiv_eq hx_eq (f t))
      choose W i hiW hint hln hdim r hcl hp using hterm
      have hfib : ∀ y : U, {t : ι | ξ t = H y}.Finite := by
        intro y
        obtain ⟨N, hN, hfinN⟩ := hlf (H y)
        refine hfinN.subset fun t ht => ?_
        simp only [Set.mem_ofPred_eq] at ht ⊢
        rw [ht]
        exact ⟨H y, subset_closure rfl, mem_of_mem_nhds hN⟩
      let fib : U → Finset ι := fun y => (hfib y).toFinset
      have hmemfib : ∀ t : ι, t ∈ fib (H.symm (ξ t)) := fun t =>
        (hfib (H.symm (ξ t))).mem_toFinset.mpr (H.apply_symm_apply (ξ t)).symm
      let e1 : ι ≃ Σ y : U, {t : ι // t ∈ fib y} :=
        { toFun := fun t => ⟨H.symm (ξ t), ⟨t, hmemfib t⟩⟩
          invFun := fun p => p.2.1
          left_inv := fun _ => rfl
          right_inv := by
            rintro ⟨y, ⟨t, ht⟩⟩
            have hξt : ξ t = H y := (hfib y).mem_toFinset.mp ht
            have hy : H.symm (ξ t) = y := by rw [hξt, H.symm_apply_apply]
            subst hy
            rfl }
      let ι' : Type u := Σ y : U, Fin (fib y).card
      let eidx : ι ≃ ι' := e1.trans (Equiv.sigmaCongrRight fun y => (fib y).equivFin)
      have hlfF : LocallyFinite fun p : ι' => Set.range (i (eidx.symm p)) := by
        intro y
        obtain ⟨M, hM, hfinM⟩ := hlf (φ y)
        refine ⟨φ ⁻¹' M, H.continuous.continuousAt.preimage_mem_nhds hM, ?_⟩
        have hsub : {t : ι | (Set.range (i t) ∩ (φ ⁻¹' M)).Nonempty} ⊆
            {t : ι | (closure {ξ t} ∩ M).Nonempty} := by
          rintro t ⟨w, hw1, hw2⟩
          exact ⟨φ w, hcl t ▸ Set.mem_image_of_mem φ hw1, hw2⟩
        have h1 : {t : ι | (Set.range (i t) ∩ (φ ⁻¹' M)).Nonempty}.Finite := hfinM.subset hsub
        refine (h1.image eidx).subset fun p hp => ?_
        exact ⟨eidx.symm p, hp, eidx.apply_symm_apply p⟩
      let F : Chow.RatEquivFamily U n :=
        { ι := ι'
          W := fun p => W (eidx.symm p)
          i := fun p => i (eidx.symm p)
          isClosedImmersion := fun p => hiW (eidx.symm p)
          isIntegral := fun p => hint (eidx.symm p)
          genericPoint_mem := fun p => hdim (eidx.symm p)
          r := fun p => r (eidx.symm p)
          locallyFinite := hlfF }
      rw [Chow.mem_ratEquiv_iff]
      refine ⟨F, Function.locallyFinsuppWithin.ext fun y => ?_⟩
      rw [F.cycle_apply y, he s y, hfin (φ y)]
      rw [← finsum_comp_equiv eidx.symm]
      refine finsum_congr fun p => ?_
      rw [F.component_def p]
      exact hp (eidx.symm p) y
    exact (AddSubgroup.closure_le (AddSubgroup.comap e.toAddMonoidHom (Chow.RatEquiv U n))).mpr
      (fun s hs => hgen s hs) hα
  · -- Backward direction: a TauCeti `RatEquivFamily` lifts to a generator of `RatEquiv (schemeStack U) n`.
    intro hα
    rw [Chow.mem_ratEquiv_iff] at hα
    obtain ⟨F, hF⟩ := hα
    let ξ₀ : F.ι → StackPoints (schemeStack U) := fun j => φ (F.i j (genericPoint (F.W j)))
    have hξ₀ : ∀ j : F.ι, ∃ m : ℕ,
        @height _ (specializationPreorder (StackPoints (schemeStack U))) (ξ₀ j) = m ∧
          (m : ℤ) = n + 1 := by
      intro j
      obtain ⟨m, hm, hmn⟩ := Chow.mem_pointsOfDimension.mp (F.genericPoint_mem j)
      refine ⟨m, ?_, hmn⟩
      rw [show ξ₀ j = H (F.i j (genericPoint (F.W j))) from rfl, hheight,
        Scheme.Hom.height_apply_eq_height (F.i j), hm]
    have hf₀ : ∀ j : F.ι, ∃ f : (functionField (schemeStack U) (ξ₀ j))ˣ,
        ∀ y : U, div (schemeStack U) (ξ₀ j) f (φ y) = F.component j y := by
      intro j
      obtain ⟨f, hf⟩ := stackChowScheme_divBackward_coefficients k U n (F.i j)
        (F.genericPoint_mem j) (F.r j)
      exact ⟨f, fun y => by rw [F.component_def j]; exact hf y⟩
    choose f₀ hf₀ using hf₀
    have hcl₀ : ∀ j : F.ι, closure {ξ₀ j} = φ '' Set.range (F.i j) := by
      intro j
      have h1 : closure {F.i j (genericPoint (F.W j))} = Set.range (F.i j) := by
        have hclosed := (F.i j).isClosedEmbedding
        rw [← Set.image_singleton, hclosed.closure_image_eq,
          genericPoint_closure, Set.image_univ]
      rw [show ({ξ₀ j} : Set (StackPoints (schemeStack U))) = H '' {F.i j (genericPoint (F.W j))} by
        simp [ξ₀, hH]]
      rw [← H.image_closure, h1]
      rfl
    have hlf : LocallyFinite fun t : ULift.{u + 1} F.ι => closure {ξ₀ t.down} := by
      intro η
      obtain ⟨N, hN, hfinN⟩ := F.locallyFinite (H.symm η)
      refine ⟨H.symm ⁻¹' N, H.symm.continuous.continuousAt.preimage_mem_nhds hN, ?_⟩
      have hsub : {t : ULift.{u + 1} F.ι | (closure {ξ₀ t.down} ∩ (H.symm ⁻¹' N)).Nonempty} ⊆
          ULift.down ⁻¹' {j : F.ι | (Set.range (F.i j) ∩ N).Nonempty} := by
        rintro t ⟨w, hw1, hw2⟩
        rw [hcl₀ t.down] at hw1
        obtain ⟨u, hu, rfl⟩ := hw1
        refine ⟨u, hu, ?_⟩
        have hw2' : H.symm (H u) ∈ N := by simpa [hH] using hw2
        simpa using hw2'
      exact (hfinN.preimage ULift.down_injective.injOn).subset hsub
    have hmem : ∀ η, (α : Function.locallyFinsuppWithin
          (Set.univ : Set (StackPoints (schemeStack U))) ℤ) η =
        ∑ᶠ t : ULift.{u + 1} F.ι, div (schemeStack U) (ξ₀ t.down) (f₀ t.down) η := by
      intro η
      have hη : φ (H.symm η) = η := H.apply_symm_apply η
      have h1 : (α : Function.locallyFinsuppWithin
          (Set.univ : Set (StackPoints (schemeStack U))) ℤ) η = (e α : AlgebraicCycle U ℤ) (H.symm η) := by
        rw [he α (H.symm η)]
        exact congrArg (α : Function.locallyFinsuppWithin
          (Set.univ : Set (StackPoints (schemeStack U))) ℤ) hη.symm
      rw [h1, ← hF, F.cycle_apply (H.symm η)]
      rw [← finsum_comp_equiv (Equiv.ulift (α := F.ι))]
      refine finsum_congr fun t => ?_
      change F.component t.down (H.symm η) = div (schemeStack U) (ξ₀ t.down) (f₀ t.down) η
      rw [← hf₀ t.down (H.symm η), hη]
    exact AddSubgroup.subset_closure
      ⟨ULift.{u + 1} F.ι, fun t => ξ₀ t.down, fun t => f₀ t.down,
        fun t => hξ₀ t.down, hlf, hmem⟩

end HodgeAtoms.Stack
