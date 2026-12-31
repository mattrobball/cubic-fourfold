module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.Curves.StableMaps.Stable.Basic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.stable_reduction_existence.auxiliary_marks_stabilize.etale_sections_through_opens
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.stable_reduction_existence.auxiliary_marks_stabilize.component_smooth_opens
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.stable_reduction_existence.auxiliary_marks_stabilize.stable_fiber_three_markings
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.stable_reduction_existence.auxiliary_marks_stabilize.stable_on_cover
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.stable_reduction_existence.auxiliary_marks_stabilize.sections_over_local_base

public section
open AlgebraicGeometry CategoryTheory Limits TauCeti.AlgebraicGeometry
namespace HodgeAtoms
open HodgeAtoms.Stack

/-- When arity is free, any map over an algebraically closed field can be stabilized without
changing the curve or losing any of its markings. -/
@[blueprint "HodgeAtoms.seidelStabilizeMarks"]
theorem seidelStabilizeMarks {K : Type} [Field K] [IsAlgClosed K] {V : Scheme.{0}} {q : V ⟶ Spec (.of K)}
    [LocallyOfFiniteType q] {n : ℕ} (F : PrestableMap q n) :
    ∃ (r : ℕ) (W : PrestableMap q (n + r)),
      W.reindex (Fin.castAddEmb r) = F ∧ W.IsStableMap := by
  classical
  let f := F.curve.toBase
  let x := IsLocalRing.closedPoint K
  let T : Set F.curve.total := Set.range fun j => F.curve.marking j x
  have hTc : IsClosed T := by
    unfold T
    rw [← Set.iUnion_singleton_eq_range]
    refine isClosed_iUnion_of_finite fun j => ?_
    have h : Set.range (F.curve.marking j) = {F.curve.marking j x} :=
      Set.eq_singleton_iff_unique_mem.2 ⟨⟨_, rfl⟩, by
        rintro _ ⟨y, rfl⟩
        exact congrArg _ (Subsingleton.elim _ _)⟩
    exact h ▸ (F.curve.marking j).isClosedEmbedding.isClosed_range
  have : IsLocallyNoetherian F.curve.total := LocallyOfFiniteType.isLocallyNoetherian f
  have : CompactSpace F.curve.total := QuasiCompact.compactSpace_of_compactSpace f
  have : AlgebraicGeometry.IsNoetherian F.curve.total := {}
  let I := irreducibleComponents F.curve.total
  have : Finite I := TopologicalSpace.NoetherianSpace.finite_irreducibleComponents.to_subtype
  choose U ho hi hs he hd using fun E : I =>
    exists_infinite_open_subset_irreducibleComponent f E.2 hTc (Set.finite_range _)
  obtain ⟨r, ⟨φ⟩⟩ := Finite.exists_equiv_fin (I × Fin 3)
  let s := 𝟙 (Spec (.of K))
  let π := pullback.fst f s
  have hπ : IsIso π := by unfold π s; infer_instance
  let O : Fin r → Set ↥(pullback f s) := fun i => π ⁻¹' U (φ.symm i).1
  have hinf : ∀ i, (O i).Infinite := by
    intro i hh
    apply hi (φ.symm i).1
    have h := hh.image π
    unfold O at h
    rwa [Set.image_preimage_eq _ (show Function.Surjective π from π.homeomorph.surjective)] at h
  obtain ⟨_, _, _, _, _, p, _, _, _, hp, hpU, hinj⟩ :=
    exists_etale_sections_mem_opens_geometricFiber f s r O
      (fun i => (ho _).preimage π.continuous) hinf (fun i _ h => hs _ h)
  let a : Fin r → (Spec (.of K) ⟶ F.curve.total) := fun i => p i ≫ π
  have ha (i : Fin r) : a i x ∈ U (φ.symm i).1 := by
    exact Set.mem_of_eq_of_mem (Scheme.Hom.comp_apply (p i) π x) (hpU i)
  let m : Fin (n + r) → (Spec (.of K) ⟶ F.curve.total) := Fin.addCases F.curve.marking a
  have ml (i : Fin n) : m (Fin.castAdd r i) = F.curve.marking i := Fin.addCases_left i
  have mr (i : Fin r) : m (Fin.natAdd n i) = a i := Fin.addCases_right i
  have hw : ∀ i, m i ≫ f = 𝟙 _ := by
    refine Fin.addCases (fun i => ?_) (fun i => ?_)
    · rw [ml]; exact F.curve.marking_comp_toBase i
    · rw [mr]; unfold a π
      rw [Category.assoc, pullback.condition, ← Category.assoc, hp, Category.id_comp]
  have hne (i j) : a i x ≠ F.curve.marking j x := fun h =>
    Set.disjoint_left.mp (hd _) (ha i) ⟨j, h.symm⟩
  have hdis : Pairwise fun i j => Disjoint (Set.range (m i)) (Set.range (m j)) := by
    intro i j hij
    apply disjoint_range_of_apply_closedPoint_ne _ _ (hw i) (hw j)
    revert hij
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;>
      refine Fin.addCases (fun j => ?_) (fun j => ?_) j <;> intro h e
    · rw [ml, ml] at e
      exact F.curve.marking_apply_ne (fun he => h (congrArg _ he)) _ e
    · rw [ml, mr] at e; exact hne j i e.symm
    · rw [mr, ml] at e; exact hne i j e
    · rw [mr, mr] at e
      unfold a at e
      have heq := (Scheme.Hom.comp_apply (p i) π x).symm.trans
        (e.trans (Scheme.Hom.comp_apply (p j) π x))
      exact h (congrArg _ (hinj (π.homeomorph.injective heq)))
  have hsm : ∀ i, Set.range (m i) ⊆ f.smoothLocus := by
    refine Fin.addCases (fun i => ?_) (fun i => ?_)
    · rw [ml]; exact F.curve.range_marking_subset_smoothLocus i
    · rw [mr]
      exact range_subset_of_apply_closedPoint_mem _ _ (hs _ (ha i))
  let C : PointedPrestableFamily (Spec (.of K)) (n + r) :=
    ⟨F.curve.total, f, m, hw, hdis, hsm⟩
  let W : PrestableMap q (n + r) := ⟨C, F.map, F.w⟩
  refine ⟨r, W, ?_, isStableMap_of_isStableFiber W ?_⟩
  · have aux (b : Fin n → (Spec (.of K) ⟶ F.curve.total)) (h1 h2 h3)
        (hb : ∀ i, b i = F.curve.marking i) :
        (⟨⟨F.curve.total, F.curve.toBase, b, h1, h2, h3⟩, F.map, F.w⟩ :
          PrestableMap q n) = F := by
      obtain rfl : b = F.curve.marking := funext hb
      rfl
    exact aux (fun i => m (Fin.castAdd r i)) _ _ _ ml
  refine isStableFiber_of_three_markings W fun E hE => ?_
  let e : I := ⟨E, hE⟩
  refine ⟨⟨fun j => Fin.natAdd n (φ (e,j)), fun i j h =>
    congrArg Prod.snd (φ.injective (Fin.natAdd_injective _ _ h))⟩, fun j => ?_⟩
  change m (Fin.natAdd n (φ (e,j))) x ∈ E
  rw [mr]
  have h := he _ (ha (φ (e,j)))
  rw [φ.symm_apply_apply] at h
  exact h

end HodgeAtoms
