module

public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.axis_degree
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.axis_length

public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.fibre_restriction
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.axis_coefficient
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.strict_axis_fibre
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.strict_axis_residue
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.strict_partition
import HodgeConjecture.Lemmas.AlgebraicGeometry.Cycle.Support
public section

open AlgebraicGeometry CategoryTheory Order TopologicalSpace
open TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry

open HodgeAtoms.Chow.FirstChernCapCommute

namespace HodgeAtoms.Stack

universe u

open SchemeFundamentalCyclePreparation

/-- Sum the strict branches over all components through a point of
the common locus. Their contribution is the degree times the sum of
products of the two generic multiplicities. -/
theorem regularSpecialization_strictAxisSum (k : Type u) [Field k] {X Y A Z T : Scheme.{u}}
    [AlgebraicGeometry.IsIntegral X] [AlgebraicGeometry.IsIntegral Y]
    [Y.Over (Spec (.of k))] [LocallyOfFiniteType (Y ↘ Spec (.of k))]
    [IsLocallyNoetherian A] [IsLocallyNoetherian X] [IsLocallyNoetherian Y]
    (p : X ⟶ Y) [IsFinite p] [IsDominant p]
    (i : A ⟶ Y) [IsClosedImmersion i]
    (l : T ⟶ Y) [IsClosedImmersion l] (m : Z ⟶ X) [IsClosedImmersion m]
    (q : Z ⟶ T) [IsFinite q] (sq : IsPullback m q p l) (x : T)
    (g s : Y.functionFieldˣ) (S : Finset X)
    (u : ∀ y : S, (X.presheaf.stalk y.val)ˣ)
    (hu : ∀ y : S, X.ord (p.functionFieldMap g.val) y.val = 0 →
      algebraMap _ X.functionField (u y).val = p.functionFieldMap g.val)
    {I : Type*} [Fintype I] (a : I → A) (ha : Function.Injective a)
    (c : I → ℤ)
    [∀ h, Fintype {y : X // p y = i (a h)}]
    (sel : ∀ h, {y : X // p y = i (a h)} → S)
    (hsel : ∀ h y, (sel h y).val = y.val)
    (hz : ∀ h y, X.ord (p.functionFieldMap g.val) (sel h y).val = 0)
    (ho : ∀ y : S, p y.val ∉ Set.range (fun h => i (a h)) →
      X.ord (p.functionFieldMap g.val) y.val = 0 →
      X.ord (p.functionFieldMap s.val) y.val = 0 ∨ l x ∉ closure {p y.val})
    (data : ∀ h, let b := a h
      b ∈ genericPoints A ∧ coheight (i b) = 1 ∧
      ∃ (D : Scheme.{u}) (hD : IsLocallyNoetherian D)
        (j : D ⟶ cycleComponent Y (i b)) (_ : IsClosedImmersion j)
        (d : D) (_ : d ∈ genericPoints D) (_ : coheight (j d) = 1)
        (r v : Y.presheaf.stalk (i b)) (t : (cycleComponent Y (i b)).functionFieldˣ)
        (w : (cycleComponent Y (i b)).presheaf.stalk (j d))
        (π : ∀ y : {y : X // p y = i b}, cycleComponent X y.val ⟶ cycleComponent Y (i b)),
        letI := hD
        (∀ y, IsFinite (π y)) ∧ (∀ y, IsDominant (π y)) ∧
        (∀ y, π y ≫ cycleComponentι Y (i b) = cycleComponentι X y.val ≫ p) ∧
        l x = cycleComponentι Y (i b) (j d) ∧
        algebraMap _ Y.functionField r = s.val ∧ algebraMap _ Y.functionField v = g.val ∧
        t.val = cycleComponentFunctionFieldEquiv (i b) (Y.residue (i b) v) ∧
        algebraMap _ (cycleComponent Y (i b)).functionField w = t.val ∧
        RingHom.ker (i.stalkMap b).hom = Ideal.span {r} ∧
        RingHom.ker (j.stalkMap d).hom = Ideal.span {w} ∧
        c h = genericComponentLengthCycle D d) :
    let fibre := (q.finite_preimage_singleton x).toFinset
    let R := fun y : S => Units.map ((cycleComponentFunctionFieldEquiv y.val).toMonoidHom.comp
      (X.residue y.val).hom.toMonoidHom) (u y)
    let D := fun (y : S) (z : Z) =>
      haveI : IsLocallyNoetherian (cycleComponent X y.val) :=
        LocallyOfFiniteType.isLocallyNoetherian (cycleComponentι X y.val)
      AlgebraicCycle.map (cycleComponentι X y.val) height height (AlgebraicCycle.div (R y)) (m z)
    (∑ y : S, if X.ord (p.functionFieldMap g.val) y.val = 0 then
      X.ord (p.functionFieldMap s.val) y.val * ∑ z ∈ fibre, D y z * (q.residueDegree z : ℤ)
      else 0) = (p.toRationalMap.topologicalDegree : ℤ) *
        ∑ h, genericComponentLengthCycle A (a h) * c h := by
  intro fibre R D
  rw [Finset.mul_sum]
  refine regularSpecialization_strictPartition (fun y => p y) (fun h => i (a h))
    (i.isClosedEmbedding.injective.comp ha) S _ _ sel hsel ?_ ?_
  · intro y hy
    split_ifs with h
    · rcases ho y hy h with hs | hn
      · rw [hs, zero_mul]
      refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun z hz => mul_eq_zero_of_left ?_ _)
      have hx : q z = x := (Set.Finite.mem_toFinset _).mp hz
      apply AlgebraicCycle.map_apply_eq_zero_of_notMem_range
      rintro ⟨b, hb⟩
      apply hn
      have hmem : m z ∈ closure {y.val} := by
        rw [← hb]
        exact (show Set.range (cycleComponentι X y.val) ⊆ closure {y.val} from
          (range_cycleComponentι X y.val).subset) ⟨b, rfl⟩
      rw [← hx, ← Scheme.Hom.comp_apply, ← sq.w, Scheme.Hom.comp_apply]
      exact (specializes_iff_mem_closure.mpr hmem).map p.continuous |>.mem_closure
    · rfl
  · intro h
    obtain ⟨ha', hx, D', hD, j, hj, d, hd, hco, r, v, t, w, π, hfin, hdom, hπ,
      hl, hr, hv, ht, hw, hi, hj', hc⟩ := data h
    rw [hc, ← mul_assoc]
    refine Eq.trans ?_ (regularSpecialization_strictAxisFibre k p i (a h) ha' hx j d hd hco
      s t r w hr hw hi hj' π l m q sq x hl hπ)
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [ite_eq_left (hz h y)]
    have eq := regularSpecialization_strictAxisResidue p (sel h y).val (i (a h))
      ((congrArg p.base (hsel h y)).trans y.property)
    have hh : (sel h y).val = y.val := hsel h y
    have hz_before := hz h y
    generalize he : sel h y = z at hh eq hz_before ⊢
    obtain ⟨y, hy⟩ := y
    obtain ⟨z, hz⟩ := z
    change z = y at hh
    subst z
    have hR : R ⟨y, hz⟩ = Units.map (π ⟨y, hy⟩).functionFieldMap.hom.toMonoidHom t :=
      eq (π ⟨y, hy⟩) (hπ _) g _ (hu ⟨y, hz⟩ hz_before) v hv t ht
    dsimp only [D]
    rw [hR]

end HodgeAtoms.Stack
