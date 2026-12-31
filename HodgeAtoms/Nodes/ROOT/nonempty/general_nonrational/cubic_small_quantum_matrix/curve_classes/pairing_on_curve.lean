module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.LineBundle.BaseChange
public import TauCeti.AlgebraicGeometry.IdealSheaf.VanishingIdeal
public import HodgeConjecture.Lemmas.AlgebraicGeometry.Cycle.Component.Dimension
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing_public.oneCyclePairing
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing_public.oneCyclePairing.api

@[expose] public section

open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry

universe u

namespace HodgeAtoms

open Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing
open Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.one_cycle_group (curveEquivalence)

/-- The kernel of a closed immersion from an integral scheme into `V` sending the generic point
to `x` is the vanishing ideal of the closure of `x`. -/
theorem ker_eq_vanishingIdeal_closure {D V : Scheme.{u}} [IsIntegral D] (j : D ⟶ V)
    [IsClosedImmersion j] {x : V} (hj : j.base (genericPoint D) = x) :
    j.ker = Scheme.IdealSheafData.vanishingIdeal ⟨closure {x}, isClosed_closure⟩ := by
  have hrange : Set.range j.base = closure {x} := by
    have h := j.isClosedEmbedding.closure_image_eq {genericPoint D}
    rw [Set.image_singleton, hj, (genericPoint_spec D).def, Set.image_univ] at h
    exact h.symm
  apply le_antisymm
  · have hs : j.ker.support = ⟨closure {x}, isClosed_closure⟩ := by
      ext1
      simp [Scheme.Hom.support_ker, hrange]
    rw [← hs, Scheme.IdealSheafData.vanishingIdeal_support]
    exact Scheme.IdealSheafData.le_radical _
  · exact Scheme.IdealSheafData.vanishingIdeal_le_ker_of_range_subset j hrange.le

/-- For a closed immersion from an integral scheme, the height of the image of the generic point
is the dimension of the source. -/
theorem topologicalKrullDim_eq_height_of_isClosedImmersion {D V : Scheme.{u}} [IsIntegral D]
    (j : D ⟶ V) [IsClosedImmersion j] :
    topologicalKrullDim D = (Order.height (j.base (genericPoint D)) : WithBot ℕ∞) := by
  let x : V := j.base (genericPoint D)
  have h1 : j.ker = _ := ker_eq_vanishingIdeal_closure j (x := x) rfl
  have hgen : cycleComponentι V x (genericPoint (cycleComponent V x)) = x := by
    rw [← cycleComponentGenericPoint_eq_genericPoint, cycleComponentι_genericPoint]
  have h2 := ker_eq_vanishingIdeal_closure (cycleComponentι V x) hgen
  have hk : (cycleComponentι V x).ker = j.ker := h2.trans h1.symm
  let φ : D ⟶ cycleComponent V x := IsClosedImmersion.lift (cycleComponentι V x) j hk.le
  have : IsIso φ := IsClosedImmersion.isIso_lift (cycleComponentι V x) j hk
  rw [← topologicalKrullDim_cycleComponent]
  exact IsHomeomorph.topologicalKrullDim_eq φ φ.homeomorph.isHomeomorph

/-- Let `V` be proper over a field `k`, let `x` be a point of height one, and let `i : C → V` be
a closed immersion over `k` of a curve over `k` sending the generic point of `C` to `x`. Then the
pairing of an invertible sheaf `L` with the cycle of `x` is the Euler degree of `i^* L`, whichever
such curve is used. -/
@[blueprint "ROOT.nonempty.general_nonrational.cubic_small_quantum_matrix.curve_classes.pairing_on_curve"]
theorem oneCyclePairing_single_eq_eulerDegree
    {k : Type u} [Field k] {V : Scheme.{u}} (f : V ⟶ Spec (.of k)) [IsProper f]
    (L : InvertibleSheaf V) (x : V) (hx : Order.height x = 1)
    (C : Scheme.{u}) [C.Over (Spec (.of k))] [C.IsCurveOver k] (i : C ⟶ V) [IsClosedImmersion i]
    (hf : i ≫ f = C ↘ Spec (.of k)) (hgen : i.base (genericPoint C) = x) :
    letI : CompactSpace V := QuasiCompact.compactSpace_of_compactSpace f
    oneCyclePairing f L ((curveEquivalence V).symm (Finsupp.single ⟨x, hx⟩ 1)) =
      ((InvertibleSheaf.pullback i).obj L).eulerDegree k := by
  classical
  let _ : CompactSpace V := QuasiCompact.compactSpace_of_compactSpace f
  have hker := fun (D : Scheme.{u}) [IsIntegral D] (j : D ⟶ V) [IsClosedImmersion j]
      (hj : j.base (genericPoint D) = x) => ker_eq_vanishingIdeal_closure j hj
  have key : ∀ (C' : Scheme.{u}) (hO' : C'.Over (Spec (.of k))) (_ : C'.IsCurveOver k)
      (i' : C' ⟶ V), IsClosedImmersion i' → i' ≫ f = (C' ↘ Spec (.of k)) →
      i'.base (genericPoint C') = x →
      ((InvertibleSheaf.pullback i').obj L).eulerDegree k =
        ((InvertibleSheaf.pullback i).obj L).eulerDegree k := by
    intro C' hO' hC' i' hi'closed hi'f hi'gen
    have := hi'closed
    have hkers : i'.ker = i.ker := (hker C' i' hi'gen).trans (hker C i hgen).symm
    let φ : C ⟶ C' := IsClosedImmersion.lift i' i hkers.le
    have : IsIso φ := IsClosedImmersion.isIso_lift i' i hkers
    have hφ : φ ≫ i' = i := IsClosedImmersion.lift_fac i' i hkers.le
    have hover : φ ≫ (C' ↘ Spec (.of k)) = C ↘ Spec (.of k) := by
      rw [← hi'f, ← Category.assoc, hφ, hf]
    have : IsIso (Spec.map (CommRingCat.ofHom (algebraMap k k))) := by
      have : CommRingCat.ofHom (algebraMap k k) = 𝟙 _ := rfl
      rw [this]
      infer_instance
    have H : IsPullback φ (C ↘ Spec (.of k)) (C' ↘ Spec (.of k))
        (Spec.map (CommRingCat.ofHom (algebraMap k k))) := by
      refine IsPullback.of_horiz_isIso ⟨?_⟩
      have : CommRingCat.ofHom (algebraMap k k) = 𝟙 _ := rfl
      rw [this, Spec.map_id, Category.comp_id, hover]
    have : CompactSpace C' := QuasiCompact.compactSpace_of_compactSpace (C' ↘ Spec (.of k))
    have : QuasiSeparatedSpace C' :=
      quasiSeparatedSpace_of_quasiSeparated (C' ↘ Spec (.of k))
    have hdeg := LineBundleClass.eulerDegree_pullback H
      (LineBundleClass.mk ((InvertibleSheaf.pullback i').obj L))
    rw [LineBundleClass.eulerDegree_mk, ← LineBundleClass.pullback_mk,
      LineBundleClass.pullback_comp, hφ, LineBundleClass.pullback_mk,
      LineBundleClass.eulerDegree_mk] at hdeg
    exact hdeg.symm
  let rep := exists_integral_curve_representative f x hx
  have hs := Classical.choose_spec (Classical.choose_spec
    (Classical.choose_spec (Classical.choose_spec rep)))
  have hsingle : Finsupp.toFreeAddCommGroup
      (Finsupp.single (⟨x, hx⟩ : {y : V // Order.height y = 1}) (1 : ℤ)) =
        FreeAddCommGroup.of ⟨x, hx⟩ := by
    simp
  rw [oneCyclePairing_eq]
  change (FreeAddCommGroup.lift _) (Finsupp.toFreeAddCommGroup
    (curveEquivalence V ((curveEquivalence V).symm (Finsupp.single ⟨x, hx⟩ 1)))) = _
  rw [LinearEquiv.apply_symm_apply, hsingle, FreeAddCommGroup.lift_apply_of]
  exact key (Classical.choose rep) (Classical.choose (Classical.choose_spec rep))
    (Classical.choose (Classical.choose_spec (Classical.choose_spec rep)))
    (Classical.choose (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec rep))))
    hs.1 hs.2.1 hs.2.2

end HodgeAtoms
