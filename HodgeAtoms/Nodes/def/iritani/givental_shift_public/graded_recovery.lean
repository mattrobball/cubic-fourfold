module

public import HodgeAtoms.Nodes.«def».iritani.total_degree_novikov_completion
public import HodgeAtoms.Nodes.«def».iritani.localized_borel_loop_degree
public import HodgeAtoms.Nodes.«def».iritani.borel_cohomology_ring_public.localizedBorelPullback
import HodgeAtoms.Nodes.«def».iritani.total_degree_novikov_completion.api
import HodgeAtoms.Nodes.«def».iritani.localized_borel_loop_degree.api
import HodgeAtoms.Nodes.«def».iritani.borel_cohomology_ring.api
import HodgeAtoms.Nodes.«def».iritani.borel_cohomology_ring_carriers_public.borelLoopGrading.api
import HodgeAtoms.Nodes.«def».iritani.borel_cohomology_ring_public.borelLoopPullback.api
import HodgeAtoms.Nodes.«def».iritani.borel_cohomology_ring_public.localizedBorelPullback.api
import HodgeAtoms.Nodes.«def».iritani.borel_trivial_action_localized_equiv_public.borelLoopIsScalarTower
import Mathlib.RingTheory.GradedAlgebra.RingHom
import TauCeti.RingTheory.NovikovSeries.Map

public noncomputable section

namespace HodgeAtoms
open TauCeti

/-- Localized restriction acts on homogeneous numerators degree by degree. -/
theorem localizedBorelPullback_mem_degree {Y Y' : Type}
    [TopologicalSpace Y] [MulAction ℂˣ Y] [ContinuousSMul ℂˣ Y]
    [TopologicalSpace Y'] [MulAction ℂˣ Y'] [ContinuousSMul ℂˣ Y']
    (f : C(Y, Y')) (hf : ∀ (t : ℂˣ) (y : Y), f (t • y) = t • f y)
    (d : ℤ) (x : LocalizedBorelLoopCohomology Y' ℂ) (hx : x ∈ localizedBorelLoopDegree Y' ℂ d) :
    localizedBorelPullback (R := ℂ) f hf x ∈ localizedBorelLoopDegree Y ℂ d := by
  have coeff (a : BorelCohomologyRing Y' ℂ) (k : ℕ) :
      borelCohomologyRingPullback (R := ℂ) f hf a k =
        (borelRestriction (ModuleCat.of ℂ ℂ) f hf k).hom (a k) := by
    induction a using DirectSum.induction_on with
    | zero => rw [map_zero, DirectSum.zero_apply, DirectSum.zero_apply, map_zero]
    | add a b ha hb => rw [map_add, DirectSum.add_apply, DirectSum.add_apply, map_add, ha, hb]
    | of i a =>
      have hi := borelCohomologyRingPullback_apply_of (R := ℂ) f hf i a
      rw [DirectSum.lof_eq_of, DirectSum.lof_eq_of] at hi
      rw [hi]
      by_cases e : k = i
      · subst k
        rw [DirectSum.of_eq_same, DirectSum.of_eq_same]
      · rw [DirectSum.of_eq_of_ne _ _ _ e, DirectSum.of_eq_of_ne _ _ _ e, map_zero]
  let φ := localizedBorelPullback (R := ℂ) f hf
  let G := localizedBorelLoopDegree Y ℂ d
  rw [localizedBorelLoopDegree_eq_span] at hx
  refine Submodule.span_induction (p := fun y _ => φ y ∈ G) ?_ ?_ ?_ ?_ hx
  · rintro _ ⟨p, n, s, m, hp, hs, hd, rfl⟩
    have h : borelLoopPullback (R := ℂ) f hf p ∈ borelLoopGrading Y n := by
      rw [borelLoopPullback_apply, mem_borelLoopGrading_iff]
      intro j k he
      rw [Polynomial.coeff_map]
      change borelCohomologyRingPullback (R := ℂ) f hf (p.coeff j) k = 0
      rw [coeff, (mem_borelLoopGrading_iff _ _ _).mp hp j k he, map_zero]
    dsimp only [G, φ]
    rw [localizedBorelLoopDegree_eq_span]
    apply Submodule.subset_span
    refine ⟨_, n, s, m, h, hs, hd, ?_⟩
    rw [localizedBorelPullback_eq_lTensor, LinearMap.lTensor_tmul]
    rfl
  · rw [map_zero]
    exact G.zero_mem
  · intro a b _ _ ha hb
    rw [map_add]
    exact G.add_mem ha hb
  · intro c a _ ha
    have e : φ (c • a) = c • φ a := map_smul (φ.restrictScalars ℂ) c a
    rw [e]
    exact G.smul_mem c ha

/-- A product restriction respecting degree reflects finite total-degree support.
Project a coefficient in the source before restricting to see that inverse
restriction preserves degree on each of the three summands. -/
theorem totalDegreeNovikov_recover_three
    {K R A B C M : Type*} [CommRing K] [Ring R] [Ring A] [Ring B] [Ring C]
    [Algebra K R] [Algebra K A] [Algebra K B] [Algebra K C] [AddCommMonoid M]
    {N : M →+ ℝ} (w : M →+ ℤ)
    (G : ℤ → Submodule K R) (U : ℤ → Submodule K A)
    (V : ℤ → Submodule K B) (W : ℤ → Submodule K C)
    [SetLike.GradedMonoid G] [SetLike.GradedMonoid U]
    [SetLike.GradedMonoid V] [SetLike.GradedMonoid W]
    (hG : DirectSum.IsInternal G) (hU : DirectSum.IsInternal U)
    (hV : DirectSum.IsInternal V) (hW : DirectSum.IsInternal W)
    (e : R ≃+* A × B × C)
    (he : ∀ d x, x ∈ G d → (e x).1 ∈ U d ∧ (e x).2.1 ∈ V d ∧ (e x).2.2 ∈ W d)
    (f : NovikovSeries R M N) (a : NovikovSeries A M N) (b : NovikovSeries B M N)
    (c : NovikovSeries C M N) (hf : ∀ q, e (f.coeff q) = (a.coeff q, b.coeff q, c.coeff q))
    (ha : a ∈ (totalDegreeNovikovToSeries N U w).range)
    (hb : b ∈ (totalDegreeNovikovToSeries N V w).range)
    (hc : c ∈ (totalDegreeNovikovToSeries N W w).range) :
    f ∈ (totalDegreeNovikovToSeries N G w).range := by
  have back (d : ℤ) (x : A × B × C) (hx : x.1 ∈ U d) (hy : x.2.1 ∈ V d)
      (hz : x.2.2 ∈ W d) : e.symm x ∈ G d := by
    let : GradedRing G := { ‹SetLike.GradedMonoid G›, DirectSum.IsInternal.chooseDecomposition G hG with }
    let : GradedRing U := { ‹SetLike.GradedMonoid U›, DirectSum.IsInternal.chooseDecomposition U hU with }
    let : GradedRing V := { ‹SetLike.GradedMonoid V›, DirectSum.IsInternal.chooseDecomposition V hV with }
    let : GradedRing W := { ‹SetLike.GradedMonoid W›, DirectSum.IsInternal.chooseDecomposition W hW with }
    let p : GradedRingHom G U :=
      ⟨(RingHom.fst _ _).comp e.toRingHom, fun h => (he _ _ h).1⟩
    let q : GradedRingHom G V :=
      ⟨((RingHom.fst _ _).comp (RingHom.snd _ _)).comp e.toRingHom, fun h => (he _ _ h).2.1⟩
    let r : GradedRingHom G W :=
      ⟨((RingHom.snd _ _).comp (RingHom.snd _ _)).comp e.toRingHom, fun h => (he _ _ h).2.2⟩
    let y := e.symm x
    have ex : e y = x := e.apply_symm_apply x
    have eq : (DirectSum.decompose G y d : R) = y := by
      apply e.injective
      refine Prod.ext ?_ (Prod.ext ?_ ?_)
      · exact (GradedRingHom.map_directSumDecompose G U p (x := y) (i := d)).trans
          (DirectSum.decompose_of_mem_same U (show (e y).1 ∈ U d by rw [ex]; exact hx))
      · exact (GradedRingHom.map_directSumDecompose G V q (x := y) (i := d)).trans
          (DirectSum.decompose_of_mem_same V (show (e y).2.1 ∈ V d by rw [ex]; exact hy))
      · exact (GradedRingHom.map_directSumDecompose G W r (x := y) (i := d)).trans
          (DirectSum.decompose_of_mem_same W (show (e y).2.2 ∈ W d by rw [ex]; exact hz))
    change y ∈ G d
    rw [← eq]
    exact (DirectSum.decompose G y d).property
  let inv := e.symm.toAddEquiv.toAddMonoidHom
  let i : A →+ R := inv.comp (AddMonoidHom.inl _ _)
  let j : B →+ R := inv.comp ((AddMonoidHom.inr _ _).comp (AddMonoidHom.inl _ _))
  let k : C →+ R := inv.comp ((AddMonoidHom.inr _ _).comp (AddMonoidHom.inr _ _))
  have hi (d : ℤ) (x : A) (h : x ∈ U d) : i x ∈ G d :=
    back d (x, 0, 0) h (V d).zero_mem (W d).zero_mem
  have hj (d : ℤ) (x : B) (h : x ∈ V d) : j x ∈ G d :=
    back d (0, x, 0) (U d).zero_mem h (W d).zero_mem
  have hk (d : ℤ) (x : C) (h : x ∈ W d) : k x ∈ G d :=
    back d (0, 0, x) (U d).zero_mem (V d).zero_mem h
  have h : ∃ t > (0 : ℝ), ∀ m, N (AddMonoidHom.id M m) = t * N m :=
    ⟨1, one_pos, fun _ => (one_mul _).symm⟩
  have eq : f = NovikovSeries.map (N' := N) i (AddMonoidHom.id M) h a +
      NovikovSeries.map (N' := N) j (AddMonoidHom.id M) h b +
      NovikovSeries.map (N' := N) k (AddMonoidHom.id M) h c := by
    apply NovikovSeries.ext
    intro m
    have hi' : (NovikovSeries.map (N' := N) i (AddMonoidHom.id M) h a).coeff m = i (a.coeff m) :=
      NovikovSeries.coeff_map_of_injective i (AddMonoidHom.id M) h (fun _ _ u => u) a m
    have hj' : (NovikovSeries.map (N' := N) j (AddMonoidHom.id M) h b).coeff m = j (b.coeff m) :=
      NovikovSeries.coeff_map_of_injective j (AddMonoidHom.id M) h (fun _ _ u => u) b m
    have hk' : (NovikovSeries.map (N' := N) k (AddMonoidHom.id M) h c).coeff m = k (c.coeff m) :=
      NovikovSeries.coeff_map_of_injective k (AddMonoidHom.id M) h (fun _ _ u => u) c m
    rw [NovikovSeries.coeff_add, NovikovSeries.coeff_add, hi', hj', hk']
    change _ = e.symm (a.coeff m, 0, 0) + e.symm (0, b.coeff m, 0) + e.symm (0, 0, c.coeff m)
    apply e.injective
    rw [hf, map_add, map_add, e.apply_symm_apply, e.apply_symm_apply, e.apply_symm_apply]
    simp only [Prod.mk_add_mk, add_zero, zero_add]
  rw [eq]
  let out := (totalDegreeNovikovToSeries N G w).range
  exact out.add_mem (out.add_mem (totalDegreeNovikovCompletion.map_mem_range G i hi h ha)
    (totalDegreeNovikovCompletion.map_mem_range G j hj h hb))
    (totalDegreeNovikovCompletion.map_mem_range G k hk h hc)

end HodgeAtoms
