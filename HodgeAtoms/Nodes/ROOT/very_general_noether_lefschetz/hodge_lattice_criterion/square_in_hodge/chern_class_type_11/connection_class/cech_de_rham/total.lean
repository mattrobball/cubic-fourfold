module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».cech_to_sheaf_cohomology_comparison
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.sheaf_singular_comparison.comparison.singular_to_sheaf
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.hyperplane_cycle_class.cochain_model_comparison
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hodge_component.de_rham_class
public import HodgeAtoms.Nodes.ROOT.very_general_noether_lefschetz.hodge_lattice_criterion.square_in_hodge.chern_class_type_11.integer_to_complex
public import Other.AlgebraicTopology.Sheaf.MapOfLocalStalks
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing.topological_duality.poincare_cup_product_nondegenerate.canonical_cohomology_cap_evaluation_comparison.betti_hc_cochain_iso
import TauCeti.AlgebraicTopology.Singular.Subdivision.Small.Equiv
import TauCeti.AlgebraicTopology.Singular.Subdivision.Small.Chains
import TauCeti.AlgebraicTopology.Singular.Basic
import TauCeti.Algebra.Homology.LinearYoneda
import TauCeti.Algebra.Homology.ModuleCat.Basic

import HodgeAtoms.Nodes.ROOT.very_general_noether_lefschetz.hodge_lattice_criterion.square_in_hodge.chern_class_type_11.connection_class.cech_de_rham.sheaf_boundary
import HodgeAtoms.Nodes.ROOT.very_general_noether_lefschetz.hodge_lattice_criterion.square_in_hodge.chern_class_type_11.connection_class.cech_de_rham.smooth_class
import HodgeAtoms.Nodes.ROOT.very_general_noether_lefschetz.hodge_lattice_criterion.square_in_hodge.chern_class_type_11.connection_class.cech_de_rham.smooth_exact
import HodgeAtoms.Nodes.ROOT.very_general_noether_lefschetz.hodge_lattice_criterion.square_in_hodge.chern_class_type_11.connection_class.cech_de_rham.sheaf_image
import HodgeAtoms.Nodes.ROOT.very_general_noether_lefschetz.hodge_lattice_criterion.square_in_hodge.chern_class_type_11.connection_class.cech_de_rham.singular_edge_descent

public section

open CategoryTheory Limits Opposite TopologicalSpace
open scoped Manifold ContDiff

attribute [local instance 2000] ModuleCat.Algebra.instLinear

namespace HodgeAtoms

/-- The small integral cocycle underlying step 1 of assessment 643: the
values of `cechDeRham_total_integralCycle` on triangles subordinate to the
cover, as a cycle in the cochain complex of the small singular subcomplex.
Route: choose an index per small triangle; independence is `htri` on faces
2, 0, 1; the cycle condition is `d^2 = 0` on a tetrahedron contained in one
cover set, via `SSet.ιChainComplex_d` twice. -/
theorem cechDeRham_total_smallCycle {Y : Type} [TopologicalSpace Y]
    {κ : Type} (U : κ → Opens Y) (hU : IsOpenCover U)
    (A : κ → C(Convexity.StdSimplex ℝ (Fin 2), Y) → ℤ)
    (htri : ∀ j k (σ₁ σ₂ σ₃ : C(Convexity.StdSimplex ℝ (Fin 2), Y)),
      (∃ i, Set.range σ₁ ⊆ (U i : Set Y)) →
      (∃ i, Set.range σ₂ ⊆ (U i : Set Y)) →
      (∃ i, Set.range σ₃ ⊆ (U i : Set Y)) →
      σ₂ (Convexity.StdSimplex.single (0 : Fin 2)) =
        σ₁ (Convexity.StdSimplex.single (1 : Fin 2)) →
      σ₃ (Convexity.StdSimplex.single (0 : Fin 2)) =
        σ₁ (Convexity.StdSimplex.single (0 : Fin 2)) →
      σ₃ (Convexity.StdSimplex.single (1 : Fin 2)) =
        σ₂ (Convexity.StdSimplex.single (1 : Fin 2)) →
      (∀ v, σ₁ v ∈ U j) → (∀ v, σ₁ v ∈ U k) →
      (∀ v, σ₂ v ∈ U j) → (∀ v, σ₂ v ∈ U k) →
      (∀ v, σ₃ v ∈ U j) → (∀ v, σ₃ v ∈ U k) →
      A k σ₁ + A k σ₂ - A k σ₃ = A j σ₁ + A j σ₂ - A j σ₃) :
    let X := TopCat.of Y
    let S := X.smallSingularSubcomplex (fun i => (U i : Set Y))
    ∃ cs : (((S : SSet).chainComplex (ModuleCat.of ℤ ℤ)).linearYonedaObj ℤ
        (ModuleCat.of ℤ ℤ)).cycles 2,
      ∀ (t : (S : SSet).obj (Opposite.op (SimplexCategory.mk 2))) (j : κ),
        (∀ v, (X.toSSetObjEquiv _ t.val) v ∈ U j) →
        TauCeti.cochainValuesEquiv ℤ (ModuleCat.of ℤ ℤ) (S : SSet) 2
            ((((S : SSet).chainComplex (ModuleCat.of ℤ ℤ)).linearYonedaObj ℤ
              (ModuleCat.of ℤ ℤ)).iCycles 2 cs) t
          = A j ((X.toSSetObjEquiv _ t.val).simplexFace 0)
            - A j ((X.toSSetObjEquiv _ t.val).simplexFace 1)
            + A j ((X.toSSetObjEquiv _ t.val).simplexFace 2) := by
  classical
  set X : TopCat := TopCat.of Y with hXdef
  set Ssets : κ → Set Y := fun i => (U i : Set Y) with hSsetsdef
  set S := X.smallSingularSubcomplex Ssets with hSdef
  set R : ModuleCat ℤ := ModuleCat.of ℤ ℤ with hRdef
  have hex : ∀ t : (S : SSet).obj (Opposite.op (SimplexCategory.mk 2)),
      ∃ i, Set.range (X.toSSetObjEquiv _ t.val) ⊆ Ssets i := by
    intro t
    exact (TopCat.mem_smallSingularSubcomplex_iff X Ssets t.val).mp t.2
  choose idx hidx using hex
  have hface_pt : ∀ (σ : C(Convexity.StdSimplex ℝ (Fin 3), Y)) (a : Fin 3)
      (x : Fin 2), σ.simplexFace a (Convexity.StdSimplex.single x) =
      σ (Convexity.StdSimplex.single (a.succAbove x)) := by
    intro σ a x
    rw [ContinuousMap.simplexFace_apply, Convexity.StdSimplex.map_single]
  have hface_range : ∀ (σ : C(Convexity.StdSimplex ℝ (Fin 3), Y)) (a : Fin 3)
      (i : κ), Set.range σ ⊆ (U i : Set Y) →
      ∃ j, Set.range (σ.simplexFace a) ⊆ (U j : Set Y) := by
    intro σ a i hi
    refine ⟨i, fun y hy => ?_⟩
    obtain ⟨v, rfl⟩ := hy
    rw [ContinuousMap.simplexFace_apply]
    exact hi ⟨v.map a.succAbove, rfl⟩
  have hval : ∀ (t : (S : SSet).obj (Opposite.op (SimplexCategory.mk 2)))
      (j : κ), (∀ v, (X.toSSetObjEquiv _ t.val) v ∈ U j) →
      A (idx t) ((X.toSSetObjEquiv _ t.val).simplexFace 0)
        - A (idx t) ((X.toSSetObjEquiv _ t.val).simplexFace 1)
        + A (idx t) ((X.toSSetObjEquiv _ t.val).simplexFace 2)
      = A j ((X.toSSetObjEquiv _ t.val).simplexFace 0)
        - A j ((X.toSSetObjEquiv _ t.val).simplexFace 1)
        + A j ((X.toSSetObjEquiv _ t.val).simplexFace 2) := by
    intro t j hj
    have hj' : ∀ (a : Fin 3) (v),
        ((X.toSSetObjEquiv _ t.val).simplexFace a) v ∈ U j := by
      intro a v
      rw [ContinuousMap.simplexFace_apply]
      exact hj _
    have hi' : ∀ (a : Fin 3) (v),
        ((X.toSSetObjEquiv _ t.val).simplexFace a) v ∈ U (idx t) := by
      intro a v
      rw [ContinuousMap.simplexFace_apply]
      exact hidx t ⟨v.map a.succAbove, rfl⟩
    have hm1 : ((X.toSSetObjEquiv _ t.val).simplexFace 0)
          (Convexity.StdSimplex.single (0 : Fin 2)) =
        ((X.toSSetObjEquiv _ t.val).simplexFace 2)
          (Convexity.StdSimplex.single (1 : Fin 2)) := by
      rw [hface_pt, hface_pt]
      have he : (0 : Fin 3).succAbove (0 : Fin 2) =
          (2 : Fin 3).succAbove (1 : Fin 2) := by decide
      rw [he]
    have hm2 : ((X.toSSetObjEquiv _ t.val).simplexFace 1)
          (Convexity.StdSimplex.single (0 : Fin 2)) =
        ((X.toSSetObjEquiv _ t.val).simplexFace 2)
          (Convexity.StdSimplex.single (0 : Fin 2)) := by
      rw [hface_pt, hface_pt]
      have he : (1 : Fin 3).succAbove (0 : Fin 2) =
          (2 : Fin 3).succAbove (0 : Fin 2) := by decide
      rw [he]
    have hm3 : ((X.toSSetObjEquiv _ t.val).simplexFace 1)
          (Convexity.StdSimplex.single (1 : Fin 2)) =
        ((X.toSSetObjEquiv _ t.val).simplexFace 0)
          (Convexity.StdSimplex.single (1 : Fin 2)) := by
      rw [hface_pt, hface_pt]
      have he : (1 : Fin 3).succAbove (1 : Fin 2) =
          (0 : Fin 3).succAbove (1 : Fin 2) := by decide
      rw [he]
    have h := htri j (idx t)
      ((X.toSSetObjEquiv _ t.val).simplexFace 2)
      ((X.toSSetObjEquiv _ t.val).simplexFace 0)
      ((X.toSSetObjEquiv _ t.val).simplexFace 1)
      (hface_range _ _ _ (hidx t)) (hface_range _ _ _ (hidx t))
      (hface_range _ _ _ (hidx t)) hm1 hm2 hm3
      (hj' 2) (hi' 2) (hj' 0) (hi' 0) (hj' 1) (hi' 1)
    omega
  have hcontδ : ∀ (n : ℕ) (p : Fin (n + 2))
      (t : (S : SSet).obj (Opposite.op (SimplexCategory.mk (n + 1)))),
      X.toSSetObjEquiv _ (((S : SSet).δ p t).val) =
        (X.toSSetObjEquiv _ t.val).simplexFace p := by
    intro n p t
    have hv : (((S : SSet).δ p t).val) =
        (TopCat.toSSet.obj X).δ p t.val := rfl
    rw [hv]
    have h := TopCat.toSSetObjEquiv_symm_δ (X.toSSetObjEquiv _ t.val) p
    rw [Equiv.symm_apply_apply] at h
    have h2 := congrArg (X.toSSetObjEquiv _) h
    simpa using h2
  have hdeval : ∀ (n : ℕ) (φ : (((S : SSet).chainComplex R).linearYonedaObj ℤ R).X n)
      (s : (S : SSet).obj (Opposite.op (SimplexCategory.mk (n + 1)))),
      TauCeti.cochainValuesEquiv ℤ R (S : SSet) (n + 1)
          (((((S : SSet).chainComplex R).linearYonedaObj ℤ R).d n (n + 1)) φ) s
        = ∑ i : Fin (n + 2), (-1 : ℤ) ^ (i : ℕ) •
            TauCeti.cochainValuesEquiv ℤ R (S : SSet) n φ
              ((S : SSet).δ i s) := by
    intro n φ s
    have hdchain : (((S : SSet).chainComplex R).d (n + 1) n)
          ((((S : SSet).ιChainComplex (R := R) s).hom 1))
        = ∑ i : Fin (n + 2), (-1 : ℤ) ^ (i : ℕ) •
            ((((S : SSet).ιChainComplex (R := R) ((S : SSet).δ i s)).hom 1)) := by
      have h := SSet.ιChainComplex_d (S : SSet) R s
      calc (((S : SSet).chainComplex R).d (n + 1) n)
              ((((S : SSet).ιChainComplex (R := R) s).hom 1))
          = ((((S : SSet).ιChainComplex (R := R) s) ≫
              (((S : SSet).chainComplex R).d (n + 1) n)).hom 1) := rfl
        _ = (∑ i : Fin (n + 2), (-1 : ℤ) ^ (i : ℕ) •
              ((S : SSet).ιChainComplex (R := R) ((S : SSet).δ i s))).hom 1 := by
            rw [h]
        _ = ∑ i : Fin (n + 2), (-1 : ℤ) ^ (i : ℕ) •
              ((((S : SSet).ιChainComplex (R := R) ((S : SSet).δ i s)).hom 1)) := by
            simp
    have hdφ : (((((S : SSet).chainComplex R).linearYonedaObj ℤ R).d n (n + 1)) φ) =
        (((S : SSet).chainComplex R).d (n + 1) n) ≫ φ :=
      TauCeti.ChainComplex.linearYonedaObj_d_apply n (n + 1) φ
    simp only [TauCeti.cochainValuesEquiv_apply]
    rw [hdφ, ModuleCat.comp_apply, hdchain]
    simp [map_sum]
  set sval : (S : SSet).obj (Opposite.op (SimplexCategory.mk 2)) → ℤ := fun t =>
    A (idx t) ((X.toSSetObjEquiv _ t.val).simplexFace 0)
      - A (idx t) ((X.toSSetObjEquiv _ t.val).simplexFace 1)
      + A (idx t) ((X.toSSetObjEquiv _ t.val).simplexFace 2) with hsvaldef
  have hsval_eq : ∀ t, sval t =
      A (idx t) ((X.toSSetObjEquiv _ t.val).simplexFace 0)
        - A (idx t) ((X.toSSetObjEquiv _ t.val).simplexFace 1)
        + A (idx t) ((X.toSSetObjEquiv _ t.val).simplexFace 2) := fun t => rfl
  set csX : (((S : SSet).chainComplex R).linearYonedaObj ℤ R).X 2 :=
    (TauCeti.cochainValuesEquiv ℤ R (S : SSet) 2).symm sval with hcsXdef
  have hcs_eval : ∀ t, TauCeti.cochainValuesEquiv ℤ R (S : SSet) 2 csX t =
      sval t := by
    intro t
    simp only [hcsXdef, LinearEquiv.apply_symm_apply]
  set aX : κ → (((S : SSet).chainComplex R).linearYonedaObj ℤ R).X 1 := fun i =>
    (TauCeti.cochainValuesEquiv ℤ R (S : SSet) 1).symm
      (fun e => A i (X.toSSetObjEquiv _ e.val)) with haXdef
  have haX_eval : ∀ (i : κ)
      (e : (S : SSet).obj (Opposite.op (SimplexCategory.mk 1))),
      TauCeti.cochainValuesEquiv ℤ R (S : SSet) 1 (aX i) e =
        A i (X.toSSetObjEquiv _ e.val) := by
    intro i e
    simp only [haXdef, LinearEquiv.apply_symm_apply]
  have hdcyc0 : ((((S : SSet).chainComplex R).linearYonedaObj ℤ R).d 2 3) csX = 0 := by
    rw [← (TauCeti.cochainValuesEquiv ℤ R (S : SSet) 3).map_eq_zero_iff]
    funext t
    rw [hdeval 2 csX t]
    simp only [Pi.zero_apply]
    obtain ⟨i, hi⟩ := (TopCat.mem_smallSingularSubcomplex_iff X Ssets t.val).mp t.2
    have hstep : ∀ p : Fin 4,
        TauCeti.cochainValuesEquiv ℤ R (S : SSet) 2 csX ((S : SSet).δ p t) =
          TauCeti.cochainValuesEquiv ℤ R (S : SSet) 2
            (((((S : SSet).chainComplex R).linearYonedaObj ℤ R).d 1 2) (aX i)) ((S : SSet).δ p t) := by
      intro p
      have hmem : ∀ v, (X.toSSetObjEquiv _ (((S : SSet).δ p t).val)) v ∈ U i := by
        intro v
        rw [hcontδ, ContinuousMap.simplexFace_apply]
        exact hi ⟨v.map p.succAbove, rfl⟩
      rw [hcs_eval, hsval_eq, hval ((S : SSet).δ p t) i hmem, hdeval 1 (aX i)
        ((S : SSet).δ p t), Fin.sum_univ_three]
      simp only [haX_eval, hcontδ]
      simp
      ring
    calc (∑ p : Fin 4, (-1 : ℤ) ^ (p : ℕ) •
            TauCeti.cochainValuesEquiv ℤ R (S : SSet) 2 csX
              ((S : SSet).δ p t))
        = ∑ p : Fin 4, (-1 : ℤ) ^ (p : ℕ) •
            TauCeti.cochainValuesEquiv ℤ R (S : SSet) 2
              (((((S : SSet).chainComplex R).linearYonedaObj ℤ R).d 1 2) (aX i)) ((S : SSet).δ p t) :=
          Finset.sum_congr rfl fun p _ => congrArg _ (hstep p)
      _ = TauCeti.cochainValuesEquiv ℤ R (S : SSet) 3
            (((((S : SSet).chainComplex R).linearYonedaObj ℤ R).d 2 3) (((((S : SSet).chainComplex R).linearYonedaObj ℤ R).d 1 2) (aX i))) t := (hdeval 2 _ t).symm
      _ = 0 := by
          have hcomp := HomologicalComplex.d_comp_d
            (((S : SSet).chainComplex R).linearYonedaObj ℤ R) 1 2 3
          have hdd : ((((S : SSet).chainComplex R).linearYonedaObj ℤ R).d 2 3) (((((S : SSet).chainComplex R).linearYonedaObj ℤ R).d 1 2) (aX i)) = 0 := by
            have h2 := ConcreteCategory.congr_hom hcomp (aX i)
            simpa [ModuleCat.comp_apply] using h2
          rw [hdd]
          simp [TauCeti.cochainValuesEquiv_apply]
  refine ⟨HomologicalComplex.moduleCatCyclesMk _ csX 3
    (CochainComplex.next ℕ 2) hdcyc0, fun t j hj => ?_⟩
  rw [HomologicalComplex.iCycles_moduleCatCyclesMk]
  rw [hcs_eval, hsval_eq]
  exact hval t j hj

/-- Step 1 of assessment 643 for `cech_de_rham_total`: from the cover `U` and
edge values `A` on all continuous edges, with the triangle-independence law
`htri` on contained edges, there is a global integral singular 2-cocycle `c`
whose value on every triangle contained in `U j` is
`A j (face 0) - A j (face 1) + A j (face 2)`. Route: feed `htri` the faces in
the order 2, 0, 1; on a small tetrahedron use one index for all faces and
`SSet.ιChainComplex_d` twice; extend the small cycle by `linearDualMap` of
the inverse of `TauCeti.smallSingularChainHomotopyEquiv`, using
`TauCeti.chainComplexMap_comp_smallSingularChainHomotopyEquiv_inv`. -/
theorem cechDeRham_total_integralCycle {Y : Type} [TopologicalSpace Y]
    {κ : Type} (U : κ → Opens Y) (hU : IsOpenCover U)
    (A : κ → C(Convexity.StdSimplex ℝ (Fin 2), Y) → ℤ)
    (htri : ∀ j k (σ₁ σ₂ σ₃ : C(Convexity.StdSimplex ℝ (Fin 2), Y)),
      (∃ i, Set.range σ₁ ⊆ (U i : Set Y)) →
      (∃ i, Set.range σ₂ ⊆ (U i : Set Y)) →
      (∃ i, Set.range σ₃ ⊆ (U i : Set Y)) →
      σ₂ (Convexity.StdSimplex.single (0 : Fin 2)) =
        σ₁ (Convexity.StdSimplex.single (1 : Fin 2)) →
      σ₃ (Convexity.StdSimplex.single (0 : Fin 2)) =
        σ₁ (Convexity.StdSimplex.single (0 : Fin 2)) →
      σ₃ (Convexity.StdSimplex.single (1 : Fin 2)) =
        σ₂ (Convexity.StdSimplex.single (1 : Fin 2)) →
      (∀ v, σ₁ v ∈ U j) → (∀ v, σ₁ v ∈ U k) →
      (∀ v, σ₂ v ∈ U j) → (∀ v, σ₂ v ∈ U k) →
      (∀ v, σ₃ v ∈ U j) → (∀ v, σ₃ v ∈ U k) →
      A k σ₁ + A k σ₂ - A k σ₃ = A j σ₁ + A j σ₂ - A j σ₃) :
    ∃ c : (AlgebraicTopology.Singular.SingularCochainComplex ℤ
        (TopCat.of Y)).cycles 2,
      ∀ j (σ : C(Convexity.StdSimplex ℝ (Fin 3), Y)), (∀ v, σ v ∈ U j) →
        TauCeti.cochainValuesEquiv ℤ (ModuleCat.of ℤ ℤ)
            (TopCat.toSSet.obj (TopCat.of Y)) 2
          (((bettiHcCochainIso ℤ (TopCat.of Y)).inv.f 2)
            (((AlgebraicTopology.Singular.SingularCochainComplex ℤ
              (TopCat.of Y)).iCycles 2 c)))
          (((TopCat.of Y).toSSetObjEquiv _).symm σ) =
          A j (σ.simplexFace 0) - A j (σ.simplexFace 1) +
            A j (σ.simplexFace 2) := by
  classical
  set X : TopCat := TopCat.of Y with hXdef
  set Ssets : κ → Set Y := fun i => (U i : Set Y) with hSsetsdef
  set S := X.smallSingularSubcomplex Ssets with hSdef
  set R : ModuleCat ℤ := ModuleCat.of ℤ ℤ with hRdef
  obtain ⟨cscyc, hcsval⟩ := cechDeRham_total_smallCycle U hU A htri
  set csX : (((S : SSet).chainComplex R).linearYonedaObj ℤ R).X 2 :=
    (((S : SSet).chainComplex R).linearYonedaObj ℤ R).iCycles 2 cscyc with hcsXdef2
  have hopen : ∀ i, IsOpen (Ssets i) := fun i => (U i).isOpen
  have hcov : ⋃ i, Ssets i = Set.univ := by
    ext y
    simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    have hy : y ∈ iSup U := by
      have htop : iSup U = ⊤ := hU
      rw [htop]
      exact TopologicalSpace.Opens.mem_top y
    exact TopologicalSpace.Opens.mem_iSup.mp hy
  set eqv : HomotopyEquiv (((S : SSet).chainComplex R))
      (((TopCat.toSSet.obj X).chainComplex R)) :=
    TauCeti.smallSingularChainHomotopyEquiv (X := X) R Ssets hopen hcov with heqvdef
  set Φ := (eqv.linearYonedaFunctorMap ℤ R).inv with hΦdef
  have hΦm : Φ.f 2 csX =
      (eqv.inv.f 2) ≫ csX := by
    simp only [hΦdef, HomotopyEquiv.linearYonedaFunctorMap_inv]
    rfl
  have hdcyc0' : ((((S : SSet).chainComplex R).linearYonedaObj ℤ R).d 2 3) csX = 0 :=
    (((S : SSet).chainComplex R).linearYonedaObj ℤ R).moduleCat_d_iCycles_apply 2 3 cscyc
  have hcfd : ((((TopCat.toSSet.obj X).chainComplex R).linearYonedaObj ℤ R).d 2 3)
        (Φ.f 2 csX) = 0 := by
    have hcomm : ((((TopCat.toSSet.obj X).chainComplex R).linearYonedaObj ℤ R).d 2 3)
          (Φ.f 2 csX)
        = (Φ.f 3) (((((S : SSet).chainComplex R).linearYonedaObj ℤ R).d 2 3) csX) :=
      ConcreteCategory.congr_hom (Φ.comm 2 3) csX
    rw [hcomm, hdcyc0']
    exact map_zero _
  set cfX : (((TopCat.toSSet.obj X).chainComplex R).linearYonedaObj ℤ R).X 2 :=
    Φ.f 2 csX with hcfXdef
  have hchd : ((AlgebraicTopology.Singular.SingularCochainComplex ℤ X).d 2 3)
        (((bettiHcCochainIso ℤ X).hom.f 2) cfX) = 0 := by
    have hcomm : ((AlgebraicTopology.Singular.SingularCochainComplex ℤ X).d 2 3)
          (((bettiHcCochainIso ℤ X).hom.f 2) cfX)
        = ((bettiHcCochainIso ℤ X).hom.f 3)
          (((((TopCat.toSSet.obj X).chainComplex R).linearYonedaObj ℤ R).d 2 3) cfX) :=
      ConcreteCategory.congr_hom ((bettiHcCochainIso ℤ X).hom.comm 2 3) cfX
    rw [hcomm, hcfd]
    exact map_zero _
  set hcHC : (AlgebraicTopology.Singular.SingularCochainComplex ℤ X).cycles 2 :=
    HomologicalComplex.moduleCatCyclesMk _ (((bettiHcCochainIso ℤ X).hom.f 2) cfX) 3
      (CochainComplex.next ℕ 2) hchd with hcHCdef
  have hiHC : (AlgebraicTopology.Singular.SingularCochainComplex ℤ X).iCycles 2
        hcHC = ((bettiHcCochainIso ℤ X).hom.f 2) cfX := by
    simp only [hcHCdef, HomologicalComplex.iCycles_moduleCatCyclesMk]
  have hbinv : ((bettiHcCochainIso ℤ X).inv.f 2)
        (((bettiHcCochainIso ℤ X).hom.f 2) cfX) = cfX := by
    have hinv : ((bettiHcCochainIso ℤ X).hom.f 2) ≫
          ((bettiHcCochainIso ℤ X).inv.f 2) = 𝟙 _ := by
      rw [← HomologicalComplex.comp_f, (bettiHcCochainIso ℤ X).hom_inv_id]
      rfl
    have h2 := ConcreteCategory.congr_hom hinv cfX
    simpa [ModuleCat.comp_apply] using h2
  have hid : ∀ x : ((S : SSet).chainComplex R).X 2,
      (eqv.inv.f 2) (((SSet.chainComplexMap S.ι R).f 2) x) = x := by
    intro x
    have hcomp := congrArg (fun f => f.f 2)
      (TauCeti.chainComplexMap_comp_smallSingularChainHomotopyEquiv_inv (X := X) R Ssets hopen hcov)
    rw [HomologicalComplex.comp_f] at hcomp
    have h2 := ConcreteCategory.congr_hom hcomp x
    simpa [ModuleCat.comp_apply] using h2
  refine ⟨hcHC, fun j σ hj => ?_⟩
  have hσsmem : ((X.toSSetObjEquiv _).symm σ) ∈
      S.obj (Opposite.op (SimplexCategory.mk 2)) := by
    apply (TopCat.mem_smallSingularSubcomplex_iff X Ssets _).mpr
    refine ⟨j, fun y hy => ?_⟩
    obtain ⟨v, rfl⟩ := hy
    rw [Equiv.apply_symm_apply]
    exact hj v
  set σs : (S : SSet).obj (Opposite.op (SimplexCategory.mk 2)) :=
    ⟨(X.toSSetObjEquiv _).symm σ, hσsmem⟩ with hσsdef
  have hιm : ((TopCat.toSSet.obj X).ιChainComplex (R := R) σs.val) =
      ((S : SSet).ιChainComplex (R := R) σs) ≫
        ((SSet.chainComplexMap S.ι R).f 2) := by
    rw [SSet.ι_chainComplexMap_f]
    exact rfl
  have hinvι : (eqv.inv.f 2)
        ((((TopCat.toSSet.obj X).ιChainComplex (R := R)
          ((X.toSSetObjEquiv _).symm σ)).hom 1))
      = (((S : SSet).ιChainComplex (R := R) σs).hom 1) := by
    have e1 := ConcreteCategory.congr_hom hιm (1 : ℤ)
    simp only [ModuleCat.comp_apply] at e1
    show (eqv.inv.f 2)
        ((((TopCat.toSSet.obj X).ιChainComplex (R := R) σs.val).hom 1)) = _
    rw [e1, hid]
  calc TauCeti.cochainValuesEquiv ℤ R (TopCat.toSSet.obj X) 2
          (((bettiHcCochainIso ℤ X).inv.f 2)
            (((AlgebraicTopology.Singular.SingularCochainComplex ℤ X).iCycles 2 hcHC)))
          (((TopCat.of Y).toSSetObjEquiv _).symm σ)
      = TauCeti.cochainValuesEquiv ℤ R (TopCat.toSSet.obj X) 2 cfX
          (((TopCat.of Y).toSSetObjEquiv _).symm σ) := by
        rw [hiHC, hbinv]
    _ = TauCeti.cochainValuesEquiv ℤ R (S : SSet) 2 csX σs := by
        rw [TauCeti.cochainValuesEquiv_apply, TauCeti.cochainValuesEquiv_apply,
          hΦm, ModuleCat.comp_apply, hinvι]
    _ = A j (σ.simplexFace 0) - A j (σ.simplexFace 1) +
          A j (σ.simplexFace 2) := by
        have hcontσs : X.toSSetObjEquiv _ σs.val = σ :=
          Equiv.apply_symm_apply _ _
        have hv := hcsval σs j (fun v => by rw [hcontσs]; exact hj v)
        rw [hcontσs] at hv
        exact hv

/-- The analytic Čech–de Rham totality step: from the zigzag total coboundary
`(Ω, 0, -2πi z)` there is a singular representative with the stated sheaf image
whose complex class scaled by `2πi` is the de Rham class of `Ω`. -/
@[blueprint "cech_de_rham_total"]
theorem cechDeRham_total {n : ℕ} (Y : Type) [TopologicalSpace Y]
    [T2Space Y] [SecondCountableTopology Y] [SigmaCompactSpace Y] [ChartedSpace (Fin n → ℂ) Y]
    [IsManifold 𝓘(ℂ, Fin n → ℂ) ω Y] [IsManifold 𝓘(ℝ, Fin n → ℂ) ∞ Y]
    {κ : Type} (U : κ → Opens Y) (hU : IsOpenCover U)
    (Ω : (closedForms (Fin n → ℂ) Y).1 (1 + 1))
    (ψ : κ → TauCeti.RoughForm 𝓘(ℝ, Fin n → ℂ) Y ℂ 1)
    (_hψ : ∀ j, ∀ y ∈ U j,
      ContMDiffAt 𝓘(ℝ, Fin n → ℂ) (𝓘(ℝ, Fin n → ℂ).prod 𝓘(ℝ, (Fin n → ℂ) [⋀^Fin 1]→L[ℝ] ℂ)) ∞
        (fun x ↦ Bundle.TotalSpace.mk' ((Fin n → ℂ) [⋀^Fin 1]→L[ℝ] ℂ) x (ψ j x)) y)
    (f : κ → κ → Y → ℂ)
    (_hf : ∀ j k, ∀ y ∈ U j ⊓ U k, ContMDiffAt 𝓘(ℝ, Fin n → ℂ) 𝓘(ℝ, ℂ) ∞ (f j k) y) :
    let X := TopCat.of Y
    let F := TopCat.Sheaf.const X (AddCommGrpCat.of ℤ)
    ∀ z : ((cechComplexFunctor U).obj F.obj).cycles 2,
      ((∀ j, ∀ y ∈ U j, TauCeti.mextDeriv (ψ j) y = Ω.1.1 y) ∧
      (∀ j k, ∀ y ∈ U j ⊓ U k,
        ψ k y - ψ j y +
          TauCeti.mextDeriv (TauCeti.RoughForm.ofFunction 𝓘(ℝ, Fin n → ℂ) (f j k)) y = 0) ∧
      (∀ s : Fin 3 → κ, let W := ∏ᶜ (U ∘ s)
        ∀ (y : Y) (hy : y ∈ W),
          let zₛ := Pi.π (fun a : Fin 3 → κ ↦ F.obj.obj (op (∏ᶜ (U ∘ a)))) s
            (((cechComplexFunctor U).obj F.obj).iCycles 2 z)
          let m : ℤ := (TopCat.Sheaf.constantSheafStalkIso (X := X) (AddCommGrpCat.of ℤ) y).inv
            (TopCat.Presheaf.germ F.obj W y hy zₛ)
          0 - (f (s 1) (s 2) y - f (s 0) (s 2) y + f (s 0) (s 1) y) =
            -(2 * Real.pi * Complex.I) * (m : ℂ))) →
      ∃ δ : AlgebraicTopology.Singular.Cohomology ℤ X 2,
        SheafSingular.singularToConstantSheafCohomology n Y 2 δ =
          cechToSheafCohomologyComparison X κ U hU F 2
            (((cechComplexFunctor U).obj F.obj).homologyπ 2 z) ∧
        (deRhamClass (E := Fin n → ℂ) Y).1 (1 + 1) Ω =
          (2 * Real.pi * Complex.I) •
            ((integerToComplexCohomology X 2).hom ((cochainModelComparison ℤ X 2).hom δ) :
              (TauCeti.singularCohomologyFunctor (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) (1 + 1)).obj
                (op X)) := by
  intro X F z h
  obtain ⟨hΩ, hmid, hz⟩ := h
  obtain ⟨B, A, hB, hA, htri⟩ := cechDeRham_singularEdgeDescent U hU z
  obtain ⟨c, hc⟩ := cechDeRham_total_integralCycle U hU A htri
  refine ⟨(AlgebraicTopology.Singular.SingularCochainComplex ℤ X).homologyπ 2 c,
    cechDeRham_total_sheafIdentification Y U hU z c ?_, ?_⟩
  · exact cechDeRham_sheafBoundary U z c B A hB hA hc
  · let r : ℂ := 2 * Real.pi * Complex.I
    refine cechDeRham_smoothClass Y U hU Ω c r
      (cechDeRham_smoothExact Y U hU Ω c r ψ _hψ f _hf B A hA hc hΩ hmid ?_)
    intro i j k y hi hj hk
    let s : Fin 3 → κ := ![i, j, k]
    have hy : y ∈ ∏ᶜ (U ∘ s) := by
      have hle : (⨅ a, U (s a)) ≤ ∏ᶜ (U ∘ s) :=
        leOfHom (Pi.lift (fun a => homOfLE (iInf_le (fun b => U (s b)) a)))
      apply hle
      rw [← SetLike.mem_coe, Opens.coe_iInf]
      apply Set.mem_iInter.mpr
      intro a
      fin_cases a
      · exact hi
      · exact hj
      · exact hk
    let m : ℤ := (TopCat.Sheaf.constantSheafStalkIso (X := X) (AddCommGrpCat.of ℤ) y).inv
      (TopCat.Presheaf.germ F.obj (∏ᶜ (U ∘ s)) y hy
        (Pi.π (fun a : Fin 3 → κ => F.obj.obj (op (∏ᶜ (U ∘ a)))) s
          (((cechComplexFunctor U).obj F.obj).iCycles 2 z)))
    have h1 : 0 - (f j k y - f i k y + f i j y) = -r * (m : ℂ) := hz s y hy
    have h2 : (B j k y : ℂ) - (B i k y : ℂ) + (B i j y : ℂ) = -(m : ℂ) := by
      rw [← Int.cast_sub, ← Int.cast_add, ← Int.cast_neg]
      exact congrArg (Int.cast : ℤ → ℂ) (hB s y hy)
    calc
      _ = (0 - (f j k y - f i k y + f i j y)) -
          r * ((B j k y : ℂ) - (B i k y : ℂ) + (B i j y : ℂ)) := by ring
      _ = 0 := by rw [h1, h2]; ring

end HodgeAtoms
