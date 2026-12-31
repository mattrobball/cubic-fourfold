module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.Curves.StableMaps.Stable.Basic
public import TauCeti.AlgebraicGeometry.Curves.StableMaps.Stable.Descent
public import TauCeti.AlgebraicGeometry.Curves.StableMaps.Contracted.Basic
public import HodgeAtoms.Nodes.«def».stack_layer.genus_zero
public import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.Projective
import Mathlib.Analysis.Complex.Polynomial.Basic
import TauCeti.AlgebraicGeometry.Blowup.Modification
import TauCeti.AlgebraicGeometry.Cohomology.Clopen
import TauCeti.AlgebraicGeometry.Cohomology.Genus
import TauCeti.AlgebraicGeometry.Curves.Node.Conductor
import TauCeti.AlgebraicGeometry.Curves.Node.Reduced
import TauCeti.AlgebraicGeometry.Geometrically.GlobalSections
import TauCeti.AlgebraicGeometry.IdealSheaf.Conductor.Cohomology
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.Locus.Dense
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.bounded_polarization_embedding.fiber_degree.prestable_blowup_cokernel_finrank

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Limits
open TauCeti.AlgebraicGeometry
open HodgeAtoms.Stack
open Classical

universe u

namespace HodgeAtoms

private lemma finite_of_linearEquiv {R M N : Type*} [Semiring R] [AddCommMonoid M] [Module R M]
    [AddCommMonoid N] [Module R N] (hM : Module.Finite R M) (e : M ≃ₗ[R] N) : Module.Finite R N :=
  have := hM
  Module.Finite.equiv e

private lemma finite_pi {R ι : Type*} [Semiring R] [Finite ι] {M : ι → Type*}
    [∀ i, AddCommMonoid (M i)] [∀ i, Module R (M i)] (h : ∀ i, Module.Finite R (M i)) :
    Module.Finite R (∀ i, M i) :=
  have := h
  Module.Finite.pi

private theorem prestable_blowup_euler_eq {K : Type u} [Field K] [IsAlgClosed K]
    (X : Scheme.{u}) [X.Over (Spec (CommRingCat.of K))]
    [PrestableFamily (X ↘ Spec (CommRingCat.of K))] {n : ℕ}
    (p : Fin n → (X ↘ Spec (.of K)).smoothLocus)
    (hH1 : Subsingleton (Scheme.Modules.Cohomology (SheafOfModules.unit X.ringCatSheaf) 1)) :
    let G := X.dualGraph p
    let f := (X.singularLocus K).blowupToBase
    let Q : X.Modules := cokernel (SheafOfModules.unitToPushforwardObjUnit f.toRingCatSheafHom)
    (Fintype.card G.Vertex : ℤ) - ∑ v : G.Vertex, (G.genus v : ℤ) =
      1 + (Module.finrank K Γ(Q, ⊤) : ℤ) := by
  intro G f Q
  obtain ⟨hNoethX, hredX, hconnX, hneX, hdimX, hfin, hmod, hdom⟩ := prestableBlowupInstances (K := K) X
  let Y : Scheme.{u} := (X.singularLocus K).blowup
  let _ : Y.Over (Spec (.of K)) := ⟨f ≫ X ↘ Spec (.of K)⟩
  have _ : f.IsOver (Spec (.of K)) := ⟨rfl⟩
  let UY : G.Vertex → Y.Opens := fun v ↦
    X.blowupComponent (X.dualGraphVertexEquiv p v)
  have hcoverY : ⨆ v : G.Vertex, UY v = ⊤ := by
    rw [eq_top_iff]
    intro b _
    rw [TopologicalSpace.Opens.mem_iSup]
    let w := TauCeti.irreducibleComponentOf b
    refine ⟨(X.dualGraphVertexEquiv p).symm w, ?_⟩
    change b ∈ (X.blowupComponent (K := K) _ : Set Y)
    rw [Scheme.coe_blowupComponent, Equiv.apply_symm_apply]
    exact TauCeti.mem_irreducibleComponentOf b
  have hdisjY : Pairwise (Function.onFun Disjoint UY) := by
    intro v w hvw
    dsimp only [Function.onFun]
    rw [disjoint_iff]
    ext b
    refine ⟨fun ⟨hbv, hbw⟩ ↦ False.elim ?_, fun h ↦ h.elim⟩
    have hbv' : b ∈ (X.dualGraphVertexEquiv p v : Set Y) := by
      rw [← Scheme.coe_blowupComponent (K := K)]
      exact hbv
    have hbw' : b ∈ (X.dualGraphVertexEquiv p w : Set Y) := by
      rw [← Scheme.coe_blowupComponent (K := K)]
      exact hbw
    have hv : TauCeti.irreducibleComponentOf b = X.dualGraphVertexEquiv p v :=
      irreducibleComponentOf_eq_iff.mpr hbv'
    have hw : TauCeti.irreducibleComponentOf b = X.dualGraphVertexEquiv p w :=
      irreducibleComponentOf_eq_iff.mpr hbw'
    exact hvw ((X.dualGraphVertexEquiv p).injective (hv.symm.trans hw))
  have eTrivY (v : G.Vertex) :
      (Scheme.Modules.restrictFunctor (UY v).ι).obj (InvertibleSheaf.trivial Y).obj ≅
        (InvertibleSheaf.trivial (UY v).toScheme).obj :=
    (Scheme.Modules.restrictFunctor (UY v).ι).mapIso (InvertibleSheaf.trivialObjIsoUnit Y) ≪≫
      Scheme.Modules.restrictUnitIso (UY v).ι ≪≫
      (InvertibleSheaf.trivialObjIsoUnit (UY v).toScheme).symm
  have hfinComp (v : G.Vertex) (m : ℕ) :
      FiniteDimensional K (Scheme.Modules.Cohomology
        ((Scheme.Modules.restrictFunctor (UY v).ι).obj (InvertibleSheaf.trivial Y).obj) m) := by
    let e := Scheme.Modules.cohomologyBaseLinearEquivOfIso K (eTrivY v) m
    have : FiniteDimensional K (Scheme.Modules.Cohomology
        (InvertibleSheaf.trivial (UY v).toScheme).obj m) := by
      dsimp only [UY]
      infer_instance
    exact Module.Finite.equiv e.symm
  have hfinY (m : ℕ) :
      FiniteDimensional K (Scheme.Modules.Cohomology (InvertibleSheaf.trivial Y).obj m) := by
    let e := Scheme.Modules.cohomologyClopenCoverLinearEquiv UY K hcoverY hdisjY
      (InvertibleSheaf.trivial Y).obj m
    exact finite_of_linearEquiv (finite_pi fun v ↦ hfinComp v m) e.symm
  have _ : FiniteDimensional K (Scheme.Modules.Cohomology (InvertibleSheaf.trivial Y).obj 0) :=
    hfinY 0
  have _ : FiniteDimensional K (Scheme.Modules.Cohomology (InvertibleSheaf.trivial Y).obj 1) :=
    hfinY 1
  have hchiY : Scheme.Modules.eulerCharBelow K Y (InvertibleSheaf.trivial Y).obj 2 =
      (Fintype.card G.Vertex : ℤ) - ∑ v : G.Vertex, (G.genus v : ℤ) := by
    rw [Scheme.Modules.eulerCharBelow_eq_sum_clopenCover UY K hcoverY hdisjY
      (InvertibleSheaf.trivial Y).obj 2 (fun i _ v ↦ hfinComp v i)]
    have hterm (v : G.Vertex) :
        Scheme.Modules.eulerCharBelow K (UY v).toScheme
            ((Scheme.Modules.restrictFunctor (UY v).ι).obj (InvertibleSheaf.trivial Y).obj) 2 =
          (1 : ℤ) - (G.genus v : ℤ) := by
      rw [Scheme.Modules.eulerCharBelow_two,
        (Scheme.Modules.cohomologyBaseLinearEquivOfIso K (eTrivY v) 0).finrank_eq,
        (Scheme.Modules.cohomologyBaseLinearEquivOfIso K (eTrivY v) 1).finrank_eq,
        ← Scheme.Modules.eulerCharBelow_two]
      have hconst := (Scheme.bijective_baseRingToGlobalSections_of_isAlgClosed_of_isReduced_of_connectedSpace
        (UY v).toScheme K).surjective
      rw [eulerCharBelow_trivial_eq_one_sub_genus_of_surjective K hconst]
      congr 2
      exact (Scheme.dualGraph_genus (X := X) p v).symm
    refine (Finset.sum_congr rfl fun v _ ↦ hterm v).trans ?_
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
  have hH1X_sub : Subsingleton (Scheme.Modules.Cohomology (InvertibleSheaf.trivial X).obj 1) :=
    (Scheme.Modules.trivialCohomologyBaseLinearEquiv K X 1).toEquiv.subsingleton_congr.mpr hH1
  have hchiX : Scheme.Modules.eulerCharBelow K X (InvertibleSheaf.trivial X).obj 2 = 1 := by
    rw [Scheme.Modules.eulerCharBelow_two,
      finrank_cohomology_zero_trivial_eq_one_of_surjective K
        (Scheme.bijective_baseRingToGlobalSections_of_isAlgClosed_of_isReduced_of_connectedSpace
          X K).surjective,
      Module.finrank_zero_of_subsingleton, Nat.cast_one, Nat.cast_zero, sub_zero]
  have h := Scheme.Modules.eulerCharBelow_trivial_eq_add_of_isModification K hdimX f
  rw [hchiY, hchiX] at h
  exact h

/-- A stable genus-zero marked map over the spectrum of an algebraically closed field whose
irreducible components are all contracted has at least three markings. -/
@[blueprint "stable_contracted_curve_three_markings_field"]
theorem stable_contracted_curve_three_markings_field {K : Type u} [Field K] [IsAlgClosed K]
    {V : Scheme.{u}} {q : V ⟶ Spec (CommRingCat.of K)} {n : ℕ}
    (F : PrestableMap q n) (hF : Stack.GenusZero F.curve.toBase)
    (hstable : PrestableMap.IsStableMap F)
    (hcontr : ∀ E : Set (F.pullback (𝟙 (Spec (CommRingCat.of K)))).curve.total,
      E ∈ irreducibleComponents (F.pullback (𝟙 (Spec (CommRingCat.of K)))).curve.total →
      (F.pullback (𝟙 (Spec (CommRingCat.of K)))).IsContractedComponent E) :
    3 ≤ n := by
  let F₁ := F.pullback (𝟙 (Spec (CommRingCat.of K)))
  let X : Scheme.{u} := F₁.curve.total
  let G := X.dualGraph F₁.curve.markingPoint
  have hNoethX : IsNoetherian X := (prestableBlowupInstances (K := K) X).1
  -- Step 1: Every vertex of `G` is contracted, so `G` is stable.
  have hG_stable : G.IsStable := by
    rw [TauCeti.DualGraph.isStable_iff]
    intro v
    have hsf : F₁.IsStableFiber := (PrestableMap.isStableMap_iff F).mp hstable K (𝟙 (Spec (.of K)))
    apply (PrestableMap.isStableFiber_iff F₁).mp hsf v
    rw [PrestableMap.isContractedVertex_iff_image]
    let S : Set X := (X.singularLocus K).blowupToBase ''
      (X.dualGraphVertexEquiv F₁.curve.markingPoint v : Set _)
    have hS_irr : IsIrreducible S := PrestableMap.isIrreducible_image_blowupToBase F₁ v
    have hfinIC : (irreducibleComponents X).Finite :=
      TopologicalSpace.NoetherianSpace.finite_irreducibleComponents
    have hS_cov : S ⊆ ⋃ E ∈ irreducibleComponents X, E := fun x _ ↦
      Set.mem_biUnion (irreducibleComponent_mem_irreducibleComponents x) mem_irreducibleComponent
    have hfin_cov : ∀ (T : Finset (Set X)), (∀ E ∈ T, IsClosed E) →
        S ⊆ ⋃ E ∈ T, E → ∃ E ∈ T, S ⊆ E := by
      intro T
      induction T using Finset.induction with
      | empty =>
        intro _ hsub
        obtain ⟨x, hx⟩ := hS_irr.nonempty
        have := hsub hx
        simp at this
      | @insert A T' hAT' ih =>
        intro hcl hsub
        have hsub' : S ⊆ A ∪ ⋃ E ∈ T', E := by
          simpa only [Finset.set_biUnion_insert] using hsub
        have hclA : IsClosed A := hcl A (Finset.mem_insert_self _ _)
        have hclT' : IsClosed (⋃ E ∈ T', E) :=
          T'.finite_toSet.isClosed_biUnion fun E hE ↦ hcl E (Finset.mem_insert_of_mem hE)
        have hsub_or : S ⊆ A ∨ S ⊆ ⋃ E ∈ T', E := by
          by_contra h
          obtain ⟨hA, hT⟩ := not_or.mp h
          obtain ⟨a, haS, haA⟩ := Set.not_subset.mp hA
          obtain ⟨b, hbS, hbT⟩ := Set.not_subset.mp hT
          obtain ⟨c, hcS, hcA, hcT⟩ := hS_irr.isPreirreducible Aᶜ (⋃ E ∈ T', E)ᶜ
            hclA.isOpen_compl hclT'.isOpen_compl ⟨a, haS, haA⟩ ⟨b, hbS, hbT⟩
          exact (hsub' hcS).elim hcA hcT
        rcases hsub_or with hSA | hST'
        · exact ⟨A, Finset.mem_insert_self _ _, hSA⟩
        · obtain ⟨E, hET', hSE⟩ := ih (fun E hE ↦ hcl E (Finset.mem_insert_of_mem hE)) hST'
          exact ⟨E, Finset.mem_insert_of_mem hET', hSE⟩
    have hS_cov' : S ⊆ ⋃ E ∈ hfinIC.toFinset, E := fun x hx ↦ by
      obtain ⟨E, hE, hxE⟩ := Set.mem_iUnion₂.mp (hS_cov hx)
      exact Set.mem_iUnion₂.mpr ⟨E, hfinIC.mem_toFinset.mpr hE, hxE⟩
    obtain ⟨E, hE', hSE⟩ := hfin_cov hfinIC.toFinset
      (fun E hE ↦ isClosed_of_mem_irreducibleComponents _ (hfinIC.mem_toFinset.mp hE)) hS_cov'
    have hE : E ∈ irreducibleComponents X := hfinIC.mem_toFinset.mp hE'
    exact (hcontr E hE).subsingleton_image.anti (Set.image_mono hSE)
  -- Step 2: Combine Euler characteristic comparison and conductor lower bound to get `G.arithmeticGenus = 0`.
  have hEuler := prestable_blowup_euler_eq X F₁.curve.markingPoint (hF K (𝟙 (Spec (.of K))))
  have hNodes := prestableCokernelFinrankGeCardEdges (K := K) X F₁.curve.markingPoint
  have hgenus_eq : G.arithmeticGenus = 0 := by
    let Q : X.Modules := cokernel
      (SheafOfModules.unitToPushforwardObjUnit (X.singularLocus K).blowupToBase.toRingCatSheafHom)
    have h1 : (Fintype.card G.Vertex : ℤ) - ((∑ v : G.Vertex, G.genus v : ℕ) : ℤ) =
        1 + (Module.finrank K Γ(Q, ⊤) : ℤ) := by
      rw [Nat.cast_sum]
      exact hEuler
    have h2 : Fintype.card G.Edge ≤ Module.finrank K Γ(Q, ⊤) := hNodes
    have hga := G.arithmeticGenus_add_card_vertex
    omega
  have hpos := hG_stable.two_mul_arithmeticGenus_sub_two_add_card_pos
  rw [hgenus_eq, Fintype.card_fin] at hpos
  omega

/-- A stable genus-zero marked map over `Spec ℂ` whose irreducible components are all contracted
has at least three markings. -/
@[blueprint "stable_contracted_curve_three_markings"]
theorem stable_contracted_curve_three_markings
    {V : Scheme.{0}} {q : V ⟶ Spec (CommRingCat.of ℂ)} {n : ℕ}
    (F : PrestableMap q n) (hF : Stack.GenusZero F.curve.toBase)
    (hstable : PrestableMap.IsStableMap F)
    (hcontr : ∀ E : Set (F.pullback (𝟙 (Spec (CommRingCat.of ℂ)))).curve.total,
      E ∈ irreducibleComponents (F.pullback (𝟙 (Spec (CommRingCat.of ℂ)))).curve.total →
      (F.pullback (𝟙 (Spec (CommRingCat.of ℂ)))).IsContractedComponent E) :
    3 ≤ n :=
  stable_contracted_curve_three_markings_field F hF hstable hcontr

end HodgeAtoms
