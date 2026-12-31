module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.algebraic_line_bundle_first_chern_class.functorial_line_bundle_analytification.invertible_pullback_holomorphic_line_bundle.holomorphic_section_sheaf
import TauCeti.Geometry.Manifold.VectorBundle.MaximalAtlas

@[expose] public section

open CategoryTheory TopologicalSpace Opposite Bundle
open scoped Manifold ContDiff

namespace HodgeAtoms

/-- Morphisms of holomorphic section sheaves are induced by unique holomorphic
fibrewise linear maps of the underlying vector bundles. -/
@[blueprint "holomorphic_section_sheaf_morphism_fiberwise"]
theorem holomorphicSectionSheaf_morphism_fiberwise
    (d : ℕ) (M : Type) [TopologicalSpace M]
    [ChartedSpace (Fin d → ℂ) M] [IsManifold 𝓘(ℂ, Fin d → ℂ) ω M]
    [T2Space M] [SecondCountableTopology M]
    (F F' : Type) [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
    [NormedAddCommGroup F'] [NormedSpace ℂ F'] [FiniteDimensional ℂ F']
    (ι ι' : Type) (Z : VectorBundleCore ℂ M F ι) (Z' : VectorBundleCore ℂ M F' ι')
    [ContMDiffVectorBundle ω F Z.Fiber 𝓘(ℂ, Fin d → ℂ)]
    [ContMDiffVectorBundle ω F' Z'.Fiber 𝓘(ℂ, Fin d → ℂ)]
    (φ : holomorphicSectionSheaf d M F ι Z ⟶ holomorphicSectionSheaf d M F' ι' Z') :
    ∃! f : ∀ x : M, Z.Fiber x →ₗ[ℂ] Z'.Fiber x,
      ContMDiff ((𝓘(ℂ, Fin d → ℂ)).prod 𝓘(ℂ, F))
        ((𝓘(ℂ, Fin d → ℂ)).prod 𝓘(ℂ, F')) ω
        (fun p : TotalSpace F Z.Fiber => (⟨p.proj, f p.proj p.2⟩ : TotalSpace F' Z'.Fiber)) ∧
      ∀ (U : Opens M) (s : (holomorphicSectionSheaf d M F ι Z).val.obj (op U)) (x : U),
        TauCeti.holomorphicSectionSheaf.toFun 𝓘(ℂ, Fin d → ℂ) F' Z'.Fiber
          (φ.val.app (op U) s) x =
        f x.1 (TauCeti.holomorphicSectionSheaf.toFun 𝓘(ℂ, Fin d → ℂ) F Z.Fiber s x) := by
  let I := 𝓘(ℂ, Fin d → ℂ)
  let R := TauCeti.holomorphicStructureSheaf I M
  let S := holomorphicSectionSheaf d M F ι Z
  let S' := holomorphicSectionSheaf d M F' ι' Z'
  let toF {U : Opens M} (s : S.val.obj (op U)) : (x : U) → Z.Fiber x :=
    TauCeti.holomorphicSectionSheaf.toFun I F Z.Fiber s
  let toF' {U : Opens M} (s : S'.val.obj (op U)) : (x : U) → Z'.Fiber x :=
    TauCeti.holomorphicSectionSheaf.toFun I F' Z'.Fiber s
  -- Basic evaluation lemmas for S and S'
  have hsmul : ∀ (U : Opens M) (r : R.obj.obj (op U)) (s : S.val.obj (op U)) (x : U),
      toF (r • s) x = r x • toF s x := fun _ _ _ x =>
    TauCeti.holomorphicSectionSheaf.ofContMDiff_apply _ _ x
  have hsmul' : ∀ (U : Opens M) (r : R.obj.obj (op U)) (s : S'.val.obj (op U)) (x : U),
      toF' (r • s) x = r x • toF' s x := fun _ _ _ x =>
    TauCeti.holomorphicSectionSheaf.ofContMDiff_apply _ _ x
  have hadd : ∀ (U : Opens M) (s t : S.val.obj (op U)) (x : U),
      toF (s + t) x = toF s x + toF t x := fun _ s t x =>
    TauCeti.holomorphicSectionSheaf.add_apply s t x
  have hadd' : ∀ (U : Opens M) (s t : S'.val.obj (op U)) (x : U),
      toF' (s + t) x = toF' s x + toF' t x := fun _ s t x =>
    TauCeti.holomorphicSectionSheaf.add_apply s t x
  have hzero : ∀ (U : Opens M) (x : U),
      toF (0 : S.val.obj (op U)) x = 0 := fun _ x =>
    TauCeti.holomorphicSectionSheaf.zero_apply x
  have hzero' : ∀ (U : Opens M) (x : U),
      toF' (0 : S'.val.obj (op U)) x = 0 := fun _ x =>
    TauCeti.holomorphicSectionSheaf.zero_apply x
  have hsum : ∀ (A : Finset (Fin (Module.finrank ℂ F))) (U : Opens M)
      (g : Fin (Module.finrank ℂ F) → S.val.obj (op U)) (x : U),
      toF (∑ i ∈ A, g i) x = ∑ i ∈ A, toF (g i) x := by
    intro A U g x
    classical
    induction A using Finset.induction_on with
    | empty => simp [hzero]
    | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, hadd, ih]
  have hsum' : ∀ (A : Finset (Fin (Module.finrank ℂ F))) (U : Opens M)
      (g : Fin (Module.finrank ℂ F) → S'.val.obj (op U)) (x : U),
      toF' (∑ i ∈ A, g i) x = ∑ i ∈ A, toF' (g i) x := by
    intro A U g x
    classical
    induction A using Finset.induction_on with
    | empty => simp [hzero']
    | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, hadd', ih]
  have hmap : ∀ {U W : Opens M} (h : W ≤ U) (s : S.val.obj (op U)) (y : W),
      toF (S.val.map (homOfLE h).op s) y = toF s ⟨y.1, h y.2⟩ := fun h s y =>
    TauCeti.holomorphicSectionSheaf.map_apply (homOfLE h).op s y
  have hmap' : ∀ {U W : Opens M} (h : W ≤ U) (s : S'.val.obj (op U)) (y : W),
      toF' (S'.val.map (homOfLE h).op s) y = toF' s ⟨y.1, h y.2⟩ := fun h s y =>
    TauCeti.holomorphicSectionSheaf.map_apply (homOfLE h).op s y
  have hnat : ∀ {U W : Opens M} (h : W ≤ U) (s : S.val.obj (op U)) (y : W),
      toF' (φ.val.app (op W) (S.val.map (homOfLE h).op s)) y =
        toF' (φ.val.app (op U) s) ⟨y.1, h y.2⟩ := by
    intro U W h s y
    have hn := ConcreteCategory.congr_hom (φ.val.naturality (homOfLE h).op) s
    exact (congrArg (fun t => toF' t y) hn).trans (hmap' h _ y)
  -- Helper: constant-in-trivialization holomorphic section over any open subset U ⊆ τ.baseSet
  let constSec (x₀ : M) {U : Opens M}
      (hU : (U : Set M) ⊆ (trivializationAt F Z.Fiber x₀).baseSet) (v : F) :
      S.val.obj (op U) :=
    TauCeti.holomorphicSectionSheaf.ofContMDiff
      (fun x : U => (trivializationAt F Z.Fiber x₀).symmL ℂ x v) (by
        intro x
        let τ := trivializationAt F Z.Fiber x₀
        have hτa := τ.mem_maximalAtlas_of_memTrivializationAtlas (n := ω) (IB := I)
        refine (τ.contMDiffAt_iff_of_mem_maximalAtlas hτa
          (τ.mem_source.2 (hU x.property))).2 ⟨contMDiff_subtypeVal x, ?_⟩
        refine (contMDiffAt_const (c := v)).congr_of_eventuallyEq ?_
        exact Filter.Eventually.of_forall fun y => by
          change (τ ⟨↑y, τ.symmL ℂ ↑y v⟩).2 = v
          rw [τ.symmL_apply (hU y.property), τ.apply_mk_symm (hU y.property)])
  have hconstSec_apply (x₀ : M) {U : Opens M}
      (hU : (U : Set M) ⊆ (trivializationAt F Z.Fiber x₀).baseSet) (v : F) (x : U) :
      toF (constSec x₀ hU v) x = (trivializationAt F Z.Fiber x₀).symmL ℂ x v :=
    TauCeti.holomorphicSectionSheaf.ofContMDiff_apply _ _ x
  -- Choose a finite basis of F
  let b := Module.finBasis ℂ F
  let n := Module.finrank ℂ F
  -- Open neighborhood of x₀ where trivializationAt F Z.Fiber x₀ is defined
  let U₀ (x₀ : M) : Opens M :=
    ⟨(trivializationAt F Z.Fiber x₀).baseSet, (trivializationAt F Z.Fiber x₀).open_baseSet⟩
  -- Define the fibrewise linear map f
  let f (x : M) : Z.Fiber x →ₗ[ℂ] Z'.Fiber x :=
    ∑ i : Fin n,
      (LinearMap.smulRight (b.coord i)
        (toF' (φ.val.app (op (U₀ x)) (constSec x Set.Subset.rfl (b i)))
          ⟨x, mem_baseSet_trivializationAt F Z.Fiber x⟩)).comp
        ((trivializationAt F Z.Fiber x).continuousLinearMapAt ℂ x).toLinearMap
  -- Step 1: φ acts via f on all sections
  have hact : ∀ (U : Opens M) (s : S.val.obj (op U)) (x : U),
      toF' (φ.val.app (op U) s) x = f x.1 (toF s x) := by
    intro U s x
    let τ := trivializationAt F Z.Fiber x.1
    have hτa := τ.mem_maximalAtlas_of_memTrivializationAtlas (n := ω) (IB := I)
    let W : Opens M := U ⊓ U₀ x.1
    have hWU : W ≤ U := inf_le_left
    have hWU₀ : W ≤ U₀ x.1 := inf_le_right
    have hx₀ : x.1 ∈ U₀ x.1 := mem_baseSet_trivializationAt F Z.Fiber x.1
    have hxW : x.1 ∈ W := ⟨x.2, hx₀⟩
    let sW : S.val.obj (op W) := S.val.map (homOfLE hWU).op s
    let c (i : Fin n) : R.obj.obj (op W) :=
      TauCeti.holomorphicStructureSheaf.ofContMDiff
        (fun y : W => b.coord i (τ.continuousLinearMapAt ℂ y (toF sW y))) (by
          intro y
          have hcoord : ContMDiffAt I 𝓘(ℂ, F) ω
              (fun z : W => (τ ⟨z.1, toF sW z⟩).2) y :=
            ((τ.contMDiffAt_iff_of_mem_maximalAtlas hτa
              (τ.mem_source.2 (hWU₀ y.2))).1
              (TauCeti.holomorphicSectionSheaf.contMDiff sW y)).2
          have hlin : ContMDiffAt 𝓘(ℂ, F) 𝓘(ℂ) ω (b.coord i).toContinuousLinearMap
              (τ ⟨y.1, toF sW y⟩).2 :=
            (b.coord i).toContinuousLinearMap.contDiff.contMDiff.contMDiffAt
          refine (hlin.comp y hcoord).congr_of_eventuallyEq ?_
          exact Filter.Eventually.of_forall fun z => by
            simp only [Function.comp_apply, LinearMap.coe_toContinuousLinearMap']
            rw [Trivialization.continuousLinearMapAt_apply_of_mem ℂ τ (hWU₀ z.2)])
    let eW (i : Fin n) : S.val.obj (op W) := constSec x.1 (SetLike.coe_subset_coe.2 hWU₀) (b i)
    have hsW_eq : sW = ∑ i : Fin n, c i • eW i := by
      apply TauCeti.holomorphicSectionSheaf.ext
      intro y
      change toF sW y = toF (∑ i ∈ Finset.univ, c i • eW i) y
      rw [hsum Finset.univ W (fun i => c i • eW i) y]
      simp only [hsmul, eW, hconstSec_apply]
      have hcval : ∀ i : Fin n, (c i) y = b.coord i (τ.continuousLinearMapAt ℂ y (toF sW y)) :=
        fun i => TauCeti.holomorphicStructureSheaf.ofContMDiff_apply _ _ y
      simp_rw [hcval, Module.Basis.coord_apply, ← map_smul, ← map_sum]
      rw [b.sum_repr, τ.symmL_continuousLinearMapAt (hWU₀ y.2)]
    have heW_map : ∀ i : Fin n,
        S.val.map (homOfLE hWU₀).op (constSec x.1 Set.Subset.rfl (b i)) = eW i := by
      intro i
      apply TauCeti.holomorphicSectionSheaf.ext
      intro y
      exact (hmap hWU₀ _ y).trans ((hconstSec_apply x.1 Set.Subset.rfl (b i) _).trans
        (hconstSec_apply x.1 (SetLike.coe_subset_coe.2 hWU₀) (b i) y).symm)
    have hstep1 : toF' (φ.val.app (op U) s) x = toF' (φ.val.app (op W) sW) ⟨x.1, hxW⟩ :=
      (hnat hWU s ⟨x.1, hxW⟩).symm
    rw [hstep1, hsW_eq]
    have hmapSum : φ.val.app (op W) (∑ i : Fin n, c i • eW i) =
        ∑ i : Fin n, c i • φ.val.app (op W) (eW i) := by
      rw [map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      exact (φ.val.app (op W)).hom.map_smul (c i) (eW i)
    rw [hmapSum, hsum' Finset.univ W (fun i => c i • φ.val.app (op W) (eW i)) ⟨x.1, hxW⟩]
    simp only [hsmul', f, LinearMap.sum_apply, LinearMap.comp_apply,
      LinearMap.smulRight_apply, ContinuousLinearMap.coe_coe]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hci : (c i) ⟨x.1, hxW⟩ = b.coord i (τ.continuousLinearMapAt ℂ x.1 (toF s x)) :=
      (TauCeti.holomorphicStructureSheaf.ofContMDiff_apply _ _ ⟨x.1, hxW⟩).trans
        (by rw [hmap hWU s ⟨x.1, hxW⟩])
    rw [hci, ← heW_map i, hnat hWU₀ (constSec x.1 Set.Subset.rfl (b i)) ⟨x.1, hxW⟩]
  -- Step 2: The total space map induced by f is holomorphic
  have hhol : ContMDiff (I.prod 𝓘(ℂ, F)) (I.prod 𝓘(ℂ, F')) ω
      (fun p : TotalSpace F Z.Fiber => (⟨p.proj, f p.proj p.2⟩ : TotalSpace F' Z'.Fiber)) := by
    intro p₀
    classical
    let x₀ : M := p₀.proj
    let τ := trivializationAt F Z.Fiber x₀
    let τ' := trivializationAt F' Z'.Fiber x₀
    have hx₀ : x₀ ∈ U₀ x₀ := mem_baseSet_trivializationAt F Z.Fiber x₀
    have hx₀' : x₀ ∈ τ'.baseSet := mem_baseSet_trivializationAt F' Z'.Fiber x₀
    rw [Bundle.contMDiffAt_totalSpace_iff]
    refine ⟨(Bundle.contMDiff_proj (IB := I) (F := F) (E := Z.Fiber)).contMDiffAt, ?_⟩
    let t (i : Fin n) : S'.val.obj (op (U₀ x₀)) :=
      φ.val.app (op (U₀ x₀)) (constSec x₀ Set.Subset.rfl (b i))
    let g (i : Fin n) (x : M) : F' :=
      if h : x ∈ U₀ x₀ then (τ' ⟨x, toF' (t i) ⟨x, h⟩⟩).2 else 0
    have hg : ∀ i : Fin n, ContMDiffAt I 𝓘(ℂ, F') ω (g i) x₀ := by
      intro i
      have ht_cont : ContMDiffAt I 𝓘(ℂ, F') ω
          (fun y : U₀ x₀ => (τ' ⟨y.1, toF' (t i) y⟩).2) ⟨x₀, hx₀⟩ :=
        (Bundle.contMDiffAt_totalSpace_iff.mp
          (TauCeti.holomorphicSectionSheaf.contMDiff (t i) ⟨x₀, hx₀⟩)).2
      have hcomp : (fun y : U₀ x₀ => g i y.1) = (fun y : U₀ x₀ => (τ' ⟨y.1, toF' (t i) y⟩).2) := by
        funext y
        simp [g]
      rw [← hcomp] at ht_cont
      exact (contMDiffAt_subtype_iff (f := g i)).mp ht_cont
    have hτp : ContMDiffAt (I.prod 𝓘(ℂ, F)) 𝓘(ℂ, F) ω (fun p : TotalSpace F Z.Fiber => (τ p).2) p₀ :=
      (Bundle.contMDiffAt_totalSpace_iff.mp contMDiffAt_id).2
    have hG : ContMDiffAt (I.prod 𝓘(ℂ, F)) 𝓘(ℂ, F') ω
        (fun p : TotalSpace F Z.Fiber => ∑ i : Fin n, b.coord i (τ p).2 • g i p.proj) p₀ := by
      refine ContMDiffAt.sum fun i _ => ?_
      have h1 : ContMDiffAt (I.prod 𝓘(ℂ, F)) 𝓘(ℂ) ω
          (fun p : TotalSpace F Z.Fiber => b.coord i (τ p).2) p₀ :=
        ((b.coord i).toContinuousLinearMap.contDiff.contMDiff.contMDiffAt).comp p₀ hτp
      have h2 : ContMDiffAt (I.prod 𝓘(ℂ, F)) 𝓘(ℂ, F') ω
          (fun p : TotalSpace F Z.Fiber => g i p.proj) p₀ :=
        (hg i).comp p₀ (Bundle.contMDiff_proj (IB := I) (F := F) (E := Z.Fiber)).contMDiffAt
      exact h1.smul h2
    refine hG.congr_of_eventuallyEq ?_
    have hopen : IsOpen ((π F Z.Fiber) ⁻¹' (τ.baseSet ∩ τ'.baseSet)) :=
      (τ.open_baseSet.inter τ'.open_baseSet).preimage (FiberBundle.continuous_proj F Z.Fiber)
    filter_upwards [hopen.mem_nhds ⟨hx₀, hx₀'⟩] with p ⟨hp₁, hp₂⟩
    have hp_decomp : p.2 = ∑ i : Fin n,
        b.coord i (τ p).2 • toF (constSec x₀ (U := U₀ x₀) Set.Subset.rfl (b i)) ⟨p.proj, hp₁⟩ := by
      have h1 : τ.continuousLinearMapAt ℂ p.proj p.2 = (τ p).2 :=
        Trivialization.continuousLinearMapAt_apply_of_mem ℂ τ hp₁ p.2
      calc p.2 = τ.symmL ℂ p.proj (τ.continuousLinearMapAt ℂ p.proj p.2) :=
            (τ.symmL_continuousLinearMapAt hp₁ p.2).symm
        _ = τ.symmL ℂ p.proj (τ p).2 := by rw [h1]
        _ = τ.symmL ℂ p.proj (∑ i : Fin n, b.coord i (τ p).2 • b i) := by
            simp_rw [Module.Basis.coord_apply]; rw [b.sum_repr]
        _ = ∑ i : Fin n, b.coord i (τ p).2 • τ.symmL ℂ p.proj (b i) := by
            rw [map_sum]; simp_rw [map_smul]
        _ = ∑ i : Fin n, b.coord i (τ p).2 •
              toF (constSec x₀ (U := U₀ x₀) Set.Subset.rfl (b i)) ⟨p.proj, hp₁⟩ := by
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [hconstSec_apply x₀ (U := U₀ x₀) Set.Subset.rfl]
    have hfp : f p.proj p.2 = ∑ i : Fin n, b.coord i (τ p).2 • toF' (t i) ⟨p.proj, hp₁⟩ := by
      rw [hp_decomp, map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_smul, ← hact (U₀ x₀) (constSec x₀ (U := U₀ x₀) Set.Subset.rfl (b i)) ⟨p.proj, hp₁⟩]
    rw [← Trivialization.continuousLinearMapAt_apply_of_mem ℂ τ' hp₂, hfp, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, Trivialization.continuousLinearMapAt_apply_of_mem ℂ τ' hp₂]
    have hp₁' : p.proj ∈ U₀ x₀ := hp₁
    simp only [g, hp₁', ↓reduceDIte]
  -- Step 3: Assemble existence and uniqueness
  refine ⟨f, ⟨hhol, hact⟩, ?_⟩
  intro g ⟨_, hgact⟩
  funext x
  ext v
  let τ := trivializationAt F Z.Fiber x
  have hx : x ∈ U₀ x := mem_baseSet_trivializationAt F Z.Fiber x
  let s := constSec x (U := U₀ x) Set.Subset.rfl (τ.continuousLinearMapAt ℂ x v)
  have hsx : toF s ⟨x, hx⟩ = v :=
    (hconstSec_apply x (U := U₀ x) Set.Subset.rfl _ ⟨x, hx⟩).trans
      (τ.symmL_continuousLinearMapAt hx v)
  rw [← hsx]
  exact (hgact (U₀ x) s ⟨x, hx⟩).symm.trans (hact (U₀ x) s ⟨x, hx⟩)

end HodgeAtoms
