module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeConjecture.Definitions.AlgebraicTopology.LocalHomology.FundamentalClass
public import HodgeConjecture.Lemmas.AlgebraicTopology.Singular.Subdivision.Affine
public import Mathlib.AlgebraicTopology.SingularHomology.HomologyZero
public import TauCeti.AlgebraicTopology.Singular.Triple
public import TauCeti.AlgebraicTopology.TopologicalSimplex
public import TauCeti.Geometry.Convex.ConvexSpace.SimplexHorn
public import HodgeAtoms.Nodes.«def».relative_homology_tau_ceti_comparison
import TauCeti.AlgebraicTopology.Singular.Homotopy.Invariance
import TauCeti.AlgebraicTopology.Singular.Excision

public section

set_option backward.isDefEq.respectTransparency false

open CategoryTheory Limits AlgebraicTopology AlgebraicTopology.Singular
open scoped Simplicial

namespace HodgeAtoms

/-- Base case of the normalization: the standard `0`-simplex is a point and its boundary
`{t | ∃ i, t i = 0}` is empty, so its relative homology in degree `0` is the ordinary `H₀` of a
point. The class of the identity `0`-simplex (the unique point) is a generator: the map
`ℤ → H₀(Δ⁰, ∅; ℤ)`, `n ↦ n · [id]`, is bijective. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.resolution_independence.proper_birational_fundamental_class.proper_degree_formula.relative_local_degree_sign_sum.local_diffeo_local_degree.positive_local_generator.real_integral_local_degree_sign.generator_infinite_cyclic.standard_local_class_integral_generator.normalized_additive_equivalence.standard_local_class_is_primitive.identity_simplex_integral_generator.integral_homology_normalization.point_base"]
theorem identitySimplexIntegralHomologyNormalization_zero
    (c : ModuleCat.of ℤ ℤ ⟶ ((relativeChainFunctor ℤ).obj (TopPair.ofSubset (X := TopCat.of (Convexity.StdSimplex ℝ (Fin (0 + 1)))) {t | ∃ i, t i = 0})).cycles 0)
    (hc : c ≫ ((relativeChainFunctor ℤ).obj (TopPair.ofSubset (X := TopCat.of (Convexity.StdSimplex ℝ (Fin (0 + 1)))) {t | ∃ i, t i = 0})).iCycles 0 =
        (TopCat.toSSet.obj (TopCat.of (Convexity.StdSimplex ℝ (Fin (0 + 1))))).ιChainComplex
          (((TopCat.of (Convexity.StdSimplex ℝ (Fin (0 + 1)))).toSSetObjEquiv _).symm (ContinuousMap.id _)) ≫
          (relativeChainProjection ℤ (TopPair.ofSubset (X := TopCat.of (Convexity.StdSimplex ℝ (Fin (0 + 1)))) {t | ∃ i, t i = 0})).f 0) :
    Function.Bijective (c ≫ ((relativeChainFunctor ℤ).obj (TopPair.ofSubset (X := TopCat.of (Convexity.StdSimplex ℝ (Fin (0 + 1)))) {t | ∃ i, t i = 0})).homologyπ 0).hom := by
  let X : TopCat := TopCat.of (Convexity.StdSimplex ℝ (Fin (0 + 1)))
  let P : TopPair := TopPair.ofSubset (X := X) {t | ∃ i, t i = 0}
  let K : ChainCategory ℤ := (relativeChainFunctor ℤ).obj P
  let A : ChainCategory ℤ := SingularChainComplex ℤ X
  have hempty (k : ℕ) : IsEmpty ((TopCat.toSSet.obj P.snd) _⦋k⦌) := by
    constructor
    intro τ
    obtain ⟨⟨t, ⟨i, hi⟩⟩, -⟩ :
        ∃ y : P.snd, True := ⟨(P.snd.toSSetObjEquiv _ τ) Convexity.StdSimplex.barycenter, trivial⟩
    have h1 : t i = 1 := by
      rw [Fin.fin_one_eq_zero i]
      simp
    rw [hi] at h1
    exact zero_ne_one h1
  have hzero : ((chainPairFunctor ℤ).obj P).hom = 0 := by
    apply HomologicalComplex.hom_ext
    intro k
    apply SSet.chainComplex_hom_ext
    intro τ
    exact (hempty k).false τ |>.elim
  have hiso : IsIso (relativeChainProjection ℤ P) := cokernel.π_of_zero hzero
  let q := relativeChainProjection ℤ P
  let σ : (TopCat.toSSet.obj X) _⦋0⦌ := (X.toSSetObjEquiv _).symm (ContinuousMap.id _)
  let a : ModuleCat.of ℤ ℤ ⟶ A.cycles 0 :=
    ((TopCat.toSSet.obj X).chainComplex (ModuleCat.of ℤ ℤ)).liftCycles
      ((TopCat.toSSet.obj X).ιChainComplex σ) 0 (by simp) (by simp)
  have ha : a ≫ HomologicalComplex.cyclesMap q 0 = c := by
    apply (cancel_mono (K.iCycles 0)).mp
    rw [Category.assoc, HomologicalComplex.cyclesMap_i, hc, ← Category.assoc]
    congr 1
    exact HomologicalComplex.liftCycles_i _ _ _ _ _
  have hε : a ≫ A.homologyπ 0 ≫ (TopCat.toSSet.obj X).homology₀ε (ModuleCat.of ℤ ℤ) =
      𝟙 _ :=
    SSet.liftCycles_ιChainComplex_homologyπ_homology₀ε _ _ σ
  have : PathConnectedSpace X := inferInstanceAs
    (PathConnectedSpace (Convexity.StdSimplex ℝ (Fin (0 + 1))))
  have : IsIso ((TopCat.toSSet.obj X).homology₀ε (ModuleCat.of ℤ ℤ)) :=
    inferInstanceAs (IsIso (X.singularHomology₀ε (ModuleCat.of ℤ ℤ)))
  have hπ : a ≫ A.homologyπ 0 =
      inv ((TopCat.toSSet.obj X).homology₀ε (ModuleCat.of ℤ ℤ)) := by
    rw [← cancel_mono ((TopCat.toSSet.obj X).homology₀ε (ModuleCat.of ℤ ℤ)),
      Category.assoc, hε, IsIso.inv_hom_id]
  have h1 : Function.Bijective (a ≫ A.homologyπ 0).hom := by
    have h := ConcreteCategory.bijective_of_isIso
      (inv ((TopCat.toSSet.obj X).homology₀ε (ModuleCat.of ℤ ℤ)))
    rwa [← hπ] at h
  have hc' : c ≫ K.homologyπ 0 = (a ≫ A.homologyπ 0) ≫ HomologicalComplex.homologyMap q 0 := by
    rw [← ha, Category.assoc, Category.assoc]
    exact congrArg (a ≫ ·) (HomologicalComplex.homologyπ_naturality q 0).symm
  change Function.Bijective (c ≫ K.homologyπ 0).hom
  rw [hc', ModuleCat.hom_comp]
  exact (ConcreteCategory.bijective_of_isIso (HomologicalComplex.homologyMap q 0)).comp h1

/-- The suspension step for the identity simplex is the actual connecting morphism of the
long exact sequence of the triple `(Δⁿ⁺¹, ∂Δⁿ⁺¹, Λ)`, followed by the inverse of the homology
map induced by the first-face pair map `(Δⁿ, ∂Δⁿ) → (∂Δⁿ⁺¹, Λ)`. The connecting and face maps
are isomorphisms. Their composite sends the class of any relative cycle representative of the
identity top simplex to the class of the identity lower face cycle. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.resolution_independence.proper_birational_fundamental_class.proper_degree_formula.relative_local_degree_sign_sum.local_diffeo_local_degree.positive_local_generator.real_integral_local_degree_sign.generator_infinite_cyclic.standard_local_class_integral_generator.normalized_additive_equivalence.standard_local_class_is_primitive.identity_simplex_integral_generator.integral_homology_normalization.suspension_step"]
theorem identitySimplexIntegralHomologyNormalization_step (n : ℕ)
    (c : ModuleCat.of ℤ ℤ ⟶ ((relativeChainFunctor ℤ).obj
      (TopPair.ofSubset (X := TopCat.of (Convexity.StdSimplex ℝ (Fin (n + 1 + 1))))
        (ULift.up ⁻¹' SimplexCategory.toTopBoundary.{0} ⦋n + 1⦌))).cycles (n + 1))
    (hc : c ≫ ((relativeChainFunctor ℤ).obj
        (TopPair.ofSubset (X := TopCat.of (Convexity.StdSimplex ℝ (Fin (n + 1 + 1))))
          (ULift.up ⁻¹' SimplexCategory.toTopBoundary.{0} ⦋n + 1⦌))).iCycles (n + 1) =
      (TopCat.toSSet.obj (TopCat.of (Convexity.StdSimplex ℝ (Fin (n + 1 + 1))))).ιChainComplex
        (((TopCat.of (Convexity.StdSimplex ℝ (Fin (n + 1 + 1)))).toSSetObjEquiv _).symm
          (ContinuousMap.id _)) ≫
        (relativeChainProjection ℤ
          (TopPair.ofSubset (X := TopCat.of (Convexity.StdSimplex ℝ (Fin (n + 1 + 1))))
            (ULift.up ⁻¹' SimplexCategory.toTopBoundary.{0} ⦋n + 1⦌))).f (n + 1)) :
    let X : TopCat := TopCat.of (Convexity.StdSimplex ℝ (Fin (n + 1 + 1)))
    let A : Set (Convexity.StdSimplex ℝ (Fin (n + 1 + 1))) :=
      ULift.up ⁻¹' SimplexCategory.toTopBoundary.{0} ⦋n + 1⦌
    let Λ : Set (Convexity.StdSimplex ℝ (Fin (n + 1 + 1))) :=
      Convexity.StdSimplex.horn (0 : Fin (n + 1 + 1))
    let hBA : Λ ⊆ A := fun _ hx =>
      let ⟨i, _, hi⟩ := Convexity.StdSimplex.mem_horn_iff.mp hx
      SimplexCategory.mem_toTopBoundary_iff.mpr ⟨i, hi⟩
    let iΛ : TopCat.of Λ ⟶ TopCat.of A :=
      TopCat.ofHom ⟨fun b => ⟨b.val, hBA b.property⟩,
        continuous_subtypeVal.subtype_mk _⟩
    let jA : TopCat.of A ⟶ X :=
      TopCat.ofHom ⟨Subtype.val, continuous_subtypeVal⟩
    let T := TauCeti.TopTriple.of iΛ jA
      (Topology.IsEmbedding.subtypeVal.codRestrict _ (fun b => hBA b.property))
      Topology.IsEmbedding.subtypeVal
    let d₀ : C(Convexity.StdSimplex ℝ (Fin (n + 1)), A) :=
      ⟨A.codRestrict (standardSimplexFaceContinuousMap n 0) fun t =>
          SimplexCategory.mem_toTopBoundary_iff.mpr ⟨0, stdSimplex_map_succAbove_self_zero n 0 t⟩,
        (standardSimplexFaceContinuousMap n 0).continuous.codRestrict _⟩
    let hm : ∀ (t : Convexity.StdSimplex ℝ (Fin (n + 1))),
        t ∈ ULift.up ⁻¹' SimplexCategory.toTopBoundary.{0} ⦋n⦌ → (d₀ t).val ∈ Λ := by
      intro t ht
      obtain ⟨i, hi⟩ := SimplexCategory.mem_toTopBoundary_iff.mp ht
      refine Convexity.StdSimplex.mem_horn_iff.mpr ⟨i.succ, Fin.succ_ne_zero i, ?_⟩
      change (Convexity.StdSimplex.map (0 : Fin (n + 2)).succAbove t).weights i.succ = 0
      rw [Convexity.StdSimplex.weights_map]
      have hinj : Function.Injective (0 : Fin (n + 2)).succAbove := Fin.succAbove_right_injective
      have heq : i.succ = (0 : Fin (n + 2)).succAbove i := rfl
      rw [heq, Finsupp.mapDomain_apply_of_injective hinj]
      exact hi
    let sq : TopPair.ofSubset
        (X := TopCat.of (Convexity.StdSimplex ℝ (Fin (n + 1))))
        (ULift.up ⁻¹' SimplexCategory.toTopBoundary.{0} ⦋n⦌) ⟶ TauCeti.TopTriple.innerPair.obj T :=
      TopPair.ofHom (TopCat.ofHom d₀)
        (TopCat.ofHom ⟨fun b => ⟨(d₀ b.val).val, hm b.val b.property⟩,
          ((continuous_subtypeVal.comp (d₀.continuous.comp continuous_subtypeVal))
            ).subtype_mk _⟩) rfl
    let Ptop : TopPair := TopPair.ofSubset (X := X) A
    let Pbottom : TopPair := TopPair.ofSubset
      (X := TopCat.of (Convexity.StdSimplex ℝ (Fin (n + 1))))
      (ULift.up ⁻¹' SimplexCategory.toTopBoundary.{0} ⦋n⦌)
    let Jtop : ((relativeChainFunctor ℤ).obj Ptop).homology (n + 1) ≅
        Ptop.singularHomology (ModuleCat.of ℤ ℤ) (n + 1) :=
      HodgeAtoms.relativeHomologyTauCetiIso ℤ Ptop (n + 1)
    let Jbottom : ((relativeChainFunctor ℤ).obj Pbottom).homology n ≅
        Pbottom.singularHomology (ModuleCat.of ℤ ℤ) n :=
      HodgeAtoms.relativeHomologyTauCetiIso ℤ Pbottom n
    let δ := T.singularHomologyδ (ModuleCat.of ℤ ℤ) (n + 1) n rfl
    let E := TopPair.singularHomologyMap sq (ModuleCat.of ℤ ℤ) n
    ∃ hδ : IsIso δ, ∃ hE : IsIso E,
      ∃ c' : ModuleCat.of ℤ ℤ ⟶ ((relativeChainFunctor ℤ).obj
          (TopPair.ofSubset (X := TopCat.of (Convexity.StdSimplex ℝ (Fin (n + 1))))
            (ULift.up ⁻¹' SimplexCategory.toTopBoundary.{0} ⦋n⦌))).cycles n,
        c' ≫ ((relativeChainFunctor ℤ).obj
            (TopPair.ofSubset (X := TopCat.of (Convexity.StdSimplex ℝ (Fin (n + 1))))
              (ULift.up ⁻¹' SimplexCategory.toTopBoundary.{0} ⦋n⦌))).iCycles n =
          (TopCat.toSSet.obj (TopCat.of (Convexity.StdSimplex ℝ (Fin (n + 1))))).ιChainComplex
            (((TopCat.of (Convexity.StdSimplex ℝ (Fin (n + 1)))).toSSetObjEquiv _).symm
              (ContinuousMap.id _)) ≫
            (relativeChainProjection ℤ
              (TopPair.ofSubset (X := TopCat.of (Convexity.StdSimplex ℝ (Fin (n + 1))))
                (ULift.up ⁻¹' SimplexCategory.toTopBoundary.{0} ⦋n⦌))).f n ∧
        letI : IsIso δ := hδ
        letI : IsIso E := hE
        ∃ e : ((relativeChainFunctor ℤ).obj Ptop).homology (n + 1) ≅
            ((relativeChainFunctor ℤ).obj Pbottom).homology n,
          e = Jtop ≪≫ asIso δ ≪≫ (asIso E).symm ≪≫ Jbottom.symm ∧
          (c ≫ ((relativeChainFunctor ℤ).obj Ptop).homologyπ (n + 1)) ≫ e.hom =
            c' ≫ ((relativeChainFunctor ℤ).obj Pbottom).homologyπ n := by
  intro X A Λ hBA iΛ jA T d₀ hm sq Ptop Pbottom Jtop Jbottom δ E
  have hΛ_iff : ∀ x : Convexity.StdSimplex ℝ (Fin (n + 1 + 1)),
      x ∈ Λ ↔ ∃ i : Fin (n + 1), x.weights i.succ = 0 := by
    intro x
    rw [Convexity.StdSimplex.mem_horn_iff]
    constructor
    · rintro ⟨j, hj0, hj⟩
      refine Fin.cases (motive := fun j => j ≠ 0 → x.weights j = 0 → _)
        (fun h => (h rfl).elim) (fun i _ hi => ⟨i, hi⟩) j hj0 hj
    · rintro ⟨i, hi⟩
      exact ⟨i.succ, Fin.succ_ne_zero i, hi⟩
  -- Helper: continuity of the coordinate function `t ↦ t.weights i` on a standard simplex.
  have hcoord_cont : ∀ (k : ℕ) (i : Fin k),
      Continuous (fun t : Convexity.StdSimplex ℝ (Fin k) => t.weights i) := fun k i =>
    (continuous_apply i).comp
      (Convexity.StdSimplex.isEmbedding_toFun_comp_weights ℝ (Fin k)).continuous
  -- Helper: continuity of the finite minimum of continuous real-valued functions.
  have hinf_cont : ∀ {α : Type} [TopologicalSpace α] {ι : Type} (s : Finset ι) (hs : s.Nonempty)
      (f : ι → α → ℝ), (∀ i ∈ s, Continuous (f i)) →
      Continuous (fun a => s.inf' hs (fun i => f i a)) := by
    intro α _ ι s hs f hf
    induction hs using Finset.Nonempty.cons_induction with
    | singleton i =>
      simpa using hf i (Finset.mem_singleton_self i)
    | cons i s hi hs ih =>
      have h1 : Continuous (f i) := hf i (Finset.mem_cons_self i s)
      have h2 : Continuous (fun a => s.inf' hs (fun j => f j a)) :=
        ih (fun j hj => hf j (Finset.mem_cons_of_mem hj))
      convert h1.min h2 using 1
      ext a
      exact Finset.inf'_cons hs (f := fun j => f j a)
  -- Helper: straight-line convex combination on a standard simplex is jointly continuous.
  have hcomb_cont : ∀ (k : ℕ) {α : Type} [TopologicalSpace α]
      (f g : α → Convexity.StdSimplex ℝ (Fin k)) (hf : Continuous f) (hg : Continuous g),
      Continuous (fun p : unitInterval × α =>
        Convexity.convexCombPair (R := ℝ) (unitInterval.symm p.1) p.1
          (unitInterval.nonneg _) (unitInterval.nonneg _) (by simp) (f p.2) (g p.2)) := by
    intro k α _ f g hf hg
    rw [(Convexity.StdSimplex.isEmbedding_toFun_comp_weights ℝ (Fin k)).continuous_iff]
    refine continuous_pi fun i => ?_
    change Continuous (fun p : unitInterval × α =>
      (Convexity.convexCombPair (R := ℝ) (unitInterval.symm p.1) p.1
        (unitInterval.nonneg _) (unitInterval.nonneg _) (by simp) (f p.2) (g p.2)).weights i)
    simp only [Convexity.StdSimplex.weights_convexCombPair, Finsupp.coe_add, Finsupp.coe_smul,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul, unitInterval.coe_symm_eq]
    have hfi : Continuous (fun p : unitInterval × α => (f p.2).weights i) :=
      (hcoord_cont k i).comp (hf.comp continuous_snd)
    have hgi : Continuous (fun p : unitInterval × α => (g p.2).weights i) :=
      (hcoord_cont k i).comp (hg.comp continuous_snd)
    have ht : Continuous (fun p : unitInterval × α => (p.1 : ℝ)) :=
      continuous_subtypeVal.comp continuous_fst
    exact ((continuous_const.sub ht).mul hfi).add (ht.mul hgi)
  -- Step 1: Acyclicity of `(X, Λ)` via straight-line contraction to vertex `0`.
  have hzero : ∀ k, IsZero ((TauCeti.TopTriple.totalPair.obj T).singularHomology
      (ModuleCat.of ℤ ℤ) k) := by
    intro k
    let v₀ : Convexity.StdSimplex ℝ (Fin (n + 1 + 1)) := Convexity.StdSimplex.single 0
    have hv₀_succ : ∀ i : Fin (n + 1), v₀.weights i.succ = 0 := fun i => by
      simp [v₀, Convexity.StdSimplex.weights_single]
    let ρ : X ⟶ X := TopCat.ofHom (ContinuousMap.const _ v₀)
    let H : (TopCat.Hom.hom (𝟙 X)).Homotopy ρ.hom :=
      { toFun := fun p =>
          Convexity.convexCombPair (R := ℝ) (unitInterval.symm p.1) p.1
            (unitInterval.nonneg _) (unitInterval.nonneg _) (by simp) p.2 v₀
        continuous_toFun := hcomb_cont (n + 1 + 1) id (fun _ => v₀) continuous_id continuous_const
        map_zero_left := fun x => by
          ext i
          simp
        map_one_left := fun x => by
          ext i
          simp [ρ]
          rfl }
    have hS : ∀ (τ : unitInterval) (x : X), x ∈ Λ → H (τ, x) ∈ Λ := by
      intro τ x hx
      obtain ⟨i, hi⟩ := (hΛ_iff x).mp hx
      refine (hΛ_iff _).mpr ⟨i, ?_⟩
      have hH : H (τ, x) = Convexity.convexCombPair (R := ℝ) (unitInterval.symm τ) τ
          (unitInterval.nonneg _) (unitInterval.nonneg _) (by simp) x v₀ := rfl
      show (H (τ, x)).weights i.succ = 0
      rw [hH, Convexity.StdSimplex.weights_convexCombPair]
      simp only [Finsupp.coe_add, Finsupp.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        hv₀_succ i, mul_zero, add_zero]
      rw [hi, mul_zero]
    have hρ : ∀ x : X, ρ x ∈ Λ := fun _ => (hΛ_iff _).mpr ⟨0, hv₀_succ 0⟩
    have hz_sub : IsZero ((TopPair.ofSubset (X := X) Λ).singularHomology (ModuleCat.of ℤ ℤ) k) :=
      TopPair.isZero_singularHomology_ofSubset_of_homotopy H hS hρ (ModuleCat.of ℤ ℤ) k
    let isoTot : TopPair.ofSubset (X := X) Λ ≅ TauCeti.TopTriple.totalPair.obj T :=
      { hom := TopPair.ofHom (𝟙 X) (𝟙 (TopCat.of Λ)) (by ext x; rfl)
        inv := TopPair.ofHom (𝟙 X) (𝟙 (TopCat.of Λ)) (by ext x; rfl)
        hom_inv_id := TopPair.hom_ext_of_fst _ (Category.comp_id _)
        inv_hom_id := TopPair.hom_ext_of_fst _ (Category.comp_id _) }
    let eTot : (TopPair.ofSubset (X := X) Λ).singularHomology (ModuleCat.of ℤ ℤ) k ≅
        (TauCeti.TopTriple.totalPair.obj T).singularHomology (ModuleCat.of ℤ ℤ) k :=
      { hom := TopPair.singularHomologyMap isoTot.hom (ModuleCat.of ℤ ℤ) k
        inv := TopPair.singularHomologyMap isoTot.inv (ModuleCat.of ℤ ℤ) k
        hom_inv_id := by
          rw [← TopPair.singularHomologyMap_comp, isoTot.hom_inv_id, TopPair.singularHomologyMap_id]
        inv_hom_id := by
          rw [← TopPair.singularHomologyMap_comp, isoTot.inv_hom_id, TopPair.singularHomologyMap_id] }
    exact IsZero.of_iso hz_sub eTot.symm
  have hδ : IsIso δ :=
    T.isIso_singularHomologyδ_of_isZero (ModuleCat.of ℤ ℤ) (n + 1) n (hzero _) (hzero _) rfl
  -- Step 2: `E = H_n(sq)` is an isomorphism via radial retraction away from barycenter + excision.
  have hE : IsIso E := by
    let Y : TopCat := TopCat.of (Convexity.StdSimplex ℝ (Fin (n + 1)))
    let Bbot : Set Y := ULift.up ⁻¹' SimplexCategory.toTopBoundary.{0} ⦋n⦌
    let b : Convexity.StdSimplex ℝ (Fin (n + 1)) := Convexity.StdSimplex.barycenter
    have hb_w : ∀ i : Fin (n + 1), b.weights i = ((n + 1 : ℕ) : ℝ)⁻¹ := fun i => by
      simpa [b, Fintype.card_fin] using
        Convexity.StdSimplex.weights_barycenter_apply (K := ℝ) (M := Fin (n + 1)) i
    have hinv_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ)⁻¹ :=
      inv_pos.mpr (Nat.cast_pos.mpr (Nat.succ_pos n))
    let Ubot : Set Y := {t | t ≠ b}
    have hBbot_sub : Bbot ⊆ Ubot := by
      intro t ht htb
      subst htb
      obtain ⟨i, hi⟩ := SimplexCategory.mem_toTopBoundary_iff.mp ht
      rw [hb_w i] at hi
      exact hinv_pos.ne' hi
    let bA : TopCat.of A := d₀ b
    have hbA_0 : bA.val.weights 0 = 0 := stdSimplex_map_succAbove_self_zero n 0 b
    have hbA_succ : ∀ i : Fin (n + 1), bA.val.weights i.succ = ((n + 1 : ℕ) : ℝ)⁻¹ := fun i => by
      change (Convexity.StdSimplex.map (0 : Fin (n + 2)).succAbove b).weights i.succ = _
      rw [Convexity.StdSimplex.weights_map]
      have hinj : Function.Injective (0 : Fin (n + 2)).succAbove := Fin.succAbove_right_injective
      have heq : i.succ = (0 : Fin (n + 2)).succAbove i := rfl
      rw [heq, Finsupp.mapDomain_apply_of_injective hinj, hb_w i]
    let ΛA : Set (TopCat.of A) := Subtype.val ⁻¹' Λ
    let UA : Set (TopCat.of A) := {a | a ≠ bA}
    have hΛA_sub : ΛA ⊆ UA := by
      intro a ha hab
      subst hab
      obtain ⟨i, hi⟩ := (hΛ_iff bA.val).mp ha
      rw [hbA_succ i] at hi
      exact hinv_pos.ne' hi
    have hd₀_inj : Function.Injective d₀ := by
      intro x y hxy
      have hval : (d₀ x).val = (d₀ y).val := congrArg Subtype.val hxy
      ext i
      have h1 : (d₀ x).val.weights i.succ = (d₀ y).val.weights i.succ :=
        congrArg (fun z : Convexity.StdSimplex ℝ (Fin (n + 1 + 1)) => z.weights i.succ) hval
      change (Convexity.StdSimplex.map (0 : Fin (n + 2)).succAbove x).weights i.succ =
        (Convexity.StdSimplex.map (0 : Fin (n + 2)).succAbove y).weights i.succ at h1
      rw [Convexity.StdSimplex.weights_map, Convexity.StdSimplex.weights_map] at h1
      have hinj : Function.Injective (0 : Fin (n + 2)).succAbove := Fin.succAbove_right_injective
      have heq : i.succ = (0 : Fin (n + 2)).succAbove i := rfl
      rw [heq, Finsupp.mapDomain_apply_of_injective hinj,
        Finsupp.mapDomain_apply_of_injective hinj] at h1
      exact h1
    -- Substep 2a: `(Ubot, Bbot)` is acyclic via radial retraction away from `b`.
    have hUbot_zero : ∀ k, IsZero ((TopPair.ofInclusion hBbot_sub).singularHomology
        (ModuleCat.of ℤ ℤ) k) := by
      intro k
      let m₁ : Ubot → ℝ := fun x =>
        Finset.univ.inf' Finset.univ_nonempty (fun i : Fin (n + 1) => x.val.weights i)
      have hm₁_cont : Continuous m₁ :=
        hinf_cont Finset.univ Finset.univ_nonempty
          (fun i (x : Ubot) => x.val.weights i)
          (fun i _ => (hcoord_cont (n + 1) i).comp continuous_subtypeVal)
      have hm₁_le : ∀ (x : Ubot) (i : Fin (n + 1)), m₁ x ≤ x.val.weights i := fun x i =>
        Finset.inf'_le (fun j => x.val.weights j) (Finset.mem_univ i)
      have hm₁_nonneg : ∀ x : Ubot, 0 ≤ m₁ x := fun x => by
        rw [Finset.le_inf'_iff]
        intro i _
        exact x.val.nonneg i
      have hm₁_ex : ∀ x : Ubot, ∃ i : Fin (n + 1), x.val.weights i = m₁ x := fun x => by
        obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty
          (fun j : Fin (n + 1) => x.val.weights j)
        exact ⟨i, hi.symm⟩
      have hm₁_denom_pos : ∀ x : Ubot, 0 < 1 - ((n + 1 : ℕ) : ℝ) * m₁ x := by
        intro x
        have hsum : ∑ i : Fin (n + 1), x.val.weights i = 1 := by
          have := x.val.total
          rw [Finsupp.sum_fintype _ _ (fun _ => rfl)] at this
          exact this
        have hle : ((n + 1 : ℕ) : ℝ) * m₁ x ≤ 1 := by
          have : ∑ _i : Fin (n + 1), m₁ x ≤ ∑ i : Fin (n + 1), x.val.weights i :=
            Finset.sum_le_sum fun i _ => hm₁_le x i
          simpa [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, hsum] using this
        have hne : ((n + 1 : ℕ) : ℝ) * m₁ x ≠ 1 := by
          intro heq
          have hsub_zero : ∑ i : Fin (n + 1), (x.val.weights i - m₁ x) = 0 := by
            rw [Finset.sum_sub_distrib, hsum, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, heq,
              sub_self]
          have hall : ∀ i : Fin (n + 1), x.val.weights i = m₁ x := by
            intro i
            have := (Finset.sum_eq_zero_iff_of_nonneg
              (fun j _ => sub_nonneg.mpr (hm₁_le x j))).mp hsub_zero i (Finset.mem_univ i)
            linarith
          have hm_val : m₁ x = ((n + 1 : ℕ) : ℝ)⁻¹ := by
            have hnpos : ((n + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
            field_simp [hnpos] at heq ⊢
            linarith
          apply x.property
          ext i
          rw [hall i, hm_val, hb_w i]
        linarith [lt_of_le_of_ne hle hne]
      let r₁_raw : Ubot → Convexity.StdSimplex ℝ (Fin (n + 1)) := fun x =>
        { weights := Finsupp.equivFunOnFinite.symm fun i =>
            (x.val.weights i - m₁ x) / (1 - ((n + 1 : ℕ) : ℝ) * m₁ x)
          nonneg := fun i => by
            change 0 ≤ (x.val.weights i - m₁ x) / (1 - ((n + 1 : ℕ) : ℝ) * m₁ x)
            exact div_nonneg (sub_nonneg.mpr (hm₁_le x i)) (hm₁_denom_pos x).le
          total := by
            rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]
            change ∑ i : Fin (n + 1), (x.val.weights i - m₁ x) / (1 - ((n + 1 : ℕ) : ℝ) * m₁ x) = 1
            simp_rw [div_eq_mul_inv]
            rw [← Finset.sum_mul, Finset.sum_sub_distrib]
            have hsum : ∑ i : Fin (n + 1), x.val.weights i = 1 := by
              have := x.val.total
              rw [Finsupp.sum_fintype _ _ (fun _ => rfl)] at this
              exact this
            rw [hsum, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
            exact mul_inv_cancel₀ (hm₁_denom_pos x).ne' }
      have hr₁_raw_cont : Continuous r₁_raw := by
        rw [(Convexity.StdSimplex.isEmbedding_toFun_comp_weights ℝ (Fin (n + 1))).continuous_iff]
        refine continuous_pi fun i => ?_
        change Continuous (fun x : Ubot =>
          (x.val.weights i - m₁ x) / (1 - ((n + 1 : ℕ) : ℝ) * m₁ x))
        exact (((hcoord_cont (n + 1) i).comp continuous_subtypeVal).sub hm₁_cont).div
          (continuous_const.sub (continuous_const.mul hm₁_cont))
          (fun x => (hm₁_denom_pos x).ne')
      have hr₁_mem : ∀ x : Ubot, r₁_raw x ∈ Bbot := fun x => by
        obtain ⟨i, hi⟩ := hm₁_ex x
        refine SimplexCategory.mem_toTopBoundary_iff.mpr ⟨i, ?_⟩
        change (x.val.weights i - m₁ x) / (1 - ((n + 1 : ℕ) : ℝ) * m₁ x) = 0
        rw [hi, sub_self, zero_div]
      let r₁ : C(Ubot, Bbot) := ⟨fun x => ⟨r₁_raw x, hr₁_mem x⟩, hr₁_raw_cont.subtype_mk _⟩
      have hr₁_fix : ∀ (x : Ubot), x.val ∈ Bbot → r₁_raw x = x.val := by
        intro x hx
        obtain ⟨i, hi⟩ := SimplexCategory.mem_toTopBoundary_iff.mp hx
        have hm0 : m₁ x = 0 := le_antisymm
          ((hm₁_le x i).trans_eq hi) (hm₁_nonneg x)
        ext j
        change (x.val.weights j - m₁ x) / (1 - ((n + 1 : ℕ) : ℝ) * m₁ x) = x.val.weights j
        simp [hm0]
      have hG₁_mem : ∀ (p : unitInterval × Ubot),
          Convexity.convexCombPair (R := ℝ) (unitInterval.symm p.1) p.1
            (unitInterval.nonneg _) (unitInterval.nonneg _) (by simp) (r₁_raw p.2) p.2.val ∈ Ubot := by
        intro ⟨τ, x⟩ hEq
        obtain ⟨i, hi⟩ := hm₁_ex x
        have hwi := congrArg (fun z : Convexity.StdSimplex ℝ (Fin (n + 1)) => z.weights i) hEq
        simp only [Convexity.StdSimplex.weights_convexCombPair, Finsupp.coe_add, Finsupp.coe_smul,
          Pi.add_apply, Pi.smul_apply, smul_eq_mul, hb_w i] at hwi
        have hr0 : (r₁_raw x).weights i = 0 := by
          change (x.val.weights i - m₁ x) / (1 - ((n + 1 : ℕ) : ℝ) * m₁ x) = 0
          rw [hi, sub_self, zero_div]
        rw [hr0, mul_zero, zero_add, hi] at hwi
        have hτm : (τ : ℝ) * m₁ x ≤ m₁ x :=
          mul_le_of_le_one_left (hm₁_nonneg x) τ.property.2
        have hnpos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos n)
        have hmul1 : ((n + 1 : ℕ) : ℝ) * ((τ : ℝ) * m₁ x) = 1 := by
          rw [hwi, mul_inv_cancel₀ hnpos.ne']
        have hmul_le : ((n + 1 : ℕ) : ℝ) * ((τ : ℝ) * m₁ x) ≤ ((n + 1 : ℕ) : ℝ) * m₁ x :=
          mul_le_mul_of_nonneg_left hτm hnpos.le
        have hpos := hm₁_denom_pos x
        linarith
      let G₁ : ((ContinuousMap.inclusion hBbot_sub).comp r₁).HomotopyRel (ContinuousMap.id Ubot)
          {x | (x : Y) ∈ Bbot} :=
        { toFun := fun p => ⟨Convexity.convexCombPair (R := ℝ) (unitInterval.symm p.1) p.1
            (unitInterval.nonneg _) (unitInterval.nonneg _) (by simp) (r₁_raw p.2) p.2.val,
            hG₁_mem p⟩
          continuous_toFun :=
            (hcomb_cont (n + 1) r₁_raw Subtype.val hr₁_raw_cont continuous_subtypeVal).subtype_mk _
          map_zero_left := fun x => Subtype.ext (by ext i; simp [r₁])
          map_one_left := fun x => Subtype.ext (by ext i; simp)
          prop' := fun τ x hx => Subtype.ext (by
            have hfix := hr₁_fix x hx
            change Convexity.convexCombPair (R := ℝ) (unitInterval.symm τ) τ
              (unitInterval.nonneg _) (unitInterval.nonneg _) (by simp) (r₁_raw x) x.val = r₁_raw x
            rw [hfix]
            ext i
            rw [Convexity.StdSimplex.weights_convexCombPair]
            simp only [Finsupp.coe_add, Finsupp.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
              unitInterval.coe_symm_eq]
            ring) }
      exact TopPair.isZero_singularHomology_ofInclusion_of_homotopyRel hBbot_sub r₁ G₁
        (ModuleCat.of ℤ ℤ) k
    -- Substep 2b: `(UA, ΛA)` is acyclic via radial retraction away from `bA`.
    have hUA_zero : ∀ k, IsZero ((TopPair.ofInclusion hΛA_sub).singularHomology
        (ModuleCat.of ℤ ℤ) k) := by
      intro k
      let m₂ : UA → ℝ := fun a =>
        Finset.univ.inf' Finset.univ_nonempty (fun i : Fin (n + 1) => a.val.val.weights i.succ)
      have hm₂_cont : Continuous m₂ :=
        hinf_cont Finset.univ Finset.univ_nonempty
          (fun (i : Fin (n + 1)) (a : UA) => a.val.val.weights i.succ)
          (fun (i : Fin (n + 1)) _ => (hcoord_cont (n + 1 + 1) i.succ).comp
            (continuous_subtypeVal.comp continuous_subtypeVal))
      have hm₂_le : ∀ (a : UA) (i : Fin (n + 1)), m₂ a ≤ a.val.val.weights i.succ := fun a i =>
        Finset.inf'_le (fun j : Fin (n + 1) => a.val.val.weights j.succ) (Finset.mem_univ i)
      have hm₂_nonneg : ∀ a : UA, 0 ≤ m₂ a := fun a => by
        rw [Finset.le_inf'_iff]
        intro i _
        exact a.val.val.nonneg i.succ
      have hm₂_ex : ∀ a : UA, ∃ i : Fin (n + 1), a.val.val.weights i.succ = m₂ a := fun a => by
        obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty
          (fun j : Fin (n + 1) => a.val.val.weights j.succ)
        exact ⟨i, hi.symm⟩
      have hm₂_denom_pos : ∀ a : UA, 0 < 1 - ((n + 1 : ℕ) : ℝ) * m₂ a := by
        intro a
        have hsum_all : ∑ j : Fin (n + 1 + 1), a.val.val.weights j = 1 := by
          have := a.val.val.total
          rw [Finsupp.sum_fintype _ _ (fun _ => rfl)] at this
          exact this
        have hsum_split : a.val.val.weights 0 + ∑ i : Fin (n + 1), a.val.val.weights i.succ = 1 := by
          rw [Fin.sum_univ_succ] at hsum_all
          exact hsum_all
        have hle_succ : ((n + 1 : ℕ) : ℝ) * m₂ a ≤ ∑ i : Fin (n + 1), a.val.val.weights i.succ := by
          have : ∑ _i : Fin (n + 1), m₂ a ≤ ∑ i : Fin (n + 1), a.val.val.weights i.succ :=
            Finset.sum_le_sum fun i _ => hm₂_le a i
          simpa [Finset.sum_const, Finset.card_fin, nsmul_eq_mul] using this
        have h0_nonneg : 0 ≤ a.val.val.weights 0 := a.val.val.nonneg 0
        have hle : ((n + 1 : ℕ) : ℝ) * m₂ a ≤ 1 := by linarith
        have hne : ((n + 1 : ℕ) : ℝ) * m₂ a ≠ 1 := by
          intro heq
          have ha0 : a.val.val.weights 0 = 0 := by linarith
          have hsum_succ : ∑ i : Fin (n + 1), a.val.val.weights i.succ = 1 := by linarith
          have hsub_zero : ∑ i : Fin (n + 1), (a.val.val.weights i.succ - m₂ a) = 0 := by
            rw [Finset.sum_sub_distrib, hsum_succ, Finset.sum_const, Finset.card_fin,
              nsmul_eq_mul, heq, sub_self]
          have hall : ∀ i : Fin (n + 1), a.val.val.weights i.succ = m₂ a := by
            intro i
            have := (Finset.sum_eq_zero_iff_of_nonneg
              (fun j _ => sub_nonneg.mpr (hm₂_le a j))).mp hsub_zero i (Finset.mem_univ i)
            linarith
          have hm_val : m₂ a = ((n + 1 : ℕ) : ℝ)⁻¹ := by
            have hnpos : ((n + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
            field_simp [hnpos] at heq ⊢
            linarith
          apply a.property
          apply Subtype.ext
          ext j
          refine Fin.cases ?_ ?_ j
          · rw [ha0, hbA_0]
          · intro i; rw [hall i, hm_val, hbA_succ i]
        linarith [lt_of_le_of_ne hle hne]
      let r₂_raw : UA → Convexity.StdSimplex ℝ (Fin (n + 1 + 1)) := fun a =>
        { weights := Finsupp.equivFunOnFinite.symm (Fin.cases
            (a.val.val.weights 0 / (1 - ((n + 1 : ℕ) : ℝ) * m₂ a))
            (fun i => (a.val.val.weights i.succ - m₂ a) / (1 - ((n + 1 : ℕ) : ℝ) * m₂ a)))
          nonneg := fun j => by
            refine Fin.cases ?_ ?_ j
            · change 0 ≤ a.val.val.weights 0 / (1 - ((n + 1 : ℕ) : ℝ) * m₂ a)
              exact div_nonneg (a.val.val.nonneg 0) (hm₂_denom_pos a).le
            · intro i
              change 0 ≤ (a.val.val.weights i.succ - m₂ a) / (1 - ((n + 1 : ℕ) : ℝ) * m₂ a)
              exact div_nonneg (sub_nonneg.mpr (hm₂_le a i)) (hm₂_denom_pos a).le
          total := by
            rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]
            rw [Fin.sum_univ_succ]
            change a.val.val.weights 0 / (1 - ((n + 1 : ℕ) : ℝ) * m₂ a) +
              ∑ i : Fin (n + 1), (a.val.val.weights i.succ - m₂ a) /
                (1 - ((n + 1 : ℕ) : ℝ) * m₂ a) = 1
            simp_rw [div_eq_mul_inv]
            rw [← Finset.sum_mul, ← add_mul, Finset.sum_sub_distrib, Finset.sum_const,
              Finset.card_fin, nsmul_eq_mul]
            have hsum_all : ∑ j : Fin (n + 1 + 1), a.val.val.weights j = 1 := by
              have := a.val.val.total
              rw [Finsupp.sum_fintype _ _ (fun _ => rfl)] at this
              exact this
            have hsum_split : a.val.val.weights 0 +
                ∑ i : Fin (n + 1), a.val.val.weights i.succ = 1 := by
              rw [Fin.sum_univ_succ] at hsum_all
              exact hsum_all
            have hnum : a.val.val.weights 0 +
                (∑ i : Fin (n + 1), a.val.val.weights i.succ - ((n + 1 : ℕ) : ℝ) * m₂ a) =
                1 - ((n + 1 : ℕ) : ℝ) * m₂ a := by linarith
            rw [hnum]
            exact mul_inv_cancel₀ (hm₂_denom_pos a).ne' }
      have hr₂_raw_cont : Continuous r₂_raw := by
        rw [(Convexity.StdSimplex.isEmbedding_toFun_comp_weights ℝ (Fin (n + 1 + 1))).continuous_iff]
        refine continuous_pi fun j => ?_
        refine Fin.cases ?_ ?_ j
        · change Continuous (fun a : UA => a.val.val.weights 0 / (1 - ((n + 1 : ℕ) : ℝ) * m₂ a))
          exact ((hcoord_cont (n + 1 + 1) 0).comp
            (continuous_subtypeVal.comp continuous_subtypeVal)).div
            (continuous_const.sub (continuous_const.mul hm₂_cont))
            (fun a => (hm₂_denom_pos a).ne')
        · intro i
          change Continuous (fun a : UA =>
            (a.val.val.weights i.succ - m₂ a) / (1 - ((n + 1 : ℕ) : ℝ) * m₂ a))
          exact (((hcoord_cont (n + 1 + 1) i.succ).comp
            (continuous_subtypeVal.comp continuous_subtypeVal)).sub hm₂_cont).div
            (continuous_const.sub (continuous_const.mul hm₂_cont))
            (fun a => (hm₂_denom_pos a).ne')
      have hr₂_memΛ : ∀ a : UA, r₂_raw a ∈ Λ := fun a => by
        obtain ⟨i, hi⟩ := hm₂_ex a
        refine (hΛ_iff _).mpr ⟨i, ?_⟩
        change (a.val.val.weights i.succ - m₂ a) / (1 - ((n + 1 : ℕ) : ℝ) * m₂ a) = 0
        rw [hi, sub_self, zero_div]
      have hr₂_memA : ∀ a : UA, r₂_raw a ∈ A := fun a =>
        hBA (hr₂_memΛ a)
      let r₂ : C(UA, ΛA) :=
        ⟨fun a => ⟨⟨r₂_raw a, hr₂_memA a⟩, hr₂_memΛ a⟩,
          (hr₂_raw_cont.subtype_mk hr₂_memA).subtype_mk _⟩
      have hr₂_fix : ∀ (a : UA), a.val ∈ ΛA → r₂_raw a = a.val.val := by
        intro a ha
        obtain ⟨i, hi⟩ := (hΛ_iff a.val.val).mp ha
        have hm0 : m₂ a = 0 := le_antisymm
          ((hm₂_le a i).trans_eq hi) (hm₂_nonneg a)
        ext j
        refine Fin.cases ?_ ?_ j
        · change a.val.val.weights 0 / (1 - ((n + 1 : ℕ) : ℝ) * m₂ a) = a.val.val.weights 0
          simp [hm0]
        · intro k
          change (a.val.val.weights k.succ - m₂ a) / (1 - ((n + 1 : ℕ) : ℝ) * m₂ a) =
            a.val.val.weights k.succ
          simp [hm0]
      have hG₂_memA : ∀ (p : unitInterval × UA),
          Convexity.convexCombPair (R := ℝ) (unitInterval.symm p.1) p.1
            (unitInterval.nonneg _) (unitInterval.nonneg _) (by simp)
            (r₂_raw p.2) p.2.val.val ∈ A := by
        intro ⟨τ, a⟩
        obtain ⟨j, hj⟩ := SimplexCategory.mem_toTopBoundary_iff.mp a.val.property
        refine Fin.cases (motive := fun j => a.val.val.weights j = 0 → _) ?_ ?_ j hj
        · intro h0
          refine SimplexCategory.mem_toTopBoundary_iff.mpr ⟨0, ?_⟩
          have hr0 : (r₂_raw a).weights 0 = 0 := by
            change a.val.val.weights 0 / (1 - ((n + 1 : ℕ) : ℝ) * m₂ a) = 0
            rw [h0, zero_div]
          change (Convexity.convexCombPair (R := ℝ) (unitInterval.symm τ) τ
            (unitInterval.nonneg _) (unitInterval.nonneg _) (by simp)
            (r₂_raw a) a.val.val).weights 0 = 0
          simp only [Convexity.StdSimplex.weights_convexCombPair, Finsupp.coe_add,
            Finsupp.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul, hr0,
            h0, mul_zero, add_zero]
        · intro i hi
          have hfix : r₂_raw a = a.val.val := hr₂_fix a ((hΛ_iff a.val.val).mpr ⟨i, hi⟩)
          refine SimplexCategory.mem_toTopBoundary_iff.mpr ⟨i.succ, ?_⟩
          change (Convexity.convexCombPair (R := ℝ) (unitInterval.symm τ) τ
            (unitInterval.nonneg _) (unitInterval.nonneg _) (by simp)
            (r₂_raw a) a.val.val).weights i.succ = 0
          simp only [hfix, Convexity.StdSimplex.weights_convexCombPair, Finsupp.coe_add,
            Finsupp.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
            hi, mul_zero, add_zero]
      have hG₂_memUA : ∀ (p : unitInterval × UA),
          (⟨Convexity.convexCombPair (R := ℝ) (unitInterval.symm p.1) p.1
            (unitInterval.nonneg _) (unitInterval.nonneg _) (by simp)
            (r₂_raw p.2) p.2.val.val, hG₂_memA p⟩ : TopCat.of A) ∈ UA := by
        intro ⟨τ, a⟩ hEq
        obtain ⟨i, hi⟩ := hm₂_ex a
        have hwi := congrArg (fun z : TopCat.of A => z.val.weights i.succ) hEq
        simp only [Convexity.StdSimplex.weights_convexCombPair, Finsupp.coe_add, Finsupp.coe_smul,
          Pi.add_apply, Pi.smul_apply, smul_eq_mul, hbA_succ i] at hwi
        have hr0 : (r₂_raw a).weights i.succ = 0 := by
          change (a.val.val.weights i.succ - m₂ a) / (1 - ((n + 1 : ℕ) : ℝ) * m₂ a) = 0
          rw [hi, sub_self, zero_div]
        rw [hr0, mul_zero, zero_add, hi] at hwi
        have hτm : (τ : ℝ) * m₂ a ≤ m₂ a :=
          mul_le_of_le_one_left (hm₂_nonneg a) τ.property.2
        have hnpos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos n)
        have hmul1 : ((n + 1 : ℕ) : ℝ) * ((τ : ℝ) * m₂ a) = 1 := by
          rw [hwi, mul_inv_cancel₀ hnpos.ne']
        have hmul_le : ((n + 1 : ℕ) : ℝ) * ((τ : ℝ) * m₂ a) ≤ ((n + 1 : ℕ) : ℝ) * m₂ a :=
          mul_le_mul_of_nonneg_left hτm hnpos.le
        have hpos := hm₂_denom_pos a
        linarith
      let G₂ : ((ContinuousMap.inclusion hΛA_sub).comp r₂).HomotopyRel (ContinuousMap.id UA)
          {x | (x : TopCat.of A) ∈ ΛA} :=
        { toFun := fun p => ⟨⟨Convexity.convexCombPair (R := ℝ) (unitInterval.symm p.1) p.1
            (unitInterval.nonneg _) (unitInterval.nonneg _) (by simp) (r₂_raw p.2) p.2.val.val,
            hG₂_memA p⟩, hG₂_memUA p⟩
          continuous_toFun :=
            ((hcomb_cont (n + 1 + 1) r₂_raw (fun a : UA => a.val.val) hr₂_raw_cont
              (continuous_subtypeVal.comp continuous_subtypeVal)).subtype_mk hG₂_memA).subtype_mk _
          map_zero_left := fun a => Subtype.ext (Subtype.ext (by ext j; simp [r₂]))
          map_one_left := fun a => Subtype.ext (Subtype.ext (by ext j; simp))
          prop' := fun τ a ha => Subtype.ext (Subtype.ext (by
            have hfix := hr₂_fix a ha
            change Convexity.convexCombPair (R := ℝ) (unitInterval.symm τ) τ
              (unitInterval.nonneg _) (unitInterval.nonneg _) (by simp) (r₂_raw a) a.val.val =
              r₂_raw a
            rw [hfix]
            ext j
            rw [Convexity.StdSimplex.weights_convexCombPair]
            simp only [Finsupp.coe_add, Finsupp.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
              unitInterval.coe_symm_eq]
            ring)) }
      exact TopPair.isZero_singularHomology_ofInclusion_of_homotopyRel hΛA_sub r₂ G₂
        (ModuleCat.of ℤ ℤ) k
    -- Substep 2c: Excision on `f_b : (Y, Ubot) ⟶ (A, UA)`.
    let f_b : TopPair.ofSubset Ubot ⟶ TopPair.ofSubset UA :=
      TopPair.ofSubsetMap (TopCat.ofHom d₀) (fun t ht h => ht (hd₀_inj h))
    have hf_b_iso : IsIso (TopPair.singularHomologyMap f_b (ModuleCat.of ℤ ℤ) n) := by
      have hf_emb : Topology.IsEmbedding (TopPair.Hom.fst f_b) := by
        dsimp only [f_b]
        rw [TopPair.ofSubsetMap_fst]
        exact (d₀.continuous.isClosedEmbedding hd₀_inj).isEmbedding
      have hsnd : ∀ x : Y, TopPair.Hom.fst f_b x ∈ Set.range (TopPair.ofSubset UA).map →
          x ∈ Set.range (TopPair.ofSubset Ubot).map := by
        intro x hx
        rw [TopPair.range_ofSubset_map] at hx ⊢
        dsimp only [f_b] at hx
        rw [TopPair.ofSubsetMap_fst_apply] at hx
        intro hxb
        apply hx
        exact congrArg d₀ hxb
      let Upos : Set (TopCat.of A) :=
        ⋂ i : Fin (n + 1), (fun a : TopCat.of A => a.val.weights i.succ) ⁻¹' Set.Ioi 0
      let U : Bool → Set (TopCat.of A) := fun flag => if flag then Upos else UA
      have hU_open : ∀ flag : Bool, IsOpen (U flag) := by
        intro flag
        cases flag
        · exact isOpen_ne
        · exact isOpen_iInter_of_finite fun i =>
            isOpen_Ioi.preimage ((hcoord_cont (n + 1 + 1) i.succ).comp continuous_subtypeVal)
      have hU_cov : ⋃ flag : Bool, U flag = Set.univ := by
        ext a
        simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
        by_cases ha : a = bA
        · refine ⟨true, ?_⟩
          subst ha
          simp only [U, Upos, ite_true, Set.mem_iInter, Set.mem_preimage, Set.mem_Ioi]
          intro i
          rw [hbA_succ i]
          exact hinv_pos
        · exact ⟨false, ha⟩
      have hUf : ∀ flag : Bool,
          U flag ⊆ Set.range (TopPair.ofSubset UA).map ∨
          U flag ⊆ Set.range (TopPair.Hom.fst f_b) := by
        intro flag
        cases flag
        · left
          rw [TopPair.range_ofSubset_map]
          exact Set.Subset.rfl
        · right
          dsimp only [f_b]
          rw [TopPair.ofSubsetMap_fst]
          intro a ha
          simp only [U, Upos, ite_true, Set.mem_iInter, Set.mem_preimage, Set.mem_Ioi] at ha
          have ha' : ∀ i : Fin (n + 1), 0 < a.val.weights i.succ := ha
          have ha0 : a.val.weights 0 = 0 := by
            obtain ⟨j, hj⟩ := SimplexCategory.mem_toTopBoundary_iff.mp a.property
            refine Fin.cases (motive := fun j => a.val.weights j = 0 → _) (fun h => h) ?_ j hj
            intro i hi
            exact ((ha' i).ne' hi).elim
          have hsum_all : ∑ j : Fin (n + 1 + 1), a.val.weights j = 1 := by
            have := a.val.total
            rw [Finsupp.sum_fintype _ _ (fun _ => rfl)] at this
            exact this
          have hsum_succ : ∑ i : Fin (n + 1), a.val.weights i.succ = 1 := by
            rw [Fin.sum_univ_succ, ha0, zero_add] at hsum_all
            exact hsum_all
          let t : Convexity.StdSimplex ℝ (Fin (n + 1)) :=
            { weights := Finsupp.equivFunOnFinite.symm (fun i => a.val.weights i.succ)
              nonneg := fun i => a.val.nonneg i.succ
              total := by
                rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]
                exact hsum_succ }
          refine ⟨t, Subtype.ext ?_⟩
          ext j
          refine Fin.cases ?_ ?_ j
          · change (Convexity.StdSimplex.map (0 : Fin (n + 2)).succAbove t).weights 0 = a.val.weights 0
            rw [ha0, Convexity.StdSimplex.weights_map]
            apply Finsupp.mapDomain_of_notMem_range
            rintro ⟨k, hk⟩
            exact Fin.succ_ne_zero k hk
          · intro i
            change (Convexity.StdSimplex.map (0 : Fin (n + 2)).succAbove t).weights i.succ =
              a.val.weights i.succ
            rw [Convexity.StdSimplex.weights_map]
            have hinj : Function.Injective (0 : Fin (n + 2)).succAbove :=
              Fin.succAbove_right_injective
            have heq : i.succ = (0 : Fin (n + 2)).succAbove i := rfl
            rw [heq, Finsupp.mapDomain_apply_of_injective hinj]
            rfl
      exact TopPair.isIso_singularHomologyMap_of_open_cover (ModuleCat.of ℤ ℤ) f_b hf_emb hsnd
        U hU_open hU_cov hUf n
    -- Substep 2d: Assemble the commuting square and conclude `IsIso E`.
    let T₁ := TauCeti.TopTriple.ofSubset (X := Y) hBbot_sub
    let T₂ := TauCeti.TopTriple.ofSubset (X := TopCat.of A) hΛA_sub
    have hT₁_iso : IsIso (TopPair.singularHomologyMap
        (TauCeti.TopTriple.totalToOuter.app T₁) (ModuleCat.of ℤ ℤ) n) :=
      T₁.isIso_singularHomologyMap_totalToOuter_of_isZero (ModuleCat.of ℤ ℤ) n
        (hUbot_zero n) (fun m _ => hUbot_zero m)
    have hT₂_iso : IsIso (TopPair.singularHomologyMap
        (TauCeti.TopTriple.totalToOuter.app T₂) (ModuleCat.of ℤ ℤ) n) :=
      T₂.isIso_singularHomologyMap_totalToOuter_of_isZero (ModuleCat.of ℤ ℤ) n
        (hUA_zero n) (fun m _ => hUA_zero m)
    let isoInner : TauCeti.TopTriple.innerPair.obj T ≅ TauCeti.TopTriple.totalPair.obj T₂ :=
      { hom := TopPair.ofHom (𝟙 (TopCat.of A))
          (TopCat.ofHom ⟨fun b => ⟨⟨b.val, hBA b.property⟩, b.property⟩,
            (continuous_subtypeVal.subtype_mk _).subtype_mk _⟩) (by ext; rfl)
        inv := TopPair.ofHom (𝟙 (TopCat.of A))
          (TopCat.ofHom ⟨fun b => ⟨b.val.val, b.property⟩,
            (continuous_subtypeVal.comp continuous_subtypeVal).subtype_mk _⟩) (by ext; rfl)
        hom_inv_id := TopPair.hom_ext_of_fst _ (Category.comp_id _)
        inv_hom_id := TopPair.hom_ext_of_fst _ (Category.comp_id _) }
    have hsq_comm : sq ≫ isoInner.hom ≫ TauCeti.TopTriple.totalToOuter.app T₂ =
        (TauCeti.TopTriple.ofSubsetTotalPairIso hBbot_sub).hom ≫
          TauCeti.TopTriple.totalToOuter.app T₁ ≫ f_b :=
      TopPair.hom_ext_of_fst _ (by
        ext t
        change d₀ t = (TopPair.Hom.fst f_b) t
        dsimp only [f_b]
        rw [TopPair.ofSubsetMap_fst_apply]
        rfl)
    have hcomp_iso : IsIso (E ≫ TopPair.singularHomologyMap
        (isoInner.hom ≫ TauCeti.TopTriple.totalToOuter.app T₂) (ModuleCat.of ℤ ℤ) n) := by
      dsimp only [E]
      rw [← TopPair.singularHomologyMap_comp, hsq_comm, TopPair.singularHomologyMap_comp,
        TopPair.singularHomologyMap_comp]
      have : IsIso (TopPair.singularHomologyMap
          (TauCeti.TopTriple.ofSubsetTotalPairIso hBbot_sub).hom (ModuleCat.of ℤ ℤ) n) :=
        ⟨TopPair.singularHomologyMap
            (TauCeti.TopTriple.ofSubsetTotalPairIso hBbot_sub).inv (ModuleCat.of ℤ ℤ) n,
          by rw [← TopPair.singularHomologyMap_comp, Iso.hom_inv_id, TopPair.singularHomologyMap_id],
          by rw [← TopPair.singularHomologyMap_comp, Iso.inv_hom_id, TopPair.singularHomologyMap_id]⟩
      infer_instance
    have hright_iso : IsIso (TopPair.singularHomologyMap
        (isoInner.hom ≫ TauCeti.TopTriple.totalToOuter.app T₂) (ModuleCat.of ℤ ℤ) n) := by
      rw [TopPair.singularHomologyMap_comp]
      have : IsIso (TopPair.singularHomologyMap isoInner.hom (ModuleCat.of ℤ ℤ) n) :=
        ⟨TopPair.singularHomologyMap isoInner.inv (ModuleCat.of ℤ ℤ) n,
          by rw [← TopPair.singularHomologyMap_comp, isoInner.hom_inv_id, TopPair.singularHomologyMap_id],
          by rw [← TopPair.singularHomologyMap_comp, isoInner.inv_hom_id, TopPair.singularHomologyMap_id]⟩
      infer_instance
    exact IsIso.of_isIso_comp_right E
      (TopPair.singularHomologyMap
        (isoInner.hom ≫ TauCeti.TopTriple.totalToOuter.app T₂) (ModuleCat.of ℤ ℤ) n)
  -- Step 3: Construct the lower-dimensional relative cycle `c'`.
  let Kbot := (relativeChainFunctor ℤ).obj Pbottom
  let σbot : (TopCat.toSSet.obj Pbottom.fst) _⦋n⦌ :=
    (Pbottom.fst.toSSetObjEquiv _).symm (ContinuousMap.id _)
  let zbot : ModuleCat.of ℤ ℤ ⟶ Kbot.X n :=
    (TopCat.toSSet.obj Pbottom.fst).ιChainComplex σbot ≫ (relativeChainProjection ℤ Pbottom).f n
  have hzbot : zbot ≫ Kbot.d n ((ComplexShape.down ℕ).next n) = 0 := by
    cases n with
    | zero =>
      simp
    | succ m =>
      have hnext : (ComplexShape.down ℕ).next (m + 1) = m := ChainComplex.next_nat_succ m
      rw [hnext]
      dsimp only [zbot]
      rw [Category.assoc, (relativeChainProjection ℤ Pbottom).comm (m + 1) m, ← Category.assoc]
      change ((TopCat.toSSet.obj Pbottom.fst).ιChainComplex σbot ≫
        ((TopCat.toSSet.obj Pbottom.fst).chainComplex (ModuleCat.of ℤ ℤ)).d (m + 1) m) ≫
          (relativeChainProjection ℤ Pbottom).f m = 0
      rw [SSet.ιChainComplex_d, Preadditive.sum_comp]
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [Preadditive.zsmul_comp]
      have hface : (TopCat.toSSet.obj Pbottom.fst).ιChainComplex
          ((TopCat.toSSet.obj Pbottom.fst).δ i σbot) ≫
            (relativeChainProjection ℤ Pbottom).f m = 0 := by
        let f : C(Convexity.StdSimplex ℝ (Fin (m + 1)), Pbottom.snd) :=
          ⟨(ULift.up ⁻¹' SimplexCategory.toTopBoundary.{0} ⦋m + 1⦌).codRestrict
              (standardSimplexFaceContinuousMap m i) fun t =>
              SimplexCategory.mem_toTopBoundary_iff.mpr ⟨i, stdSimplex_map_succAbove_self_zero m i t⟩,
            (standardSimplexFaceContinuousMap m i).continuous.codRestrict _⟩
        let τ : (TopCat.toSSet.obj Pbottom.snd) _⦋m⦌ :=
          (Pbottom.snd.toSSetObjEquiv _).symm f
        have he : (TopCat.toSSet.map Pbottom.map).app _ τ =
            (TopCat.toSSet.obj Pbottom.fst).δ i σbot := rfl
        have hm' := SSet.ι_chainComplexMap_f (TopCat.toSSet.obj Pbottom.snd)
          (TopCat.toSSet.obj Pbottom.fst) (TopCat.toSSet.map Pbottom.map) (ModuleCat.of ℤ ℤ) τ
        rw [he] at hm'
        rw [← hm', Category.assoc]
        change (TopCat.toSSet.obj Pbottom.snd).ιChainComplex τ ≫
          (((chainPairFunctor ℤ).obj Pbottom).hom.f m ≫
            (relativeChainProjection ℤ Pbottom).f m) = 0
        rw [← HomologicalComplex.comp_f, subspaceChainMap_relativeChainProjection,
          HomologicalComplex.zero_f, comp_zero]
      rw [hface, smul_zero]
  let c' : ModuleCat.of ℤ ℤ ⟶ Kbot.cycles n :=
    Kbot.liftCycles zbot ((ComplexShape.down ℕ).next n) rfl hzbot
  have hc' : c' ≫ Kbot.iCycles n = zbot :=
    Kbot.liftCycles_i zbot ((ComplexShape.down ℕ).next n) rfl hzbot
  -- Step 4: Verify the homology class equation via `ShortComplex.ShortExact.δ_eq`.
  refine ⟨hδ, hE, c', hc', _, rfl, ?_⟩
  let _ : IsIso δ := hδ
  let _ : IsIso E := hE
  -- Reduce `(c ≫ π) ≫ (Jtop ≪≫ asIso δ ≪≫ (asIso E).symm ≪≫ Jbottom.symm).hom = c' ≫ π`
  -- to `((c ≫ π) ≫ Jtop.hom) ≫ δ = ((c' ≫ π) ≫ Jbottom.hom) ≫ E`.
  suffices hmain :
      ((c ≫ ((relativeChainFunctor ℤ).obj Ptop).homologyπ (n + 1)) ≫ Jtop.hom) ≫ δ =
      ((c' ≫ Kbot.homologyπ n) ≫ Jbottom.hom) ≫ E by
    calc (c ≫ ((relativeChainFunctor ℤ).obj Ptop).homologyπ (n + 1)) ≫
            (Jtop ≪≫ asIso δ ≪≫ (asIso E).symm ≪≫ Jbottom.symm).hom
        = ((((c ≫ ((relativeChainFunctor ℤ).obj Ptop).homologyπ (n + 1)) ≫ Jtop.hom) ≫ δ) ≫
            inv E) ≫ Jbottom.inv := by simp [Category.assoc]
      _ = ((((c' ≫ Kbot.homologyπ n) ≫ Jbottom.hom) ≫ E) ≫ inv E) ≫ Jbottom.inv := by
            rw [hmain]
      _ = c' ≫ Kbot.homologyπ n := by simp [Category.assoc]
  -- Chain-level comparison isomorphisms underlying `Jtop` and `Jbottom`.
  let φtop : (relativeChainFunctor ℤ).obj Ptop ≅ Ptop.singularChainComplex (ModuleCat.of ℤ ℤ) :=
    IsColimit.coconePointUniqueUpToIso
      (cokernelIsCokernel (SSet.chainComplexMap (TopPair.toSSetPair.obj Ptop).hom (ModuleCat.of ℤ ℤ)))
      (Ptop.isColimitCokernelCoforkSingularChainComplex (ModuleCat.of ℤ ℤ))
  have hφtop_π : relativeChainProjection ℤ Ptop ≫ φtop.hom =
      Ptop.singularChainComplexπ (ModuleCat.of ℤ ℤ) :=
    IsColimit.comp_coconePointUniqueUpToIso_hom (cokernelIsCokernel _)
      (Ptop.isColimitCokernelCoforkSingularChainComplex (ModuleCat.of ℤ ℤ)) WalkingParallelPair.one
  let φbot : (relativeChainFunctor ℤ).obj Pbottom ≅
      Pbottom.singularChainComplex (ModuleCat.of ℤ ℤ) :=
    IsColimit.coconePointUniqueUpToIso
      (cokernelIsCokernel (SSet.chainComplexMap (TopPair.toSSetPair.obj Pbottom).hom (ModuleCat.of ℤ ℤ)))
      (Pbottom.isColimitCokernelCoforkSingularChainComplex (ModuleCat.of ℤ ℤ))
  have hφbot_π : relativeChainProjection ℤ Pbottom ≫ φbot.hom =
      Pbottom.singularChainComplexπ (ModuleCat.of ℤ ℤ) :=
    IsColimit.comp_coconePointUniqueUpToIso_hom (cokernelIsCokernel _)
      (Pbottom.isColimitCokernelCoforkSingularChainComplex (ModuleCat.of ℤ ℤ)) WalkingParallelPair.one
  -- Explicit chains `x₃, x₂, x₁` in the short exact sequence `T.singularChainComplexShortComplex`.
  let S := T.singularChainComplexShortComplex (ModuleCat.of ℤ ℤ)
  let σtop : (TopCat.toSSet.obj X) _⦋n + 1⦌ := (X.toSSetObjEquiv _).symm (ContinuousMap.id _)
  let x₃ : ModuleCat.of ℤ ℤ ⟶ S.X₃.X (n + 1) :=
    (TopCat.toSSet.obj X).ιChainComplex σtop ≫ (Ptop.singularChainComplexπ (ModuleCat.of ℤ ℤ)).f (n + 1)
  have hc_tc : (c ≫ HomologicalComplex.cyclesMap φtop.hom (n + 1)) ≫ S.X₃.iCycles (n + 1) = x₃ := by
    change (c ≫ HomologicalComplex.cyclesMap φtop.hom (n + 1)) ≫
      (Ptop.singularChainComplex (ModuleCat.of ℤ ℤ)).iCycles (n + 1) = x₃
    rw [Category.assoc, HomologicalComplex.cyclesMap_i, ← Category.assoc, hc, Category.assoc,
      ← HomologicalComplex.comp_f, hφtop_π]
  have hx₃ : x₃ ≫ S.X₃.d (n + 1) n = 0 := by
    rw [← hc_tc, Category.assoc, HomologicalComplex.iCycles_d, comp_zero]
  let x₂ : ModuleCat.of ℤ ℤ ⟶ S.X₂.X (n + 1) :=
    (TopCat.toSSet.obj X).ιChainComplex σtop ≫
      ((TauCeti.TopTriple.totalPair.obj T).singularChainComplexπ (ModuleCat.of ℤ ℤ)).f (n + 1)
  have hx₂ : x₂ ≫ S.g.f (n + 1) = x₃ := by
    dsimp only [x₂, x₃, S]
    rw [Category.assoc, ← HomologicalComplex.comp_f]
    exact congrArg (_ ≫ ·)
      (congrArg (fun ψ => ψ.f (n + 1)) (T.singularChainComplexπ_comp_totalToOuter (ModuleCat.of ℤ ℤ)))
  let c'_inner : ModuleCat.of ℤ ℤ ⟶ S.X₁.cycles n :=
    c' ≫ HomologicalComplex.cyclesMap φbot.hom n ≫
      HomologicalComplex.cyclesMap (TopPair.singularChainComplexMap sq (ModuleCat.of ℤ ℤ)) n
  let x₁ : ModuleCat.of ℤ ℤ ⟶ S.X₁.X n :=
    (TopCat.toSSet.obj (TopCat.of A)).ιChainComplex ((TopCat.toSSet.map (TopCat.ofHom d₀)).app _ σbot) ≫
      ((TauCeti.TopTriple.innerPair.obj T).singularChainComplexπ (ModuleCat.of ℤ ℤ)).f n
  have hc'_inner : c'_inner ≫ S.X₁.iCycles n = x₁ := by
    dsimp only [c'_inner]
    rw [Category.assoc, Category.assoc, HomologicalComplex.cyclesMap_i,
      ← Category.assoc (HomologicalComplex.cyclesMap φbot.hom n),
      HomologicalComplex.cyclesMap_i, ← Category.assoc, ← Category.assoc, hc']
    dsimp only [zbot]
    rw [Category.assoc, Category.assoc, ← HomologicalComplex.comp_f, ← HomologicalComplex.comp_f,
      ← Category.assoc, hφbot_π]
    have hnat := TopPair.singularChainComplexπ_pair_naturality sq (ModuleCat.of ℤ ℤ)
    rw [← hnat, HomologicalComplex.comp_f, ← Category.assoc, SSet.ι_chainComplexMap_f]
    rfl
  have hx₁ : x₁ ≫ S.f.f n = x₂ ≫ S.X₂.d (n + 1) n := by
    -- LHS: `x₁ ≫ S.f.f n` is the `0`-th face `δ 0 σtop` projected to `C_n(X, Λ)`.
    have hLHS : x₁ ≫ S.f.f n =
        (TopCat.toSSet.obj X).ιChainComplex ((TopCat.toSSet.obj X).δ 0 σtop) ≫
          ((TauCeti.TopTriple.totalPair.obj T).singularChainComplexπ (ModuleCat.of ℤ ℤ)).f n := by
      dsimp only [x₁, S]
      rw [Category.assoc, ← HomologicalComplex.comp_f]
      have hπ := T.singularChainComplexπ_comp_innerToTotal (ModuleCat.of ℤ ℤ)
      rw [show (TauCeti.TopTriple.innerPair.obj T).singularChainComplexπ (ModuleCat.of ℤ ℤ) ≫
            TopPair.singularChainComplexMap (TauCeti.TopTriple.innerToTotal.app T) (ModuleCat.of ℤ ℤ) =
            SSet.chainComplexMap (TopCat.toSSet.map T.outerMap) (ModuleCat.of ℤ ℤ) ≫
              (TauCeti.TopTriple.totalPair.obj T).singularChainComplexπ (ModuleCat.of ℤ ℤ) from hπ]
      rw [HomologicalComplex.comp_f, ← Category.assoc, SSet.ι_chainComplexMap_f]
      congr 2
    -- RHS: `x₂ ≫ d` is `∑ i, (-1)^i • ι(δ i σtop) ≫ π`, and all `i = j.succ` vanish in `C_n(X, Λ)`.
    have hRHS : x₂ ≫ S.X₂.d (n + 1) n =
        (TopCat.toSSet.obj X).ιChainComplex ((TopCat.toSSet.obj X).δ 0 σtop) ≫
          ((TauCeti.TopTriple.totalPair.obj T).singularChainComplexπ (ModuleCat.of ℤ ℤ)).f n := by
      dsimp only [x₂, S]
      rw [Category.assoc,
        ((TauCeti.TopTriple.totalPair.obj T).singularChainComplexπ (ModuleCat.of ℤ ℤ)).comm (n + 1) n,
        ← Category.assoc]
      change ((TopCat.toSSet.obj X).ιChainComplex σtop ≫
        ((TopCat.toSSet.obj X).chainComplex (ModuleCat.of ℤ ℤ)).d (n + 1) n) ≫
          ((TauCeti.TopTriple.totalPair.obj T).singularChainComplexπ (ModuleCat.of ℤ ℤ)).f n = _
      rw [SSet.ιChainComplex_d, Preadditive.sum_comp, Fin.sum_univ_succ]
      have htail : ∑ i : Fin (n + 1),
          (((-1 : ℤ) ^ (i.succ : ℕ) •
            (TopCat.toSSet.obj X).ιChainComplex ((TopCat.toSSet.obj X).δ i.succ σtop)) ≫
            ((TauCeti.TopTriple.totalPair.obj T).singularChainComplexπ (ModuleCat.of ℤ ℤ)).f n) = 0 := by
        refine Finset.sum_eq_zero fun i _ => ?_
        rw [Preadditive.zsmul_comp]
        have hface : (TopCat.toSSet.obj X).ιChainComplex ((TopCat.toSSet.obj X).δ i.succ σtop) ≫
            ((TauCeti.TopTriple.totalPair.obj T).singularChainComplexπ (ModuleCat.of ℤ ℤ)).f n = 0 := by
          let f : C(Convexity.StdSimplex ℝ (Fin (n + 1)), TopCat.of Λ) :=
            ⟨Λ.codRestrict (standardSimplexFaceContinuousMap n i.succ) fun t =>
                Convexity.StdSimplex.mem_horn_iff.mpr
                  ⟨i.succ, Fin.succ_ne_zero i, stdSimplex_map_succAbove_self_zero n i.succ t⟩,
              (standardSimplexFaceContinuousMap n i.succ).continuous.codRestrict _⟩
          let τ : (TopCat.toSSet.obj (TopCat.of Λ)) _⦋n⦌ :=
            ((TopCat.of Λ).toSSetObjEquiv _).symm f
          have he : (TopCat.toSSet.map T.totalMap).app _ τ =
              (TopCat.toSSet.obj X).δ i.succ σtop := rfl
          have hm' : (TopCat.toSSet.obj (TopCat.of Λ)).ιChainComplex τ ≫
              (SSet.chainComplexMap (TopCat.toSSet.map T.totalMap) (ModuleCat.of ℤ ℤ)).f n =
              (TopCat.toSSet.obj X).ιChainComplex ((TopCat.toSSet.obj X).δ i.succ σtop) :=
            (SSet.ι_chainComplexMap_f (TopCat.toSSet.obj (TopCat.of Λ))
              (TopCat.toSSet.obj X) (TopCat.toSSet.map T.totalMap) (ModuleCat.of ℤ ℤ) τ).trans
              (congrArg ((TopCat.toSSet.obj X).ιChainComplex (R := ModuleCat.of ℤ ℤ)) he)
          rw [← hm', Category.assoc]
          exact (congrArg (_ ≫ ·)
            ((TopPair.toSSetPair.obj (TauCeti.TopTriple.totalPair.obj T)).chainComplex_condition_f
              (ModuleCat.of ℤ ℤ) n)).trans comp_zero
        rw [hface, smul_zero]
      rw [htail, add_zero]
      simp
    exact hLHS.trans hRHS.symm
  -- Apply `ShortComplex.ShortExact.δ_eq` to `(x₃, x₂, x₁)`.
  have hδ_eq := (T.shortExact_singularChainComplexShortComplex (ModuleCat.of ℤ ℤ)).δ_eq
    (n + 1) n (by simp) x₃ hx₃ x₂ hx₂ x₁ hx₁ ((ComplexShape.down ℕ).next n) rfl
  have hc_lift : c ≫ HomologicalComplex.cyclesMap φtop.hom (n + 1) =
      S.X₃.liftCycles x₃ n ((ComplexShape.down ℕ).next_eq' (by simp)) hx₃ := by
    apply (cancel_mono (S.X₃.iCycles (n + 1))).mp
    rw [hc_tc, HomologicalComplex.liftCycles_i]
  have hL : ((c ≫ ((relativeChainFunctor ℤ).obj Ptop).homologyπ (n + 1)) ≫ Jtop.hom) ≫ δ =
      S.X₃.liftCycles x₃ n ((ComplexShape.down ℕ).next_eq' (by simp)) hx₃ ≫
        S.X₃.homologyπ (n + 1) ≫
        (T.shortExact_singularChainComplexShortComplex (ModuleCat.of ℤ ℤ)).δ (n + 1) n (by simp) := by
    have h1 : (c ≫ ((relativeChainFunctor ℤ).obj Ptop).homologyπ (n + 1)) ≫ Jtop.hom =
        (c ≫ HomologicalComplex.cyclesMap φtop.hom (n + 1)) ≫ S.X₃.homologyπ (n + 1) := by
      rw [Category.assoc]
      exact (congrArg (c ≫ ·)
        (HomologicalComplex.homologyπ_naturality φtop.hom (n + 1))).trans
        (Category.assoc _ _ _).symm
    have hδ_def : δ = (T.shortExact_singularChainComplexShortComplex (ModuleCat.of ℤ ℤ)).δ
        (n + 1) n (by simp) :=
      T.singularHomologyδ_def (ModuleCat.of ℤ ℤ) (n + 1) n rfl
    exact ((congrArg (· ≫ δ)
      (h1.trans (congrArg (· ≫ S.X₃.homologyπ (n + 1)) hc_lift))).trans
      (congrArg (_ ≫ ·) hδ_def)).trans (Category.assoc _ _ _)
  have hx₁_d : x₁ ≫ S.X₁.d n ((ComplexShape.down ℕ).next n) = 0 := by
    rw [← hc'_inner, Category.assoc, HomologicalComplex.iCycles_d, comp_zero]
  have hR : ((c' ≫ Kbot.homologyπ n) ≫ Jbottom.hom) ≫ E =
      S.X₁.liftCycles x₁ ((ComplexShape.down ℕ).next n) rfl hx₁_d ≫ S.X₁.homologyπ n := by
    have hc'_lift : c'_inner = S.X₁.liftCycles x₁ ((ComplexShape.down ℕ).next n) rfl hx₁_d := by
      apply (cancel_mono (S.X₁.iCycles n)).mp
      rw [hc'_inner, HomologicalComplex.liftCycles_i]
    have h1 : (c' ≫ Kbot.homologyπ n) ≫ Jbottom.hom =
        (c' ≫ HomologicalComplex.cyclesMap φbot.hom n) ≫
          (Pbottom.singularChainComplex (ModuleCat.of ℤ ℤ)).homologyπ n := by
      rw [Category.assoc]
      exact (congrArg (c' ≫ ·)
        (HomologicalComplex.homologyπ_naturality φbot.hom n)).trans
        (Category.assoc _ _ _).symm
    have h2 : ((c' ≫ HomologicalComplex.cyclesMap φbot.hom n) ≫
          (Pbottom.singularChainComplex (ModuleCat.of ℤ ℤ)).homologyπ n) ≫ E =
        c'_inner ≫ S.X₁.homologyπ n := by
      rw [Category.assoc]
      exact (congrArg ((c' ≫ HomologicalComplex.cyclesMap φbot.hom n) ≫ ·)
        (HomologicalComplex.homologyπ_naturality
          (TopPair.singularChainComplexMap sq (ModuleCat.of ℤ ℤ)) n)).trans
        ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ S.X₁.homologyπ n) (Category.assoc _ _ _)))
    exact (congrArg (· ≫ E) h1).trans (h2.trans (congrArg (· ≫ S.X₁.homologyπ n) hc'_lift))
  exact hL.trans (hδ_eq.trans hR.symm)

/-- For every dimension, any integral relative cycle lift of the identity simplex
induces a bijection from the integers to the top relative homology of the standard
simplex and its boundary. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.resolution_independence.proper_birational_fundamental_class.proper_degree_formula.relative_local_degree_sign_sum.local_diffeo_local_degree.positive_local_generator.real_integral_local_degree_sign.generator_infinite_cyclic.standard_local_class_integral_generator.normalized_additive_equivalence.standard_local_class_is_primitive.identity_simplex_integral_generator.integral_homology_normalization"]
theorem identitySimplexIntegralHomologyNormalization (d : ℕ)
    (B : Set (Convexity.StdSimplex ℝ (Fin (d + 1))))
    (hB : B = {t | ∃ i, t i = 0})
    (c : ModuleCat.of ℤ ℤ ⟶ ((relativeChainFunctor ℤ).obj
        (TopPair.ofSubset (X := TopCat.of (Convexity.StdSimplex ℝ (Fin (d + 1)))) B)).cycles d)
    (hc : c ≫ ((relativeChainFunctor ℤ).obj
        (TopPair.ofSubset (X := TopCat.of (Convexity.StdSimplex ℝ (Fin (d + 1)))) B)).iCycles d =
      (TopCat.toSSet.obj (TopCat.of (Convexity.StdSimplex ℝ (Fin (d + 1))))).ιChainComplex
        (((TopCat.of (Convexity.StdSimplex ℝ (Fin (d + 1)))).toSSetObjEquiv _).symm
          (ContinuousMap.id _)) ≫
        (relativeChainProjection ℤ
          (TopPair.ofSubset (X := TopCat.of (Convexity.StdSimplex ℝ (Fin (d + 1)))) B)).f d) :
    Function.Bijective (c ≫ ((relativeChainFunctor ℤ).obj
        (TopPair.ofSubset (X := TopCat.of (Convexity.StdSimplex ℝ (Fin (d + 1)))) B)).homologyπ d).hom := by
  subst hB
  induction d with
  | zero => exact identitySimplexIntegralHomologyNormalization_zero c hc
  | succ n ih =>
    have hB_eq : ∀ k : ℕ, ({t | ∃ i, t i = 0} : Set (Convexity.StdSimplex ℝ (Fin (k + 1)))) =
        ULift.up ⁻¹' SimplexCategory.toTopBoundary.{0} ⦋k⦌ := fun k => by
      ext t
      exact SimplexCategory.mem_toTopBoundary_iff.symm
    revert c hc
    rw [hB_eq (n + 1)]
    intro c hc
    rw [hB_eq n] at ih
    obtain ⟨hδ, hE, c', hc', e, hecanon, he⟩ :=
      identitySimplexIntegralHomologyNormalization_step n c hc
    let Hhi := (relativeChainFunctor ℤ).obj
      (TopPair.ofSubset (X := TopCat.of (Convexity.StdSimplex ℝ (Fin (n + 1 + 1))))
        (ULift.up ⁻¹' SimplexCategory.toTopBoundary.{0} ⦋n + 1⦌))
    let Hlo := (relativeChainFunctor ℤ).obj
      (TopPair.ofSubset (X := TopCat.of (Convexity.StdSimplex ℝ (Fin (n + 1))))
        (ULift.up ⁻¹' SimplexCategory.toTopBoundary.{0} ⦋n⦌))
    have he' : c ≫ Hhi.homologyπ (n + 1) =
        (c' ≫ Hlo.homologyπ n) ≫ e.inv := by
      calc
        _ = ((c ≫ Hhi.homologyπ (n + 1)) ≫ e.hom) ≫ e.inv := by
          simp [Category.assoc]
        _ = _ := by rw [he]
    rw [he', ModuleCat.hom_comp]
    exact (ConcreteCategory.bijective_of_isIso e.inv).comp (ih c' hc')

/-- The identity of the standard simplex defines an integral relative cycle whose
homology classes give every integral class uniquely. `B` names the
boundary; chains and cycles use the existing relative singular complex. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.resolution_independence.proper_birational_fundamental_class.proper_degree_formula.relative_local_degree_sign_sum.local_diffeo_local_degree.positive_local_generator.real_integral_local_degree_sign.generator_infinite_cyclic.standard_local_class_integral_generator.normalized_additive_equivalence.standard_local_class_is_primitive.identity_simplex_integral_generator"]
theorem identitySimplexIntegralGenerator (d : ℕ) (hd : 1 ≤ d)
    (B : Set (Convexity.StdSimplex ℝ (Fin (d + 1))))
    (hB : B = {t | ∃ i, t i = 0}) :
    ∃ c : ModuleCat.of ℤ ℤ ⟶ ((relativeChainFunctor ℤ).obj
        (TopPair.ofSubset (X := TopCat.of (Convexity.StdSimplex ℝ (Fin (d + 1)))) B)).cycles d,
      c ≫ ((relativeChainFunctor ℤ).obj
        (TopPair.ofSubset (X := TopCat.of (Convexity.StdSimplex ℝ (Fin (d + 1)))) B)).iCycles d =
        (TopCat.toSSet.obj (TopCat.of (Convexity.StdSimplex ℝ (Fin (d + 1))))).ιChainComplex
          (((TopCat.of (Convexity.StdSimplex ℝ (Fin (d + 1)))).toSSetObjEquiv _).symm
            (ContinuousMap.id _)) ≫
          (relativeChainProjection ℤ
            (TopPair.ofSubset (X := TopCat.of (Convexity.StdSimplex ℝ (Fin (d + 1)))) B)).f d ∧
      Function.Bijective (c ≫ ((relativeChainFunctor ℤ).obj
        (TopPair.ofSubset (X := TopCat.of (Convexity.StdSimplex ℝ (Fin (d + 1)))) B)).homologyπ d).hom := by
  subst B
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show d ≠ 0 by omega)
  let P : TopPair := TopPair.ofSubset
    (X := TopCat.of (Convexity.StdSimplex ℝ (Fin (n + 2)))) {t | ∃ i, t i = 0}
  let K : ChainCategory ℤ := (relativeChainFunctor ℤ).obj P
  let σ : (TopCat.toSSet.obj P.fst) _⦋n + 1⦌ :=
    (P.fst.toSSetObjEquiv _).symm (ContinuousMap.id _)
  let a : ModuleCat.of ℤ ℤ ⟶ (SingularChainComplex ℤ P.fst).X (n + 1) :=
    (TopCat.toSSet.obj P.fst).ιChainComplex σ
  let q := relativeChainProjection ℤ P
  let z : ModuleCat.of ℤ ℤ ⟶ K.X (n + 1) := a ≫ q.f (n + 1)
  have hz : z ≫ K.d (n + 1) n = 0 := by
    dsimp only [z]
    rw [Category.assoc, q.comm (n + 1) n, ← Category.assoc]
    change ((TopCat.toSSet.obj P.fst).ιChainComplex σ ≫
      ((TopCat.toSSet.obj P.fst).chainComplex (ModuleCat.of ℤ ℤ)).d (n + 1) n) ≫
        q.f n = 0
    rw [SSet.ιChainComplex_d, Preadditive.sum_comp]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [Preadditive.zsmul_comp]
    have hface :
        (TopCat.toSSet.obj P.fst).ιChainComplex
          ((TopCat.toSSet.obj P.fst).δ i σ) ≫ q.f n = 0 := by
      let f : C(Convexity.StdSimplex ℝ (Fin (n + 1)), P.snd) :=
        ⟨fun t => ⟨Convexity.StdSimplex.map i.succAbove t,
          ⟨i, stdSimplex_map_succAbove_self_zero n i t⟩⟩,
          by fun_prop⟩
      let τ : (TopCat.toSSet.obj P.snd) _⦋n⦌ :=
        (P.snd.toSSetObjEquiv _).symm f
      have he : (TopCat.toSSet.map P.map).app _ τ =
          (TopCat.toSSet.obj P.fst).δ i σ := by
        rfl
      have hm := SSet.ι_chainComplexMap_f (TopCat.toSSet.obj P.snd)
        (TopCat.toSSet.obj P.fst) (TopCat.toSSet.map P.map)
        (ModuleCat.of ℤ ℤ) τ
      rw [he] at hm
      rw [← hm, Category.assoc]
      change (TopCat.toSSet.obj P.snd).ιChainComplex τ ≫
        (((chainPairFunctor ℤ).obj P).hom.f n ≫ q.f n) = 0
      rw [← HomologicalComplex.comp_f, subspaceChainMap_relativeChainProjection,
        HomologicalComplex.zero_f, comp_zero]
    rw [hface, smul_zero]
  let c : ModuleCat.of ℤ ℤ ⟶ K.cycles (n + 1) :=
    K.liftCycles z n (ChainComplex.next_nat_succ n) hz
  refine ⟨c, ?_, ?_⟩
  · exact K.liftCycles_i z n (ChainComplex.next_nat_succ n) hz
  · apply identitySimplexIntegralHomologyNormalization (n + 1)
      {t | ∃ i, t i = 0} rfl c
    exact K.liftCycles_i z n (ChainComplex.next_nat_succ n) hz

end HodgeAtoms
