module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeConjecture.Lemmas.AlgebraicTopology.Singular.RelativeHomotopyInvariance
public import HodgeConjecture.Lemmas.AlgebraicTopology.Singular.Contractible
public import Mathlib.Algebra.Homology.HomologySequenceLemmas
public import Mathlib.Analysis.Convex.Contractible
public import Mathlib.Algebra.BigOperators.Field
public import HodgeConjecture.Lemmas.AlgebraicTopology.LocalHomology.PuncturedEuclidean

public section

open CategoryTheory
open scoped Simplicial
open AlgebraicTopology.Singular
open scoped ContinuousMap

namespace HodgeAtoms

/-- The affine map `t ↦ (t_j - t_d)_j` sends the boundary of the standard
`d`-simplex (points with some barycentric coordinate zero) into `ℝ^d \ {0}`, and this map of
the boundary into punctured space is a homotopy equivalence. The inverse is radial projection
onto the boundary of the affine simplex, whose interior contains the origin. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.resolution_independence.proper_birational_fundamental_class.proper_degree_formula.relative_local_degree_sign_sum.local_diffeo_local_degree.positive_local_generator.real_integral_local_degree_sign.generator_infinite_cyclic.standard_local_class_integral_generator.normalized_additive_equivalence.standard_local_class_is_primitive.identity_simplex_integral_generator.integral_homology_normalization.boundary_radial_homotopy_equiv"]
theorem affineSimplexBoundaryHomotopyEquiv (d : ℕ) :
    ∃ e : ↥({t | ∃ i : Fin (d + 1), t i = 0} : Set (stdSimplex ℝ (Fin (d + 1)))) ≃ₕ
        ({0}ᶜ : Set (Fin d → ℝ)),
      ∀ x, ((e x : ({0}ᶜ : Set (Fin d → ℝ))) : Fin d → ℝ) = standardAffineSimplex d x.1 := by
  classical
  let Bd : Set (stdSimplex ℝ (Fin (d + 1))) := {t | ∃ i : Fin (d + 1), t i = 0}
  let Pu : Set (Fin d → ℝ) := {0}ᶜ
  let ec : Fin (d + 1) → (Fin d → ℝ) → ℝ := fun i x => standardExtendedCoordinate d i x
  let m : (Fin d → ℝ) → ℝ := fun x =>
    Finset.univ.sup' Finset.univ_nonempty (fun i => -ec i x)
  let N : (Fin d → ℝ) → ℝ := fun x => ∑ i, (m x + ec i x)
  have hm_le : ∀ x i, 0 ≤ m x + ec i x := fun x i => by
    have := Finset.le_sup' (fun i => -ec i x) (Finset.mem_univ i)
    simp only [m]
    linarith
  have hm_eq : ∀ x, ∃ i, m x + ec i x = 0 := fun x => by
    obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun i => -ec i x)
    exact ⟨i, by simp only [m]; rw [hi]; ring⟩
  have hN : ∀ x : Fin d → ℝ, x ≠ 0 → 0 < N x := by
    intro x hx
    by_contra hlt
    have hle := not_lt.mp hlt
    have h0 : ∑ i, (m x + ec i x) = 0 :=
      le_antisymm hle (Finset.sum_nonneg fun i _ => hm_le x i)
    have hz : ∀ i, m x + ec i x = 0 := fun i =>
      (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => hm_le x i)).mp h0 i (Finset.mem_univ i)
    have hm0 : m x = 0 := by simpa [ec] using hz (Fin.last d)
    apply hx
    funext j
    have := hz (Fin.castSucc j)
    simp only [ec, standardExtendedCoordinate_castSucc, hm0] at this
    simpa using this
  have hce : ∀ i, Continuous fun x : Pu => ec i x.1 := fun i =>
    continuous_standardExtendedCoordinate d i
  have hcm : Continuous fun x : Pu => m x.1 :=
    Continuous.finset_sup'_apply (s := Finset.univ) Finset.univ_nonempty
      (f := fun i (x : Pu) => -ec i x.1) (fun i _ => (hce i).neg)
  have hcN : Continuous fun x : Pu => N x.1 :=
    continuous_finsetSum _ fun i _ => hcm.add (hce i)
  let gw : Pu → Fin (d + 1) → ℝ := fun x i => (m x.1 + ec i x.1) / N x.1
  have gw_nonneg : ∀ x i, 0 ≤ gw x i := fun x i => div_nonneg (hm_le _ _) (hN x.1 x.2).le
  have gw_sum : ∀ x, ∑ i, gw x i = 1 := fun x => by
    simp only [gw, ← Finset.sum_div]
    exact div_self (hN x.1 x.2).ne'
  let gs : Pu → stdSimplex ℝ (Fin (d + 1)) := fun x =>
    { weights := Finsupp.equivFunOnFinite.symm (gw x)
      nonneg := fun i => by simpa using gw_nonneg x i
      total := by
        rw [Finsupp.sum_fintype _ _ (by simp)]
        simpa using gw_sum x }
  have gs_apply : ∀ x i, gs x i = gw x i := fun x i => by
    change (Finsupp.equivFunOnFinite.symm (gw x)) i = gw x i
    simp
  have gs_mem : ∀ x, gs x ∈ Bd := fun x => by
    obtain ⟨i, hi⟩ := hm_eq x.1
    exact ⟨i, by rw [gs_apply]; simp [gw, hi]⟩
  have gs_cont : Continuous gs := by
    rw [(Convexity.StdSimplex.isEmbedding_toFun_comp_weights ℝ (Fin (d + 1))).continuous_iff]
    refine continuous_pi fun i => ?_
    have : (fun x => ((gs x).weights : Fin (d + 1) → ℝ) i) = fun x => gw x i :=
      funext fun x => gs_apply x i
    change Continuous (fun x => ((gs x).weights : Fin (d + 1) → ℝ) i)
    rw [this]
    exact (hcm.add (hce i)).div hcN fun x => (hN x.1 x.2).ne'
  have fmem : ∀ t : Bd, standardAffineSimplex d t.1 ∈ Pu := fun t => by
    obtain ⟨i, hi⟩ := t.2
    exact standardAffineSimplex_ne_zero_of_coord_zero d t.1 i hi
  let fwd : C(Bd, Pu) :=
    ⟨fun t => ⟨standardAffineSimplex d t.1, fmem t⟩,
      ((continuous_standardAffineSimplex d).comp continuous_subtype_val).subtype_mk fmem⟩
  let bwd : C(Pu, Bd) := ⟨fun x => ⟨gs x, gs_mem x⟩, gs_cont.subtype_mk _⟩
  have hleft : bwd.comp fwd = ContinuousMap.id Bd := by
    ext t : 2
    apply Convexity.StdSimplex.ext
    ext i
    change gs (fwd t) i = t.1 i
    rw [gs_apply]
    have hec : ∀ j, ec j (standardAffineSimplex d t.1) = t.1 j - t.1 (Fin.last d) := fun j =>
      standardExtendedCoordinate_standardAffineSimplex d j t.1
    have hmt : m (standardAffineSimplex d t.1) = t.1 (Fin.last d) := by
      apply le_antisymm
      · refine Finset.sup'_le _ _ fun j _ => ?_
        rw [hec]
        have := t.1.weights_nonneg j
        change -(t.1 j - t.1 (Fin.last d)) ≤ _
        linarith
      · obtain ⟨j, hj⟩ := t.2
        calc t.1 (Fin.last d) = -ec j (standardAffineSimplex d t.1) := by
              rw [hec, hj]; ring
          _ ≤ m (standardAffineSimplex d t.1) :=
              Finset.le_sup' (fun i => -ec i (standardAffineSimplex d t.1)) (Finset.mem_univ j)
    have hNt : N (standardAffineSimplex d t.1) = 1 := by
      simp only [N, hmt, hec]
      simp only [add_sub_cancel]
      exact t.1.total_of_fintype
    change (m (standardAffineSimplex d t.1) + ec i (standardAffineSimplex d t.1)) /
      N (standardAffineSimplex d t.1) = t.1 i
    rw [hNt, hmt, hec, div_one]
    ring
  have hfg : ∀ x : Pu, ((fwd (bwd x) : Pu) : Fin d → ℝ) = (N x.1)⁻¹ • x.1 := fun x => by
    funext j
    change gs x (Fin.castSucc j) - gs x (Fin.last d) = _
    rw [gs_apply, gs_apply]
    simp only [gw, ec, standardExtendedCoordinate_castSucc, standardExtendedCoordinate_last,
      Pi.smul_apply, smul_eq_mul]
    field_simp
    ring
  have hpos : ∀ (s : unitInterval) (x : Pu), 0 < (1 - (s : ℝ)) * (N x.1)⁻¹ + s := by
    intro s x
    have hN' := inv_pos.mpr (hN x.1 x.2)
    have h0 := s.2.1
    have h1 := s.2.2
    rcases eq_or_lt_of_le h0 with h | h
    · rw [← h]; simpa using hN'
    · have : 0 ≤ (1 - (s : ℝ)) * (N x.1)⁻¹ := mul_nonneg (by linarith) hN'.le
      linarith
  let H : ContinuousMap.Homotopy (fwd.comp bwd) (ContinuousMap.id Pu) :=
    { toFun := fun p => ⟨((1 - (p.1 : ℝ)) * (N p.2.1)⁻¹ + p.1) • p.2.1,
        smul_ne_zero (hpos p.1 p.2).ne' p.2.2⟩
      continuous_toFun := by
        refine Continuous.subtype_mk ?_ _
        have hs : Continuous fun p : unitInterval × Pu =>
            (1 - (p.1 : ℝ)) * (N p.2.1)⁻¹ + p.1 :=
          ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul
            ((hcN.comp continuous_snd).inv₀ fun p => (hN p.2.1 p.2.2).ne')).add
            (continuous_subtype_val.comp continuous_fst)
        have hx : Continuous fun p : unitInterval × Pu => p.2.1 :=
          continuous_subtype_val.comp continuous_snd
        exact hs.smul hx
      map_zero_left := fun x => by
        apply Subtype.ext
        change ((1 - (0 : ℝ)) * (N x.1)⁻¹ + 0) • x.1 = ((fwd (bwd x) : Pu) : Fin d → ℝ)
        rw [hfg]
        simp
      map_one_left := fun x => by
        apply Subtype.ext
        change ((1 - (1 : ℝ)) * (N x.1)⁻¹ + 1) • x.1 = x.1
        simp }
  refine ⟨⟨fwd, bwd, ?_, ⟨H⟩⟩, fun x => rfl⟩
  rw [hleft]

/-- Integral comparison of the simplex boundary pair with the punctured affine space.
Both ambient spaces are contractible and the boundary map is a homotopy equivalence, so the
five lemma on the long exact sequences of the two pairs gives an isomorphism.
-/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.resolution_independence.proper_birational_fundamental_class.proper_degree_formula.relative_local_degree_sign_sum.local_diffeo_local_degree.positive_local_generator.real_integral_local_degree_sign.generator_infinite_cyclic.standard_local_class_integral_generator.normalized_additive_equivalence.standard_local_class_is_primitive.affine_simplex_local_comparison.integral_radial_excision"]
theorem affineSimplexLocalHomologyBijective
    (d : ℕ) (hd : 1 ≤ d)
    (B : Set (stdSimplex ℝ (Fin (d + 1))))
    (hB : B = {t | ∃ i : Fin (d + 1), t i = 0})
    (f : TopPair.ofSubset (X := TopCat.of (stdSimplex ℝ (Fin (d + 1)))) B ⟶
      puncturedPair ℝ d)
    (hf : ∀ t, TopPair.Hom.fst f t = standardAffineSimplex d t) :
    Function.Bijective (relativeHomologyMap ℤ d f) := by
  -- The argument below works for every `d`.
  have _hd := hd
  subst hB
  let P : TopPair := TopPair.ofSubset (X := TopCat.of (stdSimplex ℝ (Fin (d + 1))))
    {t | ∃ i : Fin (d + 1), t i = 0}
  let F := (AlgebraicTopology.singularChainComplexFunctor (ModuleCat.{0} ℤ)).obj (ModuleCat.of ℤ ℤ)
  let φ : relativeChainShortComplex ℤ P ⟶ relativeChainShortComplex ℤ (puncturedPair ℝ d) :=
    { τ₁ := ((chainPairFunctor ℤ).map f).left
      τ₂ := ((chainPairFunctor ℤ).map f).right
      τ₃ := (relativeChainFunctor ℤ).map f
      comm₁₂ := Arrow.w ((chainPairFunctor ℤ).map f)
      comm₂₃ := (TopPair.Homotopy.relativeChainProjection_naturality (R := ℤ) f).symm }
  have h₂ : QuasiIso φ.τ₂ := by
    let _ : ContractibleSpace (stdSimplex ℝ (Fin (d + 1))) :=
      standardTopologicalSimplex_contractibleSpace d
    let eX := AlgebraicTopology.contractibleSingularChainHomotopyEquiv ℤ (stdSimplex ℝ (Fin (d + 1)))
    let eY := AlgebraicTopology.contractibleSingularChainHomotopyEquiv ℤ (Fin d → ℝ)
    have hcomp : φ.τ₂ ≫ eY.hom = eX.hom := by
      refine (F.map_comp (X := TopCat.of (stdSimplex ℝ (Fin (d + 1))))
        (Y := TopCat.of (Fin d → ℝ)) (TopPair.Hom.fst f) _).symm.trans ?_
      congr 1
    have hY : QuasiIso eY.hom := HomotopyEquiv.quasiIso_hom eY
    have hc : QuasiIso (φ.τ₂ ≫ eY.hom) := by rw [hcomp]; exact HomotopyEquiv.quasiIso_hom eX
    exact quasiIso_of_comp_right (hφ := hY) (hφφ' := hc) φ.τ₂ eY.hom
  have h₁ : QuasiIso φ.τ₁ := by
    obtain ⟨e, he⟩ := affineSimplexBoundaryHomotopyEquiv d
    let E := AlgebraicTopology.singularChainHomotopyEquivOfHomotopyEquiv ℤ e
    have hsnd : TopPair.Hom.snd f = TopCat.ofHom e.toFun := by
      ext x
      apply Subtype.ext
      have hw := ConcreteCategory.congr_hom (TopPair.Hom.w f) x
      change (TopPair.Hom.snd f x).1 = TopPair.Hom.fst f x.1 at hw
      change (TopPair.Hom.snd f x).1 = (e x).1
      rw [hw]
      exact (hf x.1).trans (he x).symm
    have : φ.τ₁ = E.hom := by
      change F.map (TopPair.Hom.snd f) = F.map _
      rw [hsnd]
    rw [this]
    exact HomotopyEquiv.quasiIso_hom E
  have h₃ := HomologicalComplex.HomologySequence.quasiIso_τ₃ φ
    (relativeChainShortComplex_shortExact ℤ P)
    (relativeChainShortComplex_shortExact ℤ (puncturedPair ℝ d)) h₁ h₂
  have : IsIso (HomologicalComplex.homologyMap ((relativeChainFunctor ℤ).map f) d) := by
    change IsIso (HomologicalComplex.homologyMap φ.τ₃ d)
    infer_instance
  exact ConcreteCategory.bijective_of_isIso
    (HomologicalComplex.homologyMap ((relativeChainFunctor ℤ).map f) d)

set_option backward.isDefEq.respectTransparency false in
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.resolution_independence.proper_birational_fundamental_class.proper_degree_formula.relative_local_degree_sign_sum.local_diffeo_local_degree.positive_local_generator.real_integral_local_degree_sign.generator_infinite_cyclic.standard_local_class_integral_generator.normalized_additive_equivalence.standard_local_class_is_primitive.affine_simplex_local_comparison"]
theorem affineSimplexLocalComparison
    (d : ℕ) (hd : 1 ≤ d)
    (B : Set (stdSimplex ℝ (Fin (d + 1))))
    (hB : B = {t | ∃ i : Fin (d + 1), t i = 0})
    (σ : (TopCat.toSSet.obj (TopCat.of (stdSimplex ℝ (Fin (d + 1))))) _⦋d⦌)
    (hσ : (TopCat.of (stdSimplex ℝ (Fin (d + 1)))).toSSetObjEquiv _ σ =
      ContinuousMap.id _)
    (c : ModuleCat.of ℤ ℤ ⟶
      ((relativeChainFunctor ℤ).obj (TopPair.ofSubset (X := TopCat.of
        (stdSimplex ℝ (Fin (d + 1)))) B)).cycles d)
    (hc : c ≫ ((relativeChainFunctor ℤ).obj (TopPair.ofSubset (X := TopCat.of
        (stdSimplex ℝ (Fin (d + 1)))) B)).iCycles d =
      (TopCat.toSSet.obj (TopCat.of (stdSimplex ℝ (Fin (d + 1))))).ιChainComplex σ ≫
        (relativeChainProjection ℤ (TopPair.ofSubset (X := TopCat.of (stdSimplex ℝ (Fin (d + 1)))) B)).f d)
    (f : TopPair.ofSubset (X := TopCat.of (stdSimplex ℝ (Fin (d + 1)))) B ⟶
      puncturedPair ℝ d)
    (hf : ∀ t, TopPair.Hom.fst f t = standardAffineSimplex d t) :
    Function.Bijective (relativeHomologyMap ℤ d f) ∧
      relativeHomologyMap ℤ d f
        ((c ≫ ((relativeChainFunctor ℤ).obj (TopPair.ofSubset (X := TopCat.of (stdSimplex ℝ (Fin (d + 1)))) B)).homologyπ d).hom 1) =
        standardLocalClass ℤ d := by
  constructor
  · exact affineSimplexLocalHomologyBijective d hd B hB f hf
  · let P : TopPair := TopPair.ofSubset (X := TopCat.of (stdSimplex ℝ (Fin (d + 1)))) B
    let F := (relativeChainFunctor ℤ).map f
    have hσf : (TopCat.toSSet.map (TopPair.Hom.fst f)).app _ σ =
        standardSingularSimplex d := by
      apply ((puncturedPair ℝ d).fst.toSSetObjEquiv _).injective
      ext t
      change TopPair.Hom.fst f
        (((TopCat.of (stdSimplex ℝ (Fin (d + 1)))).toSSetObjEquiv _ σ) t) =
          standardAffineSimplex d t
      rw [hσ]
      exact hf t
    let ι : ModuleCat.of ℤ ℤ ⟶ ((chainPairFunctor ℤ).obj P).right.X d :=
      (TopCat.toSSet.obj P.fst).ιChainComplex σ
    have hc' : c ≫ ((relativeChainFunctor ℤ).obj P).iCycles d =
        ι ≫ (relativeChainProjection ℤ P).f d := hc
    have hambient : ι ≫ (((chainPairFunctor ℤ).map f).right).f d =
        standardAmbientSimplexChain ℤ d := by
      change (TopCat.toSSet.obj P.fst).ιChainComplex σ ≫
        (SSet.chainComplexMap (TopCat.toSSet.map (TopPair.Hom.fst f))
          (ModuleCat.of ℤ ℤ)).f d = _
      rw [SSet.ι_chainComplexMap_f, hσf]
      rfl
    have hprojection : (relativeChainProjection ℤ P).f d ≫ F.f d =
        (((chainPairFunctor ℤ).map f).right).f d ≫
          (standardLocalProjection ℤ d).f d :=
      congrArg (fun q => q.f d)
        (TopPair.Homotopy.relativeChainProjection_naturality (R := ℤ) f)
    have hchain : c ≫ HomologicalComplex.cyclesMap F d = standardLocalCycle ℤ d := by
      apply (cancel_mono ((standardLocalRelativeChainComplex ℤ d).iCycles d)).mp
      calc
        (c ≫ HomologicalComplex.cyclesMap F d) ≫
            (standardLocalRelativeChainComplex ℤ d).iCycles d =
            (c ≫ ((relativeChainFunctor ℤ).obj P).iCycles d) ≫ F.f d := by
          rw [Category.assoc, HomologicalComplex.cyclesMap_i, ← Category.assoc]
        _ = (ι ≫ (relativeChainProjection ℤ P).f d) ≫ F.f d :=
          congrArg (fun q => q ≫ F.f d) hc'
        _ = ι ≫ ((((chainPairFunctor ℤ).map f).right).f d ≫
            (standardLocalProjection ℤ d).f d) := by
          rw [Category.assoc, hprojection]
        _ = standardLocalChain ℤ d := by
          rw [← Category.assoc, hambient]
          rfl
        _ = standardLocalCycle ℤ d ≫
            (standardLocalRelativeChainComplex ℤ d).iCycles d :=
          (HomologicalComplex.liftCycles_i _ _ _ _ _).symm
    have hclass : (c ≫ ((relativeChainFunctor ℤ).obj P).homologyπ d) ≫
        HomologicalComplex.homologyMap F d =
        standardLocalCycle ℤ d ≫ (standardLocalRelativeChainComplex ℤ d).homologyπ d := by
      rw [Category.assoc, HomologicalComplex.homologyπ_naturality, ← Category.assoc,
        hchain]
    exact congrArg (fun q => q.hom (1 : ℤ)) hclass

end HodgeAtoms
