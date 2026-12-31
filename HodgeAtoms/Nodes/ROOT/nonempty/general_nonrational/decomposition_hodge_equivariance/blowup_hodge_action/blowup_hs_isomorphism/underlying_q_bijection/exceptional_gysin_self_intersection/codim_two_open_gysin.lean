module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicTopology.Cohomology.Cup.Relative
public import TauCeti.AlgebraicTopology.Cohomology.Cap.Basic
public import TauCeti.AlgebraicTopology.Singular.LocalHomology.FundamentalClass
import TauCeti.AlgebraicTopology.Cohomology.Cap.Relative
import TauCeti.AlgebraicTopology.Cohomology.CompactSupport.Extension
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.blowup_hs_isomorphism.underlying_q_bijection.exceptional_gysin_self_intersection.codim_two_open_thom_class
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.blowup_hs_isomorphism.underlying_q_bijection.exceptional_gysin_self_intersection.codim_two_cap_commute
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.blowup_hs_isomorphism.underlying_q_bijection.exceptional_gysin_self_intersection.codim_two_cap_bridge
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.blowup_hs_isomorphism.underlying_q_bijection.exceptional_gysin_self_intersection.topological_closed_embedding_neighborhood_retraction
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.blowup_cohomology_basis.ordinary_blowup_cohomology_splitting.candidate_classes_independent.holomorphic_divisor_transverse_cap.coefficient_pair

public section

open CategoryTheory Limits MonoidalCategory AlgebraicTopology TopologicalSpace TauCeti

attribute [local instance] hasFiniteCoproducts_of_hasCoproducts
attribute [local instance] HasFiniteBiproducts.of_hasFiniteCoproducts

namespace HodgeAtoms

/-- Restriction of a Gysin class to a neighbourhood of the embedded submanifold.

Let `j : D → B` be a closed embedding of a compact `nD`-manifold into a compact oriented
`nB`-manifold, `c = nB - nD` even, and `μD ∈ H_nD(D; ℚ)`. There are a space `V` with maps
`i : V → B`, `f : D → V`, `r : V → D` with `i ∘ f = j` and `r ∘ f = id`, and a class
`zV ∈ H^c(V; ℚ)`, such that a class `z` of `B` dual to `j_* μD` restricts to `zV`, and a class
`y` of `B` dual to `j_*(x ⌢ μD)` restricts to `r^* x ∪ zV`. -/
@[blueprint "codim_two_open_gysin"]
theorem codim_two_open_gysin (nD nB c : ℕ) (hc : Even c) (hn : nD + c = nB)
    (D B : Type) [TopologicalSpace D] [T2Space D] [ChartedSpace (Fin nD → ℝ) D] [CompactSpace D]
    [TopologicalSpace B] [T2Space B] [ChartedSpace (Fin nB → ℝ) B] [CompactSpace B]
    (oB : TauCeti.HomologicalOrientation B (Fin nB → ℝ) nB)
    (j : C(D, B)) (hj : Topology.IsClosedEmbedding j)
    (μD : ((singularHomologyFunctor (ModuleCat.{0} ℚ) nD).obj (𝟙_ (ModuleCat.{0} ℚ))).obj
      (TopCat.of D)) :
    ∃ (V : TopCat.{0}) (i : V ⟶ TopCat.of B) (f : TopCat.of D ⟶ V) (r : V ⟶ TopCat.of D)
      (zV : V.singularCohomology (𝟙_ (ModuleCat.{0} ℚ)) ℚ (𝟙_ (ModuleCat.{0} ℚ)) c),
      f ≫ i = TopCat.ofHom j ∧ f ≫ r = 𝟙 _ ∧
      (∀ z : (TopCat.of B).singularCohomology (𝟙_ (ModuleCat.{0} ℚ)) ℚ
          (𝟙_ (ModuleCat.{0} ℚ)) c,
        ((TopCat.of B).singularCap ℚ (λ_ (𝟙_ (ModuleCat.{0} ℚ))).inv
            (ρ_ (𝟙_ (ModuleCat.{0} ℚ))).hom c nD nB (by omega) z)
            (oB.fundamentalClassOver (Module.finrank_fin_fun ℝ) ℚ) =
          (((singularHomologyFunctor (ModuleCat.{0} ℚ) nD).obj (𝟙_ (ModuleCat.{0} ℚ))).map
            (TopCat.ofHom j)) μD →
        TopCat.singularCohomologyMap i c z = zV) ∧
      (∀ (a : ℕ) (ha : a ≤ nD)
        (x : (TopCat.of D).singularCohomology (𝟙_ (ModuleCat.{0} ℚ)) ℚ
          (𝟙_ (ModuleCat.{0} ℚ)) a)
        (y : (TopCat.of B).singularCohomology (𝟙_ (ModuleCat.{0} ℚ)) ℚ
          (𝟙_ (ModuleCat.{0} ℚ)) (a + c)),
        ((TopCat.of B).singularCap ℚ (λ_ (𝟙_ (ModuleCat.{0} ℚ))).inv
            (ρ_ (𝟙_ (ModuleCat.{0} ℚ))).hom (a + c) (nD - a) nB (by omega) y)
            (oB.fundamentalClassOver (Module.finrank_fin_fun ℝ) ℚ) =
          (((singularHomologyFunctor (ModuleCat.{0} ℚ) (nD - a)).obj
              (𝟙_ (ModuleCat.{0} ℚ))).map (TopCat.ofHom j))
            (((TopCat.of D).singularCap ℚ (λ_ (𝟙_ (ModuleCat.{0} ℚ))).inv
              (ρ_ (𝟙_ (ModuleCat.{0} ℚ))).hom a (nD - a) nD (by omega) x) μD) →
        TopCat.singularCohomologyMap i (a + c) y =
          V.singularCup ℚ (λ_ (𝟙_ (ModuleCat.{0} ℚ))).inv
            (ρ_ (𝟙_ (ModuleCat.{0} ℚ))).hom a c (a + c) rfl
            (TopCat.singularCohomologyMap r a x) zV) := by
  classical
  obtain rfl : c = nB - nD := by omega
  obtain ⟨U, hUo, hUj, r, hr⟩ :=
    topologicalClosedEmbedding_neighborhood_retraction nD D B j hj
  let V : Opens B := ⟨U, hUo⟩
  let iv : C(V, B) := ⟨Subtype.val, continuous_subtypeVal⟩
  have hiv : Topology.IsOpenEmbedding iv := V.isOpenEmbedding'
  let fv : C(D, V) := ⟨fun d => ⟨j d, hUj ⟨d, rfl⟩⟩, j.continuous.subtype_mk _⟩
  let rv : C(V, D) := r
  let iT : TopCat.of V ⟶ TopCat.of B := TopCat.ofHom iv
  let fT : TopCat.of D ⟶ TopCat.of V := TopCat.ofHom fv
  let rT : TopCat.of V ⟶ TopCat.of D := TopCat.ofHom rv
  have hfi : fT ≫ iT = TopCat.ofHom j := rfl
  have hfr : fT ≫ rT = 𝟙 _ := by
    apply ConcreteCategory.hom_ext
    intro d
    exact hr d _
  have hn' : Module.finrank ℝ (Fin nB → ℝ) = nB := Module.finrank_fin_fun ℝ
  obtain ⟨K, τ, hτ⟩ := codim_two_open_thom_class nB nD (by omega) B oB V iv hiv
    ((((singularHomologyFunctor (ModuleCat.{0} ℚ) nD).obj (𝟙_ (ModuleCat.{0} ℚ))).map fT) μD)
  let P : TopPair.{0} := TopPair.ofSubset (X := TopCat.of V) (K : Set (TopCat.of V))ᶜ
  let K' : Compacts (TopCat.of B) := K.map iT iT.hom.continuous
  let Q : TopPair.{0} := TopPair.ofSubset (X := TopCat.of B) (K' : Set (TopCat.of B))ᶜ
  have hmaps : Set.MapsTo iT (K : Set (TopCat.of V))ᶜ (K' : Set (TopCat.of B))ᶜ := by
    rintro v hv ⟨w, hw, e⟩
    exact hv (Subtype.val_injective e ▸ hw)
  let t : P ⟶ Q := TopPair.ofSubsetMap iT hmaps
  have htfst : TopPair.Hom.fst t = iT := TopPair.ofSubsetMap_fst _ _
  have hsurj : ∀ (p : ℕ) (α : P.singularCohomology (𝟙_ (ModuleCat.{0} ℚ)) ℚ
        (𝟙_ (ModuleCat.{0} ℚ)) p),
      ∃ Φ : Q.singularCohomology (𝟙_ (ModuleCat.{0} ℚ)) ℚ (𝟙_ (ModuleCat.{0} ℚ)) p,
        TopPair.singularCohomologyMap t p Φ = α := by
    intro p α
    let e := TopCat.singularCohomologyComplCompactsMapIso (𝟙_ (ModuleCat.{0} ℚ)) ℚ
      (𝟙_ (ModuleCat.{0} ℚ)) (f := iT) hiv K p
    refine ⟨e.inv α, ?_⟩
    have h : e.hom = TopPair.singularCohomologyMap t p :=
      TopCat.singularCohomologyComplCompactsMapIso_hom _ _ _
    rw [← h]
    exact Iso.inv_hom_id_apply e α
  let μ := SSetPair.intCastHomologyMap ℚ (TopPair.toSSetPair.obj P) nB
    ((oB.comap hiv).fundamentalClassOn hn' K.isCompact)
  have hZ : TopPair.singularHomologyMap t (ModuleCat.of ℤ (ULift.{0} ℤ)) nB
        ((oB.comap hiv).fundamentalClassOn hn' K.isCompact) =
      Q.singularHomologyπ (ModuleCat.of ℤ (ULift.{0} ℤ)) nB (oB.fundamentalClass hn') := by
    have h1 := oB.localHomologyMap_fundamentalClassOn_comap hn' hiv K.isCompact
    rw [localHomologyMap_def] at h1
    exact h1.trans (oB.singularHomologyπ_fundamentalClass hn' _).symm
  have key1 : TopPair.singularHomologyMap t (𝟙_ (ModuleCat.{0} ℚ)) nB μ =
      Q.singularHomologyπ (𝟙_ (ModuleCat.{0} ℚ)) nB (oB.fundamentalClassOver hn' ℚ) := by
    dsimp only [μ]
    rw [SSetPair.intCastHomologyMap_def]
    refine (singularHomologyMap_restrictScalarsHomologyMap (algebraMap ℤ ℚ)
      (ModuleCat.uliftUnitToRestrictScalars (algebraMap ℤ ℚ)) t nB _).trans ?_
    rw [hZ, oB.fundamentalClassOver_def]
    exact ConcreteCategory.congr_hom (singularHomologyπ_restrictScalarsHomologyMap
      (algebraMap ℤ ℚ) (ModuleCat.uliftUnitToRestrictScalars (algebraMap ℤ ℚ)) Q nB)
      (oB.fundamentalClass hn')
  have hcap : ∀ (p q : ℕ) (h : p + q = nB)
      (Φ : Q.singularCohomology (𝟙_ (ModuleCat.{0} ℚ)) ℚ (𝟙_ (ModuleCat.{0} ℚ)) p),
      ((TopCat.of B).singularCap ℚ (λ_ (𝟙_ (ModuleCat.{0} ℚ))).inv
          (ρ_ (𝟙_ (ModuleCat.{0} ℚ))).hom p q nB h
          (Q.singularCohomologyπ (𝟙_ (ModuleCat.{0} ℚ)) ℚ (𝟙_ (ModuleCat.{0} ℚ)) p Φ))
          (oB.fundamentalClassOver hn' ℚ) =
        (((singularHomologyFunctor (ModuleCat.{0} ℚ) q).obj (𝟙_ (ModuleCat.{0} ℚ))).map iT)
          ((P.singularCap ℚ (λ_ (𝟙_ (ModuleCat.{0} ℚ))).inv
            (ρ_ (𝟙_ (ModuleCat.{0} ℚ))).hom p q nB h
            (TopPair.singularCohomologyMap t p Φ)) μ) := by
    intro p q h Φ
    have h1 := ConcreteCategory.congr_hom (TopPair.singularCap_singularCohomologyπ Q ℚ
      (λ_ (𝟙_ (ModuleCat.{0} ℚ))).inv (ρ_ (𝟙_ (ModuleCat.{0} ℚ))).hom p q nB h Φ)
      (oB.fundamentalClassOver hn' ℚ)
    have h2 := ConcreteCategory.congr_hom (TopPair.singularCap_naturality t ℚ
      (λ_ (𝟙_ (ModuleCat.{0} ℚ))).inv (ρ_ (𝟙_ (ModuleCat.{0} ℚ))).hom p q nB h Φ) μ
    rw [htfst] at h2
    refine h1.trans ?_
    change (Q.singularCap ℚ (λ_ (𝟙_ (ModuleCat.{0} ℚ))).inv
        (ρ_ (𝟙_ (ModuleCat.{0} ℚ))).hom p q nB h Φ)
        (Q.singularHomologyπ (𝟙_ (ModuleCat.{0} ℚ)) nB (oB.fundamentalClassOver hn' ℚ)) = _
    rw [← key1]
    exact h2.symm
  have hinj : ∀ (p q : ℕ) (h : p + q = nB)
      (y y' : (TopCat.of B).singularCohomology (𝟙_ (ModuleCat.{0} ℚ)) ℚ
        (𝟙_ (ModuleCat.{0} ℚ)) p),
      ((TopCat.of B).singularCap ℚ (λ_ (𝟙_ (ModuleCat.{0} ℚ))).inv
          (ρ_ (𝟙_ (ModuleCat.{0} ℚ))).hom p q nB h y) (oB.fundamentalClassOver hn' ℚ) =
        ((TopCat.of B).singularCap ℚ (λ_ (𝟙_ (ModuleCat.{0} ℚ))).inv
          (ρ_ (𝟙_ (ModuleCat.{0} ℚ))).hom p q nB h y') (oB.fundamentalClassOver hn' ℚ) →
      y = y' := by
    intro p q h y y' e
    have e' := (codim_two_cap_bridge nB B oB p q h y).symm.trans
      (e.trans (codim_two_cap_bridge nB B oB p q h y'))
    have e'' := (capFundamentalClass_bijective ℚ nB B oB p q h).1 e'
    exact (ConcreteCategory.bijective_of_isIso
      (cochainModelComparison ℚ (TopCat.of B) p).inv).1 e''
  have hres : ∀ (p : ℕ)
      (Φ : Q.singularCohomology (𝟙_ (ModuleCat.{0} ℚ)) ℚ (𝟙_ (ModuleCat.{0} ℚ)) p),
      TopCat.singularCohomologyMap iT p
          (Q.singularCohomologyπ (𝟙_ (ModuleCat.{0} ℚ)) ℚ (𝟙_ (ModuleCat.{0} ℚ)) p Φ) =
        P.singularCohomologyπ (𝟙_ (ModuleCat.{0} ℚ)) ℚ (𝟙_ (ModuleCat.{0} ℚ)) p
          (TopPair.singularCohomologyMap t p Φ) := by
    intro p Φ
    have h := ConcreteCategory.congr_hom (TopPair.singularCohomologyπ_naturality
      (R := 𝟙_ (ModuleCat.{0} ℚ)) (k := ℚ) (M := 𝟙_ (ModuleCat.{0} ℚ)) t p) Φ
    simp only [ConcreteCategory.comp_apply] at h
    rw [htfst] at h
    exact h
  have hτ' : (P.singularCap ℚ (λ_ (𝟙_ (ModuleCat.{0} ℚ))).inv
        (ρ_ (𝟙_ (ModuleCat.{0} ℚ))).hom (nB - nD) nD nB (by omega) τ) μ =
      (((singularHomologyFunctor (ModuleCat.{0} ℚ) nD).obj (𝟙_ (ModuleCat.{0} ℚ))).map fT)
        μD := hτ
  have hmapj : ∀ (q : ℕ)
      (w : ((singularHomologyFunctor (ModuleCat.{0} ℚ) q).obj (𝟙_ (ModuleCat.{0} ℚ))).obj
        (TopCat.of D)),
      (((singularHomologyFunctor (ModuleCat.{0} ℚ) q).obj (𝟙_ (ModuleCat.{0} ℚ))).map
          (TopCat.ofHom j)) w =
        (((singularHomologyFunctor (ModuleCat.{0} ℚ) q).obj (𝟙_ (ModuleCat.{0} ℚ))).map iT)
          ((((singularHomologyFunctor (ModuleCat.{0} ℚ) q).obj (𝟙_ (ModuleCat.{0} ℚ))).map fT)
            w) := by
    intro q w
    rw [← hfi, Functor.map_comp]
    rfl
  refine ⟨TopCat.of V, iT, fT, rT,
    P.singularCohomologyπ (𝟙_ (ModuleCat.{0} ℚ)) ℚ (𝟙_ (ModuleCat.{0} ℚ)) (nB - nD) τ,
    hfi, hfr, ?_, ?_⟩
  · intro z hz
    obtain ⟨Φ, hΦ⟩ := hsurj (nB - nD) τ
    have hz' : z = Q.singularCohomologyπ (𝟙_ (ModuleCat.{0} ℚ)) ℚ (𝟙_ (ModuleCat.{0} ℚ))
        (nB - nD) Φ := by
      apply hinj (nB - nD) nD (by omega)
      rw [hz, hcap _ _ (by omega) Φ, hΦ, hτ']
      exact hmapj nD μD
    rw [hz', hres, hΦ]
  · intro a ha x y hy
    have hpull : TopCat.singularCohomologyMap fT a
        (TopCat.singularCohomologyMap (R := 𝟙_ (ModuleCat.{0} ℚ)) (k := ℚ)
          (M := 𝟙_ (ModuleCat.{0} ℚ)) rT a x) = x := by
      have h := ConcreteCategory.congr_hom (TopCat.singularCohomologyMap_comp
        (R := 𝟙_ (ModuleCat.{0} ℚ)) (k := ℚ) (M := 𝟙_ (ModuleCat.{0} ℚ)) fT rT a) x
      simp only [ConcreteCategory.comp_apply] at h
      rw [hfr] at h
      simpa using h.symm
    let α := P.singularCup ℚ (λ_ (𝟙_ (ModuleCat.{0} ℚ))).inv
      (ρ_ (𝟙_ (ModuleCat.{0} ℚ))).hom a (nB - nD) (a + (nB - nD)) rfl
      (TopCat.singularCohomologyMap rT a x) τ
    obtain ⟨Φ, hΦ⟩ := hsurj (a + (nB - nD)) α
    have hfa : (P.singularCap ℚ (λ_ (𝟙_ (ModuleCat.{0} ℚ))).inv
          (ρ_ (𝟙_ (ModuleCat.{0} ℚ))).hom (a + (nB - nD)) (nD - a) nB (by omega) α) μ =
        (((singularHomologyFunctor (ModuleCat.{0} ℚ) (nD - a)).obj
            (𝟙_ (ModuleCat.{0} ℚ))).map fT)
          (((TopCat.of D).singularCap ℚ (λ_ (𝟙_ (ModuleCat.{0} ℚ))).inv
            (ρ_ (𝟙_ (ModuleCat.{0} ℚ))).hom a (nD - a) nD (by omega) x) μD) := by
      have hrel := ConcreteCategory.congr_hom (codim_two_relative_cap_cup (P := P)
        (p := a) (q := nB - nD) (r := nD - a) (m := nB - a) (n := nB) (by omega) (by omega)
        (TopCat.singularCohomologyMap rT a x) τ) μ
      have hcomm := codim_two_cap_commute (P := P) (a := a) (c := nB - nD) (r := nD - a)
        (m := nB - a) (s := nD) (N := nB) hc (by omega) (by omega) (by omega) (by omega)
        (TopCat.singularCohomologyMap rT a x) τ μ
      have hnat := ConcreteCategory.congr_hom (TopCat.singularCap_naturality fT ℚ
        (λ_ (𝟙_ (ModuleCat.{0} ℚ))).inv (ρ_ (𝟙_ (ModuleCat.{0} ℚ))).hom a (nD - a) nD
        (by omega) (TopCat.singularCohomologyMap rT a x)) μD
      simp only [ConcreteCategory.comp_apply] at hnat
      rw [hpull] at hnat
      refine hrel.symm.trans (hcomm.trans ?_)
      rw [hτ']
      exact hnat.symm
    have hy' : y = Q.singularCohomologyπ (𝟙_ (ModuleCat.{0} ℚ)) ℚ (𝟙_ (ModuleCat.{0} ℚ))
        (a + (nB - nD)) Φ := by
      apply hinj (a + (nB - nD)) (nD - a) (by omega)
      rw [hy, hcap _ _ (by omega) Φ, hΦ, hfa]
      exact hmapj (nD - a) _
    rw [hy', hres, hΦ]
    exact TopPair.singularCohomologyπ_singularCup ℚ P _ _ a (nB - nD) (a + (nB - nD)) rfl
      (TopCat.singularCohomologyMap rT a x) τ

end HodgeAtoms
