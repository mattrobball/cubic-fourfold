module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_tilde.finite_model_inclusion
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_tilde.finite_model_last_point_locus
public import Mathlib.Topology.Algebra.Group.Units
public import TauCeti.AlgebraicTopology.Cohomology.ConnectedMap
public import TauCeti.AlgebraicTopology.Cohomology.Excision
public import TauCeti.Topology.VectorBundle.Thom.Connectivity
import Mathlib.LinearAlgebra.FreeModule.PID
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_tilde.finite_model_inclusion.api
public import HodgeAtoms.Nodes.«def».iritani.borel_cohomology_stability_public.borelUnit
import HodgeAtoms.Nodes.«def».iritani.borel_cohomology_stability_public.padNonzero.api
public import Mathlib.Algebra.Category.ModuleCat.Algebra
public import Mathlib.Algebra.Category.ModuleCat.Projective
public import Mathlib.Algebra.Homology.GrothendieckAbelian
public import Mathlib.Algebra.Homology.Monoidal
import Mathlib.CategoryTheory.Limits.MorphismProperty
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Mod
public import TauCeti.CategoryTheory.Discrete.Basic

@[expose] public noncomputable section

open CategoryTheory MonoidalCategory

namespace HodgeAtoms

section StabilityHelpers

universe w

/-- Open-cover comparison: if `U ∩ V → U` is `(d+1)`-connected, then restriction
`H^d(X; M) → H^d(V; M)` is an isomorphism. -/
theorem isIso_singularCohomologyMap_subtypeVal_of_openCover {R : Type w} [CommRing R]
    (M : ModuleCat.{w} R) {X : TopCat.{w}} {U V : Set X} (hU : IsOpen U) (hV : IsOpen V)
    (hUV : U ∪ V = Set.univ) (d : ℕ)
    (h : (ContinuousMap.subtypeVal (Subtype.val ⁻¹' V : Set U)).IsNConnected (d + 1)) :
    IsIso (TopCat.singularCohomologyMap (R := ModuleCat.of R R) (k := R) (M := M)
      (TopCat.ofHom (ContinuousMap.subtypeVal V) : TopCat.of V ⟶ X) d) := by
  have hcov : interior U ∪ interior V = Set.univ := by
    rw [hU.interior_eq, hV.interior_eq, hUV]
  have hQ : ∀ j ≤ d + 1, Limits.IsZero
      ((TopPair.interPair U V).singularCohomology (ModuleCat.of R R) R M j) := by
    intro j hj
    let A : Set (TopCat.of U) := Subtype.val ⁻¹' V
    let f : TopPair.ofSubset (X := TopCat.of A) Set.univ ⟶ TopPair.interPair U V :=
      TopPair.ofHom (TopCat.ofHom (ContinuousMap.subtypeVal A))
        (TopCat.ofHom (Homeomorph.Set.univ A).toContinuousMap) (by ext x; rfl)
    have hfst : (TopPair.Hom.fst f).hom.IsNConnected (d + 1) := h
    have hsnd : (TopPair.Hom.snd f).hom.IsNConnected (d + 1 - 1) :=
      (Homeomorph.isWeakHomotopyEquivalence (Homeomorph.Set.univ A)).isNConnected _
    have hm := TopPair.mono_singularCohomologyMap_of_isNConnected (R := R) (k := R) (M := M)
      f hfst hsnd hj
    exact (TopPair.isZero_singularCohomology_of_surjective_map
      (TopPair.ofSubset (X := TopCat.of A) Set.univ) (ModuleCat.of R R) R M
      (fun x => ⟨⟨x, trivial⟩, rfl⟩) j).of_mono (TopPair.singularCohomologyMap f j)
  have hP : ∀ j ≤ d + 1, Limits.IsZero
      ((TopPair.ofSubset V).singularCohomology (ModuleCat.of R R) R M j) := by
    intro j hj
    have hiso := TopPair.isIso_singularCohomologyMap_excisionMap (ModuleCat.of R R) R M U V hcov j
    exact (hQ j hj).of_iso (asIso (TopPair.singularCohomologyMap
      (R := ModuleCat.of R R) (k := R) (M := M) (TopPair.excisionMap U V) j))
  have hmono := ((TopPair.ofSubset V).singularCohomology_exact_space (ModuleCat.of R R) R M
    d).mono_g ((hP d (Nat.le_succ d)).eq_of_src _ _)
  have hepi := ((TopPair.ofSubset V).singularCohomology_exact_subspace (ModuleCat.of R R) R M
    d (d + 1)).epi_f ((hP (d + 1) le_rfl).eq_of_tgt _ _)
  exact @isIso_of_mono_of_epi _ _ _ _ _ _ hmono hepi



theorem finiteModelInclusion_self (Y : Type w) [TopologicalSpace Y] [MulAction ℂˣ Y]
    [ContinuousSMul ℂˣ Y] (k : ℕ) :
    finiteModelInclusion Y k k le_rfl = 𝟙 _ := by
  ext x
  obtain ⟨⟨v, y⟩, rfl⟩ := Quotient.exists_rep
    (show TauCeti.BalancedProduct ℂˣ (Units.nonZeroSubMul ℂ (Fin (k + 1) → ℂ)) Y from x)
  have hv : padNonzero (le_refl k) v = v :=
    Subtype.ext (funext fun i => (padNonzero_apply _ v i).trans (dite_eq_left i.isLt))
  exact (finiteModelInclusion_mk Y k k le_rfl v y).trans
    (congrArg (fun u => TauCeti.BalancedProduct.mk ℂˣ u y) hv)

theorem finiteModelInclusion_trans (Y : Type w) [TopologicalSpace Y] [MulAction ℂˣ Y]
    [ContinuousSMul ℂˣ Y] {a b c : ℕ} (hab : a ≤ b) (hbc : b ≤ c) :
    finiteModelInclusion Y a b hab ≫ finiteModelInclusion Y b c hbc =
      finiteModelInclusion Y a c (hab.trans hbc) := by
  ext x
  obtain ⟨⟨v, y⟩, rfl⟩ := Quotient.exists_rep
    (show TauCeti.BalancedProduct ℂˣ (Units.nonZeroSubMul ℂ (Fin (a + 1) → ℂ)) Y from x)
  have hv : padNonzero hbc (padNonzero hab v) = padNonzero (hab.trans hbc) v := by
    refine Subtype.ext (funext fun i => ?_)
    simp only [padNonzero_apply]
    split_ifs <;> first | rfl | omega
  exact (congrArg (finiteModelInclusion Y b c hbc).hom
      (finiteModelInclusion_mk Y a b hab v y)).trans
    ((finiteModelInclusion_mk Y b c hbc (padNonzero hab v) y).trans
      ((congrArg (fun u => TauCeti.BalancedProduct.mk ℂˣ u y) hv).trans
        (finiteModelInclusion_mk Y a c (hab.trans hbc) v y).symm))

local notation "𝔼[" n "]" => (Units.nonZeroSubMul ℂ (Fin (n + 1) → ℂ) : Type)

attribute [local instance high] SubMulAction.mulAction
attribute [local instance high] SMulMemClass.continuousSMul

/-- The class map `E × A → E ×_G A` of a balanced product is an open quotient map. -/
theorem isOpenQuotientMap_balancedProductMk {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] {E A : Type*} [TopologicalSpace E] [TopologicalSpace A]
    [MulAction G E] [MulAction G A] [ContinuousSMul G E] [ContinuousSMul G A] :
    IsOpenQuotientMap (fun p : E × A =>
      (TauCeti.BalancedProduct.mk G p.1 p.2 : TauCeti.BalancedProduct G E A)) :=
  MulAction.isOpenQuotientMap_quotientMk (Γ := G) (T := E × A)

/-- The open subset of `E_{m+1} ×_T Y` where the first `m+1` coordinates are not all zero:
the complement of the last-point locus. -/
def borelHeadSet (Y : Type w) [TopologicalSpace Y] [MulAction ℂˣ Y] (m : ℕ) :
    Set (borelApproximation Y (m + 1)) :=
  (finiteModelLastPointLocus Y (m + 1))ᶜ

/-- `borelHeadSet Y m` is the complement of the last-point locus in stage `m + 1`. -/
theorem borelHeadSet_eq_finiteModelLastPointLocus_compl (Y : Type w) [TopologicalSpace Y]
    [MulAction ℂˣ Y] (m : ℕ) :
    borelHeadSet Y m = (finiteModelLastPointLocus Y (m + 1))ᶜ :=
  rfl

/-- A class `[v, y]` lies in `borelHeadSet Y m` iff the first `m + 1` coordinates of `v`
are not all zero. -/
theorem mem_borelHeadSet_mk_iff (Y : Type w) [TopologicalSpace Y] [MulAction ℂˣ Y] {m : ℕ}
    (v : 𝔼[m + 1]) (y : Y) :
    (TauCeti.BalancedProduct.mk ℂˣ v y : borelApproximation Y (m + 1)) ∈ borelHeadSet Y m ↔
      (Fin.init v.1 : Fin (m + 1) → ℂ) ≠ 0 := by
  constructor
  · intro hnot hzero
    refine hnot ⟨v, y, rfl, ?_⟩
    intro i hi
    have hz := congrFun hzero (⟨i.val, hi⟩ : Fin (m + 1))
    change v.1 (⟨i.val, hi⟩ : Fin (m + 1)).castSucc = 0 at hz
    have hidx : (⟨i.val, hi⟩ : Fin (m + 1)).castSucc = i := Fin.ext rfl
    rw [hidx] at hz
    exact hz
  · intro hv hloc
    obtain ⟨e, y', heq, hzero⟩ := hloc
    obtain ⟨t, ht⟩ := Quotient.exact heq
    have hcoord : ∀ i : Fin (m + 1 + 1), (t : ℂ) * e.1 i = v.1 i := by
      intro i
      have ht' := congrArg Prod.fst ht
      have ht'' := congrArg Subtype.val ht'
      change (t : ℂ) • e.1 = v.1 at ht''
      have hi := congrFun ht'' i
      simpa only [Pi.smul_apply, smul_eq_mul] using hi
    apply hv
    ext j
    change v.1 j.castSucc = 0
    rw [← hcoord j.castSucc]
    simp [hzero j.castSucc (by simpa using j.isLt)]

theorem isOpen_borelHeadSet (Y : Type w) [TopologicalSpace Y] [MulAction ℂˣ Y]
    [ContinuousSMul ℂˣ Y] (m : ℕ) : IsOpen (borelHeadSet Y m) := by
  have hq := (isOpenQuotientMap_balancedProductMk (G := ℂˣ) (E := 𝔼[m + 1]) (A := Y)).isQuotientMap
  refine hq.isOpen_preimage.1 ?_
  have hc : Continuous fun p : 𝔼[m + 1] × Y => (Fin.init p.1.1 : Fin (m + 1) → ℂ) :=
    continuous_pi fun i => (continuous_apply _).comp (continuous_subtypeVal.comp continuous_fst)
  have hpre : (fun p : 𝔼[m + 1] × Y =>
        (TauCeti.BalancedProduct.mk ℂˣ p.1 p.2 : borelApproximation Y (m + 1))) ⁻¹'
          borelHeadSet Y m =
      {p : 𝔼[m + 1] × Y | (Fin.init p.1.1 : Fin (m + 1) → ℂ) ≠ 0} := by
    ext p
    exact mem_borelHeadSet_mk_iff Y p.1 p.2
  rw [hpre]
  exact isOpen_ne_fun hc continuous_const


theorem borelUnit_val {z : ℂ} (h : z ≠ 0) : (borelUnit z : ℂ) = z := by
  simp [borelUnit, h]

theorem continuousOn_borelUnit : ContinuousOn borelUnit {z : ℂ | z ≠ 0} := by
  refine (Units.isEmbedding_val₀.isInducing.continuousOn_iff).2 ?_
  exact continuousOn_id.congr fun z hz => borelUnit_val hz

/-- The vector `(w, 1)` of `E_{m+1}`, over a nontrivial semiring. -/
def borelChartVec {S : Type*} [Semiring S] [Nontrivial S] {m : ℕ}
    (w : Fin (m + 1) → S) : Units.nonZeroSubMul S (Fin (m + 2) → S) :=
  ⟨Fin.snoc (α := fun _ => S) w 1, by
    change (Fin.snoc (α := fun _ => S) w (1 : S)) ≠ 0
    intro h
    have := congrFun h (Fin.last _)
    simp at this⟩

/-- The chart `(y, w) ↦ [(w, 1), y]` of `E_{m+1} ×_T Y`. -/
def borelChart (Y : Type w) [TopologicalSpace Y] [MulAction ℂˣ Y] (m : ℕ) :
    Y × ULift.{w} (Fin (m + 1) → ℂ) → borelApproximation Y (m + 1) :=
  fun a => TauCeti.BalancedProduct.mk ℂˣ (borelChartVec a.2.down) a.1

/-- The inverse of `borelChart`, on representatives whose last coordinate is nonzero. -/
@[no_expose] def borelChartInv (Y : Type w) [MulAction ℂˣ Y] (m : ℕ) (p : 𝔼[m + 1] × Y) :
    Y × ULift.{w} (Fin (m + 1) → ℂ) :=
  ((borelUnit (p.1.1 (Fin.last _)))⁻¹ • p.2,
    ⟨(borelUnit (p.1.1 (Fin.last _)))⁻¹ • (Fin.init p.1.1 : Fin (m + 1) → ℂ)⟩)

theorem mk_eq_borelChart_borelChartInv (Y : Type w) [TopologicalSpace Y] [MulAction ℂˣ Y]
    {m : ℕ} (p : 𝔼[m + 1] × Y) (h : p.1.1 (Fin.last _) ≠ 0) :
    (TauCeti.BalancedProduct.mk ℂˣ p.1 p.2 : TauCeti.BalancedProduct ℂˣ 𝔼[m + 1] Y) =
      borelChart Y m (borelChartInv Y m p) := by
  obtain ⟨v, y⟩ := p
  refine Quotient.sound ⟨borelUnit (v.1 (Fin.last _)), Prod.ext (Subtype.ext ?_) ?_⟩
  · funext i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simpa [borelChartVec, borelChartInv, Units.smul_def] using borelUnit_val h
    · simp [borelChartVec, borelChartInv, Fin.init]
  · simp [borelChartInv]

theorem borelChartInv_smul (Y : Type w) [MulAction ℂˣ Y] {m : ℕ} (t : ℂˣ)
    (w' : Fin (m + 1) → ℂ) (y : Y) :
    borelChartInv Y m (t • borelChartVec w', t • y) = (y, ⟨w'⟩) := by
  have hl : (t • borelChartVec w').1 (Fin.last _) = (t : ℂ) := by
    simp [borelChartVec, Units.smul_def]
  have hu : borelUnit ((t • borelChartVec w').1 (Fin.last _)) = t :=
    Units.ext (by rw [borelUnit_val (by rw [hl]; exact t.ne_zero), hl])
  refine Prod.ext ?_ (ULift.ext ?_)
  · change (borelUnit ((t • borelChartVec w').1 (Fin.last _)))⁻¹ • t • y = y
    rw [hu, inv_smul_smul]
  · change (borelUnit ((t • borelChartVec w').1 (Fin.last _)))⁻¹ •
      (Fin.init (t • borelChartVec w').1 : Fin (m + 1) → ℂ) = w'
    rw [hu]
    funext j
    simp [borelChartVec, Fin.init]

theorem isOpenEmbedding_borelChart (Y : Type w) [TopologicalSpace Y] [MulAction ℂˣ Y]
    [ContinuousSMul ℂˣ Y] (m : ℕ) : Topology.IsOpenEmbedding (borelChart Y m) := by
  have hq := isOpenQuotientMap_balancedProductMk (G := ℂˣ) (E := 𝔼[m + 1]) (A := Y)
  have hvec : Continuous (borelChartVec (S := ℂ) (m := m)) := by
    refine Topology.IsInducing.subtypeVal.continuous_iff.2 (continuous_pi fun i => ?_)
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simpa [borelChartVec] using continuous_const
    · simpa [borelChartVec] using continuous_apply j
  have hcont : Continuous (borelChart Y m) :=
    hq.continuous.comp ((hvec.comp (continuous_uliftDown.comp continuous_snd)).prodMk
      continuous_fst)
  have hinj : Function.Injective (borelChart Y m) := by
    intro a b hab
    obtain ⟨t, ht⟩ := Quotient.exact hab
    have hf : t • borelChartVec b.2.down = borelChartVec a.2.down := congrArg Prod.fst ht
    have hs : t • b.1 = a.1 := congrArg Prod.snd ht
    have h1 := borelChartInv_smul Y t b.2.down b.1
    have h2 := borelChartInv_smul Y (1 : ℂˣ) a.2.down a.1
    simp only [one_smul] at h2
    rw [hf, hs] at h1
    exact h2.symm.trans h1
  refine .of_continuous_injective_isOpenMap hcont hinj ?_
  intro W hW
  refine hq.isQuotientMap.isOpen_preimage.1 ?_
  have hlast : Continuous fun p : 𝔼[m + 1] × Y => p.1.1 (Fin.last _) :=
    (continuous_apply _).comp (continuous_subtypeVal.comp continuous_fst)
  have hD : IsOpen {p : 𝔼[m + 1] × Y | p.1.1 (Fin.last _) ≠ 0} :=
    isOpen_ne_fun hlast continuous_const
  have hu : ContinuousOn (fun p : 𝔼[m + 1] × Y => (borelUnit (p.1.1 (Fin.last _)))⁻¹)
      {p | p.1.1 (Fin.last _) ≠ 0} :=
    (continuousOn_borelUnit.comp hlast.continuousOn fun _ hp => hp).inv
  have hρ : ContinuousOn (borelChartInv Y m) {p | p.1.1 (Fin.last _) ≠ 0} := by
    refine ContinuousOn.prodMk (hu.smul continuous_snd.continuousOn) ?_
    refine continuous_uliftUp.comp_continuousOn (hu.smul (Continuous.continuousOn ?_))
    exact continuous_pi fun i => (continuous_apply _).comp
      (continuous_subtypeVal.comp continuous_fst)
  convert hρ.isOpen_inter_preimage hD hW using 1
  ext p
  constructor
  · rintro ⟨a, ha, hap⟩
    obtain ⟨t, ht⟩ := Quotient.exact hap.symm
    have h₁ : t • borelChartVec a.2.down = p.1 := congrArg Prod.fst ht
    have h₂ : t • a.1 = p.2 := congrArg Prod.snd ht
    refine ⟨?_, ?_⟩
    · change p.1.1 (Fin.last _) ≠ 0
      rw [← h₁]
      simp [borelChartVec, Units.smul_def]
    · have h3 := borelChartInv_smul Y t a.2.down a.1
      rw [h₁, h₂] at h3
      change borelChartInv Y m (p.1, p.2) ∈ W
      rw [h3]
      exact ha
  · rintro ⟨hp, hpW⟩
    exact ⟨_, hpW, (mk_eq_borelChart_borelChartInv Y p hp).symm⟩

/-- On the chart, the locus where the first `m+1` coordinates do not all vanish includes
`(2m+1)`-connectedly: it is the complement of the zero section of a trivial bundle of real rank
`2m+2`. -/
theorem isNConnected_borelChart_inter (Y : Type w) [TopologicalSpace Y] [MulAction ℂˣ Y]
    [ContinuousSMul ℂˣ Y] (m : ℕ) :
    (ContinuousMap.subtypeVal (Subtype.val ⁻¹' borelHeadSet Y m :
      Set (Set.range (borelChart Y m)))).IsNConnected (2 * m + 1) := by
  let F' := ULift.{w} (Fin (m + 1) → ℂ)
  have hfin : Module.finrank ℝ F' = (2 * m + 1) + 1 := by
    rw [(ULift.moduleEquiv (R := ℝ) (M := Fin (m + 1) → ℂ)).finrank_eq,
      Module.finrank_pi_fintype]
    simp [Complex.finrank_real_complex]
    ring
  have hZ := TauCeti.isNConnected_subtypeVal_zeroSectionCompl (F := F')
    (Bundle.Trivial Y F') hfin
  let Θ : Bundle.TotalSpace F' (Bundle.Trivial Y F') ≃ₜ Set.range (borelChart Y m) :=
    (Bundle.Trivial.homeomorphProd Y F').trans
      (isOpenEmbedding_borelChart Y m).isEmbedding.toHomeomorph
  have hΘ : ∀ x, (Θ x).1 = borelChart Y m (x.1, x.2) := fun x => rfl
  have hmem : ∀ x, x ∈ TauCeti.zeroSectionCompl F' (Bundle.Trivial Y F') ↔
      Θ x ∈ (Subtype.val ⁻¹' borelHeadSet Y m : Set (Set.range (borelChart Y m))) := by
    intro x
    rw [TauCeti.mem_zeroSectionCompl]
    change (x.2 ≠ 0) ↔ (Θ x).1 ∈ borelHeadSet Y m
    rw [hΘ]
    change (x.2 ≠ 0) ↔ (TauCeti.BalancedProduct.mk ℂˣ
      (borelChartVec (ULift.down (x.2 : F'))) x.1 : borelApproximation Y (m + 1)) ∈
        borelHeadSet Y m
    rw [mem_borelHeadSet_mk_iff]
    rw [show (Fin.init (borelChartVec (ULift.down (x.2 : F'))).1 : Fin (m + 1) → ℂ) =
      ULift.down (x.2 : F') from Fin.init_snoc _ _]
    exact not_congr ⟨fun h => congrArg ULift.down h, fun h => ULift.ext h⟩
  let Θ' := Θ.subtype hmem
  have h1 := (Homeomorph.isWeakHomotopyEquivalence Θ).isNConnected (2 * m + 1)
  have h2 := (Homeomorph.isWeakHomotopyEquivalence Θ'.symm).isNConnected (2 * m + 1)
  have h3 := h1.comp (hZ.comp h2)
  convert h3 using 1
  exact ContinuousMap.ext fun x => (congrArg Subtype.val (Θ'.apply_symm_apply x)).symm

/-- The zero-padding inclusion `E_m ×_T Y → E_{m+1} ×_T Y` is a homotopy equivalence onto the open
locus where the first `m+1` coordinates do not all vanish. -/
theorem exists_homotopyEquiv_borelHeadSet (Y : Type w) [TopologicalSpace Y] [MulAction ℂˣ Y]
    [ContinuousSMul ℂˣ Y] (m : ℕ) :
    ∃ e : ContinuousMap.HomotopyEquiv (borelApproximation Y m) (borelHeadSet Y m),
      ∀ x, (e.toFun x : borelApproximation Y (m + 1)) =
        (finiteModelInclusion Y m (m + 1) (Nat.le_succ m)).hom x := by
  let q : 𝔼[m + 1] × Y → borelApproximation Y (m + 1) :=
    fun p => TauCeti.BalancedProduct.mk ℂˣ p.1 p.2
  have hq : IsOpenQuotientMap q := isOpenQuotientMap_balancedProductMk (G := ℂˣ) (E := 𝔼[m + 1]) (A := Y)
  have hqm := isOpenQuotientMap_balancedProductMk (G := ℂˣ) (E := 𝔼[m]) (A := Y)
  let V : Set (borelApproximation Y (m + 1)) := borelHeadSet Y m
  let V' : Set (𝔼[m + 1] × Y) := q ⁻¹' V
  let Qc : C(V', V) := ⟨V.restrictPreimage q, hq.continuous.restrictPreimage⟩
  have hQ : IsOpenQuotientMap Qc := ⟨fun x => by
    obtain ⟨p, hp⟩ := hq.surjective x.1
    exact ⟨⟨p, by change q p ∈ V; rw [hp]; exact x.2⟩, Subtype.ext hp⟩,
    Qc.continuous, hq.isOpenMap.restrictPreimage V⟩
  have hQc : Topology.IsQuotientMap Qc := hQ.isQuotientMap
  have hv : ∀ p : V', (Fin.init p.1.1.1 : Fin (m + 1) → ℂ) ≠ 0 :=
    fun p => (mem_borelHeadSet_mk_iff Y p.1.1 p.1.2).1 p.2
  have horb : ∀ a b : V', Qc a = Qc b → ∃ t : ℂˣ, t • b.1.1 = a.1.1 ∧ t • b.1.2 = a.1.2 := by
    intro a b h
    obtain ⟨t, ht⟩ := Quotient.exact
      (show (TauCeti.BalancedProduct.mk ℂˣ a.1.1 a.1.2 :
          TauCeti.BalancedProduct ℂˣ 𝔼[m + 1] Y) =
        TauCeti.BalancedProduct.mk ℂˣ b.1.1 b.1.2 from congrArg Subtype.val h)
    exact ⟨t, congrArg Prod.fst ht, congrArg Prod.snd ht⟩
  -- The retraction forgetting the last coordinate.
  have hinit : Continuous fun p : V' => (Fin.init p.1.1.1 : Fin (m + 1) → ℂ) :=
    continuous_pi fun j => (continuous_apply j.castSucc).comp
      (continuous_subtypeVal.comp (continuous_fst.comp continuous_subtypeVal))
  let r₀ : C(V', borelApproximation Y m) :=
    ⟨fun p => TauCeti.BalancedProduct.mk ℂˣ (⟨Fin.init p.1.1.1, hv p⟩ : 𝔼[m]) p.1.2,
      hqm.continuous.comp (Continuous.prodMk (Continuous.subtype_mk hinit _)
        (continuous_snd.comp continuous_subtypeVal))⟩
  have hfr : Function.FactorsThrough r₀ Qc := by
    intro a b h
    obtain ⟨t, h₁, h₂⟩ := horb a b h
    refine Quotient.sound ⟨t, Prod.ext (Subtype.ext (funext fun j => ?_)) h₂⟩
    exact congrFun (congrArg Subtype.val h₁) j.castSucc
  let r : C(V, borelApproximation Y m) := hQc.lift r₀ hfr
  have hrQ : ∀ p, r (Qc p) = r₀ p := fun p => DFunLike.congr_fun (hQc.lift_comp r₀ hfr) p
  -- The straight-line homotopy scaling the last coordinate.
  let sv : unitInterval × V' → 𝔼[m + 1] := fun a =>
    ⟨Fin.snoc (α := fun _ => ℂ) (Fin.init a.2.1.1.1)
      (((a.1 : ℝ) : ℂ) * a.2.1.1.1 (Fin.last _)), by
      change Fin.snoc (α := fun _ => ℂ) _ _ ≠ 0
      intro h
      exact hv a.2 (funext fun j => by simpa using congrFun h j.castSucc)⟩
  have hsvl : ∀ a, (sv a).1 (Fin.last _) = ((a.1 : ℝ) : ℂ) * a.2.1.1.1 (Fin.last _) :=
    fun a => Fin.snoc_last (α := fun _ => ℂ) _ _
  have hsvc : ∀ a (j : Fin (m + 1)), (sv a).1 j.castSucc = a.2.1.1.1 j.castSucc :=
    fun a j => Fin.snoc_castSucc (α := fun _ => ℂ) _ _ j
  have hval : Continuous fun a : unitInterval × V' => a.2.1.1.1 :=
    continuous_subtypeVal.comp (continuous_fst.comp (continuous_subtypeVal.comp continuous_snd))
  have hsv : Continuous sv := by
    refine Topology.IsInducing.subtypeVal.continuous_iff.2 (continuous_pi fun i => ?_)
    refine Fin.lastCases ?_ (fun j => ?_) i
    · change Continuous fun a => (sv a).1 (Fin.last _)
      rw [funext hsvl]
      exact (Complex.continuous_ofReal.comp (continuous_subtypeVal.comp continuous_fst)).mul
        ((continuous_apply _).comp hval)
    · change Continuous fun a => (sv a).1 j.castSucc
      rw [funext fun a => hsvc a j]
      exact (continuous_apply j.castSucc).comp hval
  have hKmem : ∀ a : unitInterval × V', q (sv a, a.2.1.2) ∈ V := by
    intro a
    show (TauCeti.BalancedProduct.mk ℂˣ (sv a) a.2.1.2 : borelApproximation Y (m + 1)) ∈
      borelHeadSet Y m
    apply (mem_borelHeadSet_mk_iff Y (sv a) a.2.1.2).2
    rw [show (Fin.init (sv a).1 : Fin (m + 1) → ℂ) = Fin.init a.2.1.1.1 from
      Fin.init_snoc _ _]
    exact hv a.2
  have hKc : Continuous fun a : unitInterval × V' => q (sv a, a.2.1.2) :=
    hq.continuous.comp (hsv.prodMk
      (continuous_snd.comp (continuous_subtypeVal.comp continuous_snd)))
  let K₀ : C(unitInterval × V', V) :=
    ⟨fun a => ⟨q (sv a, a.2.1.2), hKmem a⟩, hKc.subtype_mk hKmem⟩
  let QI : C(unitInterval × V', unitInterval × V) := (ContinuousMap.id _).prodMap Qc
  have hQI : Topology.IsQuotientMap QI := (IsOpenQuotientMap.id.prodMap hQ).isQuotientMap
  have hfK : Function.FactorsThrough K₀ QI := by
    rintro ⟨s, a⟩ ⟨s', b⟩ h
    have hs : s = s' := congrArg Prod.fst h
    have hab : Qc a = Qc b := congrArg Prod.snd h
    subst hs
    obtain ⟨t, h₁, h₂⟩ := horb a b hab
    have hsmul : ∀ i, (t : ℂ) * b.1.1.1 i = a.1.1.1 i :=
      fun i => congrFun (congrArg Subtype.val h₁) i
    refine Subtype.ext (Quotient.sound ⟨t, Prod.ext (Subtype.ext (funext fun i => ?_)) h₂⟩)
    refine Fin.lastCases ?_ (fun j => ?_) i
    · change (t : ℂ) * (sv (s, b)).1 (Fin.last _) = (sv (s, a)).1 (Fin.last _)
      rw [hsvl, hsvl, ← hsmul]
      ring
    · change (t : ℂ) * (sv (s, b)).1 j.castSucc = (sv (s, a)).1 j.castSucc
      rw [hsvc, hsvc]
      exact hsmul j.castSucc
  let H : C(unitInterval × V, V) := hQI.lift K₀ hfK
  have hHQ : ∀ s p, H (s, Qc p) = K₀ (s, p) :=
    fun s p => DFunLike.congr_fun (hQI.lift_comp K₀ hfK) (s, p)
  -- The inclusion, with image in `V`.
  let inc : C(borelApproximation Y m, borelApproximation Y (m + 1)) :=
    (finiteModelInclusion Y m (m + 1) (Nat.le_succ m)).hom
  have hpad : ∀ v : 𝔼[m], (Fin.init (padNonzero (Nat.le_succ m) v).1 : Fin (m + 1) → ℂ) = v.1 :=
    fun v => funext fun j => (padNonzero_apply _ v _).trans (dite_eq_left j.isLt)
  have hinc : ∀ x, inc x ∈ V := by
    intro x
    obtain ⟨⟨v, y⟩, rfl⟩ := Quotient.exists_rep
      (show TauCeti.BalancedProduct ℂˣ 𝔼[m] Y from x)
    change (finiteModelInclusion Y m (m + 1) (Nat.le_succ m)).hom
      (TauCeti.BalancedProduct.mk ℂˣ v y) ∈ V
    rw [finiteModelInclusion_mk Y m (m + 1) (Nat.le_succ m) v y]
    apply (mem_borelHeadSet_mk_iff Y (padNonzero (Nat.le_succ m) v) y).2
    rw [hpad]
    exact v.2
  let i : C(borelApproximation Y m, V) :=
    ⟨fun x => ⟨inc x, hinc x⟩, inc.continuous.subtype_mk hinc⟩
  have hri : r.comp i = ContinuousMap.id _ := by
    ext x
    obtain ⟨⟨v, y⟩, rfl⟩ := Quotient.exists_rep
      (show TauCeti.BalancedProduct ℂˣ 𝔼[m] Y from x)
    have hm : ((padNonzero (Nat.le_succ m) v, y) : 𝔼[m + 1] × Y) ∈ V' := by
      apply (mem_borelHeadSet_mk_iff Y (padNonzero (Nat.le_succ m) v) y).2
      rw [hpad]
      exact v.2
    have hi : i (TauCeti.BalancedProduct.mk ℂˣ v y) = Qc ⟨(padNonzero (Nat.le_succ m) v, y), hm⟩ :=
      Subtype.ext (finiteModelInclusion_mk Y m (m + 1) (Nat.le_succ m) v y)
    change r (i (TauCeti.BalancedProduct.mk ℂˣ v y)) = TauCeti.BalancedProduct.mk ℂˣ v y
    rw [hi, hrQ]
    exact congrArg (fun u : 𝔼[m] => (TauCeti.BalancedProduct.mk ℂˣ u y :
      TauCeti.BalancedProduct ℂˣ 𝔼[m] Y)) (Subtype.ext (hpad v))
  have hzero : ∀ x, H (0, x) = (i.comp r) x := by
    intro x
    obtain ⟨p, rfl⟩ := hQ.surjective x
    change H (0, Qc p) = i (r (Qc p))
    rw [hHQ, hrQ]
    refine Subtype.ext ?_
    refine Eq.trans ?_ (finiteModelInclusion_mk Y m (m + 1) (Nat.le_succ m)
      (⟨Fin.init p.1.1.1, hv p⟩ : 𝔼[m]) p.1.2).symm
    refine congrArg (fun u : 𝔼[m + 1] => (TauCeti.BalancedProduct.mk ℂˣ u p.1.2 :
      TauCeti.BalancedProduct ℂˣ 𝔼[m + 1] Y)) (Subtype.ext (funext fun l => ?_))
    refine Fin.lastCases ?_ (fun j => ?_) l
    · rw [hsvl]
      have hp : (padNonzero (Nat.le_succ m) (⟨Fin.init p.1.1.1, hv p⟩ : 𝔼[m])).1
          (Fin.last _) = 0 := by rw [padNonzero_apply]; simp
      change _ = (padNonzero (Nat.le_succ m) (⟨Fin.init p.1.1.1, hv p⟩ : 𝔼[m])).1 (Fin.last _)
      rw [hp]
      simp
    · rw [hsvc]
      exact (congrFun (hpad (⟨Fin.init p.1.1.1, hv p⟩ : 𝔼[m])) j).symm
  have hone : ∀ x, H (1, x) = (ContinuousMap.id _ : C(V, V)) x := by
    intro x
    obtain ⟨p, rfl⟩ := hQ.surjective x
    change H (1, Qc p) = Qc p
    rw [hHQ]
    refine Subtype.ext ?_
    refine congrArg (fun u : 𝔼[m + 1] => (TauCeti.BalancedProduct.mk ℂˣ u p.1.2 :
      TauCeti.BalancedProduct ℂˣ 𝔼[m + 1] Y)) (Subtype.ext (funext fun l => ?_))
    refine Fin.lastCases ?_ (fun j => ?_) l
    · rw [hsvl]
      simp
    · rw [hsvc]
  have hHt : (i.comp r).Homotopic (ContinuousMap.id _) :=
    ⟨{ toContinuousMap := H, map_zero_left := hzero, map_one_left := hone }⟩
  have hL : (r.comp i).Homotopic (ContinuousMap.id _) := by
    rw [hri]
  exact ⟨{ toFun := i, invFun := r, left_inv := hL, right_inv := hHt }, fun x => rfl⟩

theorem finiteModelInclusion_succ_isIso {R : Type w} [CommRing R] (M : ModuleCat.{w} R)
    (Y : Type w) [TopologicalSpace Y] [MulAction ℂˣ Y] [ContinuousSMul ℂˣ Y]
    (m d : ℕ) (hd : d ≤ m) :
    IsIso (TopCat.singularCohomologyMap (R := ModuleCat.of R R) (k := R) (M := M)
      (finiteModelInclusion Y m (m + 1) (Nat.le_succ m)) d) := by
  have hU : IsOpen (Set.range (borelChart Y m)) := (isOpenEmbedding_borelChart Y m).isOpen_range
  have hV := isOpen_borelHeadSet Y m
  have hUV : Set.range (borelChart Y m) ∪ borelHeadSet Y m = Set.univ := by
    refine Set.eq_univ_of_forall fun x => ?_
    obtain ⟨⟨v, y⟩, rfl⟩ := Quotient.exists_rep
      (show TauCeti.BalancedProduct ℂˣ 𝔼[m + 1] Y from x)
    by_cases h : v.1 (Fin.last _) = 0
    · right
      apply (mem_borelHeadSet_mk_iff Y v y).2
      intro h0
      apply v.2
      funext i
      exact Fin.lastCases h (fun j => congrFun h0 j) i
    · left
      exact ⟨_, (mk_eq_borelChart_borelChartInv Y (v, y) h).symm⟩
  have hconn := (isNConnected_borelChart_inter Y m).mono (show d + 1 ≤ 2 * m + 1 by omega)
  have h1 := isIso_singularCohomologyMap_subtypeVal_of_openCover M hU hV hUV d hconn
  obtain ⟨e, he⟩ := exists_homotopyEquiv_borelHeadSet Y m
  have h2 := e.isIso_singularCohomologyMap (ModuleCat.of R R) R M d
  have hfac : finiteModelInclusion Y m (m + 1) (Nat.le_succ m) =
      TopCat.ofHom e.toFun ≫ TopCat.ofHom (ContinuousMap.subtypeVal (borelHeadSet Y m)) := by
    ext x
    exact (he x).symm
  rw [hfac, TopCat.singularCohomologyMap_comp]
  exact @IsIso.comp_isIso _ _ _ _ _ _ _ h1 h2

end StabilityHelpers


end HodgeAtoms
