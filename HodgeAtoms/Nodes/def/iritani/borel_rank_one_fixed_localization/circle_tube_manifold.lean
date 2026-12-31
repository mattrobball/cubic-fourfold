module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Topology.UnitInterval
public import TauCeti.Geometry.Manifold.TubularNeighborhood.Riemannian.Equivariant
import TauCeti.Geometry.Manifold.Riemannian.Invariant
import TauCeti.Geometry.Manifold.Riemannian.Isometry.FixedPoints.Submanifold
import TauCeti.Geometry.Manifold.Riemannian.Isometry.FixedPoints.Components
import TauCeti.Topology.VectorBundle.Smul
import TauCeti.Topology.Algebra.ConstMulAction
import HodgeAtoms.Nodes.«def».iritani.borel_rank_one_fixed_localization.circle_tube_glue

public section

open Set Topology Bundle Manifold MulAction
open scoped ContDiff Manifold

namespace HodgeAtoms

set_option quotPrecheck false

/-- `Tube[K, N, S, O]`: an open `V` with `S ⊆ V ⊆ O`, invariant under `K`, and an equivariant
deformation retraction of `V` onto `S` which fixes `S`. -/
local notation "Tube[" K ", " N ", " S ", " O "]" =>
  ∃ (V : Set N) (h : unitInterval × N → N), IsOpen V ∧ V ⊆ O ∧ S ⊆ V ∧
    ContinuousOn h (univ ×ˢ V) ∧ (∀ t : K, ∀ y ∈ V, t • y ∈ V) ∧
    (∀ s, ∀ y ∈ V, h (s, y) ∈ V) ∧ (∀ y ∈ V, h (0, y) = y) ∧ (∀ y ∈ V, h (1, y) ∈ S) ∧
    (∀ s, ∀ y ∈ S, h (s, y) = y) ∧ ∀ t : K, ∀ s, ∀ y ∈ V, h (s, t • y) = t • h (s, y)

section Isometry

variable {E V P H G M N : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [TopologicalSpace H] [TopologicalSpace G]
  {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ V G}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [TopologicalSpace N] [ChartedSpace G N] [IsManifold J ∞ N]
  [I.Boundaryless] [J.Boundaryless] [T2Space N] [SecondCountableTopology N]
  [RiemannianBundle (fun y : N ↦ TangentSpace J y)]
  [IsContMDiffRiemannianBundle J ∞ V (fun y : N ↦ TangentSpace J y)]
  {K : Type*} [Group K] [MulAction K N] [ContMDiffConstSMul J ∞ K N]

/-- The normal disc bundle of a submanifold of fixed points of isometries retracts onto its zero
section by scaling, which commutes with the action. -/
private theorem equivariantNeighborhoodRetraction_range [Nonempty M]
    (f : TauCeti.SmoothEmbedding I J ∞ M N) (hf : ∀ (k : K) (x : M), k • f x = f x)
    (hK : ∀ (k : K) (y : N) (u w : TangentSpace J y),
      inner ℝ (mfderiv J J (k • ·) y u) (mfderiv J J (k • ·) y w) = inner ℝ u w)
    {O : Set N} (hO : IsOpen O) (hfO : range f ⊆ O) :
    Tube[K, N, range f, O] := by
  let P := EuclideanSpace ℝ (Fin (Module.finrank ℝ V - Module.finrank ℝ E))
  have hdim : Module.finrank ℝ P = Module.finrank ℝ V - Module.finrank ℝ E :=
    finrank_euclideanSpace_fin
  let hn : (∞ : ℕ∞ω) ≠ 0 := by simp
  let := f.normalSpaceFiberBundle hn hdim
  have := f.normalSpaceVectorBundle hn hdim
  let ν : M → Type _ := fun x ↦ f.isImmersion.NormalSpace x hn
  let : RiemannianBundle ν := ⟨f.normalRiemannianMetric hn⟩
  let : ∀ x, NormedAddCommGroup (ν x) := fun x ↦ inferInstance
  obtain ⟨Φ, r, hΦ, hr, hsource, htarget, hsrc, htgt, hequiv, hsymm⟩ :=
    f.exists_partialDiffeomorph_normalExp_fixedNormalRepresentation hf hK hdim hO hfO
  have hscale (s : unitInterval) (p : TotalSpace P ν) (hp : p ∈ Φ.source) :
      TotalSpace.mk' P (E := ν) p.proj ((1 - (s : ℝ)) • p.snd) ∈ Φ.source := by
    rw [hsource] at hp ⊢
    change ‖p.snd‖ < r p.proj at hp
    change ‖(1 - (s : ℝ)) • p.snd‖ < r p.proj
    refine lt_of_le_of_lt ?_ hp
    rw [norm_smul, Real.norm_of_nonneg (sub_nonneg.2 s.2.2)]
    exact mul_le_of_le_one_left (norm_nonneg _) (by linarith [s.2.1])
  have hzero (x : M) : zeroSection P ν x ∈ Φ.source ∧ Φ (zeroSection P ν x) = f x := by
    refine ⟨?_, ?_⟩
    · rw [hsource]
      exact (norm_zero (E := ν x)).trans_lt (hr x)
    · rw [hΦ]
      exact f.normalExp_zeroSection hn x
  have hsymmsrc {y : N} (hy : y ∈ Φ.target) : Φ.symm y ∈ Φ.source := Φ.map_target hy
  have hinv {y : N} (hy : y ∈ Φ.target) : Φ (Φ.symm y) = y := Φ.right_inv hy
  have hsymm0 (x : M) : Φ.symm (f x) = zeroSection P ν x := by
    rw [← (hzero x).2]
    exact Φ.left_inv (hzero x).1
  have hftgt (x : M) : f x ∈ Φ.target := (hzero x).2 ▸ Φ.map_source (hzero x).1
  refine ⟨Φ.target, fun p => Φ (TotalSpace.mk' P (E := ν) (Φ.symm p.2).proj
      ((1 - (p.1 : ℝ)) • (Φ.symm p.2).snd)), Φ.open_target, htarget, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro _ ⟨x, rfl⟩
    exact hftgt x
  · have hc1 : ContinuousOn (fun p : unitInterval × N => TotalSpace.mk' P (E := ν) (Φ.symm p.2).proj
        ((1 - (p.1 : ℝ)) • (Φ.symm p.2).snd)) (univ ×ˢ Φ.target) := by
      rw [continuousOn_iff_continuous_domRestrict]
      have hs : Continuous fun q : (univ ×ˢ Φ.target : Set (unitInterval × N)) =>
          Φ.symm q.val.2 :=
        Φ.contMDiffOn_invFun.continuousOn.comp_continuous
          (continuous_snd.comp continuous_subtypeVal) fun q => q.2.2
      have hr' : Continuous fun q : (univ ×ˢ Φ.target : Set (unitInterval × N)) =>
          (1 - (q.val.1 : ℝ)) :=
        continuous_const.sub (continuous_subtypeVal.comp
          (continuous_fst.comp continuous_subtypeVal))
      exact hr'.smul_totalSpace hs
    exact Φ.contMDiffOn_toFun.continuousOn.comp hc1 fun p hp => hscale _ _ (hsymmsrc hp.2)
  · exact fun t y hy => (htgt t y).2 hy
  · exact fun s y hy => Φ.map_source (hscale s _ (hsymmsrc hy))
  · intro y hy
    have h1 : ((1 : ℝ) - ((0 : unitInterval) : ℝ)) • (Φ.symm y).snd = (Φ.symm y).snd := by
      rw [Set.Icc.coe_zero, sub_zero, one_smul]
    change Φ (TotalSpace.mk' P (E := ν) (Φ.symm y).proj _) = y
    rw [h1]
    exact hinv hy
  · intro y hy
    have h1 : ((1 : ℝ) - ((1 : unitInterval) : ℝ)) • (Φ.symm y).snd = 0 := by
      rw [Set.Icc.coe_one, sub_self, zero_smul]
    change Φ (TotalSpace.mk' P (E := ν) (Φ.symm y).proj _) ∈ range f
    rw [h1]
    exact ⟨_, ((hzero _).2).symm⟩
  · rintro s _ ⟨x, rfl⟩
    change Φ (TotalSpace.mk' P (E := ν) (Φ.symm (f x)).proj ((1 - (s : ℝ)) • (Φ.symm (f x)).snd)) = f x
    rw [hsymm0]
    change Φ (TotalSpace.mk' P (E := ν) x ((1 - (s : ℝ)) • (0 : ν x))) = f x
    rw [smul_zero]
    exact (hzero x).2
  · intro t s y hy
    change Φ (TotalSpace.mk' P (E := ν) (Φ.symm (t • y)).proj ((1 - (s : ℝ)) • (Φ.symm (t • y)).snd)) =
      t • Φ (TotalSpace.mk' P (E := ν) (Φ.symm y).proj ((1 - (s : ℝ)) • (Φ.symm y).snd))
    rw [hsymm t y hy, ← hequiv]
    refine congrArg Φ (congrArg (TotalSpace.mk' P (E := ν) (Φ.symm y).proj) ?_)
    exact (map_smul _ _ _).symm

end Isometry

variable {E H M EK HK K : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [CompactSpace M]
  [SecondCountableTopology M]
  [NormedAddCommGroup EK] [NormedSpace ℝ EK] [TopologicalSpace HK]
  {IK : ModelWithCorners ℝ EK HK} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
  [CompactSpace K] [T2Space K] [ChartedSpace HK K] [IsManifold IK ∞ K]
  [MulAction K M] [ContMDiffSMul IK I ∞ K M]

variable (I IK) in
include I IK in
/-- The fixed set of a smooth action of a compact Lie group on a compact manifold has an invariant
open neighborhood which deformation retracts onto it equivariantly. -/
theorem equivariantNeighborhoodRetraction_fixedPoints :
    Tube[K, M, fixedPoints K M, (univ : Set M)] := by
  have : ContMDiffConstSMul I ∞ K M := ContMDiffSMul.contMDiffConstSMul IK
  refine TauCeti.of_forall_riemannianBundle_inner_mfderiv (I := I) (M := M) IK K fun hK ↦ ?_
  let Fix := fixedPoints K M
  have : ContinuousConstSMul K M :=
    ⟨fun k => (ContMDiffConstSMul.contMDiff_const_smul (I := I) (n := ∞) k).continuous⟩
  have hFix : IsCompact Fix := (TauCeti.isClosed_fixedPoints_of_continuousConstSMul).isCompact
  let ι := {C : Set M // ∃ p ∈ Fix, C = connectedComponentIn Fix p}
  have hopen (p : M) (hp : p ∈ Fix) :
      IsOpen ((↑) ⁻¹' connectedComponentIn Fix p : Set Fix) :=
    TauCeti.isOpen_preimage_val_connectedComponentIn_fixedPoints hK hp
  have hdis : Pairwise fun i j : ι => Disjoint i.val j.val := by
    rintro ⟨_, p, hp, rfl⟩ ⟨_, q, hq, rfl⟩ hne
    refine disjoint_left.2 fun y hy hy' => hne (Subtype.ext ?_)
    exact (connectedComponentIn_eq hy).trans (connectedComponentIn_eq hy').symm
  have hfin : Finite ι := by
    have : CompactSpace Fix := isCompact_iff_compactSpace.1 hFix
    obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover
      (fun p : Fix => ((↑) ⁻¹' connectedComponentIn Fix p.val : Set Fix))
      (fun p => hopen p.val p.2)
      (by
        intro p _
        refine mem_iUnion.2 ⟨p, ?_⟩
        exact mem_connectedComponentIn p.2)
    have hsurj : ∀ i : ι, ∃ q : t, i.val = connectedComponentIn Fix q.val.val := by
      rintro ⟨_, p, hp, rfl⟩
      obtain ⟨q, hq, hpq⟩ := mem_iUnion₂.1 (ht (mem_univ (⟨p, hp⟩ : Fix)))
      exact ⟨⟨q, hq⟩, (connectedComponentIn_eq hpq).symm⟩
    choose q hq using hsurj
    exact Finite.of_injective q fun i j hij => Subtype.ext ((hq i).trans (hij ▸ (hq j).symm))
  have hcomp (i : ι) : IsCompact i.val := by
    obtain ⟨_, p, hp, rfl⟩ := i
    have h1 : IsClosed (connectedComponentIn Fix p) := by
      rw [connectedComponentIn_eq_image hp]
      exact hFix.isClosed.isClosedEmbedding_subtypeVal.isClosedMap _ isClosed_connectedComponent
    exact h1.isCompact
  obtain ⟨O, hO, hCO, hOd⟩ := exists_pairwise_disjoint_opens_of_isCompact
    (fun i : ι => i.val) hcomp hdis
  have hT1 (p : M) (hp : p ∈ Fix) (O' : Set M) (hO' : IsOpen O')
      (hC : connectedComponentIn Fix p ⊆ O') : Tube[K, M, connectedComponentIn Fix p, O'] := by
    let L : Submodule ℝ E := TauCeti.fixedTangentSubspace I K p
    obtain ⟨Ch, hman, hemb, -⟩ :=
      TauCeti.exists_isSmoothEmbedding_connectedComponentIn_fixedPoints hK hp (L := L) rfl
    let f : TauCeti.SmoothEmbedding 𝓘(ℝ, L) I ∞ (connectedComponentIn Fix p) M :=
      ⟨⟨Subtype.val, hemb.contMDiff⟩, hemb⟩
    have hrange : range f = connectedComponentIn Fix p := Subtype.range_val
    have : Nonempty (connectedComponentIn Fix p) := ⟨⟨p, mem_connectedComponentIn hp⟩⟩
    have h1 := equivariantNeighborhoodRetraction_range (K := K) f
      (fun k x => connectedComponentIn_subset _ _ x.2 k) hK hO' (hrange.trans_subset hC)
    rwa [hrange] at h1
  have hT (i : ι) : Tube[K, M, i.val, O i] := by
    obtain ⟨p, hp, hip⟩ := i.2
    have h1 := hT1 p hp (O i) (hO i) (hip ▸ hCO i)
    rwa [← hip] at h1
  obtain ⟨V, h, hVo, -, hSV, hrest⟩ := equivariantNeighborhoodRetraction_iUnion _ O hOd hT
  have hU : (⋃ i : ι, i.val) = Fix := by
    refine subset_antisymm (iUnion_subset ?_) fun p hp =>
      mem_iUnion.2 ⟨⟨_, p, hp, rfl⟩, mem_connectedComponentIn hp⟩
    rintro ⟨_, p, hp, rfl⟩
    exact connectedComponentIn_subset _ _
  rw [hU] at hSV hrest
  exact ⟨V, h, hVo, subset_univ _, hSV, hrest⟩

end HodgeAtoms
