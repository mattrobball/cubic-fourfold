module

public meta import HodgeAtoms.Blueprint.Attr
public import Hironaka.Scheme.Resolution.Defs
public import TauCeti.AlgebraicGeometry.BaseChangeSection
public import TauCeti.AlgebraicGeometry.Curves.StableReduction.NodalReduction
public import TauCeti.AlgebraicGeometry.Curves.StableReduction.Model.Sections
import TauCeti.AlgebraicGeometry.Curves.StableReduction.Model.Normalization
import Mathlib.AlgebraicGeometry.Normalization
import Hironaka.Algebra.RegularSmooth.SmoothAt
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.stable_reduction_existence.tame_nodal_domination.eisenstein
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.stable_reduction_existence.tame_nodal_domination.monomial_chart
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.stable_reduction_existence.tame_nodal_domination.base_change_model
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.stable_reduction_existence.tame_nodal_domination.nodality
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.stable_reduction_existence.tame_nodal_domination.sections

public section

open AlgebraicGeometry CategoryTheory Limits

universe u

namespace HodgeAtoms.Stack

/-- Let `R` be a discrete valuation ring containing `ℚ` with fraction field `K`, and let `M` be a
flat, finitely presented, proper model of a smooth relative curve `C` over `K`. Suppose the
support of the special fibre is a simple normal crossings divisor and the sections extending
the marked `K`-points have pairwise disjoint images. After a finite extension of DVRs `R → R'`
with fraction fields `K'/K` finite separable, the normalization of `M ×_R R'` is a proper,
flat, finitely presented, at-worst-nodal model `N` of `C ×_K K'`, of relative dimension one,
and maps to `M` over `Spec R' ⟶ Spec R` inducing the generic-fibre projection. The sections
extending the base-changed markings have pairwise disjoint images in the relative smooth
locus. Romagny, *Models of Curves*, §3.2, Theorem 3.2.1 gives the local normalization
calculation over a complete DVR with algebraically closed residue field. For a DVR containing
`ℚ`, strict henselization and completion reduce the local calculation to that setting.
Normalization commutes with local strict henselization (Stacks Project, Tag 081J) and with
completion for models of geometrically normal generic fibres (Tag 0C2T); nodality follows
from the geometric-fibre criterion (Tag 0C58). -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.stable_reduction_existence.tame_nodal_domination"]
theorem tame_nodalDomination {R K : Type u} [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] [Algebra ℚ R] [Field K] [Algebra R K] [IsFractionRing R K]
    {C : Scheme.{u}} {toK : C ⟶ Spec (.of K)} [SmoothOfRelativeDimension 1 toK]
    (M : TauCeti.Model R K C toK) [M.IsProper]
    (hsnc : Scheme.IsSncDivisor (Set.range (TauCeti.specialFiberι R M.toBase)))
    {s : ℕ} (p : Fin s → (Spec (.of K) ⟶ C)) (hp : ∀ i, p i ≫ toK = 𝟙 _)
    (hdisj : Pairwise fun i j ↦ Disjoint (Set.range (M.extendSection (p i) (hp i)))
      (Set.range (M.extendSection (p j) (hp j)))) :
    ∃ E : TauCeti.FiniteDVRExtension R K,
      let k := Spec.map (CommRingCat.ofHom (algebraMap K E.extensionField))
      let r := Spec.map (CommRingCat.ofHom (algebraMap R E.localRing))
      let p' (i : Fin s) : Spec (.of E.extensionField) ⟶ pullback toK k :=
        TauCeti.AlgebraicGeometry.baseChangeSection toK (p i) (hp i) (Over.mk k) ≫
          (pullbackSymmetry k toK).hom
      let hp' (i : Fin s) : p' i ≫ pullback.snd toK k = 𝟙 _ := by
        simpa [p', Category.assoc] using
          TauCeti.AlgebraicGeometry.baseChangeSection_fst toK (p i) (hp i) (Over.mk k)
      ∃ (N : TauCeti.Model E.localRing E.extensionField (pullback toK k) (pullback.snd toK k))
        (_ : N.IsProper),
        TauCeti.AlgebraicGeometry.AtWorstNodalOfRelativeDimensionOne N.toBase ∧
        ∃ h : N.total ⟶ M.total, h ≫ M.toBase = N.toBase ≫ r ∧
          N.genericι ≫ h = pullback.fst toK k ≫ M.genericι ∧
          (∀ i, Set.range (N.extendSection (p' i) (hp' i)) ⊆ N.toBase.smoothLocus) ∧
          Pairwise (fun i j ↦ Disjoint (Set.range (N.extendSection (p' i) (hp' i)))
            (Set.range (N.extendSection (p' j) (hp' j)))) := by
  classical
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible R
  haveI hmreg : ∀ x : M.total, IsRegularLocalRing (M.total.presheaf.stalk x) := by
    obtain ⟨F, hF, -⟩ := hsnc
    intro x
    obtain ⟨n, z, ⟨hspan, hdim⟩, -⟩ := hF.2 x
    haveI := M.isNoetherian_total
    haveI : IsNoetherianRing (M.total.presheaf.stalk x) := inferInstance
    refine ⟨le_antisymm ?_ ?_⟩
    · have h1 : ((Ideal.span (Set.range z)).spanFinrank : ℕ∞) ≤ (Set.range z).encard :=
        Submodule.spanFinrank_span_le_encard _
      have h2 : (Set.range z).encard ≤ n := by
        rw [← Set.image_univ]
        exact (Set.encard_image_le _ _).trans_eq (by simp)
      have hle : (Ideal.span (Set.range z)).spanFinrank ≤ n := by exact_mod_cast h1.trans h2
      rw [← hspan, ← hdim]
      exact_mod_cast hle
    · rw [← IsLocalRing.maximalIdeal_height_eq_ringKrullDim]
      exact_mod_cast Ideal.height_le_spanFinrank _
        ((inferInstance : (IsLocalRing.maximalIdeal (M.total.presheaf.stalk x)).IsMaximal).ne_top)
  have hchart : ∀ (x : M.total) (hx : M.toBase x = IsLocalRing.closedPoint R),
      ∃ (a b : ℕ) (U : Scheme.{u}) (φ : U ⟶ M.total)
        (ψ : U ⟶ Spec (.of (MvPolynomial (Fin 2) R ⧸ Ideal.span
          {(MvPolynomial.X 0) ^ a * (MvPolynomial.X 1) ^ b - MvPolynomial.C π}))),
        0 < a ∧ Etale φ ∧ Etale ψ ∧
          φ ≫ M.toBase = ψ ≫ Spec.map (CommRingCat.ofHom (algebraMap R _)) ∧
          x ∈ Set.range φ :=
    fun x hx ↦ monomial_chart M hsnc hπ x hx
  choose a b U φ ψ ha hφet hψet hcompat hxrange using hchart
  set F : Set M.total := M.toBase ⁻¹' {IsLocalRing.closedPoint R} with hFdef
  have hFcompact : IsCompact F := by
    haveI := M.isNoetherian_total
    exact TopologicalSpace.NoetherianSpace.isCompact F
  obtain ⟨t, ht⟩ := hFcompact.elim_finite_subcover
    (fun x : {x : M.total // M.toBase x = IsLocalRing.closedPoint R} ↦
      Set.range (φ x.1 x.2))
    (fun x ↦ by
      haveI := hφet x.1 x.2
      rw [← Set.image_univ]
      exact Scheme.Hom.isOpenMap _ _ isOpen_univ)
    (fun y hy ↦ Set.mem_iUnion.mpr ⟨⟨y, hy⟩, hxrange y hy⟩)
  set e : ℕ := (∏ x ∈ t, a x.1 x.2) *
    ∏ x ∈ t.filter (fun x ↦ b x.1 x.2 ≠ 0), b x.1 x.2 with hedef
  have he0 : 0 < e := by
    rw [hedef]
    exact Nat.mul_pos (Finset.prod_pos fun x _ ↦ ha x.1 x.2)
      (Finset.prod_pos fun x hx ↦ Nat.pos_of_ne_zero (Finset.mem_filter.mp hx).2)
  have hae_of : ∀ x ∈ t, a x.1 x.2 ∣ e := fun x hx ↦
    dvd_mul_of_dvd_left (Finset.dvd_prod_of_mem _ hx) _
  have hbe_of : ∀ x ∈ t, b x.1 x.2 = 0 ∨ b x.1 x.2 ∣ e := by
    intro x hx
    by_cases hb : b x.1 x.2 = 0
    · exact Or.inl hb
    · right
      rw [hedef]
      exact dvd_mul_of_dvd_right
        (Finset.dvd_prod_of_mem _ (Finset.mem_filter.mpr ⟨hx, hb⟩)) _
  obtain ⟨E, ρ, hρpow, hρirr⟩ := exists_finiteDVRExtension_pow_eq (K := K) hπ he0
  obtain ⟨M', q, hM'proper, hq, hgen⟩ := exists_model_baseChange_proper M E
  haveI := hM'proper
  have hnodal : TauCeti.AlgebraicGeometry.AtWorstNodalOfRelativeDimensionOne
      M'.normalization.toBase :=
    atWorstNodal_normalization_of_charts M hπ E he0 hρpow hρirr M' q hq
      (ι := {x // x ∈ t})
      (fun x ↦ a x.1.1 x.1.2) (fun x ↦ b x.1.1 x.1.2) (fun x ↦ U x.1.1 x.1.2)
      (fun x ↦ φ x.1.1 x.1.2) (fun x ↦ ψ x.1.1 x.1.2)
      (fun x ↦ ha x.1.1 x.1.2) (fun x ↦ hφet x.1.1 x.1.2) (fun x ↦ hψet x.1.1 x.1.2)
      (fun x ↦ hcompat x.1.1 x.1.2)
      (fun y hy ↦ by
        obtain ⟨a, hamem, hmem⟩ := Set.mem_iUnion₂.mp (ht hy)
        exact ⟨⟨a, hamem⟩, hmem⟩)
      (fun x ↦ hae_of x.1 x.2)
      (fun x ↦ hbe_of x.1 x.2)
  haveI hNproper : M'.normalization.IsProper :=
    TauCeti.Model.isProper_normalization (M := M')
  obtain ⟨hsmooth_all, hdisj'⟩ :=
    extendSection_normalization_smooth_and_disjoint M p hp hdisj hmreg E M' q hq hgen
  refine ⟨E, M'.normalization, hNproper, hnodal, M'.normalizationHom.hom ≫ q, ?_, ?_,
    hsmooth_all, hdisj'⟩
  · show (M'.normalizationHom.hom ≫ q) ≫ M.toBase =
      M'.normalization.toBase ≫
        Spec.map (CommRingCat.ofHom (algebraMap R E.localRing))
    calc (M'.normalizationHom.hom ≫ q) ≫ M.toBase
        = M'.normalizationHom.hom ≫ (q ≫ M.toBase) := Category.assoc _ _ _
      _ = M'.normalizationHom.hom ≫ (M'.toBase ≫
            Spec.map (CommRingCat.ofHom (algebraMap R E.localRing))) := by rw [hq.w]
      _ = (M'.normalizationHom.hom ≫ M'.toBase) ≫
            Spec.map (CommRingCat.ofHom (algebraMap R E.localRing)) := (Category.assoc _ _ _).symm
      _ = M'.normalization.toBase ≫
            Spec.map (CommRingCat.ofHom (algebraMap R E.localRing)) := by
            rw [TauCeti.Model.normalizationHom_hom, TauCeti.Model.normalization_toBase]
  · show M'.normalization.genericι ≫ (M'.normalizationHom.hom ≫ q) =
      pullback.fst toK (Spec.map (CommRingCat.ofHom (algebraMap K E.extensionField))) ≫
        M.genericι
    rw [TauCeti.Model.genericι_normalization M',
      TauCeti.Model.normalizationHom_hom,
      Scheme.Hom.toNormalization_fromNormalization_assoc]
    exact hgen

end HodgeAtoms.Stack
