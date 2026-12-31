module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.qstab2_expansion_uniqueness_pole_data
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.qstab2_expansion_uniqueness_relations
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.qstab2_expansion_uniqueness_mark_unique
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.qstab2_expansion_uniqueness_mark_relation
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.qstab2_expansion_uniqueness_mark_case
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.qstab2_expansion_uniqueness_pole_change
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.qstab2_expansion_uniqueness_pole_from_marking
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.qstab2_expansion_uniqueness_mark_contraction
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.qstab2_expansion_uniqueness_L1c_section
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.qstab2_expansion_uniqueness_step1
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.qstab2_part1_compat_uniqueness
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.qstab2_part1_basic_geometry_reindex
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.qstab2_expansion_uniqueness_pullback
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.forgotten_mark_fiber_contraction.api
public import HodgeAtoms.Nodes.def.stack_layer.genus_zero.pullback
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.qstab2_expansion_stable_helpers
public import StacksFrontier.Deformation.Examples.Geometric.SchemeMorphismSourceLift
public import Oka.Geometry.RingedSpace.Basic

public section

open CategoryTheory AlgebraicGeometry CategoryTheory.Limits TopologicalSpace Opposite Polynomial
open TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry

set_option quotPrecheck false in
local notation "res[" X ", " h "]" =>
  CommRingCat.Hom.hom ((X).presheaf.map (Quiver.Hom.op (homOfLE h)))

set_option quotPrecheck false in
local notation "pb[" f ", " V ", " T ", " e "]" =>
  CommRingCat.Hom.hom (Scheme.Hom.appLE f V T e)

namespace TauCeti.AlgebraicGeometry

/-- Reindex the markings of a prestable map along an equivalence of the marking indices. -/
abbrev PrestableMap.reindexMarkings {V S : Scheme.{u}} {q : V ⟶ S} {n : ℕ}
    (F : PrestableMap q n) (e : Fin n ≃ Fin n) :
    PrestableMap q n :=
  F.reindex e.toEmbedding

end TauCeti.AlgebraicGeometry

namespace HodgeAtoms

universe u

/-- If a forgotten-mark fibre contraction is contracted at a marking `a`, and the markings `a`
and `b` have the same image in the target of the contraction, then it is also contracted at
`b`. -/
theorem isForgottenMarkFiberContraction_of_marking_comp_eq
    {V S : Scheme.{u}} {q : V ⟶ S} {n m : ℕ}
    {F : PrestableMap q n} {G : PrestableMap q m}
    {a b : Fin n} (hab : a ≠ b)
    {r : F.curve.total ⟶ G.curve.total} {hr : r ≫ G.curve.toBase = F.curve.toBase}
    (hfib : IsForgottenMarkFiberContraction F G a r hr)
    (heq : F.curve.marking a ≫ r = F.curve.marking b ≫ r) :
    IsForgottenMarkFiberContraction F G b r hr := by
  rw [isForgottenMarkFiberContraction_iff] at hfib ⊢
  intro K _ _ t
  dsimp only
  let rt : (F.pullback t).curve.total ⟶ (G.pullback t).curve.total :=
    pullback.map F.curve.toBase t G.curve.toBase t r (𝟙 _) (𝟙 _)
      (by simpa using hr.symm) (by simp)
  have hmaps_fst :
      rt ≫ pullback.fst G.curve.toBase t =
        pullback.fst F.curve.toBase t ≫ r := by
    change pullback.map F.curve.toBase t G.curve.toBase t r (𝟙 _) (𝟙 _)
        (by simpa using hr.symm) (by simp) ≫ pullback.fst G.curve.toBase t =
      pullback.fst F.curve.toBase t ≫ r
    exact Limits.pullback.lift_fst _ _ _
  have hmaps_snd :
      rt ≫ pullback.snd G.curve.toBase t = pullback.snd F.curve.toBase t := by
    change pullback.map F.curve.toBase t G.curve.toBase t r (𝟙 _) (𝟙 _)
        (by simpa using hr.symm) (by simp) ≫ pullback.snd G.curve.toBase t =
      pullback.snd F.curve.toBase t
    exact Limits.pullback.lift_snd _ _ _
  have hrt_marks : ∀ c d : Fin n, F.curve.marking c ≫ r = F.curve.marking d ≫ r →
      (F.pullback t).curve.marking c ≫ rt =
        (F.pullback t).curve.marking d ≫ rt := by
    intro c d hcd
    apply Limits.pullback.hom_ext (f := G.curve.toBase) (g := t)
    · refine (Category.assoc ((F.pullback t).curve.marking c) rt
          (pullback.fst G.curve.toBase t)).trans ?_
      refine (congrArg (fun k => (F.pullback t).curve.marking c ≫ k) hmaps_fst).trans ?_
      refine (Category.assoc ((F.pullback t).curve.marking c)
          (pullback.fst F.curve.toBase t) r).symm.trans ?_
      refine (congrArg (fun k => k ≫ r)
        (PointedPrestableFamily.pullback_marking_fst (P := F.curve) t c)).trans ?_
      refine (Category.assoc t (F.curve.marking c) r).trans ?_
      refine (congrArg (fun k => t ≫ k) hcd).trans ?_
      refine (Category.assoc t (F.curve.marking d) r).symm.trans ?_
      refine (congrArg (fun k => k ≫ r)
        (PointedPrestableFamily.pullback_marking_fst (P := F.curve) t d).symm).trans ?_
      refine (Category.assoc ((F.pullback t).curve.marking d)
          (pullback.fst F.curve.toBase t) r).trans ?_
      exact ((Category.assoc ((F.pullback t).curve.marking d) rt
          (pullback.fst G.curve.toBase t)).trans
        (congrArg (fun k => (F.pullback t).curve.marking d ≫ k) hmaps_fst)).symm
    · refine (Category.assoc ((F.pullback t).curve.marking c) rt
          (pullback.snd G.curve.toBase t)).trans ?_
      refine (congrArg (fun k => (F.pullback t).curve.marking c ≫ k) hmaps_snd).trans ?_
      refine (PointedPrestableFamily.pullback_marking_snd (P := F.curve) t c).trans ?_
      refine (PointedPrestableFamily.pullback_marking_snd (P := F.curve) t d).symm.trans ?_
      refine (congrArg (fun k => (F.pullback t).curve.marking d ≫ k) hmaps_snd.symm).trans ?_
      exact (Category.assoc ((F.pullback t).curve.marking d) rt
          (pullback.snd G.curve.toBase t)).symm
  have hxab : (F.pullback t).curve.marking a (IsLocalRing.closedPoint K) ≠
      (F.pullback t).curve.marking b (IsLocalRing.closedPoint K) :=
    (F.pullback t).curve.marking_apply_ne hab (IsLocalRing.closedPoint K)
  have hrt_xa_xb :
      rt ((F.pullback t).curve.marking a (IsLocalRing.closedPoint K)) =
        rt ((F.pullback t).curve.marking b (IsLocalRing.closedPoint K)) := by
    have h := congrArg (fun s : Spec (.of K) ⟶ (G.pullback t).curve.total =>
      s (IsLocalRing.closedPoint K)) (hrt_marks a b heq)
    change rt ((F.pullback t).curve.marking a (IsLocalRing.closedPoint K)) =
      rt ((F.pullback t).curve.marking b (IsLocalRing.closedPoint K)) at h
    exact h
  have hnotIso : ¬ IsIso rt := by
    intro hiso
    have hinj : Function.Injective rt := by
      intro y z hyz
      have h := congrArg (CategoryTheory.inv rt) hyz
      simpa [← Scheme.Hom.comp_apply] using h
    exact hxab (hinj hrt_xa_xb)
  have hK := hfib K t
  dsimp only at hK
  obtain ⟨hIso_or_exc, -, hthird⟩ := hK
  obtain ⟨E, hE, hxaE, hspcE⟩ :
      ∃ (E : Set (F.pullback t).curve.total)
        (hE : (F.pullback t).IsContractedComponent E),
        {(F.pullback t).curve.marking a (IsLocalRing.closedPoint K)} ⊆ E ∧
        specialPointCount (F.pullback t).curve
          hE.mem_irreducibleComponents.1.genericPoint = 3 := by
    rcases hIso_or_exc with hiso | hexc
    · exact (hnotIso hiso).elim
    · exact hexc
  obtain ⟨p, hp, hpre, hsub, hisoComplement⟩ := hthird E hE hxaE hspcE
  have hpre' : rt ⁻¹' ({p} : Set (G.pullback t).curve.total) = E := by
    simpa [rt] using hpre
  have hrt_a : rt ((F.pullback t).curve.marking a (IsLocalRing.closedPoint K)) = p := by
    have hmem : rt ((F.pullback t).curve.marking a (IsLocalRing.closedPoint K)) ∈
        ({p} : Set (G.pullback t).curve.total) := by
      have h := hxaE
      rw [← hpre'] at h
      simpa [Set.mem_preimage] using h
    simpa using hmem
  have hxbE : (F.pullback t).curve.marking b (IsLocalRing.closedPoint K) ∈ E := by
    have hmem : rt ((F.pullback t).curve.marking b (IsLocalRing.closedPoint K)) ∈
        ({p} : Set (G.pullback t).curve.total) := by
      rw [← hrt_xa_xb, hrt_a]
      exact Set.mem_singleton_iff.mpr rfl
    have hmem' : (F.pullback t).curve.marking b (IsLocalRing.closedPoint K) ∈
        rt ⁻¹' ({p} : Set (G.pullback t).curve.total) := hmem
    rwa [hpre'] at hmem' 
  have hexc_b : ∃ (E : Set (F.pullback t).curve.total)
        (hE : (F.pullback t).IsContractedComponent E),
      {(F.pullback t).curve.marking b (IsLocalRing.closedPoint K)} ⊆ E ∧
      specialPointCount (F.pullback t).curve
        hE.mem_irreducibleComponents.1.genericPoint = 3 :=
    ⟨E, hE, by simpa using hxbE, hspcE⟩
  have hxb_smooth :
      (F.pullback t).curve.marking b (IsLocalRing.closedPoint K) ∈
        (F.pullback t).curve.toBase.smoothLocus := by
    exact (F.pullback t).curve.range_marking_subset_smoothLocus b
      ⟨IsLocalRing.closedPoint K, rfl⟩
  refine ⟨Or.inr hexc_b, ?_, ?_⟩
  · constructor
    · intro _
      exact hnotIso
    · intro _
      exact hexc_b
  · intro E' hE' hxbE' hspcE'
    have hxbE'' : (F.pullback t).curve.marking b (IsLocalRing.closedPoint K) ∈ E' := by
      simpa using hxbE'
    have hE'E : E' = E := by
      apply HodgeAtoms.Stack.eq_of_mem_smoothLocus_irreducibleComponents
        (F.pullback t).curve.toBase hxb_smooth
      · exact hE'.mem_irreducibleComponents
      · exact hE.mem_irreducibleComponents
      · exact hxbE''
      · exact hxbE
    subst hE'E
    exact ⟨p, hp, hpre, hsub, hisoComplement⟩

/-- A normalized pole chart around the image of a base point under the `i`-th marking, with a
base-retract pair `(W_S, V)`. -/
theorem exists_normalized_poleData
    {V S : Scheme.{u}} {q : V ⟶ S} {n : ℕ}
    {F : PrestableMap q (n + 1)} {G : PrestableMap q n}
    {r : F.curve.total ⟶ G.curve.total} {hr : r ≫ G.curve.toBase = F.curve.toBase}
    {a b : Fin (n + 1)} {i : Fin n}
    (hfib : IsForgottenMarkFiberContraction F G a r hr)
    (hF : Stack.GenusZero F.curve.toBase) (hG : Stack.GenusZero G.curve.toBase)
    (hab : a ≠ b) (ha : F.curve.marking a ≫ r = G.curve.marking i)
    (hb : F.curve.marking b ≫ r = G.curve.marking i)
    (Um : F.curve.total.Opens)
    (hUm : ∀ x, x ∈ Um ↔ x ∉ Set.range (F.curve.marking a)) (s : S) :
    ∃ (W_S : S.Opens) (hWS : IsAffineOpen W_S) (hs : s ∈ W_S)
      (V' : G.curve.total.Opens) (hV' : IsAffineOpen V')
      (hVle : V' ≤ G.curve.toBase ⁻¹ᵁ W_S)
      (hpre : (G.curve.marking i) ⁻¹ᵁ V' = W_S)
      (g : Γ(G.curve.total, V'))
      (hker : (G.curve.marking i).ker.ideal ⟨V', hV'⟩ = Ideal.span {g})
      (hreg : g ∈ nonZeroDivisors Γ(G.curve.total, V'))
      (D : PoleData r (F.curve.marking a) Um V'),
      (pb[r, V', r ⁻¹ᵁ V' ⊓ Um, inf_le_left] g * D.h =
        pb[r, V', r ⁻¹ᵁ V' ⊓ Um, inf_le_left] g) ∧
      (∀ e : (F.curve.marking b ≫ r) ⁻¹ᵁ V' ≤
          F.curve.marking b ⁻¹ᵁ (r ⁻¹ᵁ V' ⊓ Um),
        (F.curve.marking b).appLE (r ⁻¹ᵁ V' ⊓ Um)
          ((F.curve.marking b ≫ r) ⁻¹ᵁ V') e D.h = 0) := by
  classical
  let y : G.curve.total := G.curve.marking i s
  -- Reindex the source so that its first marking is the forgotten marking `a`.
  let σ : Equiv.Perm (Fin (n + 1)) := Equiv.swap 0 a
  have hσ0 : σ 0 = a := by simp [σ]
  have hmark0 : (F.reindexMarkings σ).curve.marking 0 = F.curve.marking a := by
    change F.curve.marking (σ 0) = F.curve.marking a
    rw [hσ0]
  have hF' : Stack.GenusZero (F.reindexMarkings σ).curve.toBase := by
    change Stack.GenusZero (F.reindex σ.toEmbedding).curve.toBase
    rw [PrestableMap.reindex_curve, PointedPrestableFamily.reindex_toBase]
    exact hF
  have hfib' : IsForgottenMarkFiberContraction (F.reindexMarkings σ) G 0 r hr := by
    exact (isForgottenMarkFiberContraction_reindex_perm (F := F) (G := G) σ 0
      (ρ := r) (hρ := hr)).2 (by simpa [hσ0] using hfib)
  have hUm' : ∀ x, x ∈ Um ↔ x ∉ Set.range ((F.reindexMarkings σ).curve.marking 0) := by
    rw [hmark0]
    exact hUm
  -- A local frame of the marking on the target curve and a pole chart on the source.
  obtain ⟨σG, hσG⟩ := exists_markingSection_localFrame G.curve i
  obtain ⟨U, g, e, hyU, hgreg, hgker, -, -⟩ := hσG y
  obtain ⟨A, hA, hyA, ⟨D₀⟩⟩ :=
    exists_poleData_of_isForgottenMarkFiberContraction hfib' hF' Um hUm' y
  rw [hmark0] at D₀
  -- Pick an affine open of `S` containing `s`.
  obtain ⟨σF, -, hbasisF⟩ := exists_affine_basis_first_markingSection F.curve a hF
  obtain ⟨W₀, hW₀, hsW₀, -⟩ := hbasisF s
  have hyW₀ : y ∈ G.curve.toBase ⁻¹ᵁ W₀ := by
    change G.curve.toBase (G.curve.marking i s) ∈ W₀
    have h := congrArg (fun τ => τ s) (G.curve.marking_comp_toBase i)
    change (G.curve.marking i ≫ G.curve.toBase) s ∈ W₀
    rw [G.curve.marking_comp_toBase i]
    exact hsW₀
  -- Common basic affine open of `A` and `U`, then shrink to lie over `W₀`.
  obtain ⟨a0, b0, habasic, hya0⟩ :=
    exists_basicOpen_le_affine_inter hA U.2 y ⟨hyA, hyU⟩
  have hVAaff : IsAffineOpen (G.curve.total.basicOpen b0) := by
    rw [← habasic]
    exact hA.basicOpen a0
  have hyVA : y ∈ G.curve.total.basicOpen b0 := by
    rw [← habasic]
    exact hya0
  let VA : G.curve.total.Opens := G.curve.total.basicOpen b0
  let g_A : Γ(G.curve.total, VA) :=
    res[G.curve.total, G.curve.total.basicOpen_le b0] g
  have hVA_le_U : VA ≤ U.1 := G.curve.total.basicOpen_le b0
  have hg0 : g ∈ nonZeroDivisors Γ(G.curve.total, U.1) :=
    mem_nonZeroDivisors_iff_right.mpr fun z hz => hgreg (by
      change g * z = g * 0
      rw [mul_comm, hz, mul_zero])
  have hreg_A : g_A ∈ nonZeroDivisors Γ(G.curve.total, VA) := by
    have hloc := U.2.isLocalization_basicOpen b0
    exact IsLocalization.map_nonZeroDivisors_le (Submonoid.powers b0)
      Γ(G.curve.total, VA) ⟨g, hg0, rfl⟩
  have hker_A : (G.curve.marking i).ker.ideal ⟨VA, hVAaff⟩ = Ideal.span {g_A} := by
    rw [← (G.curve.marking i).ker.map_ideal (U := ⟨VA, hVAaff⟩) (V := U) hVA_le_U,
      hgker, Ideal.map_span, Set.image_singleton]
    rfl
  obtain ⟨D_A0, -⟩ := D₀.exists_restrict_basicOpen a0
  let D_A : PoleData r (F.curve.marking a) Um VA := by
    change PoleData r (F.curve.marking a) Um (G.curve.total.basicOpen b0)
    rw [← habasic]
    exact D_A0
  obtain ⟨f2, hV₁_le, hyV₁⟩ := hVAaff.exists_basicOpen_le
    (V := VA ⊓ G.curve.toBase ⁻¹ᵁ W₀) ⟨y, hyVA, hyW₀⟩ hyVA
  let V₁ : G.curve.total.Opens := G.curve.total.basicOpen f2
  have hV₁aff : IsAffineOpen V₁ := hVAaff.basicOpen f2
  have hV₁_le_VA : V₁ ≤ VA := G.curve.total.basicOpen_le f2
  have hV₁_le_W₀ : V₁ ≤ G.curve.toBase ⁻¹ᵁ W₀ := hV₁_le.trans inf_le_right
  obtain ⟨D₁, hD₁⟩ := D_A.exists_restrict_basicOpen f2
  let g₁ : Γ(G.curve.total, V₁) := res[G.curve.total, hV₁_le_VA] g_A
  have hker₁ : (G.curve.marking i).ker.ideal ⟨V₁, hV₁aff⟩ = Ideal.span {g₁} := by
    rw [← (G.curve.marking i).ker.map_ideal (U := ⟨V₁, hV₁aff⟩)
      (V := ⟨VA, hVAaff⟩) hV₁_le_VA, hker_A, Ideal.map_span, Set.image_singleton]
    rfl
  have hreg₁ : g₁ ∈ nonZeroDivisors Γ(G.curve.total, V₁) := by
    have hloc := hVAaff.isLocalization_basicOpen f2
    exact IsLocalization.map_nonZeroDivisors_le (Submonoid.powers f2)
      Γ(G.curve.total, V₁) ⟨g_A, hreg_A, rfl⟩
  -- Structural instances.
  have hPr : IsProper r := by
    have : IsProper F.curve.toBase := F.curve.prestableFamily.toIsProper
    have : IsProper G.curve.toBase := G.curve.prestableFamily.toIsProper
    have : IsProper (r ≫ G.curve.toBase) := by rw [hr]; infer_instance
    exact IsProper.of_comp r G.curve.toBase
  haveI : IsProper r := hPr
  have : IsClosedImmersion (F.curve.marking a ≫ r) := by rw [ha]; infer_instance
  have : IsClosedImmersion (F.curve.marking b ≫ r) := by rw [hb]; infer_instance
  have : IsAffineHom (Um.ι ≫ r) :=
    isAffineHom_compl_marking_of_contraction hfib' hF' Um hUm'
  have hrW : ∀ W : G.curve.total.Opens, IsIso (r.app W) :=
    Stacks.AlgebraicGeometry.Scheme.isIso_app_of_isIso_unitToPushforwardUnit r
      (isIso_unitToPushforwardUnit_of_isForgottenMarkFiberContraction hfib hF hG)
  have hxUm : ∀ t : S, F.curve.marking b t ∈ Um := fun t => (hUm _).mpr fun hmem => by
    obtain ⟨s', hs'⟩ := hmem
    exact (Set.disjoint_left.mp (F.curve.pairwise_disjoint_range hab)
      (Set.mem_range_self s')) ⟨t, hs'.symm⟩
  -- Make the pole function vanish at the second marking.
  obtain ⟨D₂, hD₂van⟩ :=
    exists_poleData_vanishing D₁ hV₁aff hUm hrW (F.curve.marking b) hxUm
  have hprin : ∀ z : F.curve.total, ∃ N : F.curve.total.affineOpens,
      z ∈ N.1 ∧ ∃ e, (F.curve.marking b).ker.ideal N = Ideal.span {e} := by
    intro z
    obtain ⟨σb, hσb⟩ := exists_markingSection_localFrame F.curve b
    obtain ⟨N, gN, -, hzN, -, hkerN, -⟩ := hσb z
    exact ⟨N, hzN, gN, hkerN⟩
  have hg₁_zero : (G.curve.marking i).app V₁ g₁ = 0 := by
    have h1 : g₁ ∈ (G.curve.marking i).ker.ideal ⟨V₁, hV₁aff⟩ := by
      rw [hker₁]
      exact Ideal.mem_span_singleton_self g₁
    rw [Scheme.Hom.ker_apply] at h1
    exact h1
  have hg₁_zero_p : (F.curve.marking a ≫ r).app V₁ g₁ = 0 := by
    rw [ha]
    exact hg₁_zero
  obtain ⟨c, hc⟩ := D₂.exists_relation hUm hrW g₁ hg₁_zero_p
  have hc_zero : (G.curve.marking i).app V₁ c = 0 := by
    have h := D₂.app_relation_eq_zero_of_marking (F.curve.marking b) hxUm hD₂van g₁ c hc
    rwa [hb] at h
  have hc_mem : c ∈ Ideal.span {g₁} := by
    have h1 : c ∈ (G.curve.marking i).ker.ideal ⟨V₁, hV₁aff⟩ := by
      rw [Scheme.Hom.ker_apply]
      exact hc_zero
    rwa [hker₁] at h1
  obtain ⟨b₁, hb₁⟩ := Ideal.mem_span_singleton'.mp hc_mem
  have hps : r (F.curve.marking a s) = y := by
    change (F.curve.marking a ≫ r) s = y
    rw [ha]
  have hxs : r (F.curve.marking b s) = y := by
    change (F.curve.marking b ≫ r) s = y
    rw [hb]
  have hg' : (F.curve.marking b ≫ r).ker.ideal ⟨V₁, hV₁aff⟩ = Ideal.span {g₁} := by
    rw [hb]
    exact hker₁
  have hs_eq : r (F.curve.marking b s) = r (F.curve.marking a s) := by
    rw [hxs, hps]
  have hsV : r (F.curve.marking b s) ∈ V₁ := by
    rw [hxs]
    exact hyV₁
  obtain ⟨f, w, hf_zero, hrel, hyw⟩ := D₂.exists_relation_isUnit_of_mark
    hV₁aff hUm hrW (F.curve.marking b) hxUm hD₂van hprin g₁ hg' hreg₁ s s hs_eq hsV
  have hf_zeroG : (G.curve.marking i).app V₁ f = 0 := by
    rw [← ha]
    exact hf_zero
  have hf_mem : f ∈ Ideal.span {g₁} := by
    have h1 : f ∈ (G.curve.marking i).ker.ideal ⟨V₁, hV₁aff⟩ := by
      rw [Scheme.Hom.ker_apply]
      exact hf_zeroG
    rwa [hker₁] at h1
  obtain ⟨a₁, ha₁⟩ := Ideal.mem_span_singleton'.mp hf_mem
  let φ : Γ(G.curve.total, V₁) →+* Γ(F.curve.total, r ⁻¹ᵁ V₁ ⊓ Um) :=
    pb[r, V₁, r ⁻¹ᵁ V₁ ⊓ Um, inf_le_left]
  have hcφ : φ g₁ * D₂.h = φ c := hc
  have hcφ' : φ g₁ * D₂.h = φ (b₁ * g₁) := by
    rw [hc, ← hb₁]
  have hrelφ : φ f * D₂.h = φ (w * g₁) := hrel
  have hstep : (φ a₁ * φ g₁) * D₂.h = φ a₁ * (φ b₁ * φ g₁) := by
    rw [mul_assoc, hcφ', map_mul]
  have hφ_eq : φ (a₁ * b₁ * g₁) = φ (w * g₁) := by
    calc φ (a₁ * b₁ * g₁)
        = φ a₁ * (φ b₁ * φ g₁) := by
          rw [show a₁ * b₁ * g₁ = a₁ * (b₁ * g₁) by ring, map_mul, map_mul]
      _ = (φ a₁ * φ g₁) * D₂.h := hstep.symm
      _ = φ (a₁ * g₁) * D₂.h := by rw [map_mul]
      _ = φ f * D₂.h := by rw [ha₁]
      _ = φ (w * g₁) := hrelφ
  have hφ_zero : φ ((a₁ * b₁ - w) * g₁) = 0 := by
    have hsub : (a₁ * b₁ - w) * g₁ = a₁ * b₁ * g₁ - w * g₁ := by ring
    rw [hsub, map_sub, hφ_eq, sub_self]
  have hprod_zero : (a₁ * b₁ - w) * g₁ = 0 :=
    D₂.eq_zero_of_appLE_eq_zero hrW _ hφ_zero
  have hab1 : a₁ * b₁ = w :=
    sub_eq_zero.mp (mem_nonZeroDivisors_iff_right.mp hreg₁ _ hprod_zero)
  have hyb : y ∈ G.curve.total.basicOpen b₁ := by
    have hyw' : y ∈ G.curve.total.basicOpen w := by
      simpa [hxs] using hyw
    rw [← hab1, Scheme.basicOpen_mul] at hyw'
    exact hyw'.2
  -- Shrink to the basic open of `b₁` on the target curve.
  let V₂ : G.curve.total.Opens := G.curve.total.basicOpen b₁
  have hV₂aff : IsAffineOpen V₂ := hV₁aff.basicOpen b₁
  have hyV₂ : y ∈ V₂ := hyb
  have hV₂_le_V₁ : V₂ ≤ V₁ := G.curve.total.basicOpen_le b₁
  obtain ⟨D₂', hD₂'⟩ := D₂.exists_restrict_basicOpen b₁
  let b₂ : Γ(G.curve.total, V₂) := res[G.curve.total, hV₂_le_V₁] b₁
  let g₂ : Γ(G.curve.total, V₂) := res[G.curve.total, hV₂_le_V₁] g₁
  have hker₂ : (G.curve.marking i).ker.ideal ⟨V₂, hV₂aff⟩ = Ideal.span {g₂} := by
    rw [← (G.curve.marking i).ker.map_ideal (U := ⟨V₂, hV₂aff⟩)
      (V := ⟨V₁, hV₁aff⟩) hV₂_le_V₁, hker₁, Ideal.map_span, Set.image_singleton]
    rfl
  have hreg₂ : g₂ ∈ nonZeroDivisors Γ(G.curve.total, V₂) := by
    have hloc := hV₁aff.isLocalization_basicOpen b₁
    exact IsLocalization.map_nonZeroDivisors_le (Submonoid.powers b₁)
      Γ(G.curve.total, V₂) ⟨g₁, hreg₁, rfl⟩
  have hc_res : b₂ * g₂ = res[G.curve.total, hV₂_le_V₁] c := by
    have h := congrArg (res[G.curve.total, hV₂_le_V₁]) hb₁
    simpa [b₂, g₂, map_mul] using h
  have hmV : r ⁻¹ᵁ V₂ ⊓ Um ≤ r ⁻¹ᵁ V₁ ⊓ Um :=
    inf_le_inf_right Um (r.preimage_mono hV₂_le_V₁)
  have hc_restrict :
      pb[r, V₂, r ⁻¹ᵁ V₂ ⊓ Um, inf_le_left] g₂ * D₂'.h =
        pb[r, V₂, r ⁻¹ᵁ V₂ ⊓ Um, inf_le_left] (b₂ * g₂) := by
    rw [hD₂']
    have h := relation_restrict hV₂_le_V₁ hmV D₂.h g₁ c hc
    simpa [g₂, b₂, hc_res] using h
  have hunit_b₂ : IsUnit b₂ := G.curve.total.toRingedSpace.isUnit_res_basicOpen b₁
  obtain ⟨u, hu⟩ := hunit_b₂
  let v : Γ(G.curve.total, V₂) := ↑u⁻¹
  have hvunit : IsUnit v := ⟨u⁻¹, rfl⟩
  have hvb : v * b₂ = 1 := by
    change (↑u⁻¹ : Γ(G.curve.total, V₂)) * b₂ = 1
    rw [← hu]
    simp
  obtain ⟨D₃, hD₃⟩ := D₂'.exists_change hV₂aff hUm hrW v 0 hvunit
  rw [map_zero, add_zero] at hD₃
  let φ₂ : Γ(G.curve.total, V₂) →+* Γ(F.curve.total, r ⁻¹ᵁ V₂ ⊓ Um) :=
    pb[r, V₂, r ⁻¹ᵁ V₂ ⊓ Um, inf_le_left]
  have hcomp_unit : φ₂ v * φ₂ b₂ = 1 := by
    rw [← map_mul, hvb, map_one]
  have hD₃_rel :
      pb[r, V₂, r ⁻¹ᵁ V₂ ⊓ Um, inf_le_left] g₂ * D₃.h =
        pb[r, V₂, r ⁻¹ᵁ V₂ ⊓ Um, inf_le_left] g₂ := by
    rw [hD₃]
    calc φ₂ g₂ * (φ₂ v * D₂'.h)
        = φ₂ v * (φ₂ g₂ * D₂'.h) := by ring
      _ = φ₂ v * φ₂ (b₂ * g₂) := by rw [hc_restrict]
      _ = (φ₂ v * φ₂ b₂) * φ₂ g₂ := by rw [map_mul]; ring
      _ = φ₂ g₂ := by rw [hcomp_unit, one_mul]
  have hD₂'_van : ∀ e : (F.curve.marking b ≫ r) ⁻¹ᵁ V₂ ≤
        F.curve.marking b ⁻¹ᵁ (r ⁻¹ᵁ V₂ ⊓ Um),
      (F.curve.marking b).appLE (r ⁻¹ᵁ V₂ ⊓ Um)
        ((F.curve.marking b ≫ r) ⁻¹ᵁ V₂) e D₂'.h = 0 := by
    intro e
    rw [hD₂']
    exact vanish_restrict hxUm hV₂_le_V₁ hmV D₂.h hD₂van e
  have hD₃_van : ∀ e : (F.curve.marking b ≫ r) ⁻¹ᵁ V₂ ≤
        F.curve.marking b ⁻¹ᵁ (r ⁻¹ᵁ V₂ ⊓ Um),
      (F.curve.marking b).appLE (r ⁻¹ᵁ V₂ ⊓ Um)
        ((F.curve.marking b ≫ r) ⁻¹ᵁ V₂) e D₃.h = 0 := by
    intro e
    rw [hD₃]
    change CommRingCat.Hom.hom ((F.curve.marking b).appLE (r ⁻¹ᵁ V₂ ⊓ Um)
      ((F.curve.marking b ≫ r) ⁻¹ᵁ V₂) e) (φ₂ v * D₂'.h) = 0
    rw [map_mul, hD₂'_van e, mul_zero]
  -- Shrink to the retract pair.
  have hsV₂ : s ∈ (G.curve.marking i) ⁻¹ᵁ V₂ := by
    change G.curve.marking i s ∈ V₂
    exact hyV₂
  obtain ⟨d, hd_le, hsd⟩ := hW₀.exists_basicOpen_le
    (V := W₀ ⊓ (G.curve.marking i) ⁻¹ᵁ V₂) ⟨s, hsW₀, hsV₂⟩ hsW₀
  let WS : S.Opens := S.basicOpen d
  have hWSaff : IsAffineOpen WS := hW₀.basicOpen d
  have hWS_le_mark : WS ≤ (G.curve.marking i) ⁻¹ᵁ V₂ := hd_le.trans inf_le_right
  have hV₂_le_W₀ : V₂ ≤ G.curve.toBase ⁻¹ᵁ W₀ := hV₂_le_V₁.trans hV₁_le_W₀
  let V' : G.curve.total.Opens :=
    G.curve.total.basicOpen (pb[G.curve.toBase, W₀, V₂, hV₂_le_W₀] d)
  have hV'eq : V' = V₂ ⊓ G.curve.toBase ⁻¹ᵁ WS := by
    change G.curve.total.basicOpen
      (G.curve.toBase.appLE W₀ V₂ hV₂_le_W₀ d) = _
    rw [Scheme.basicOpen_appLE]
  have hV'aff : IsAffineOpen V' := hV₂aff.basicOpen _
  have hVle : V' ≤ G.curve.toBase ⁻¹ᵁ WS := by
    rw [hV'eq]
    exact inf_le_right
  have hpre : (G.curve.marking i) ⁻¹ᵁ V' = WS := by
    ext t
    constructor
    · intro ht
      rw [hV'eq] at ht
      have ht2 : G.curve.toBase (G.curve.marking i t) ∈ WS := ht.2
      have ht2' : (G.curve.marking i ≫ G.curve.toBase) t ∈ WS := ht2
      rw [G.curve.marking_comp_toBase i] at ht2'
      exact ht2'
    · intro ht
      rw [hV'eq]
      refine ⟨?_, ?_⟩
      · exact hWS_le_mark ht
      · have h : (G.curve.marking i ≫ G.curve.toBase) t ∈ WS := by
          rwa [G.curve.marking_comp_toBase i]
        exact h
  have hV'_le_V₂ : V' ≤ V₂ := by
    rw [hV'eq]
    exact inf_le_left
  obtain ⟨D, hD⟩ := D₃.exists_restrict_basicOpen
    (pb[G.curve.toBase, W₀, V₂, hV₂_le_W₀] d)
  let g' : Γ(G.curve.total, V') := res[G.curve.total, hV'_le_V₂] g₂
  have hker' : (G.curve.marking i).ker.ideal ⟨V', hV'aff⟩ = Ideal.span {g'} := by
    rw [← (G.curve.marking i).ker.map_ideal (U := ⟨V', hV'aff⟩)
      (V := ⟨V₂, hV₂aff⟩) hV'_le_V₂, hker₂, Ideal.map_span, Set.image_singleton]
    rfl
  have hreg' : g' ∈ nonZeroDivisors Γ(G.curve.total, V') := by
    have hloc := hV₂aff.isLocalization_basicOpen
      (pb[G.curve.toBase, W₀, V₂, hV₂_le_W₀] d)
    exact IsLocalization.map_nonZeroDivisors_le
      (Submonoid.powers (pb[G.curve.toBase, W₀, V₂, hV₂_le_W₀] d))
      Γ(G.curve.total, V') ⟨g₂, hreg₂, rfl⟩
  have hmV' : r ⁻¹ᵁ V' ⊓ Um ≤ r ⁻¹ᵁ V₂ ⊓ Um :=
    inf_le_inf_right Um (r.preimage_mono hV'_le_V₂)
  have hD_rel :
      pb[r, V', r ⁻¹ᵁ V' ⊓ Um, inf_le_left] g' * D.h =
        pb[r, V', r ⁻¹ᵁ V' ⊓ Um, inf_le_left] g' := by
    rw [hD]
    have h := relation_restrict hV'_le_V₂ hmV' D₃.h g₂ g₂ hD₃_rel
    simpa [g'] using h
  have hD_van : ∀ e : (F.curve.marking b ≫ r) ⁻¹ᵁ V' ≤
        F.curve.marking b ⁻¹ᵁ (r ⁻¹ᵁ V' ⊓ Um),
      (F.curve.marking b).appLE (r ⁻¹ᵁ V' ⊓ Um)
        ((F.curve.marking b ≫ r) ⁻¹ᵁ V') e D.h = 0 := by
    intro e
    rw [hD]
    exact vanish_restrict hxUm hV'_le_V₂ hmV' D₃.h hD₃_van e
  exact ⟨WS, hWSaff, hsd, V', hV'aff, hVle, hpre, g', hker', hreg', D, hD_rel, hD_van⟩

/-- Generalized uniqueness of a normalized pole function: a function off the marking with a
simple pole along it, satisfying the same linear relation and vanishing along a second marking
with the same image, equals the pole function. -/
theorem eq_poleData_h_of_normalized
    {S Y X : Scheme.{u}} {r : X ⟶ Y} {p x : S ⟶ X} {Um : X.Opens} {V : Y.Opens}
    [IsClosedImmersion p] [IsClosedImmersion x] [IsClosedImmersion (p ≫ r)]
    (D : PoleData r p Um V) (hV : IsAffineOpen V)
    (hUm : ∀ z, z ∈ Um ↔ z ∉ Set.range p) (hr : ∀ W : Y.Opens, IsIso (r.app W))
    (hpx : p ≫ r = x ≫ r) (hxUm : ∀ s, x s ∈ Um)
    (g : Γ(Y, V)) (hker : (p ≫ r).ker.ideal ⟨V, hV⟩ = Ideal.span {g})
    (hreg : g ∈ nonZeroDivisors Γ(Y, V))
    (hD_rel : pb[r, V, r ⁻¹ᵁ V ⊓ Um, inf_le_left] g * D.h =
      pb[r, V, r ⁻¹ᵁ V ⊓ Um, inf_le_left] g)
    (hD_van : ∀ e : (x ≫ r) ⁻¹ᵁ V ≤ x ⁻¹ᵁ (r ⁻¹ᵁ V ⊓ Um),
      x.appLE (r ⁻¹ᵁ V ⊓ Um) ((x ≫ r) ⁻¹ᵁ V) e D.h = 0)
    (m : Γ(X, r ⁻¹ᵁ V ⊓ Um))
    (hm_pole : ∀ s : S, p s ∈ D.W → ∃ (N : X.Opens) (hN : N ≤ D.W), p s ∈ N ∧ ∃ c : Γ(X, N),
      res[X, (inf_le_inf_right Um (hN.trans D.le) : N ⊓ Um ≤ r ⁻¹ᵁ V ⊓ Um)] m *
        res[X, (inf_le_left.trans hN : N ⊓ Um ≤ D.W)] D.u =
      res[X, (inf_le_left : N ⊓ Um ≤ N)] c)
    (hm_rel : pb[r, V, r ⁻¹ᵁ V ⊓ Um, inf_le_left] g * m =
      pb[r, V, r ⁻¹ᵁ V ⊓ Um, inf_le_left] g)
    (hm_van : ∀ e : (x ≫ r) ⁻¹ᵁ V ≤ x ⁻¹ᵁ (r ⁻¹ᵁ V ⊓ Um),
      x.appLE (r ⁻¹ᵁ V ⊓ Um) ((x ≫ r) ⁻¹ᵁ V) e m = 0) :
    m = D.h := by
  haveI : IsClosedImmersion (x ≫ r) := by
    rw [← hpx]
    infer_instance
  obtain ⟨z, hz⟩ := D.exists_mul_u_of_locally hUm m hm_pole
  obtain ⟨v, c, hvc⟩ := D.exists_eq_linear hV hUm hr m z hz
  let U : X.Opens := r ⁻¹ᵁ V ⊓ Um
  let φ : Γ(Y, V) →+* Γ(X, U) := pb[r, V, U, inf_le_left]
  have hvcφ : m = φ v * D.h + φ c := hvc
  have hD_relφ : φ g * D.h = φ g := hD_rel
  have hm_relφ : φ g * m = φ g := hm_rel
  have e0 : (x ≫ r) ⁻¹ᵁ V ≤ x ⁻¹ᵁ U := fun s hs => by
    refine ⟨?_, hxUm s⟩
    change r (x s) ∈ V
    exact hs
  have key : ∀ d : Γ(Y, V),
      x.appLE U ((x ≫ r) ⁻¹ᵁ V) e0 (pb[r, V, U, inf_le_left] d) =
      (x ≫ r).app V d := by
    intro d
    have h1 : r.appLE V U inf_le_left ≫
        x.appLE U ((x ≫ r) ⁻¹ᵁ V) e0 = (x ≫ r).app V := by
      rw [Scheme.Hom.app_eq_appLE, Scheme.Hom.appLE_comp_appLE]
    exact congrArg (fun ψ => ψ.hom d) h1
  have hxc : (x ≫ r).app V c = 0 := by
    have h1 := hm_van e0
    have h2 : x.appLE U ((x ≫ r) ⁻¹ᵁ V) e0
        (pb[r, V, U, inf_le_left] v * D.h + pb[r, V, U, inf_le_left] c) = 0 := by
      rw [← hvc]
      exact h1
    rw [map_add, map_mul, key v, key c, hD_van e0, mul_zero, zero_add] at h2
    exact h2
  have hpc : (p ≫ r).app V c = 0 := by
    rw [hpx]
    exact hxc
  have hc_mem : c ∈ Ideal.span {g} := by
    rw [← hker]
    rw [Scheme.Hom.ker_apply]
    exact hpc
  obtain ⟨b, hb⟩ := Ideal.mem_span_singleton'.mp hc_mem
  have hmul_rel : φ g * m = φ ((v + c) * g) := by
    calc φ g * m
        = φ g * (φ v * D.h + φ c) := by rw [hvcφ]
      _ = φ v * (φ g * D.h) + φ g * φ c := by ring
      _ = φ v * φ g + φ c * φ g := by rw [hD_relφ]; ring
      _ = φ ((v + c) * g) := by
        rw [map_mul, map_add]
        ring
  have hgel : φ g = φ ((v + c) * g) := hm_relφ.symm.trans hmul_rel
  have hunit_rel : φ g - φ ((v + c) * g) = 0 := sub_eq_zero.mpr hgel
  have h5 : φ ((1 - (v + c)) * g) = 0 := by
    have hsub : (1 - (v + c)) * g = g - (v + c) * g := by ring
    rw [hsub, map_sub]
    exact hunit_rel
  have h6 : (1 - (v + c)) * g = 0 := D.eq_zero_of_appLE_eq_zero hr _ h5
  have hv1 : v + c = 1 := by
    have h7 : 1 - (v + c) = 0 := mem_nonZeroDivisors_iff_right.mp hreg _ h6
    linear_combination -h7
  have hv_eq : v = 1 - b * g := by
    have hvc_eq : v + (b * g) = 1 := by
      rw [hb]
      exact hv1
    linear_combination hvc_eq
  calc m = φ v * D.h + φ c := hvcφ
    _ = φ (1 - b * g) * D.h + φ (b * g) := by rw [hv_eq, ← hb]
    _ = (1 - φ (b * g)) * D.h + φ (b * g) := by rw [map_sub, map_one]
    _ = D.h := by
      have hmul : φ (b * g) * D.h = φ (b * g) := by
        rw [map_mul, mul_assoc, hD_relφ]
      rw [sub_mul, one_mul, hmul, sub_add_cancel]


/-- On an affine open where `g` generates the ideal of a closed immersion `p`, the basic open
of `g` is the complement of the image of `p`. -/
theorem basicOpen_generator_eq_compl
    {S Y : Scheme.{u}} {p : S ⟶ Y} [IsClosedImmersion p]
    {V : Y.Opens} (hV : IsAffineOpen V) (g : Γ(Y, V))
    (hker : p.ker.ideal ⟨V, hV⟩ = Ideal.span {g}) :
    Y.basicOpen g =
      V ⊓ ⟨(Set.range p)ᶜ, p.isClosedEmbedding.isClosed_range.isOpen_compl⟩ := by
  let V₀ : Y.Opens := ⟨(Set.range p)ᶜ, p.isClosedEmbedding.isClosed_range.isOpen_compl⟩
  change Y.basicOpen g = V ⊓ V₀
  have hsupp : ∀ z : Y, z ∈ p.ker.support ↔ z ∈ Set.range p := by
    intro z
    change z ∈ (↑p.ker.support : Set Y) ↔ _
    rw [Scheme.Hom.support_ker, p.isClosedEmbedding.isClosed_range.closure_eq]
  ext y
  constructor
  · intro hy
    have hyV : y ∈ V := (Y.basicOpen_le g) hy
    refine ⟨hyV, ?_⟩
    intro hyr
    have hstalk_eq : p.ker.stalkIdeal y =
        Ideal.span {Y.presheaf.germ V y hyV g} := by
      have h := Scheme.IdealSheafData.stalkIdeal_eq_map p.ker ⟨V, hV⟩ y hyV
      rw [hker, Ideal.map_span, Set.image_singleton] at h
      exact h
    have hunit : IsUnit (Y.presheaf.germ V y hyV g) :=
      (Y.mem_basicOpen g y hyV).mp hy
    have htop : p.ker.stalkIdeal y = ⊤ := by
      rw [hstalk_eq, Ideal.span_singleton_eq_top.mpr hunit]
    have hne : p.ker.stalkIdeal y ≠ ⊤ :=
      (Scheme.IdealSheafData.mem_support_iff_stalkIdeal_ne_top p.ker y).mp
        ((hsupp y).mpr hyr)
    exact hne htop
  · rintro ⟨hyV, hyV₀⟩
    have hyr : y ∉ Set.range p := by simpa [V₀] using hyV₀
    have hnotmem : y ∉ p.ker.support := fun hs => hyr ((hsupp y).mp hs)
    have htop : p.ker.stalkIdeal y = ⊤ :=
      Scheme.IdealSheafData.stalkIdeal_eq_top_of_notMem_support p.ker hnotmem
    have hstalk_eq : p.ker.stalkIdeal y =
        Ideal.span {Y.presheaf.germ V y hyV g} := by
      have h := Scheme.IdealSheafData.stalkIdeal_eq_map p.ker ⟨V, hV⟩ y hyV
      rw [hker, Ideal.map_span, Set.image_singleton] at h
      exact h
    have hspan : Ideal.span {Y.presheaf.germ V y hyV g} = ⊤ :=
      hstalk_eq.symm.trans htop
    have hunit : IsUnit (Y.presheaf.germ V y hyV g) :=
      Ideal.span_singleton_eq_top.mp hspan
    exact (Y.mem_basicOpen g y hyV).mpr hunit

/-- Two normalized pole charts agree on the preimage of the intersection of their base opens. -/
theorem normalized_chart_h_eq_on_inter
    {V S : Scheme.{u}} {q : V ⟶ S} {n : ℕ}
    {F : PrestableMap q (n + 1)} {G : PrestableMap q n}
    {a b : Fin (n + 1)} {i : Fin n}
    {r : F.curve.total ⟶ G.curve.total} {hr : r ≫ G.curve.toBase = F.curve.toBase}
    (hfib : IsForgottenMarkFiberContraction F G a r hr)
    (hF : Stack.GenusZero F.curve.toBase) (hG : Stack.GenusZero G.curve.toBase)
    (hab : a ≠ b) (ha : F.curve.marking a ≫ r = G.curve.marking i)
    (hb : F.curve.marking b ≫ r = G.curve.marking i)
    (Um : F.curve.total.Opens)
    (hUm : ∀ x, x ∈ Um ↔ x ∉ Set.range (F.curve.marking a))
    {V₁ V₂ : G.curve.total.Opens} (hV₁ : IsAffineOpen V₁) (hV₂ : IsAffineOpen V₂)
    {g₁ : Γ(G.curve.total, V₁)} {g₂ : Γ(G.curve.total, V₂)}
    (hg₁ : (G.curve.marking i).ker.ideal ⟨V₁, hV₁⟩ = Ideal.span {g₁})
    (hg₂ : (G.curve.marking i).ker.ideal ⟨V₂, hV₂⟩ = Ideal.span {g₂})
    (hreg₁ : g₁ ∈ nonZeroDivisors Γ(G.curve.total, V₁))
    (hreg₂ : g₂ ∈ nonZeroDivisors Γ(G.curve.total, V₂))
    (D₁ : PoleData r (F.curve.marking a) Um V₁)
    (D₂ : PoleData r (F.curve.marking a) Um V₂)
    (hD₁rel : pb[r, V₁, r ⁻¹ᵁ V₁ ⊓ Um, inf_le_left] g₁ * D₁.h =
      pb[r, V₁, r ⁻¹ᵁ V₁ ⊓ Um, inf_le_left] g₁)
    (hD₂rel : pb[r, V₂, r ⁻¹ᵁ V₂ ⊓ Um, inf_le_left] g₂ * D₂.h =
      pb[r, V₂, r ⁻¹ᵁ V₂ ⊓ Um, inf_le_left] g₂)
    (hD₁van : ∀ e : (F.curve.marking b ≫ r) ⁻¹ᵁ V₁ ≤
        F.curve.marking b ⁻¹ᵁ (r ⁻¹ᵁ V₁ ⊓ Um),
      (F.curve.marking b).appLE (r ⁻¹ᵁ V₁ ⊓ Um)
        ((F.curve.marking b ≫ r) ⁻¹ᵁ V₁) e D₁.h = 0)
    (hD₂van : ∀ e : (F.curve.marking b ≫ r) ⁻¹ᵁ V₂ ≤
        F.curve.marking b ⁻¹ᵁ (r ⁻¹ᵁ V₂ ⊓ Um),
      (F.curve.marking b).appLE (r ⁻¹ᵁ V₂ ⊓ Um)
        ((F.curve.marking b ≫ r) ⁻¹ᵁ V₂) e D₂.h = 0) :
    res[F.curve.total, inf_le_inf_right Um
        (r.preimage_mono (inf_le_left : V₁ ⊓ V₂ ≤ V₁))] D₁.h =
      res[F.curve.total, inf_le_inf_right Um
        (r.preimage_mono (inf_le_right : V₁ ⊓ V₂ ≤ V₂))] D₂.h := by
  classical
  have hPr : IsProper r := by
    have : IsProper F.curve.toBase := F.curve.prestableFamily.toIsProper
    have : IsProper G.curve.toBase := G.curve.prestableFamily.toIsProper
    have : IsProper (r ≫ G.curve.toBase) := by rw [hr]; infer_instance
    exact IsProper.of_comp r G.curve.toBase
  haveI : IsProper r := hPr
  have : IsClosedImmersion (F.curve.marking a ≫ r) := by rw [ha]; infer_instance
  have : IsClosedImmersion (F.curve.marking b ≫ r) := by rw [hb]; infer_instance
  have : IsAffineHom (Um.ι ≫ r) := by
    let σ : Equiv.Perm (Fin (n + 1)) := Equiv.swap 0 a
    have hσ0 : σ 0 = a := by simp [σ]
    have hmark0 : (F.reindexMarkings σ).curve.marking 0 = F.curve.marking a := by
      change F.curve.marking (σ 0) = F.curve.marking a
      rw [hσ0]
    have hF' : Stack.GenusZero (F.reindexMarkings σ).curve.toBase := by
      change Stack.GenusZero (F.reindex σ.toEmbedding).curve.toBase
      rw [PrestableMap.reindex_curve, PointedPrestableFamily.reindex_toBase]
      exact hF
    have hfib' : IsForgottenMarkFiberContraction (F.reindexMarkings σ) G 0 r hr :=
      (isForgottenMarkFiberContraction_reindex_perm (F := F) (G := G) σ 0
        (ρ := r) (hρ := hr)).2 (by simpa [hσ0] using hfib)
    have hUm' : ∀ x, x ∈ Um ↔ x ∉ Set.range ((F.reindexMarkings σ).curve.marking 0) := by
      rw [hmark0]
      exact hUm
    exact isAffineHom_compl_marking_of_contraction hfib' hF' Um hUm'
  have hrW : ∀ W : G.curve.total.Opens, IsIso (r.app W) :=
    Stacks.AlgebraicGeometry.Scheme.isIso_app_of_isIso_unitToPushforwardUnit r
      (isIso_unitToPushforwardUnit_of_isForgottenMarkFiberContraction hfib hF hG)
  have hxUm : ∀ t : S, F.curve.marking b t ∈ Um := fun t => (hUm _).mpr fun hmem => by
    obtain ⟨s', hs'⟩ := hmem
    exact (Set.disjoint_left.mp (F.curve.pairwise_disjoint_range hab)
      (Set.mem_range_self s')) ⟨t, hs'.symm⟩
  let T : F.curve.total.Opens := r ⁻¹ᵁ (V₁ ⊓ V₂) ⊓ Um
  let mV1 : T ≤ r ⁻¹ᵁ V₁ ⊓ Um :=
    inf_le_inf_right Um (r.preimage_mono (inf_le_left : V₁ ⊓ V₂ ≤ V₁))
  let mV2 : T ≤ r ⁻¹ᵁ V₂ ⊓ Um :=
    inf_le_inf_right Um (r.preimage_mono (inf_le_right : V₁ ⊓ V₂ ≤ V₂))
  have hcov : ∀ z : T, ∃ (f : Γ(G.curve.total, V₁)) (f' : Γ(G.curve.total, V₂)),
      G.curve.total.basicOpen f = G.curve.total.basicOpen f' ∧
      r (z : F.curve.total) ∈ G.curve.total.basicOpen f' := by
    intro z
    obtain ⟨f, f', hff, hmem⟩ :=
      exists_basicOpen_le_affine_inter hV₁ hV₂ (r (z : F.curve.total)) z.2.1
    exact ⟨f, f', hff, by rw [hff] at hmem; exact hmem⟩
  choose f f' hrest using hcov
  let W : T → G.curve.total.Opens := fun z => G.curve.total.basicOpen (f' z)
  have hWaff : ∀ z, IsAffineOpen (W z) := fun z => hV₂.basicOpen (f' z)
  have hWleV₁ : ∀ z, W z ≤ V₁ := fun z => by
    have h1 : G.curve.total.basicOpen (f z) = W z := (hrest z).1
    rw [← h1]
    exact G.curve.total.basicOpen_le (f z)
  have hWleV₂ : ∀ z, W z ≤ V₂ := fun z => G.curve.total.basicOpen_le (f' z)
  have hrWmem : ∀ z : T, r (z : F.curve.total) ∈ W z := fun z => (hrest z).2
  let N : T → F.curve.total.Opens := fun z => r ⁻¹ᵁ (W z) ⊓ Um
  have hNT : ∀ z, N z ≤ T := fun z =>
    inf_le_inf_right Um (r.preimage_mono (le_inf (hWleV₁ z) (hWleV₂ z)))
  have hNcover : T ≤ iSup N := by
    intro x hx
    rw [Opens.mem_iSup]
    refine ⟨⟨x, hx⟩, ?_⟩
    exact ⟨hrWmem ⟨x, hx⟩, hx.2⟩
  refine F.curve.total.sheaf.eq_of_locally_eq' N T (fun z => homOfLE (hNT z)) hNcover
    (res[F.curve.total, mV1] D₁.h) (res[F.curve.total, mV2] D₂.h) ?_
  intro z
  let Wz := W z
  have hWaffz : IsAffineOpen Wz := hWaff z
  have hWle₁ : Wz ≤ V₁ := hWleV₁ z
  have hWle₂ : Wz ≤ V₂ := hWleV₂ z
  obtain ⟨D₂W, hD₂W⟩ := D₂.exists_restrict_basicOpen (f' z)
  have hWdef : G.curve.total.basicOpen (f' z) = Wz := rfl
  let hm₁ : N z ≤ r ⁻¹ᵁ V₁ ⊓ Um :=
    inf_le_inf_right Um (r.preimage_mono hWle₁)
  let m : Γ(F.curve.total, N z) := res[F.curve.total, hm₁] D₁.h
  let gW : Γ(G.curve.total, Wz) := res[G.curve.total, hWle₂] g₂
  have hkerW : (G.curve.marking i).ker.ideal ⟨Wz, hWaffz⟩ = Ideal.span {gW} := by
    rw [← (G.curve.marking i).ker.map_ideal (U := ⟨Wz, hWaffz⟩)
      (V := ⟨V₂, hV₂⟩) hWle₂, hg₂, Ideal.map_span, Set.image_singleton]
    rfl
  have hregW : gW ∈ nonZeroDivisors Γ(G.curve.total, Wz) := by
    have hloc := hV₂.isLocalization_basicOpen (f' z)
    exact IsLocalization.map_nonZeroDivisors_le (Submonoid.powers (f' z))
      Γ(G.curve.total, Wz) ⟨g₂, hreg₂, rfl⟩
  have hmV₂ : N z ≤ r ⁻¹ᵁ V₂ ⊓ Um :=
    inf_le_inf_right Um (r.preimage_mono hWle₂)
  have hDrelW : pb[r, Wz, r ⁻¹ᵁ Wz ⊓ Um, inf_le_left] gW * D₂W.h =
      pb[r, Wz, r ⁻¹ᵁ Wz ⊓ Um, inf_le_left] gW := by
    have h := relation_restrict hWle₂ hmV₂ D₂.h g₂ g₂ hD₂rel
    simpa [gW, hD₂W] using h
  have hDvanW : ∀ e : (F.curve.marking b ≫ r) ⁻¹ᵁ Wz ≤
      F.curve.marking b ⁻¹ᵁ (r ⁻¹ᵁ Wz ⊓ Um),
      (F.curve.marking b).appLE (r ⁻¹ᵁ Wz ⊓ Um)
        ((F.curve.marking b ≫ r) ⁻¹ᵁ Wz) e D₂W.h = 0 := by
    intro e
    rw [hD₂W]
    exact vanish_restrict hxUm hWle₂ hmV₂ D₂.h hD₂van e
  have hm_van : ∀ e : (F.curve.marking b ≫ r) ⁻¹ᵁ Wz ≤
      F.curve.marking b ⁻¹ᵁ (r ⁻¹ᵁ Wz ⊓ Um),
      (F.curve.marking b).appLE (r ⁻¹ᵁ Wz ⊓ Um)
        ((F.curve.marking b ≫ r) ⁻¹ᵁ Wz) e m = 0 := by
    intro e
    exact vanish_restrict hxUm hWle₁ hm₁ D₁.h hD₁van e
  have hrelm : pb[r, Wz, r ⁻¹ᵁ Wz ⊓ Um, inf_le_left] gW * m =
      pb[r, Wz, r ⁻¹ᵁ Wz ⊓ Um, inf_le_left] gW := by
    let g₁W : Γ(G.curve.total, Wz) := res[G.curve.total, hWle₁] g₁
    have hker1W : (G.curve.marking i).ker.ideal ⟨Wz, hWaffz⟩ =
        Ideal.span {g₁W} := by
      rw [← (G.curve.marking i).ker.map_ideal (U := ⟨Wz, hWaffz⟩)
        (V := ⟨V₁, hV₁⟩) hWle₁, hg₁, Ideal.map_span, Set.image_singleton]
      rfl
    have hmemg : gW ∈ Ideal.span {g₁W} := by
      rw [← hker1W, hkerW]
      exact Ideal.mem_span_singleton_self gW
    obtain ⟨cassoc, hcassoc⟩ := Ideal.mem_span_singleton'.mp hmemg
    have hrel₁W : pb[r, Wz, r ⁻¹ᵁ Wz ⊓ Um, inf_le_left] g₁W * m =
        pb[r, Wz, r ⁻¹ᵁ Wz ⊓ Um, inf_le_left] g₁W := by
      have h := relation_restrict hWle₁ hm₁ D₁.h g₁ g₁ hD₁rel
      simpa [g₁W, m] using h
    let φW : Γ(G.curve.total, Wz) →+* Γ(F.curve.total, r ⁻¹ᵁ Wz ⊓ Um) :=
      pb[r, Wz, r ⁻¹ᵁ Wz ⊓ Um, inf_le_left]
    have hrel₁Wφ : φW g₁W * m = φW g₁W := hrel₁W
    calc φW gW * m
        = φW (cassoc * g₁W) * m := by rw [hcassoc]
      _ = φW cassoc * (φW g₁W * m) := by rw [map_mul]; ring
      _ = φW cassoc * φW g₁W := by rw [hrel₁Wφ]
      _ = φW gW := by rw [← map_mul, hcassoc]
  have hm_pole : ∀ s : S, F.curve.marking a s ∈ D₂W.W →
      ∃ (N' : F.curve.total.Opens) (hN' : N' ≤ D₂W.W),
        F.curve.marking a s ∈ N' ∧ ∃ c : Γ(F.curve.total, N'),
          res[F.curve.total, (inf_le_inf_right Um (hN'.trans D₂W.le) :
              N' ⊓ Um ≤ r ⁻¹ᵁ Wz ⊓ Um)] m *
            res[F.curve.total, (inf_le_left.trans hN' :
              N' ⊓ Um ≤ D₂W.W)] D₂W.u =
          res[F.curve.total, (inf_le_left : N' ⊓ Um ≤ N')] c := by
    intro s hsW
    have hpsD1W : F.curve.marking a s ∈ D₁.W := by
      have hpsR : r (F.curve.marking a s) ∈ Wz := D₂W.le hsW
      have hpsV₁ : r (F.curve.marking a s) ∈ V₁ := hWle₁ hpsR
      have hpsrV₁ : F.curve.marking a s ∈ r ⁻¹ᵁ V₁ := hpsV₁
      have hpsnotUm : F.curve.marking a s ∉ Um := fun h =>
        (hUm (F.curve.marking a s)).mp h ⟨s, rfl⟩
      rcases Opens.mem_sup.mp (D₁.cover hpsrV₁) with h | h
      · exact absurd h hpsnotUm
      · exact h
    obtain ⟨N', hN'aff, hpsN', hN'le⟩ :=
      (Opens.isBasis_iff_nbhd.mp F.curve.total.isBasis_affineOpens)
        (show F.curve.marking a s ∈ D₂W.W ⊓ D₁.W from ⟨hsW, hpsD1W⟩)
    have hN'W : N' ≤ D₂W.W := hN'le.trans inf_le_left
    have hN'D1 : N' ≤ D₁.W := hN'le.trans inf_le_right
    have hkerN1 : (F.curve.marking a).ker.ideal ⟨N', hN'aff⟩ =
        Ideal.span {res[F.curve.total, hN'D1] D₁.u} := by
      rw [← (F.curve.marking a).ker.map_ideal (U := ⟨N', hN'aff⟩)
        (V := ⟨D₁.W, D₁.isAffine⟩) hN'D1, D₁.ker, Ideal.map_span,
        Set.image_singleton]
      rfl
    have hkerN2 : (F.curve.marking a).ker.ideal ⟨N', hN'aff⟩ =
        Ideal.span {res[F.curve.total, hN'W] D₂W.u} := by
      rw [← (F.curve.marking a).ker.map_ideal (U := ⟨N', hN'aff⟩)
        (V := ⟨D₂W.W, D₂W.isAffine⟩) hN'W, D₂W.ker, Ideal.map_span,
        Set.image_singleton]
      rfl
    have hmemc : res[F.curve.total, hN'W] D₂W.u ∈
        Ideal.span {res[F.curve.total, hN'D1] D₁.u} := by
      rw [← hkerN1, hkerN2]
      exact Ideal.mem_span_singleton_self _
    obtain ⟨c0, hc0⟩ := Ideal.mem_span_singleton'.mp hmemc
    refine ⟨N', hN'W, hpsN', c0, ?_⟩
    let hN3 : N' ⊓ Um ≤ N' := inf_le_left
    let hN1 : N' ⊓ Um ≤ r ⁻¹ᵁ Wz ⊓ Um :=
      inf_le_inf_right Um (hN'W.trans D₂W.le)
    let hN2 : N' ⊓ Um ≤ D₂W.W := hN3.trans hN'W
    have hNbasic : N' ⊓ Um ≤ F.curve.total.basicOpen D₁.u := by
      rw [D₁.basic_u]
      exact le_inf (inf_le_left.trans hN'D1) inf_le_right
    have hc0R : res[F.curve.total, hN3] c0 *
          res[F.curve.total, hN3.trans hN'D1] D₁.u =
        res[F.curve.total, hN3.trans hN'W] D₂W.u := by
      have h := congrArg (res[F.curve.total, hN3]) hc0
      rw [map_mul, functionRestrict_restrict, functionRestrict_restrict] at h
      exact h
    have hmulR : res[F.curve.total, hN1.trans hm₁] D₁.h *
          res[F.curve.total, hN3.trans hN'D1] D₁.u = 1 := by
      have h := congrArg (res[F.curve.total, hNbasic]) D₁.mul
      rw [map_mul, functionRestrict_restrict, functionRestrict_restrict,
        map_one] at h
      simpa using h
    have hmrestrict : res[F.curve.total, hN1] m =
        res[F.curve.total, hN1.trans hm₁] D₁.h := by
      change res[F.curve.total, hN1] (res[F.curve.total, hm₁] D₁.h) = _
      rw [functionRestrict_restrict]
    rw [hmrestrict, ← hc0R]
    calc res[F.curve.total, hN1.trans hm₁] D₁.h *
          (res[F.curve.total, hN3] c0 *
            res[F.curve.total, hN3.trans hN'D1] D₁.u)
        = res[F.curve.total, hN3] c0 *
            (res[F.curve.total, hN1.trans hm₁] D₁.h *
              res[F.curve.total, hN3.trans hN'D1] D₁.u) := by ring
      _ = res[F.curve.total, hN3] c0 * 1 := by rw [hmulR]
      _ = res[F.curve.total, hN3] c0 := mul_one _
  have hkerW' : (F.curve.marking a ≫ r).ker.ideal ⟨Wz, hWaffz⟩ =
      Ideal.span {gW} := by
    rw [ha]
    exact hkerW
  have hA2 := eq_poleData_h_of_normalized D₂W hWaffz hUm hrW
    (ha.trans hb.symm) hxUm gW hkerW' hregW hDrelW hDvanW m hm_pole hrelm hm_van
  have hleft : res[F.curve.total, hNT z] (res[F.curve.total, mV1] D₁.h) = m := by
    change res[F.curve.total, hNT z] (res[F.curve.total, mV1] D₁.h) = m
    rw [functionRestrict_restrict]
  have hright : res[F.curve.total, hNT z] (res[F.curve.total, mV2] D₂.h) = D₂W.h := by
    change res[F.curve.total, hNT z] (res[F.curve.total, mV2] D₂.h) = D₂W.h
    rw [functionRestrict_restrict]
    rw [← hD₂W]
  change res[F.curve.total, hNT z] (res[F.curve.total, mV1] D₁.h) =
    res[F.curve.total, hNT z] (res[F.curve.total, mV2] D₂.h)
  rw [hleft, hright, hA2]

/-- A normalized pole chart has pole function `1` outside the image of the marking. -/
theorem normalized_chart_h_eq_one_on_compl
    {V S : Scheme.{u}} {q : V ⟶ S} {n : ℕ}
    {F : PrestableMap q (n + 1)} {G : PrestableMap q n}
    {a : Fin (n + 1)} {i : Fin n}
    {r : F.curve.total ⟶ G.curve.total} {hr : r ≫ G.curve.toBase = F.curve.toBase}
    (hfib : IsForgottenMarkFiberContraction F G a r hr)
    (hF : Stack.GenusZero F.curve.toBase) (hG : Stack.GenusZero G.curve.toBase)
    (ha : F.curve.marking a ≫ r = G.curve.marking i)
    (Um : F.curve.total.Opens)
    (hUm : ∀ x, x ∈ Um ↔ x ∉ Set.range (F.curve.marking a))
    {Vc : G.curve.total.Opens} (hVc : IsAffineOpen Vc)
    {g : Γ(G.curve.total, Vc)} (hker : (G.curve.marking i).ker.ideal ⟨Vc, hVc⟩ =
      Ideal.span {g})
    (D : PoleData r (F.curve.marking a) Um Vc)
    (hDrel : pb[r, Vc, r ⁻¹ᵁ Vc ⊓ Um, inf_le_left] g * D.h =
      pb[r, Vc, r ⁻¹ᵁ Vc ⊓ Um, inf_le_left] g)
    (T : F.curve.total.Opens) (hTU : T ≤ r ⁻¹ᵁ Vc ⊓ Um)
    (hTb : T ≤ r ⁻¹ᵁ (G.curve.total.basicOpen g) ⊓ Um) :
    res[F.curve.total, hTU] D.h = 1 := by
  have hPr : IsProper r := by
    have : IsProper F.curve.toBase := F.curve.prestableFamily.toIsProper
    have : IsProper G.curve.toBase := G.curve.prestableFamily.toIsProper
    have : IsProper (r ≫ G.curve.toBase) := by rw [hr]; infer_instance
    exact IsProper.of_comp r G.curve.toBase
  haveI : IsProper r := hPr
  have : IsClosedImmersion (F.curve.marking a ≫ r) := by rw [ha]; infer_instance
  have : IsAffineHom (Um.ι ≫ r) := by
    let σ : Equiv.Perm (Fin (n + 1)) := Equiv.swap 0 a
    have hσ0 : σ 0 = a := by simp [σ]
    have hmark0 : (F.reindexMarkings σ).curve.marking 0 = F.curve.marking a := by
      change F.curve.marking (σ 0) = F.curve.marking a
      rw [hσ0]
    have hF' : Stack.GenusZero (F.reindexMarkings σ).curve.toBase := by
      change Stack.GenusZero (F.reindex σ.toEmbedding).curve.toBase
      rw [PrestableMap.reindex_curve, PointedPrestableFamily.reindex_toBase]
      exact hF
    have hfib' : IsForgottenMarkFiberContraction (F.reindexMarkings σ) G 0 r hr :=
      (isForgottenMarkFiberContraction_reindex_perm (F := F) (G := G) σ 0
        (ρ := r) (hρ := hr)).2 (by simpa [hσ0] using hfib)
    have hUm' : ∀ x, x ∈ Um ↔ x ∉ Set.range ((F.reindexMarkings σ).curve.marking 0) := by
      rw [hmark0]
      exact hUm
    exact isAffineHom_compl_marking_of_contraction hfib' hF' Um hUm'
  let U : F.curve.total.Opens := r ⁻¹ᵁ Vc ⊓ Um
  let u : Γ(F.curve.total, U) := pb[r, Vc, U, inf_le_left] g
  have hT : F.curve.total.basicOpen u = r ⁻¹ᵁ (G.curve.total.basicOpen g) ⊓ Um := by
    change F.curve.total.basicOpen (r.appLE Vc U inf_le_left g) = _
    rw [Scheme.basicOpen_appLE]
    ext z
    constructor
    · rintro ⟨⟨hzV, hzU⟩, hzg⟩
      exact ⟨hzg, hzU⟩
    · rintro ⟨hzg, hzU⟩
      exact ⟨⟨r.preimage_mono (G.curve.total.basicOpen_le g) hzg, hzU⟩, hzg⟩
  have hsub : T ≤ F.curve.total.basicOpen u := by
    rw [hT]
    exact hTb
  have hunitT : IsUnit (res[F.curve.total, hTU] u) :=
    AlgebraicGeometry.RingedSpace.isUnit_res_of_le_basicOpen
      F.curve.total.toLocallyRingedSpace.toRingedSpace u hTU hsub
  have hrelT : res[F.curve.total, hTU] u * res[F.curve.total, hTU] D.h =
      res[F.curve.total, hTU] u := by
    have h := congrArg (res[F.curve.total, hTU]) hDrel
    rw [map_mul] at h
    exact h
  obtain ⟨v, hv⟩ := hunitT.exists_left_inv
  have h2 := congrArg (fun z => v * z) hrelT
  rw [← mul_assoc, hv] at h2
  simpa using h2


/-- Existence of a section on the complement of the marking whose restriction to any normalized
pole chart is the pole function, whose restriction off the marking is `1`, and which vanishes
along the second marking. -/
theorem exists_canonicalBubbleCoord
    {V S : Scheme.{u}} {q : V ⟶ S} {n : ℕ}
    {F : PrestableMap q (n + 1)} {G : PrestableMap q n}
    {a b : Fin (n + 1)} {i : Fin n}
    {r : F.curve.total ⟶ G.curve.total} {hr : r ≫ G.curve.toBase = F.curve.toBase}
    (hfib : IsForgottenMarkFiberContraction F G a r hr)
    (hF : Stack.GenusZero F.curve.toBase) (hG : Stack.GenusZero G.curve.toBase)
    (hab : a ≠ b) (ha : F.curve.marking a ≫ r = G.curve.marking i)
    (hb : F.curve.marking b ≫ r = G.curve.marking i)
    (Um : F.curve.total.Opens)
    (hUm : ∀ x, x ∈ Um ↔ x ∉ Set.range (F.curve.marking a)) :
    ∃ h : Γ(F.curve.total, Um),
      (∀ {Vc : G.curve.total.Opens} (hVc : IsAffineOpen Vc)
          {g : Γ(G.curve.total, Vc)}
          (hgker : (G.curve.marking i).ker.ideal ⟨Vc, hVc⟩ = Ideal.span {g})
          (hgreg : g ∈ nonZeroDivisors Γ(G.curve.total, Vc))
          (D : PoleData r (F.curve.marking a) Um Vc),
          (pb[r, Vc, r ⁻¹ᵁ Vc ⊓ Um, inf_le_left] g * D.h =
            pb[r, Vc, r ⁻¹ᵁ Vc ⊓ Um, inf_le_left] g) →
          (∀ e : (F.curve.marking b ≫ r) ⁻¹ᵁ Vc ≤
              F.curve.marking b ⁻¹ᵁ (r ⁻¹ᵁ Vc ⊓ Um),
            (F.curve.marking b).appLE (r ⁻¹ᵁ Vc ⊓ Um)
              ((F.curve.marking b ≫ r) ⁻¹ᵁ Vc) e D.h = 0) →
          res[F.curve.total, (inf_le_right : r ⁻¹ᵁ Vc ⊓ Um ≤ Um)] h = D.h) ∧
      (let V₀ : G.curve.total.Opens :=
          ⟨(Set.range (G.curve.marking i))ᶜ,
            (G.curve.marking i).isClosedEmbedding.isClosed_range.isOpen_compl⟩;
        res[F.curve.total, (inf_le_right : r ⁻¹ᵁ V₀ ⊓ Um ≤ Um)] h = 1) ∧
      (∀ e : ⊤ ≤ (F.curve.marking b) ⁻¹ᵁ Um,
        (F.curve.marking b).appLE Um ⊤ e h = 0) := by
  classical
  choose W hWS hs V' hV' hVle hpre g hker hreg D hDrest using
    fun s : S => exists_normalized_poleData hfib hF hG hab ha hb Um hUm s
  let V₀ : G.curve.total.Opens :=
    ⟨(Set.range (G.curve.marking i))ᶜ,
      (G.curve.marking i).isClosedEmbedding.isClosed_range.isOpen_compl⟩
  have hbasic : ∀ s : S, G.curve.total.basicOpen (g s) = V' s ⊓ V₀ := by
    intro s
    have h := basicOpen_generator_eq_compl (hV' s) (g s) (hker s)
    simpa [V₀] using h
  have hxUm : ∀ t : S, F.curve.marking b t ∈ Um := fun t => (hUm _).mpr fun hmem => by
    obtain ⟨s', hs'⟩ := hmem
    exact (Set.disjoint_left.mp (F.curve.pairwise_disjoint_range hab)
      (Set.mem_range_self s')) ⟨t, hs'.symm⟩
  let O : Option S → F.curve.total.Opens := fun idx =>
    match idx with
    | none => r ⁻¹ᵁ V₀ ⊓ Um
    | some s => r ⁻¹ᵁ (V' s) ⊓ Um
  let sec : ∀ idx, Γ(F.curve.total, O idx) := fun idx =>
    match idx with
    | none => 1
    | some s => (D s).h
  have hOle : ∀ idx, O idx ≤ Um := fun idx => by
    cases idx with
    | none => exact inf_le_right
    | some s => exact inf_le_right
  have hcompat : TopCat.Presheaf.IsCompatible F.curve.total.sheaf.obj O sec := by
    intro i j
    change res[F.curve.total, (inf_le_left : O i ⊓ O j ≤ O i)] (sec i) =
      res[F.curve.total, (inf_le_right : O i ⊓ O j ≤ O j)] (sec j)
    cases i with
    | none =>
      cases j with
      | none => simp [sec]
      | some t =>
        have hTb : O none ⊓ O (some t) ≤
            r ⁻¹ᵁ (G.curve.total.basicOpen (g t)) ⊓ Um := by
          intro z hz
          have hzr : r z ∈ V' t ⊓ V₀ := ⟨hz.2.1, hz.1.1⟩
          have hzb : r z ∈ G.curve.total.basicOpen (g t) := by
            have h := hzr
            rwa [← hbasic t] at h
          exact ⟨hzb, hz.2.2⟩
        have hone := normalized_chart_h_eq_one_on_compl hfib hF hG ha Um hUm
          (hV' t) (hker t) (D t) (hDrest t).1
          (O none ⊓ O (some t)) (inf_le_right : O none ⊓ O (some t) ≤ O (some t)) hTb
        change res[F.curve.total, (inf_le_left : O none ⊓ O (some t) ≤ O none)]
            (1 : Γ(F.curve.total, O none)) =
          res[F.curve.total, (inf_le_right : O none ⊓ O (some t) ≤ O (some t))]
            ((D t).h)
        rw [map_one]
        exact hone.symm
    | some s =>
      cases j with
      | none =>
        have hTb : O (some s) ⊓ O none ≤
            r ⁻¹ᵁ (G.curve.total.basicOpen (g s)) ⊓ Um := by
          intro z hz
          have hzr : r z ∈ V' s ⊓ V₀ := ⟨hz.1.1, hz.2.1⟩
          have hzb : r z ∈ G.curve.total.basicOpen (g s) := by
            have h := hzr
            rwa [← hbasic s] at h
          exact ⟨hzb, hz.1.2⟩
        have hone := normalized_chart_h_eq_one_on_compl hfib hF hG ha Um hUm
          (hV' s) (hker s) (D s) (hDrest s).1
          (O (some s) ⊓ O none) (inf_le_left : O (some s) ⊓ O none ≤ O (some s)) hTb
        change res[F.curve.total, (inf_le_left : O (some s) ⊓ O none ≤ O (some s))]
            ((D s).h) =
          res[F.curve.total, (inf_le_right : O (some s) ⊓ O none ≤ O none)]
            (1 : Γ(F.curve.total, O none))
        rw [map_one]
        exact hone
      | some t =>
        have hchart := normalized_chart_h_eq_on_inter hfib hF hG hab ha hb Um hUm
          (hV' s) (hV' t) (hker s) (hker t) (hreg s) (hreg t) (D s) (D t)
          (hDrest s).1 (hDrest t).1 (hDrest s).2 (hDrest t).2
        have hTle : O (some s) ⊓ O (some t) ≤ r ⁻¹ᵁ (V' s ⊓ V' t) ⊓ Um := by
          intro z hz
          exact ⟨⟨hz.1.1, hz.2.1⟩, hz.1.2⟩
        have hres := congrArg (res[F.curve.total, hTle]) hchart
        rw [functionRestrict_restrict, functionRestrict_restrict] at hres
        change res[F.curve.total, (inf_le_left : O (some s) ⊓ O (some t) ≤ O (some s))]
            ((D s).h) =
          res[F.curve.total, (inf_le_right : O (some s) ⊓ O (some t) ≤ O (some t))]
            ((D t).h)
        simpa using hres
  have hcover : Um ≤ iSup O := by
    intro x hx
    rw [Opens.mem_iSup]
    by_cases hxr : r x ∈ Set.range (G.curve.marking i)
    · obtain ⟨s, hs_eq⟩ := hxr
      refine ⟨some s, ?_, hx⟩
      have hzW : s ∈ W s := hs s
      have hzV : s ∈ (G.curve.marking i) ⁻¹ᵁ V' s := by
        rw [hpre s]
        exact hzW
      have hmi : G.curve.marking i s ∈ V' s := hzV
      show r x ∈ V' s
      rw [← hs_eq]
      exact hmi
    · refine ⟨none, ?_, hx⟩
      show r x ∈ V₀
      exact hxr
  obtain ⟨h, hh, -⟩ :=
    F.curve.total.sheaf.existsUnique_gluing' O Um (fun idx => homOfLE (hOle idx))
      hcover sec hcompat
  change ∀ idx, res[F.curve.total, hOle idx] h = sec idx at hh
  refine ⟨h, ?_, ?_, ?_⟩
  · intro Vc hVc g' hgker hgreg Dc hDrel hDvan
    let T : F.curve.total.Opens := r ⁻¹ᵁ Vc ⊓ Um
    let N : Option S → F.curve.total.Opens := fun idx => O idx ⊓ T
    have hNT : ∀ idx, N idx ≤ T := fun _ => inf_le_right
    have hNcover : T ≤ iSup N := by
      intro x hx
      have hxO : x ∈ iSup O := hcover hx.2
      rw [Opens.mem_iSup] at hxO ⊢
      obtain ⟨idx, hxidx⟩ := hxO
      exact ⟨idx, hxidx, hx⟩
    refine F.curve.total.sheaf.eq_of_locally_eq' N T (fun idx => homOfLE (hNT idx))
      hNcover (res[F.curve.total, (inf_le_right : T ≤ Um)] h) Dc.h ?_
    intro idx
    change res[F.curve.total, hNT idx] (res[F.curve.total, (inf_le_right : T ≤ Um)] h) =
      res[F.curve.total, hNT idx] Dc.h
    have hL : res[F.curve.total, hNT idx] (res[F.curve.total, (inf_le_right : T ≤ Um)] h) =
        res[F.curve.total, (inf_le_left : N idx ≤ O idx)] (sec idx) := by
      have hL1 : res[F.curve.total, hNT idx] (res[F.curve.total, (inf_le_right : T ≤ Um)] h) =
          res[F.curve.total, (hNT idx).trans (inf_le_right : T ≤ Um)] h :=
        functionRestrict_restrict (hNT idx) (inf_le_right : T ≤ Um) h
      have hL2 : res[F.curve.total, (inf_le_left : N idx ≤ O idx)]
            (res[F.curve.total, hOle idx] h) =
          res[F.curve.total, (inf_le_left : N idx ≤ O idx).trans (hOle idx)] h :=
        functionRestrict_restrict (inf_le_left : N idx ≤ O idx) (hOle idx) h
      have hL3 : res[F.curve.total, (hNT idx).trans (inf_le_right : T ≤ Um)] h =
          res[F.curve.total, (inf_le_left : N idx ≤ O idx).trans (hOle idx)] h := rfl
      calc res[F.curve.total, hNT idx] (res[F.curve.total, (inf_le_right : T ≤ Um)] h)
          = res[F.curve.total, (hNT idx).trans (inf_le_right : T ≤ Um)] h := hL1
        _ = res[F.curve.total, (inf_le_left : N idx ≤ O idx).trans (hOle idx)] h := hL3
        _ = res[F.curve.total, (inf_le_left : N idx ≤ O idx)]
              (res[F.curve.total, hOle idx] h) := hL2.symm
        _ = res[F.curve.total, (inf_le_left : N idx ≤ O idx)] (sec idx) := by rw [hh idx]
    rw [hL]
    cases idx with
    | none =>
      change res[F.curve.total, (inf_le_left : N none ≤ O none)]
          (1 : Γ(F.curve.total, O none)) = res[F.curve.total, hNT none] Dc.h
      rw [map_one]
      have hbasicVc : G.curve.total.basicOpen g' = Vc ⊓ V₀ := by
        have h := basicOpen_generator_eq_compl hVc g' hgker
        simpa [V₀] using h
      have hTb : N none ≤ r ⁻¹ᵁ (G.curve.total.basicOpen g') ⊓ Um := by
        intro z hz
        have hzr : r z ∈ Vc ⊓ V₀ := ⟨hz.2.1, hz.1.1⟩
        have hzb : r z ∈ G.curve.total.basicOpen g' := by
          have h := hzr
          rwa [← hbasicVc] at h
        exact ⟨hzb, hz.2.2⟩
      have hone := normalized_chart_h_eq_one_on_compl hfib hF hG ha Um hUm
        hVc hgker Dc hDrel (N none) (hNT none) hTb
      exact hone.symm
    | some t =>
      have hchart := normalized_chart_h_eq_on_inter hfib hF hG hab ha hb Um hUm
        (hV' t) hVc (hker t) hgker (hreg t) hgreg (D t) Dc
        (hDrest t).1 hDrel (hDrest t).2 hDvan
      have hNle : N (some t) ≤ r ⁻¹ᵁ (V' t ⊓ Vc) ⊓ Um := by
        intro z hz
        exact ⟨⟨hz.1.1, hz.2.1⟩, hz.1.2⟩
      have hres := congrArg (res[F.curve.total, hNle]) hchart
      rw [functionRestrict_restrict, functionRestrict_restrict] at hres
      change res[F.curve.total, (inf_le_left : N (some t) ≤ O (some t))] ((D t).h) =
        res[F.curve.total, hNT (some t)] Dc.h
      simpa using hres
  · change res[F.curve.total, (inf_le_right : r ⁻¹ᵁ V₀ ⊓ Um ≤ Um)] h = 1
    simpa [O, sec] using hh none
  · intro e
    let gsec : Γ(S, ⊤) := (F.curve.marking b).appLE Um ⊤ e h
    let N : S → S.Opens := fun s => (F.curve.marking b ≫ r) ⁻¹ᵁ V' s
    have hNle : ∀ s, N s ≤ ⊤ := fun s => le_top
    have hcoverN : (⊤ : S.Opens) ≤ iSup N := by
      intro z _
      rw [Opens.mem_iSup]
      refine ⟨z, ?_⟩
      have hzW : z ∈ W z := hs z
      have hzV : z ∈ (G.curve.marking i) ⁻¹ᵁ V' z := by
        rw [hpre z]
        exact hzW
      have hmarkz : G.curve.marking i z ∈ V' z := hzV
      change (F.curve.marking b ≫ r) z ∈ V' z
      rw [hb]
      exact hmarkz
    refine S.sheaf.eq_of_locally_eq' N ⊤ (fun s => homOfLE (hNle s)) hcoverN
      gsec 0 ?_
    intro s
    change res[S, hNle s] gsec = res[S, hNle s] 0
    rw [map_zero]
    have hNmark : N s ≤ (F.curve.marking b) ⁻¹ᵁ O (some s) := by
      intro z hz
      have hz' : (F.curve.marking b ≫ r) z ∈ V' s := hz
      have hzv : r (F.curve.marking b z) ∈ V' s := by
        simpa [Scheme.Hom.comp_apply] using hz'
      exact ⟨hzv, hxUm z⟩
    have eUm : N s ≤ (F.curve.marking b) ⁻¹ᵁ Um := fun z hz => (hNmark hz).2
    have hmap : res[S, hNle s] gsec =
        (F.curve.marking b).appLE Um (N s) eUm h := by
      change res[S, hNle s] ((F.curve.marking b).appLE Um ⊤ e h) = _
      have hcomp := Scheme.Hom.appLE_map (F.curve.marking b) e
        (Quiver.Hom.op (homOfLE (hNle s)))
      exact congrArg (fun ψ => CommRingCat.Hom.hom ψ h) hcomp
    rw [hmap]
    have hrestrict := appLE_functionRestrict (F.curve.marking b)
      (hNmark : N s ≤ (F.curve.marking b) ⁻¹ᵁ O (some s))
      (hOle (some s)) h
    rw [← hrestrict]
    have hresO : res[F.curve.total, hOle (some s)] h = (D s).h := by
      change res[F.curve.total, hOle (some s)] h = sec (some s)
      exact hh (some s)
    rw [hresO]
    exact (hDrest s).2 hNmark


/-- The canonical bubble coordinate on the complement of the first marking: a function whose
restriction to every normalized pole chart is the pole function, which is `1` off the marking,
and which vanishes along the second marking. -/
noncomputable def canonicalBubbleCoord
    {V S : Scheme.{u}} {q : V ⟶ S} {n : ℕ}
    {F : PrestableMap q (n + 1)} {G : PrestableMap q n}
    {a b : Fin (n + 1)} {i : Fin n}
    {r : F.curve.total ⟶ G.curve.total} {hr : r ≫ G.curve.toBase = F.curve.toBase}
    (hfib : IsForgottenMarkFiberContraction F G a r hr)
    (hF : Stack.GenusZero F.curve.toBase) (hG : Stack.GenusZero G.curve.toBase)
    (hab : a ≠ b) (ha : F.curve.marking a ≫ r = G.curve.marking i)
    (hb : F.curve.marking b ≫ r = G.curve.marking i)
    (Um : F.curve.total.Opens)
    (hUm : ∀ x, x ∈ Um ↔ x ∉ Set.range (F.curve.marking a)) :
    Γ(F.curve.total, Um) :=
  Classical.choose (exists_canonicalBubbleCoord hfib hF hG hab ha hb Um hUm)

/-- The canonical bubble coordinate restricts to the pole function on every normalized pole
chart. -/
theorem canonicalBubbleCoord_restrict_chart
    {V S : Scheme.{u}} {q : V ⟶ S} {n : ℕ}
    {F : PrestableMap q (n + 1)} {G : PrestableMap q n}
    {a b : Fin (n + 1)} {i : Fin n}
    {r : F.curve.total ⟶ G.curve.total} {hr : r ≫ G.curve.toBase = F.curve.toBase}
    (hfib : IsForgottenMarkFiberContraction F G a r hr)
    (hF : Stack.GenusZero F.curve.toBase) (hG : Stack.GenusZero G.curve.toBase)
    (hab : a ≠ b) (ha : F.curve.marking a ≫ r = G.curve.marking i)
    (hb : F.curve.marking b ≫ r = G.curve.marking i)
    (Um : F.curve.total.Opens)
    (hUm : ∀ x, x ∈ Um ↔ x ∉ Set.range (F.curve.marking a))
    {Vc : G.curve.total.Opens} (hVc : IsAffineOpen Vc)
    {g : Γ(G.curve.total, Vc)}
    (hgker : (G.curve.marking i).ker.ideal ⟨Vc, hVc⟩ = Ideal.span {g})
    (hgreg : g ∈ nonZeroDivisors Γ(G.curve.total, Vc))
    (D : PoleData r (F.curve.marking a) Um Vc)
    (hDrel : pb[r, Vc, r ⁻¹ᵁ Vc ⊓ Um, inf_le_left] g * D.h =
      pb[r, Vc, r ⁻¹ᵁ Vc ⊓ Um, inf_le_left] g)
    (hDvan : ∀ e : (F.curve.marking b ≫ r) ⁻¹ᵁ Vc ≤
        F.curve.marking b ⁻¹ᵁ (r ⁻¹ᵁ Vc ⊓ Um),
      (F.curve.marking b).appLE (r ⁻¹ᵁ Vc ⊓ Um)
        ((F.curve.marking b ≫ r) ⁻¹ᵁ Vc) e D.h = 0) :
    res[F.curve.total, (inf_le_right : r ⁻¹ᵁ Vc ⊓ Um ≤ Um)]
      (canonicalBubbleCoord hfib hF hG hab ha hb Um hUm) = D.h := by
  unfold canonicalBubbleCoord
  exact (Classical.choose_spec (exists_canonicalBubbleCoord hfib hF hG hab ha hb Um hUm)).1
    (Vc := Vc) (g := g) hVc hgker hgreg D hDrel hDvan

/-- The canonical bubble coordinate is `1` away from the image of the marking. -/
theorem canonicalBubbleCoord_restrict_compl
    {V S : Scheme.{u}} {q : V ⟶ S} {n : ℕ}
    {F : PrestableMap q (n + 1)} {G : PrestableMap q n}
    {a b : Fin (n + 1)} {i : Fin n}
    {r : F.curve.total ⟶ G.curve.total} {hr : r ≫ G.curve.toBase = F.curve.toBase}
    (hfib : IsForgottenMarkFiberContraction F G a r hr)
    (hF : Stack.GenusZero F.curve.toBase) (hG : Stack.GenusZero G.curve.toBase)
    (hab : a ≠ b) (ha : F.curve.marking a ≫ r = G.curve.marking i)
    (hb : F.curve.marking b ≫ r = G.curve.marking i)
    (Um : F.curve.total.Opens)
    (hUm : ∀ x, x ∈ Um ↔ x ∉ Set.range (F.curve.marking a)) :
    let V₀ : G.curve.total.Opens :=
        ⟨(Set.range (G.curve.marking i))ᶜ,
          (G.curve.marking i).isClosedEmbedding.isClosed_range.isOpen_compl⟩;
      res[F.curve.total, (inf_le_right : r ⁻¹ᵁ V₀ ⊓ Um ≤ Um)]
        (canonicalBubbleCoord hfib hF hG hab ha hb Um hUm) = 1 := by
  unfold canonicalBubbleCoord
  exact (Classical.choose_spec (exists_canonicalBubbleCoord hfib hF hG hab ha hb Um hUm)).2.1

/-- The canonical bubble coordinate vanishes along the second marking. -/
theorem canonicalBubbleCoord_marking_b
    {V S : Scheme.{u}} {q : V ⟶ S} {n : ℕ}
    {F : PrestableMap q (n + 1)} {G : PrestableMap q n}
    {a b : Fin (n + 1)} {i : Fin n}
    {r : F.curve.total ⟶ G.curve.total} {hr : r ≫ G.curve.toBase = F.curve.toBase}
    (hfib : IsForgottenMarkFiberContraction F G a r hr)
    (hF : Stack.GenusZero F.curve.toBase) (hG : Stack.GenusZero G.curve.toBase)
    (hab : a ≠ b) (ha : F.curve.marking a ≫ r = G.curve.marking i)
    (hb : F.curve.marking b ≫ r = G.curve.marking i)
    (Um : F.curve.total.Opens)
    (hUm : ∀ x, x ∈ Um ↔ x ∉ Set.range (F.curve.marking a))
    (e : ⊤ ≤ (F.curve.marking b) ⁻¹ᵁ Um) :
    (F.curve.marking b).appLE Um ⊤ e
      (canonicalBubbleCoord hfib hF hG hab ha hb Um hUm) = 0 := by
  unfold canonicalBubbleCoord
  exact (Classical.choose_spec (exists_canonicalBubbleCoord hfib hF hG hab ha hb Um hUm)).2.2 e

end HodgeAtoms
