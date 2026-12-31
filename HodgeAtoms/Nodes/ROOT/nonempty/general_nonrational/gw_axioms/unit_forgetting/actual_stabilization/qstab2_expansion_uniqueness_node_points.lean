module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.forgotten_mark_fiber_contraction
public import HodgeAtoms.Nodes.«def».stack_layer.genus_zero
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.qstab2_expansion_uniqueness_two_nodes
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.forgotten_mark_fiber_contraction.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.qstab2_expansion_uniqueness_pullback
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.qstab2_expansion_uniqueness_L1_fibre
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.valuative_uniqueness.component_smooth_interior
import StacksFrontier.AlgebraicGeometry.Curves.VanishingResults.SubcurveFieldExtension
import StacksFrontier.Deformation.Examples.Geometric.SmoothingReduced
import StacksFrontier.AlgebraicGeometry.Morphisms.Smooth.SmoothAtIso
import StacksFrontier.AlgebraicGeometry.Morphisms.Smooth.LocusBaseChange
import TauCeti.AlgebraicGeometry.Curves.Node.FiniteEtale
import TauCeti.AlgebraicGeometry.Scheme.ConstantOnClosed

public section

open CategoryTheory AlgebraicGeometry Limits TopologicalSpace
open TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry

namespace HodgeAtoms

universe u

/-- A non-smooth point of a component `E` of a prestable curve over an algebraically closed field
with `H¹ = 0` has a generization outside `E`. -/
theorem exists_generization_notMem_of_notMem_smoothLocus {K : Type u} [Field K] [IsAlgClosed K]
    {n : ℕ} (C : PointedPrestableFamily (Spec (.of K)) n)
    (hX : Subsingleton (Scheme.Modules.Cohomology
      (SheafOfModules.unit C.total.ringCatSheaf) 1))
    {E : Set C.total} (hE : E ∈ irreducibleComponents C.total) {a : C.total}
    (ha : a ∉ C.toBase.smoothLocus) : ∃ a' : C.total, a' ⤳ a ∧ a' ∉ E := by
  have : PrestableFamily C.toBase := C.prestableFamily
  have : IsProper C.toBase := C.prestableFamily.toIsProper
  have : AlgebraicGeometry.IsNoetherian C.total :=
    Stacks.AlgebraicGeometry.isNoetherian_of_isProper K C.toBase
  have hint : ∀ E ∈ irreducibleComponents C.total, interior E ⊆ C.toBase.smoothLocus :=
    fun E hE => Stack.interior_subset_smoothLocus_of_mem_irreducibleComponents K C.toBase hX hE
  have hfin : (irreducibleComponents C.total \ {E}).Finite :=
    (NoetherianSpace.finite_irreducibleComponents (α := C.total)).subset Set.sdiff_subset
  have hclosed : IsClosed (⋃ Z ∈ irreducibleComponents C.total \ {E}, Z) :=
    hfin.isClosed_biUnion fun Z hZ => isClosed_of_mem_irreducibleComponents Z hZ.1
  have hacl : a ∈ closure Eᶜ := by
    rw [closure_compl]
    exact fun h => ha (hint E hE h)
  have hsub : Eᶜ ⊆ ⋃ Z ∈ irreducibleComponents C.total \ {E}, Z := by
    intro z hz
    refine Set.mem_biUnion (x := irreducibleComponent z)
      ⟨irreducibleComponent_mem_irreducibleComponents z, ?_⟩ mem_irreducibleComponent
    intro h
    rw [Set.mem_singleton_iff] at h
    exact hz (h ▸ mem_irreducibleComponent)
  have haU := closure_minimal hsub hclosed hacl
  rw [Set.mem_iUnion₂] at haU
  obtain ⟨Z, ⟨hZ, hZE⟩, haZ⟩ := haU
  have hZc : IsClosed Z := isClosed_of_mem_irreducibleComponents Z hZ
  refine ⟨hZ.1.genericPoint, ?_, ?_⟩
  · exact (hZ.1.isGenericPoint_genericPoint hZc).specializes haZ
  · intro h
    have hEc : IsClosed E := isClosed_of_mem_irreducibleComponents E hE
    have hZsub : Z ⊆ E := by
      rw [← (hZ.1.isGenericPoint_genericPoint hZc).def]
      exact hEc.closure_subset_iff.mpr (Set.singleton_subset_iff.mpr h)
    exact hZE (Set.Subset.antisymm hZsub (hZ.2 hE.1 hZsub))

/-- **Two geometric points over a non-smooth point of the target.** Let `r : F ⟶ G` be a
forgotten-first-mark contraction of genus-zero prestable maps, and `y` a geometric point of `G`
which is the image of the first marking and not smooth. Then over `y` there are two distinct
geometric points `a`, `b` of `F` off the first marking, each a specialization of a point
which lies over the same point of the base and is mapped by `r` outside the image of the section
`marking 0 ≫ r`. -/
theorem exists_two_points_of_notMem_smoothLocus {V S : Scheme.{u}} {q : V ⟶ S} {n : ℕ}
    {F : PrestableMap q (n + 1)} {G : PrestableMap q n}
    {r : F.curve.total ⟶ G.curve.total} {hr : r ≫ G.curve.toBase = F.curve.toBase}
    (hfib : IsForgottenMarkFiberContraction F G 0 r hr)
    (hF : Stack.GenusZero F.curve.toBase)
    (hmarks : ∀ i : Fin n, F.curve.marking i.succ ≫ r = G.curve.marking i)
    (K : Type u) [Field K] [IsAlgClosed K] (t : Spec (.of K) ⟶ S)
    (y : Spec (.of K) ⟶ G.curve.total) (hy : y ≫ G.curve.toBase = t)
    (hyδ : y = t ≫ F.curve.marking 0 ≫ r)
    (hysm : y (IsLocalRing.closedPoint K) ∉ G.curve.toBase.smoothLocus) :
    ∃ a b : Spec (.of K) ⟶ F.curve.total,
      a ≫ F.curve.toBase = t ∧ b ≫ F.curve.toBase = t ∧ a ≫ r = y ∧ b ≫ r = y ∧ a ≠ b ∧
      a (IsLocalRing.closedPoint K) ∉ Set.range (F.curve.marking 0) ∧
      b (IsLocalRing.closedPoint K) ∉ Set.range (F.curve.marking 0) ∧
      (∃ z : F.curve.total, z ⤳ a (IsLocalRing.closedPoint K) ∧
        F.curve.toBase z = t (IsLocalRing.closedPoint K) ∧
        r z ∉ Set.range (F.curve.marking 0 ≫ r)) ∧
      (∃ z : F.curve.total, z ⤳ b (IsLocalRing.closedPoint K) ∧
        F.curve.toBase z = t (IsLocalRing.closedPoint K) ∧
        r z ∉ Set.range (F.curve.marking 0 ≫ r)) := by
  have hpt : ∀ x : Spec (.of K), x = IsLocalRing.closedPoint K := fun x =>
    Subsingleton.elim (α := PrimeSpectrum K) _ _
  have : PrestableFamily F.curve.toBase := F.curve.prestableFamily
  have : PrestableFamily G.curve.toBase := G.curve.prestableFamily
  have : IsProper F.curve.toBase := F.curve.prestableFamily.toIsProper
  have : IsProper G.curve.toBase := G.curve.prestableFamily.toIsProper
  have : PrestableFamily (F.pullback t).curve.toBase := (F.pullback t).curve.prestableFamily
  have : PrestableFamily (G.pullback t).curve.toBase := (G.pullback t).curve.prestableFamily
  have : IsProper (F.pullback t).curve.toBase := (F.pullback t).curve.prestableFamily.toIsProper
  have : AlgebraicGeometry.IsNoetherian (F.pullback t).curve.total :=
    Stacks.AlgebraicGeometry.isNoetherian_of_isProper K (F.pullback t).curve.toBase
  have hX : Subsingleton (Scheme.Modules.Cohomology
      (SheafOfModules.unit (F.pullback t).curve.total.ringCatSheaf) 1) := hF K t
  haveI : LocallyOfFinitePresentation (F.pullback t).curve.toBase :=
    (inferInstance : LocallyOfFinitePresentation (pullback.snd F.curve.toBase t))
  haveI : LocallyOfFinitePresentation (G.pullback t).curve.toBase :=
    (inferInstance : LocallyOfFinitePresentation (pullback.snd G.curve.toBase t))
  obtain ⟨rt, hrtdef⟩ : ∃ rt : pullback F.curve.toBase t ⟶ pullback G.curve.toBase t,
      rt = pullback.map F.curve.toBase t G.curve.toBase t r (𝟙 _) (𝟙 _)
        (by simpa using hr.symm) (by simp) := ⟨_, rfl⟩
  have hm : rt ≫ pullback.fst G.curve.toBase t = pullback.fst F.curve.toBase t ≫ r := by
    rw [hrtdef]
    exact pullback.lift_fst _ _ _
  have hms : rt ≫ pullback.snd G.curve.toBase t = pullback.snd F.curve.toBase t := by
    rw [hrtdef]
    exact (pullback.lift_snd _ _ _).trans (Category.comp_id _)
  set g : pullback F.curve.toBase t ⟶ F.curve.total := pullback.fst F.curve.toBase t with hg
  set g' : pullback G.curve.toBase t ⟶ G.curve.total := pullback.fst G.curve.toBase t with hg'
  set m0 : Spec (.of K) ⟶ pullback F.curve.toBase t := (F.pullback t).curve.marking 0 with hm0
  have hm0base : m0 ≫ (F.pullback t).curve.toBase = 𝟙 _ := (F.pullback t).curve.marking_comp_toBase 0
  have hm0g : m0 ≫ g = t ≫ F.curve.marking 0 := F.curve.pullback_marking_fst t 0
  have hm0y : m0 ≫ rt ≫ g' = y := by
    rw [hm, ← Category.assoc, hm0g, Category.assoc, hyδ]
  have hm0y' : g' (rt (m0 (IsLocalRing.closedPoint K))) = y (IsLocalRing.closedPoint K) := by
    change (m0 ≫ rt ≫ g') (IsLocalRing.closedPoint K) = _
    rw [hm0y]
  have h := (isForgottenMarkFiberContraction_iff F G 0 r hr).mp hfib K t
  dsimp only at h
  rw [← hrtdef] at h
  change (IsIso rt ∨ _) ∧ _ at h
  obtain ⟨hcases, -, hex⟩ := h
  rcases hcases with hiso | ⟨E, hE, hmE, hsp⟩
  · exfalso
    let rt' : (F.pullback t).curve.total ⟶ (G.pullback t).curve.total := rt
    haveI : IsIso rt' := hiso
    have hms' : rt' ≫ (G.pullback t).curve.toBase = (F.pullback t).curve.toBase := hms
    have h1 := Stacks.AlgebraicGeometry.Scheme.Hom.smoothLocus_eq_preimage_of_iso (asIso rt')
      (Iso.refl (Spec (.of K))) (F.pullback t).curve.toBase (G.pullback t).curve.toBase
      (by rw [Iso.refl_hom, Category.comp_id]; exact hms')
    have h2 : m0 (IsLocalRing.closedPoint K) ∈ (F.pullback t).curve.toBase.smoothLocus :=
      (F.pullback t).curve.range_marking_subset_smoothLocus 0 ⟨IsLocalRing.closedPoint K, rfl⟩
    have h2' : (asIso rt').hom (m0 (IsLocalRing.closedPoint K)) ∈
        (G.pullback t).curve.toBase.smoothLocus :=
      Eq.mp (congrArg (fun U : (F.pullback t).curve.total.Opens =>
        m0 (IsLocalRing.closedPoint K) ∈ U) h1) h2
    have h3 := Stacks.AlgebraicGeometry.Scheme.Hom.smoothLocus_eq_preimage_of_isPullback
      (IsPullback.of_hasPullback G.curve.toBase t)
      (Or.inl (inferInstance : Flat G.curve.toBase))
    have h4 : g' ((asIso rt').hom (m0 (IsLocalRing.closedPoint K))) ∈
        G.curve.toBase.smoothLocus :=
      Eq.mp (congrArg (fun U : (G.pullback t).curve.total.Opens =>
        (asIso rt').hom (m0 (IsLocalRing.closedPoint K)) ∈ U) h3) h2'
    exact hysm (hm0y' ▸ h4)
  obtain ⟨p, hp, hpre, -, -⟩ := hex E hE hmE hsp
  change rt ⁻¹' {p} = E at hpre
  have hfibE : ∀ z, z ∈ E ↔ rt z = p := fun z => by
    rw [← hpre]
    exact Iff.rfl
  have hm0E : m0 (IsLocalRing.closedPoint K) ∈ E := hmE rfl
  have hmp : rt (m0 (IsLocalRing.closedPoint K)) = p := (hfibE _).mp hm0E
  have hpy : g' p = y (IsLocalRing.closedPoint K) := by rw [← hmp]; exact hm0y'
  have hmarkst : ∀ i : Fin n, (F.pullback t).curve.marking i.succ ≫ rt =
      (G.pullback t).curve.marking i := by
    intro i
    refine pullback.hom_ext ?_ ?_
    · have h1 := F.curve.pullback_marking_fst t i.succ
      have h2 := G.curve.pullback_marking_fst t i
      refine (Category.assoc _ _ _).trans
        ((congrArg ((F.pullback t).curve.marking i.succ ≫ ·) hm).trans ?_)
      refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ r) h1).trans ?_)
      exact (Category.assoc _ _ _).trans ((congrArg (t ≫ ·) (hmarks i)).trans h2.symm)
    · refine (Category.assoc _ _ _).trans
        ((congrArg ((F.pullback t).curve.marking i.succ ≫ ·) hms).trans ?_)
      exact (((F.curve.pullback t).marking_comp_toBase i.succ).trans
        ((G.curve.pullback t).marking_comp_toBase i).symm)
  have hmE' : ∀ i : Fin (n + 1), i ≠ 0 → ∀ s, (F.pullback t).curve.marking i s ∉ E := by
    intro i hi s hs
    obtain ⟨j, rfl⟩ := Fin.exists_succ_eq.mpr hi
    have h1 : rt ((F.pullback t).curve.marking j.succ s) = p := (hfibE _).mp hs
    have h2 : (G.pullback t).curve.marking j s = p := by
      rw [← h1, ← hmarkst j]
      rfl
    apply hysm
    rw [← hpy, ← h2]
    have h3 : g' ((G.pullback t).curve.marking j s) = G.curve.marking j (t s) :=
      by exact congrArg (fun f => f s) (G.curve.pullback_marking_fst t j)
    rw [h3]
    exact G.curve.range_marking_subset_smoothLocus j ⟨t s, rfl⟩
  obtain ⟨a₀, b₀, ha₀E, hb₀E, hab₀, ha₀, hb₀⟩ :=
    exists_two_notMem_smoothLocus_of_specialPointCount_eq_three (F.pullback t).curve hX
      hE.mem_irreducibleComponents 0 hsp hmE'
  have hfinC : (((F.pullback t).curve.toBase.smoothLocus :
      Set (F.pullback t).curve.total)ᶜ).Finite := by
    letI : (F.pullback t).curve.total.Over (Spec (.of K)) := ⟨(F.pullback t).curve.toBase⟩
    haveI : IsProper ((F.pullback t).curve.total ↘ Spec (.of K)) :=
      (inferInstance : IsProper (F.pullback t).curve.toBase)
    exact Scheme.finite_compl_smoothLocus (K := K) (F.pullback t).curve.total
      (F.pullback t).curve.prestableFamily.atWorstNodalOfRelativeDimensionOne
  have hclosed : ∀ (T : Scheme.{u}) (P : PointedPrestableFamily T (n + 1)),
      IsClosedImmersion (P.marking 0) := by
    intro T P
    have : IsProper P.toBase := P.prestableFamily.toIsProper
    have : IsClosedImmersion (P.marking 0 ≫ P.toBase) := by
      rw [P.marking_comp_toBase 0]; infer_instance
    exact IsClosedImmersion.of_comp (P.marking 0) P.toBase
  haveI hmcl0 : IsClosedImmersion (F.curve.marking 0) := hclosed _ F.curve
  haveI hmcl : IsClosedImmersion m0 := hclosed _ (F.pullback t).curve
  have hker : m0.ker = (F.curve.marking 0).ker.comap g :=
    markingPullback_ker F.curve t 0
  have hrange : ∀ x : (F.pullback t).curve.total,
      g x ∈ Set.range (F.curve.marking 0) → x ∈ Set.range m0 := by
    intro x hx
    have h1 : x ∈ (m0.ker.support : Set ↥(pullback F.curve.toBase t)) := by
      rw [hker, Scheme.IdealSheafData.support_comap]
      change g x ∈ ((F.curve.marking 0).ker.support : Set F.curve.total)
      rw [Scheme.Hom.support_ker]
      exact subset_closure hx
    rw [Scheme.Hom.support_ker, m0.isClosedEmbedding.isClosed_range.closure_eq] at h1
    exact h1
  haveI : LocallyOfFiniteType (F.pullback t).curve.toBase := inferInstance
  haveI : LocallyOfFiniteType (G.pullback t).curve.toBase := inferInstance
  haveI : Subsingleton (Spec (.of K)) := ⟨fun x y => (hpt x).trans (hpt y).symm⟩
  have hσ : (F.curve.marking 0 ≫ r) ≫ G.curve.toBase = 𝟙 S := by
    rw [Category.assoc, hr, F.curve.marking_comp_toBase 0]
  have hsub := Scheme.Hom.subsingleton_preimage_range_pullback_fst G.curve.toBase t hσ
  have hpδ : g' p ∈ Set.range (F.curve.marking 0 ≫ r) := by
    rw [hpy, hyδ]
    exact ⟨t (IsLocalRing.closedPoint K), rfl⟩
  have key : ∀ a₀ : (F.pullback t).curve.total, a₀ ∈ E →
      a₀ ∉ (F.pullback t).curve.toBase.smoothLocus →
      ∃ (a : Spec (.of K) ⟶ F.curve.total) (a₀' : Spec (.of K) ⟶ pullback F.curve.toBase t),
        a₀' (IsLocalRing.closedPoint K) = a₀ ∧
        a₀' ≫ pullback.snd F.curve.toBase t = 𝟙 _ ∧ a₀' ≫ g = a ∧
        a ≫ F.curve.toBase = t ∧ a ≫ r = y ∧
        a (IsLocalRing.closedPoint K) ∉ Set.range (F.curve.marking 0) ∧
        (∃ z : F.curve.total, z ⤳ a (IsLocalRing.closedPoint K) ∧
          F.curve.toBase z = t (IsLocalRing.closedPoint K) ∧
          r z ∉ Set.range (F.curve.marking 0 ≫ r)) := by
    intro a₀ haE ha
    have hA : IsClosed ({a₀} : Set (F.pullback t).curve.total) :=
      Stacks.Deformation.Examples.Smoothing.isClosed_singleton_of_notMem_smoothLocus K
        (F.pullback t).curve.toBase hfinC ha
    let a₁ : Spec (.of K) ⟶ (F.pullback t).curve.total :=
      pointOfClosedPoint (F.pullback t).curve.toBase a₀ hA
    have ha₁base : a₁ ≫ (F.pullback t).curve.toBase = 𝟙 _ :=
      pointOfClosedPoint_comp (F.pullback t).curve.toBase a₀ hA
    have ha₁pt : a₁ (IsLocalRing.closedPoint K) = a₀ :=
      pointOfClosedPoint_apply (F.pullback t).curve.toBase a₀ hA _
    set a₀' : Spec (.of K) ⟶ pullback F.curve.toBase t := a₁ with ha₀'def
    have ha₀'base : a₀' ≫ pullback.snd F.curve.toBase t = 𝟙 _ := ha₁base
    have ha₀'pt : a₀' (IsLocalRing.closedPoint K) = a₀ := ha₁pt
    have hrta : a₀' ≫ rt = m0 ≫ rt := by
      refine ext_of_apply_closedPoint_eq (X := (G.pullback t).curve.total)
        (f := a₀' ≫ rt) (g := m0 ≫ rt) (G.pullback t).curve.toBase ?_ ?_ ?_
      · exact (Category.assoc a₀' rt (pullback.snd G.curve.toBase t)).trans
          ((congrArg (a₀' ≫ ·) hms).trans ha₀'base)
      · exact (Category.assoc m0 rt (pullback.snd G.curve.toBase t)).trans
          ((congrArg (m0 ≫ ·) hms).trans hm0base)
      · change rt (a₀' (IsLocalRing.closedPoint K)) = rt (m0 (IsLocalRing.closedPoint K))
        rw [ha₀'pt, hmp]
        exact (hfibE _).mp haE
    refine ⟨a₀' ≫ g, a₀', ha₀'pt, ha₀'base, rfl, ?_, ?_, ?_, ?_⟩
    · rw [Category.assoc a₀' g F.curve.toBase, pullback.condition, ← Category.assoc, ha₀'base,
        Category.id_comp]
    · rw [Category.assoc a₀' g r, ← hm, ← Category.assoc, hrta, Category.assoc, hm0y]
    · rintro ⟨s, hs⟩
      have h1 : a₀ ∈ Set.range m0 := by
        apply hrange
        rw [← ha₀'pt]
        exact ⟨s, hs⟩
      obtain ⟨s', hs'⟩ := h1
      apply ha
      rw [← hs', hpt s']
      exact (F.pullback t).curve.range_marking_subset_smoothLocus 0
        ⟨IsLocalRing.closedPoint K, rfl⟩
    · obtain ⟨a', haa, ha'⟩ := exists_generization_notMem_of_notMem_smoothLocus
        (F.pullback t).curve hX hE.mem_irreducibleComponents ha
      refine ⟨g a', ?_, ?_, ?_⟩
      · change g a' ⤳ (a₀' ≫ g) (IsLocalRing.closedPoint K)
        have : (a₀' ≫ g) (IsLocalRing.closedPoint K) = g a₀ := by
          change g (a₀' (IsLocalRing.closedPoint K)) = _
          rw [ha₀'pt]
        rw [this]
        exact haa.map g.continuous
      · have h1 : g ≫ F.curve.toBase = pullback.snd F.curve.toBase t ≫ t := pullback.condition
        change (g ≫ F.curve.toBase) a' = t (IsLocalRing.closedPoint K)
        rw [h1]
        change t ((F.pullback t).curve.toBase a') = _
        rw [hpt ((F.pullback t).curve.toBase a')]
      · rintro ⟨s, hs⟩
        apply ha'
        rw [hfibE]
        have h1 : g' (rt a') = (F.curve.marking 0 ≫ r) s := by
          change (rt ≫ g') a' = _
          rw [hm]
          exact hs.symm
        exact hsub ⟨s, h1.symm⟩ hpδ ▸ rfl
  obtain ⟨a, a₀', ha₀'pt, ha₀'b, ha₀'g, hat, har, hamk, hza⟩ := key a₀ ha₀E ha₀
  obtain ⟨b, b₀', hb₀'pt, hb₀'b, hb₀'g, hbt, hbr, hbmk, hzb⟩ := key b₀ hb₀E hb₀
  refine ⟨a, b, hat, hbt, har, hbr, fun hab => hab₀ ?_, hamk, hbmk, hza, hzb⟩
  have hab' : a₀' = b₀' := by
    refine pullback.hom_ext ?_ ?_
    · change a₀' ≫ g = b₀' ≫ g
      rw [ha₀'g, hb₀'g, hab]
    · rw [ha₀'b, hb₀'b]
  rw [← ha₀'pt, ← hb₀'pt, hab']

end HodgeAtoms
