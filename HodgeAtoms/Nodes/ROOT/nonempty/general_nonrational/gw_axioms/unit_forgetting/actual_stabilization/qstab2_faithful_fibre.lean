module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.forgotten_mark_fiber_contraction
public import HodgeAtoms.Nodes.«def».stack_layer.genus_zero
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.forgotten_mark_fiber_contraction.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.qstab2_expansion_uniqueness_step1
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.qstab2_expansion_stable_helpers
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.qstab2_expansion_uniqueness_pole_from_marking
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.qstab2_expansion_uniqueness_factN_chart
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.qstab2_expansion_uniqueness_factN_projectiveLine
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.valuative_uniqueness.component_smooth_interior
import StacksFrontier.AlgebraicGeometry.ComponentDegreeReduction.IrreducibleComponentStalk
import StacksFrontier.Deformation.Examples.Geometric.SmoothingReduced
import StacksFrontier.AlgebraicGeometry.Morphisms.Smooth.Section
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.Points

public section

open CategoryTheory AlgebraicGeometry Limits Opposite TopologicalSpace
open TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- A point outside the smooth locus of a genus-zero prestable curve over an algebraically
closed field lies in the closure of the complement of every irreducible component. -/
theorem mem_closure_compl_of_notMem_smoothLocus
    (K : Type u) [Field K] [IsAlgClosed K] {X : Scheme.{u}} (f : X ⟶ Spec (.of K))
    [PrestableFamily f] [AlgebraicGeometry.IsNoetherian X]
    (hX : Subsingleton (Scheme.Modules.Cohomology (SheafOfModules.unit X.ringCatSheaf) 1))
    {E : Set X} (hE : E ∈ irreducibleComponents X) {z : X} (hz : z ∉ f.smoothLocus) :
    z ∈ closure Eᶜ := by
  rw [closure_compl]
  exact fun hzE => hz
    (interior_subset_smoothLocus_of_mem_irreducibleComponents K f hX hE hzE)

end HodgeAtoms.Stack

namespace HodgeAtoms

/-- A linear relation for the simple-pole function on a geometric fibre has zero coefficients
when it vanishes away from the forgotten marking and at every remaining marking. -/
theorem eq_zero_of_linear_vanishing {V S : Scheme.{u}} {q : V ⟶ S} {n : ℕ}
    {F : PrestableMap q (n + 1)} {G : PrestableMap q n}
    {r : F.curve.total ⟶ G.curve.total} {hr : r ≫ G.curve.toBase = F.curve.toBase}
    (hfib : IsForgottenMarkFiberContraction F G 0 r hr)
    (hF : Stack.GenusZero F.curve.toBase)
    (B : S.Opens) (D W : F.curve.total.Opens) (u : Γ(F.curve.total, W)) (f : Γ(F.curve.total, D))
    (hD : ∀ x : F.curve.total, F.curve.toBase x ∈ B →
      (x ∈ D ↔ x ∉ Set.range (F.curve.marking 0)))
    (hSP : ∀ x : F.curve.total, x ∈ Set.range (F.curve.marking 0) → F.curve.toBase x ∈ B →
      ∃ (N : F.curve.total.affineOpens) (hN : (N : F.curve.total.Opens) ≤ W),
        x ∈ (N : F.curve.total.Opens) ∧
        (F.curve.marking 0).ker.ideal N =
          Ideal.span {F.curve.total.presheaf.map (homOfLE hN).op u})
    (huf : F.curve.total.presheaf.map (homOfLE (inf_le_left : D ⊓ W ≤ D)).op f *
      F.curve.total.presheaf.map (homOfLE (inf_le_right : D ⊓ W ≤ W)).op u = 1)
    (K : Type u) [Field K] [IsAlgClosed K] (t : Spec (.of K) ⟶ S)
    (htB : t (IsLocalRing.closedPoint K) ∈ B) (x y : K) :
    let Ft := F.pullback t
    let g : Ft.curve.total ⟶ F.curve.total := pullback.fst F.curve.toBase t
    let Dt : Ft.curve.total.Opens := g ⁻¹ᵁ D
    let ct : K →+* Γ(Ft.curve.total, Dt) :=
      (Ft.curve.toBase.appLE ⊤ Dt le_top).hom.comp (Scheme.ΓSpecIso (.of K)).inv.hom
    let κ : Γ(Ft.curve.total, Dt) := ct x * g.app D f + ct y
    (∀ z : Ft.curve.total, r (g z) ∉ Set.range (F.curve.marking 0 ≫ r) →
      z ∉ Ft.curve.total.basicOpen κ) →
    (∀ i : Fin n, Ft.curve.marking i.succ (IsLocalRing.closedPoint K) ∉
      Ft.curve.total.basicOpen κ) →
    x = 0 ∧ y = 0 := by
  intro Ft g Dt ct κ H1 H2
  let mt : Spec (.of K) ⟶ Ft.curve.total := Ft.curve.marking 0
  let Gt := G.pullback t
  let rt : Ft.curve.total ⟶ Gt.curve.total :=
    pullback.map F.curve.toBase t G.curve.toBase t r (𝟙 _) (𝟙 _)
      (by simpa using hr.symm) (by simp)
  have hpt : ∀ z : Spec (.of K), z = IsLocalRing.closedPoint K := fun z =>
    Subsingleton.elim _ _
  have hclosed : ∀ {m : ℕ} (T : Scheme.{u}) (P : PointedPrestableFamily T m) (i : Fin m),
      IsClosedImmersion (P.marking i) := by
    intro m T P i
    have : IsProper P.toBase := P.prestableFamily.toIsProper
    have : IsClosedImmersion (P.marking i ≫ P.toBase) := by
      rw [P.marking_comp_toBase i]
      infer_instance
    exact IsClosedImmersion.of_comp (P.marking i) P.toBase
  have hmcl : IsClosedImmersion mt := hclosed _ Ft.curve 0
  have hmcl0 : IsClosedImmersion (F.curve.marking 0) := hclosed _ F.curve 0
  have hmtbase : mt ≫ Ft.curve.toBase = 𝟙 _ := Ft.curve.marking_comp_toBase 0
  have hmtg : mt ≫ g = t ≫ F.curve.marking 0 := F.curve.pullback_marking_fst t 0
  have hker : mt.ker = (F.curve.marking 0).ker.comap g :=
    CategoryTheory.IsPullback.ker_eq_comap_of_comp_eq_id
      (CategoryTheory.IsPullback.of_hasPullback F.curve.toBase t)
      (F.curve.marking_comp_toBase 0) hmtbase hmtg
  have hrange : ∀ z : Ft.curve.total,
      g z ∈ Set.range (F.curve.marking 0) → z ∈ Set.range mt := by
    intro z hz
    have h1 : z ∈ (mt.ker.support : Set Ft.curve.total) := by
      rw [hker, Scheme.IdealSheafData.support_comap]
      change g z ∈ ((F.curve.marking 0).ker.support : Set F.curve.total)
      rw [Scheme.Hom.support_ker]
      exact subset_closure hz
    rw [Scheme.Hom.support_ker, mt.isClosedEmbedding.isClosed_range.closure_eq] at h1
    exact h1
  have hbase (z : Ft.curve.total) : F.curve.toBase (g z) ∈ B := by
    have h1 : g ≫ F.curve.toBase = Ft.curve.toBase ≫ t := pullback.condition
    change (g ≫ F.curve.toBase) z ∈ B
    rw [h1]
    change t (Ft.curve.toBase z) ∈ B
    rw [hpt (Ft.curve.toBase z)]
    exact htB
  have hE1 : ∀ z : Ft.curve.total, z ≠ mt (IsLocalRing.closedPoint K) → z ∈ Dt := by
    intro z hz
    change g z ∈ D
    refine (hD _ (hbase z)).2 ?_
    intro hzmark
    obtain ⟨w, hw⟩ := hrange z hzmark
    apply hz
    rw [← hw, hpt w]
  let gg : Gt.curve.total ⟶ G.curve.total := pullback.fst G.curve.toBase t
  let δ : S ⟶ G.curve.total := F.curve.marking 0 ≫ r
  have hδbase : δ ≫ G.curve.toBase = 𝟙 S := by
    change (F.curve.marking 0 ≫ r) ≫ G.curve.toBase = 𝟙 S
    rw [Category.assoc, hr, F.curve.marking_comp_toBase 0]
  have hδcl : IsClosedImmersion δ := by
    have : IsProper G.curve.toBase := G.curve.prestableFamily.toIsProper
    have : IsClosedImmersion (δ ≫ G.curve.toBase) := by
      rw [hδbase]
      infer_instance
    exact IsClosedImmersion.of_comp δ G.curve.toBase
  let σ : Spec (.of K) ⟶ Gt.curve.total :=
    pullback.lift (t ≫ δ) (𝟙 _) (by rw [Category.assoc, hδbase, Category.comp_id, Category.id_comp])
  have hσg : σ ≫ gg = t ≫ δ := pullback.lift_fst _ _ _
  have hσbase : σ ≫ Gt.curve.toBase = 𝟙 _ := pullback.lift_snd _ _ _
  have hσcl : IsClosedImmersion σ := by
    have : IsProper Gt.curve.toBase := Gt.curve.prestableFamily.toIsProper
    have : IsClosedImmersion (σ ≫ Gt.curve.toBase) := by
      rw [hσbase]
      infer_instance
    exact IsClosedImmersion.of_comp σ Gt.curve.toBase
  have hkerσ : σ.ker = δ.ker.comap gg :=
    CategoryTheory.IsPullback.ker_eq_comap_of_comp_eq_id
      (CategoryTheory.IsPullback.of_hasPullback G.curve.toBase t) hδbase hσbase hσg
  have hrangeσ : ∀ y : Gt.curve.total, gg y ∈ Set.range δ → y ∈ Set.range σ := by
    intro y hy
    have h1 : y ∈ (σ.ker.support : Set Gt.curve.total) := by
      rw [hkerσ, Scheme.IdealSheafData.support_comap]
      change gg y ∈ (δ.ker.support : Set G.curve.total)
      rw [Scheme.Hom.support_ker]
      exact subset_closure hy
    rw [Scheme.Hom.support_ker, σ.isClosedEmbedding.isClosed_range.closure_eq] at h1
    exact h1
  have hrtg : rt ≫ gg = g ≫ r := pullback.lift_fst _ _ _
  have hrtbase : rt ≫ Gt.curve.toBase = Ft.curve.toBase := by
    refine (pullback.lift_snd _ _ _).trans ?_
    exact Category.comp_id _
  have hσmt : mt ≫ rt = σ := by
    apply pullback.hom_ext
    · change (mt ≫ rt) ≫ gg = σ ≫ gg
      calc
        (mt ≫ rt) ≫ gg = mt ≫ (g ≫ r) := by rw [Category.assoc, hrtg]
        _ = (mt ≫ g) ≫ r := by simp only [Category.assoc]
        _ = (t ≫ F.curve.marking 0) ≫ r := by rw [hmtg]
        _ = t ≫ δ := by simp only [δ, Category.assoc]
        _ = σ ≫ gg := hσg.symm
    · change (mt ≫ rt) ≫ Gt.curve.toBase = σ ≫ Gt.curve.toBase
      rw [Category.assoc, hrtbase, hmtbase, hσbase]
  have hE2 : ∀ z : Ft.curve.total,
      r (g z) ∈ Set.range (F.curve.marking 0 ≫ r) →
      rt z = rt (mt (IsLocalRing.closedPoint K)) := by
    intro z hz
    have hy : gg (rt z) ∈ Set.range δ := by
      have hgz : gg (rt z) = r (g z) := by
        change (rt ≫ gg) z = (g ≫ r) z
        rw [hrtg]
      rw [hgz]
      exact hz
    obtain ⟨w, hw⟩ := hrangeσ (rt z) hy
    rw [← hw, ← hσmt]
    change rt (mt w) = rt (mt (IsLocalRing.closedPoint K))
    rw [hpt w]
  have hE3 : ∀ {E : Set Ft.curve.total}, E ∈ irreducibleComponents Ft.curve.total →
      mt (IsLocalRing.closedPoint K) ∈ E →
      ∀ (P Q : Spec (.of K) ⟶ Ft.curve.total),
      P ≫ Ft.curve.toBase = 𝟙 _ → Q ≫ Ft.curve.toBase = 𝟙 _ →
      P (IsLocalRing.closedPoint K) ∈ E → Q (IsLocalRing.closedPoint K) ∈ E →
      ⊤ ≤ (P ≫ g) ⁻¹ᵁ D → ⊤ ≤ (Q ≫ g) ⁻¹ᵁ D →
      P (IsLocalRing.closedPoint K) ∉ Ft.curve.total.basicOpen κ →
      Q (IsLocalRing.closedPoint K) ∉ Ft.curve.total.basicOpen κ →
      P ≠ Q → x = 0 ∧ y = 0 := by
    intro E hE hm P Q hP hQ hPE hQE hPD hQD hP0 hQ0 hPQ
    have hPDt : ⊤ ≤ P ⁻¹ᵁ Dt := hPD
    have hQDt : ⊤ ≤ Q ⁻¹ᵁ Dt := hQD
    have hct : ∀ (R : Spec (.of K) ⟶ Ft.curve.total),
        R ≫ Ft.curve.toBase = 𝟙 _ → ∀ (hRD : ⊤ ≤ R ⁻¹ᵁ Dt) (a : K),
        R.appLE Dt ⊤ hRD (ct a) = (Scheme.ΓSpecIso (.of K)).inv.hom a := by
      intro R hR hRD a
      change R.appLE Dt ⊤ hRD
        ((Ft.curve.toBase.appLE ⊤ Dt le_top).hom ((Scheme.ΓSpecIso (.of K)).inv.hom a)) = _
      rw [← CommRingCat.comp_apply,
        Stacks.AlgebraicGeometry.Scheme.Hom.appLE_comp_appLE_eq_id
          Ft.curve.toBase R hR ⊤ Dt le_top hRD]
      rfl
    have hgapp : g.app D f = g.appLE D Dt le_rfl f := by
      rw [Scheme.Hom.appLE_eq_app]
    have hgtP : P.appLE Dt ⊤ hPDt (g.app D f) = (P ≫ g).appLE D ⊤ hPD f := by
      rw [hgapp, ← CommRingCat.comp_apply, Scheme.Hom.appLE_comp_appLE]
    have hgtQ : Q.appLE Dt ⊤ hQDt (g.app D f) = (Q ≫ g).appLE D ⊤ hQD f := by
      rw [hgapp, ← CommRingCat.comp_apply, Scheme.Hom.appLE_comp_appLE]
    have hPzero : P.appLE Dt ⊤ hPDt κ = 0 :=
      (appLE_eq_zero_iff_notMem_basicOpen κ P hPDt).2 hP0
    have hQzero : Q.appLE Dt ⊤ hQDt κ = 0 :=
      (appLE_eq_zero_iff_notMem_basicOpen κ Q hQDt).2 hQ0
    change P.appLE Dt ⊤ hPDt (ct x * g.app D f + ct y) = 0 at hPzero
    change Q.appLE Dt ⊤ hQDt (ct x * g.app D f + ct y) = 0 at hQzero
    rw [map_add, map_mul, hct P hP hPDt x, hgtP, hct P hP hPDt y] at hPzero
    rw [map_add, map_mul, hct Q hQ hQDt x, hgtQ, hct Q hQ hQDt y] at hQzero
    let ι : Γ(Spec (.of K), ⊤) ≃+* K :=
      CategoryTheory.Iso.commRingCatIsoToRingEquiv (Scheme.ΓSpecIso (.of K))
    have hι (a : K) : ι ((Scheme.ΓSpecIso (.of K)).inv.hom a) = a := by
      change (Scheme.ΓSpecIso (.of K)).hom.hom ((Scheme.ΓSpecIso (.of K)).inv.hom a) = a
      exact CategoryTheory.Iso.inv_hom_id_apply (Scheme.ΓSpecIso (.of K)) a
    have hPeq : x * ι ((P ≫ g).appLE D ⊤ hPD f) + y = 0 := by
      have h := congrArg (fun s : Γ(Spec (.of K), ⊤) => ι s) hPzero
      simpa only [map_add, map_mul, map_zero, hι] using h
    have hQeq : x * ι ((Q ≫ g).appLE D ⊤ hQD f) + y = 0 := by
      have h := congrArg (fun s : Γ(Spec (.of K), ⊤) => ι s) hQzero
      simpa only [map_add, map_mul, map_zero, hι] using h
    by_cases hx : x = 0
    · subst x
      exact ⟨rfl, by simpa using hPeq⟩
    · have hvalK : ι ((P ≫ g).appLE D ⊤ hPD f) = ι ((Q ≫ g).appLE D ⊤ hQD f) := by
        apply mul_left_cancel₀ hx
        linear_combination hPeq - hQeq
      have hval : (P ≫ g).appLE D ⊤ hPD f = (Q ≫ g).appLE D ⊤ hQD f := by
        exact ι.injective hvalK
      exact (hPQ (eq_of_mem_component_eq_of_pole hF B D W u f hD hSP huf K t htB
        hE hm P Q hP hQ hPE hQE hPD hQD hval)).elim
  haveI : PrestableFamily Ft.curve.toBase := Ft.curve.prestableFamily
  haveI : IsProper Ft.curve.toBase := Ft.curve.prestableFamily.toIsProper
  haveI : AlgebraicGeometry.IsNoetherian Ft.curve.total := by
    have : IsLocallyNoetherian Ft.curve.total :=
      LocallyOfFiniteType.isLocallyNoetherian Ft.curve.toBase
    have : CompactSpace Ft.curve.total :=
      QuasiCompact.compactSpace_of_compactSpace Ft.curve.toBase
    exact {}
  have hX := hF K t
  obtain ⟨hcases, -, hex⟩ :=
    (isForgottenMarkFiberContraction_iff F G 0 r hr).1 hfib K t
  change (IsIso rt ∨ ∃ (E : Set Ft.curve.total) (hE : Ft.IsContractedComponent E),
    {mt (IsLocalRing.closedPoint K)} ⊆ E ∧
    specialPointCount Ft.curve hE.mem_irreducibleComponents.1.genericPoint = 3) at hcases
  rcases hcases with hiso | ⟨E, hE, hmE, hsp⟩
  · haveI : IsIso rt := hiso
    have hoff : ∀ z : Ft.curve.total, z ≠ mt (IsLocalRing.closedPoint K) →
        z ∉ Ft.curve.total.basicOpen κ := by
      intro z hz
      by_cases hzr : r (g z) ∈ Set.range (F.curve.marking 0 ≫ r)
      · have hzy : z = mt (IsLocalRing.closedPoint K) :=
          (Scheme.homeoOfIso (asIso rt)).injective (hE2 z hzr)
        exact (hz hzy).elim
      · exact H1 z hzr
    obtain ⟨E, hE, hsub⟩ := exists_mem_irreducibleComponents_subset_of_isIrreducible
      ({mt (IsLocalRing.closedPoint K)} : Set Ft.curve.total) isIrreducible_singleton
    have hmE : mt (IsLocalRing.closedPoint K) ∈ E := hsub (Set.mem_singleton _)
    obtain ⟨e, mC, hmC, heb, hmCe⟩ := exists_iso_projectiveLine_of_irreducibleComponent
      Ft.curve.toBase hX hE mt hmtbase hmE
    set ι := Ft.curve.total.irreducibleComponentι E hE with hι
    let j : projectiveLine K ⟶ Ft.curve.total := e.inv ≫ ι
    have hj : projectiveLine.infinitySection K ≫ j = mt := by
      rw [← projectiveLine.polynomialPoint_zero, ← hmCe]
      simp only [j, Category.assoc, Iso.hom_inv_id_assoc]
      exact hmC
    have hjcl : IsClosedImmersion j := by
      have : IsClosedImmersion ι := by
        rw [hι]
        exact inferInstanceAs (IsClosedImmersion
          (Ft.curve.total.irreducibleComponentIdeal E hE).subschemeι)
      exact inferInstanceAs (IsClosedImmersion (e.inv ≫ ι))
    haveI : IsClosedImmersion j := hjcl
    haveI : Mono j := inferInstance
    have hjbase : j ≫ Ft.curve.toBase = projectiveLine K ↘ Spec (.of K) := by
      change (e.inv ≫ ι) ≫ Ft.curve.toBase = _
      rw [Category.assoc, ← heb, ← Category.assoc, Iso.inv_hom_id, Category.id_comp]
    have hjE (a : projectiveLine K) : j a ∈ E := by
      rw [← Stacks.AlgebraicGeometry.range_irreducibleComponentι Ft.curve.total E hE]
      exact ⟨e.inv a, rfl⟩
    let P : Spec (.of K) ⟶ Ft.curve.total :=
      projectiveLine.polynomialPoint K (RingHom.id K) 0 0 ≫ j
    let Q : Spec (.of K) ⟶ Ft.curve.total :=
      projectiveLine.polynomialPoint K (RingHom.id K) 0 1 ≫ j
    have hPbase : P ≫ Ft.curve.toBase = 𝟙 _ := by
      change (projectiveLine.polynomialPoint K (RingHom.id K) 0 0 ≫ j) ≫ _ = _
      rw [Category.assoc, hjbase, projectiveLine.polynomialPoint_over]
      simp
    have hQbase : Q ≫ Ft.curve.toBase = 𝟙 _ := by
      change (projectiveLine.polynomialPoint K (RingHom.id K) 0 1 ≫ j) ≫ _ = _
      rw [Category.assoc, hjbase, projectiveLine.polynomialPoint_over]
      simp
    have hPne : P (IsLocalRing.closedPoint K) ≠ mt (IsLocalRing.closedPoint K) := by
      intro h
      have hpinf : projectiveLine.polynomialPoint K (RingHom.id K) 0 0
          (IsLocalRing.closedPoint K) =
          projectiveLine.infinitySection K (IsLocalRing.closedPoint K) := by
        apply j.isClosedEmbedding.injective
        change (projectiveLine.polynomialPoint K (RingHom.id K) 0 0 ≫ j)
          (IsLocalRing.closedPoint K) =
          (projectiveLine.infinitySection K ≫ j) (IsLocalRing.closedPoint K)
        rw [hj]
        exact h
      have hmem : projectiveLine.infinitySection K (IsLocalRing.closedPoint K) ∈
          Set.range (projectiveLine.polynomialChartι K 0) := by
        rw [← hpinf]
        exact projectiveLine.polynomialPoint_mem_range_polynomialChartι
          K (RingHom.id K) 0 0 (IsLocalRing.closedPoint K)
      exact projectiveLine.infinitySection_notMem_range_polynomialChartι K
        (IsLocalRing.closedPoint K) hmem
    have hQne : Q (IsLocalRing.closedPoint K) ≠ mt (IsLocalRing.closedPoint K) := by
      intro h
      have hpinf : projectiveLine.polynomialPoint K (RingHom.id K) 0 1
          (IsLocalRing.closedPoint K) =
          projectiveLine.infinitySection K (IsLocalRing.closedPoint K) := by
        apply j.isClosedEmbedding.injective
        change (projectiveLine.polynomialPoint K (RingHom.id K) 0 1 ≫ j)
          (IsLocalRing.closedPoint K) =
          (projectiveLine.infinitySection K ≫ j) (IsLocalRing.closedPoint K)
        rw [hj]
        exact h
      have hmem : projectiveLine.infinitySection K (IsLocalRing.closedPoint K) ∈
          Set.range (projectiveLine.polynomialChartι K 0) := by
        rw [← hpinf]
        exact projectiveLine.polynomialPoint_mem_range_polynomialChartι
          K (RingHom.id K) 0 1 (IsLocalRing.closedPoint K)
      exact projectiveLine.infinitySection_notMem_range_polynomialChartι K
        (IsLocalRing.closedPoint K) hmem
    have hPE : P (IsLocalRing.closedPoint K) ∈ E := by
      change j (projectiveLine.polynomialPoint K (RingHom.id K) 0 0
        (IsLocalRing.closedPoint K)) ∈ E
      exact hjE _
    have hQE : Q (IsLocalRing.closedPoint K) ∈ E := by
      change j (projectiveLine.polynomialPoint K (RingHom.id K) 0 1
        (IsLocalRing.closedPoint K)) ∈ E
      exact hjE _
    have hPD : ⊤ ≤ (P ≫ g) ⁻¹ᵁ D := by
      intro z _
      change g (P z) ∈ D
      rw [hpt z]
      exact hE1 _ hPne
    have hQD : ⊤ ≤ (Q ≫ g) ⁻¹ᵁ D := by
      intro z _
      change g (Q z) ∈ D
      rw [hpt z]
      exact hE1 _ hQne
    have hP0 : P (IsLocalRing.closedPoint K) ∉ Ft.curve.total.basicOpen κ := hoff _ hPne
    have hQ0 : Q (IsLocalRing.closedPoint K) ∉ Ft.curve.total.basicOpen κ := hoff _ hQne
    have hPQ : P ≠ Q := by
      intro h
      have hpoly : projectiveLine.polynomialPoint K (RingHom.id K) 0 0 =
          projectiveLine.polynomialPoint K (RingHom.id K) 0 1 :=
        (cancel_mono j).1 h
      have h01 : (0 : K) = 1 :=
        projectiveLine.polynomialPoint_injective K (RingHom.id K) 0 hpoly
      exact zero_ne_one h01
    exact hE3 hE hmE P Q hPbase hQbase hPE hQE hPD hQD hP0 hQ0 hPQ
  · obtain ⟨p, hp, hpre, -, _hisoU⟩ := hex E hE hmE hsp
    change rt ⁻¹' {p} = E at hpre
    have hmE' : mt (IsLocalRing.closedPoint K) ∈ E := Set.singleton_subset_iff.mp hmE
    have hmrt : rt (mt (IsLocalRing.closedPoint K)) = p := by
      have h : mt (IsLocalRing.closedPoint K) ∈ E := hmE'
      rw [← hpre] at h
      exact h
    have hoffE : ∀ z : Ft.curve.total, z ∉ E → z ∉ Ft.curve.total.basicOpen κ := by
      intro z hzE
      apply H1 z
      intro hzr
      apply hzE
      rw [← hpre]
      change rt z = p
      rw [← hmrt]
      exact hE2 z hzr
    have hnot_closure : ∀ z : Ft.curve.total, z ∈ closure Eᶜ →
        z ∉ Ft.curve.total.basicOpen κ := by
      intro z hzcl hz
      obtain ⟨w, hwκ, hwE⟩ := (mem_closure_iff.mp hzcl)
        (Ft.curve.total.basicOpen κ : Set Ft.curve.total)
        (Ft.curve.total.basicOpen κ).isOpen hz
      exact hoffE w hwE hwκ
    let Sp : Set Ft.curve.total := {y | y ∈ E ∧
      (y ∉ Ft.curve.toBase.smoothLocus ∨
        ∃ i : Fin (n + 1), y ∈ Set.range (Ft.curve.marking i))}
    have hSp_card : Sp.ncard = 3 := by
      change ({y : Ft.curve.total | y ∈ E ∧
        (y ∉ Ft.curve.toBase.smoothLocus ∨
          ∃ i : Fin (n + 1), y ∈ Set.range (Ft.curve.marking i))}).ncard = 3
      rw [← Stack.specialPointCount_eq_ncard_of_component (K := K) (C := Ft.curve)
        (hX := hX) hE.mem_irreducibleComponents]
      exact hsp
    have hclosed_special : ∀ y ∈ Sp, IsClosed ({y} : Set Ft.curve.total) := by
      intro y hy
      rcases hy.2 with hnon | ⟨i, hi⟩
      · letI : Ft.curve.total.Over (Spec (.of K)) := ⟨Ft.curve.toBase⟩
        haveI : IsProper (Ft.curve.total ↘ Spec (.of K)) := by
          change IsProper Ft.curve.toBase
          infer_instance
        have hnodal : TauCeti.AlgebraicGeometry.AtWorstNodalOfRelativeDimensionOne
            (Ft.curve.total ↘ Spec (.of K)) := by
          change TauCeti.AlgebraicGeometry.AtWorstNodalOfRelativeDimensionOne Ft.curve.toBase
          exact PrestableFamily.atWorstNodalOfRelativeDimensionOne (f := Ft.curve.toBase)
        have hcompl := Ft.curve.total.finite_compl_smoothLocus hnodal
        exact Stacks.Deformation.Examples.Smoothing.isClosed_singleton_of_notMem_smoothLocus
          K (Ft.curve.total ↘ Spec (.of K)) hcompl hnon
      · obtain ⟨tt, rfl⟩ := hi
        have htt : tt = IsLocalRing.closedPoint K := hpt tt
        rw [htt]
        exact TauCeti.AlgebraicGeometry.isClosed_singleton_of_section
          (Ft.curve.marking_comp_toBase i)
    have hvanish_special : ∀ y ∈ Sp, y ≠ mt (IsLocalRing.closedPoint K) →
        y ∉ Ft.curve.total.basicOpen κ := by
      intro y hy hy0
      rcases hy.2 with hnon | ⟨i, hi⟩
      · apply hnot_closure y
        exact Stack.mem_closure_compl_of_notMem_smoothLocus K Ft.curve.toBase hX
          hE.mem_irreducibleComponents hnon
      · obtain ⟨tt, rfl⟩ := hi
        have htt : tt = IsLocalRing.closedPoint K := hpt tt
        subst tt
        rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨j, rfl⟩
        · exact (hy0 rfl).elim
        · exact H2 j
    obtain ⟨a, b, c, hab, hac, hbc, hSp_eq⟩ := Set.ncard_eq_three.mp hSp_card
    have haS : a ∈ Sp := by rw [hSp_eq]; simp
    have hbS : b ∈ Sp := by rw [hSp_eq]; simp
    have hcS : c ∈ Sp := by rw [hSp_eq]; simp
    have hmSp : mt (IsLocalRing.closedPoint K) ∈ Sp := by
      refine ⟨hmE', Or.inr ⟨0, ?_⟩⟩
      exact ⟨IsLocalRing.closedPoint K, rfl⟩
    rw [hSp_eq] at hmSp
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hmSp
    have hex2 : ∃ d e : Ft.curve.total, d ∈ Sp ∧ e ∈ Sp ∧
        d ≠ mt (IsLocalRing.closedPoint K) ∧ e ≠ mt (IsLocalRing.closedPoint K) ∧ d ≠ e := by
      rcases hmSp with rfl | rfl | rfl
      · exact ⟨b, c, hbS, hcS, hab.symm, hac.symm, hbc⟩
      · exact ⟨a, c, haS, hcS, hab, hbc.symm, hac⟩
      · exact ⟨a, b, haS, hbS, hac, hbc, hab⟩
    obtain ⟨d, e, hdS, heS, hd0, he0, hde⟩ := hex2
    let dpt : closedPoints Ft.curve.total := ⟨d, hclosed_special d hdS⟩
    let ept : closedPoints Ft.curve.total := ⟨e, hclosed_special e heS⟩
    let P : {P : Spec (.of K) ⟶ Ft.curve.total // P ≫ Ft.curve.toBase = 𝟙 _} :=
      (pointEquivClosedPoint Ft.curve.toBase).symm dpt
    let Q : {Q : Spec (.of K) ⟶ Ft.curve.total // Q ≫ Ft.curve.toBase = 𝟙 _} :=
      (pointEquivClosedPoint Ft.curve.toBase).symm ept
    have hPpoint : P.val (IsLocalRing.closedPoint K) = d := by
      have h := pointEquivClosedPoint_apply_coe Ft.curve.toBase P
      rw [show (pointEquivClosedPoint Ft.curve.toBase) P = dpt from
        Equiv.apply_symm_apply _ _] at h
      exact h.symm
    have hQpoint : Q.val (IsLocalRing.closedPoint K) = e := by
      have h := pointEquivClosedPoint_apply_coe Ft.curve.toBase Q
      rw [show (pointEquivClosedPoint Ft.curve.toBase) Q = ept from
        Equiv.apply_symm_apply _ _] at h
      exact h.symm
    have hPE : P.val (IsLocalRing.closedPoint K) ∈ E := by
      rw [hPpoint]
      exact hdS.1
    have hQE : Q.val (IsLocalRing.closedPoint K) ∈ E := by
      rw [hQpoint]
      exact heS.1
    have hPD : ⊤ ≤ (P.val ≫ g) ⁻¹ᵁ D := by
      intro z _
      change g (P.val z) ∈ D
      rw [hpt z, hPpoint]
      exact hE1 d hd0
    have hQD : ⊤ ≤ (Q.val ≫ g) ⁻¹ᵁ D := by
      intro z _
      change g (Q.val z) ∈ D
      rw [hpt z, hQpoint]
      exact hE1 e he0
    have hP0 : P.val (IsLocalRing.closedPoint K) ∉ Ft.curve.total.basicOpen κ := by
      rw [hPpoint]
      exact hvanish_special d hdS hd0
    have hQ0 : Q.val (IsLocalRing.closedPoint K) ∉ Ft.curve.total.basicOpen κ := by
      rw [hQpoint]
      exact hvanish_special e heS he0
    have hPQ : P.val ≠ Q.val := by
      intro h
      apply hde
      rw [← hPpoint, ← hQpoint, h]
    exact hE3 hE.mem_irreducibleComponents hmE' P.val Q.val P.property Q.property
      hPE hQE hPD hQD hP0 hQ0 hPQ

end HodgeAtoms
