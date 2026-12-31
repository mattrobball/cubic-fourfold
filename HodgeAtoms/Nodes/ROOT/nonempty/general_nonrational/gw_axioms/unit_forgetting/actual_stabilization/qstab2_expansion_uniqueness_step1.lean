module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.forgotten_mark_fiber_contraction
public import HodgeAtoms.Nodes.«def».stack_layer.genus_zero
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.forgotten_mark_fiber_contraction.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.qstab2_expansion_uniqueness_L1c_section
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.qstab2_expansion_uniqueness_L1c_generate
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.qstab2_expansion_uniqueness_L3_pole
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.qstab2_expansion_uniqueness_factN_projectiveLine
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.qstab2_expansion_uniqueness_factN_contracted
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.qstab2_expansion_uniqueness_ratio_affine
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.qstab2_expansion_uniqueness_pole_chart_data
import TauCeti.AlgebraicGeometry.IdealSheaf.Affine

public section

open CategoryTheory AlgebraicGeometry Limits Opposite TopologicalSpace
open TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry

namespace HodgeAtoms

universe u

/-- **A simple-pole function separates points on one component.** On a geometric fibre, two
sections whose points lie on the same irreducible component as the first marking coincide when
the simple-pole function takes the same value at them. -/
theorem eq_of_mem_component_eq_of_pole {V S : Scheme.{u}} {q : V ⟶ S} {n : ℕ}
    {F : PrestableMap q (n + 1)}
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
    (htB : t (IsLocalRing.closedPoint K) ∈ B)
    {E : Set (F.pullback t).curve.total}
    (hE : E ∈ irreducibleComponents (F.pullback t).curve.total)
    (hm : (F.pullback t).curve.marking 0 (IsLocalRing.closedPoint K) ∈ E)
    (P Q : Spec (.of K) ⟶ (F.pullback t).curve.total)
    (hP : P ≫ (F.pullback t).curve.toBase = 𝟙 _)
    (hQ : Q ≫ (F.pullback t).curve.toBase = 𝟙 _)
    (hPE : P (IsLocalRing.closedPoint K) ∈ E)
    (hQE : Q (IsLocalRing.closedPoint K) ∈ E)
    (hPD : ⊤ ≤ (P ≫ pullback.fst F.curve.toBase t) ⁻¹ᵁ D)
    (hQD : ⊤ ≤ (Q ≫ pullback.fst F.curve.toBase t) ⁻¹ᵁ D)
    (hval : (P ≫ pullback.fst F.curve.toBase t).appLE D ⊤ hPD f =
      (Q ≫ pullback.fst F.curve.toBase t).appLE D ⊤ hQD f) :
    P = Q := by
  have hpt : ∀ x : Spec (.of K), x = IsLocalRing.closedPoint K := fun x =>
    Subsingleton.elim (α := PrimeSpectrum K) _ _
  let Ft := F.pullback t
  set g : Ft.curve.total ⟶ F.curve.total := pullback.fst F.curve.toBase t with hg
  let at' : Spec (.of K) ⟶ Ft.curve.total := P
  let bt' : Spec (.of K) ⟶ Ft.curve.total := Q
  let a : Spec (.of K) ⟶ F.curve.total := at' ≫ g
  let b : Spec (.of K) ⟶ F.curve.total := bt' ≫ g
  have hag : at' ≫ g = a := rfl
  have hbg : bt' ≫ g = b := rfl
  have habase : at' ≫ Ft.curve.toBase = 𝟙 _ := hP
  have hbbase : bt' ≫ Ft.curve.toBase = 𝟙 _ := hQ
  set mt : Spec (.of K) ⟶ Ft.curve.total := Ft.curve.marking 0 with hmt
  have hmtbase : mt ≫ Ft.curve.toBase = 𝟙 _ := Ft.curve.marking_comp_toBase 0
  have hmtg : mt ≫ g = t ≫ F.curve.marking 0 := F.curve.pullback_marking_fst t 0
  have : PrestableFamily Ft.curve.toBase := Ft.curve.prestableFamily
  have : IsProper Ft.curve.toBase := Ft.curve.prestableFamily.toIsProper
  have : IsProper F.curve.toBase := F.curve.prestableFamily.toIsProper
  have hclosed : ∀ (T : Scheme.{u}) (P : PointedPrestableFamily T (n + 1)),
      IsClosedImmersion (P.marking 0) := by
    intro T P
    have : IsProper P.toBase := P.prestableFamily.toIsProper
    have : IsClosedImmersion (P.marking 0 ≫ P.toBase) := by
      rw [P.marking_comp_toBase 0]; infer_instance
    exact IsClosedImmersion.of_comp (P.marking 0) P.toBase
  have hmcl : IsClosedImmersion mt := hclosed _ Ft.curve
  have hmcl0 : IsClosedImmersion (F.curve.marking 0) := hclosed _ F.curve
  have hker : mt.ker = (F.curve.marking 0).ker.comap g :=
    IsPullback.ker_eq_comap_of_comp_eq_id (IsPullback.of_hasPullback F.curve.toBase t)
      (F.curve.marking_comp_toBase 0) hmtbase hmtg
  have hrange : ∀ x : Ft.curve.total,
      g x ∈ Set.range (F.curve.marking 0) → x ∈ Set.range mt := by
    intro x hx
    have h1 : x ∈ (mt.ker.support : Set Ft.curve.total) := by
      rw [hker, Scheme.IdealSheafData.support_comap]
      change g x ∈ ((F.curve.marking 0).ker.support : Set F.curve.total)
      rw [Scheme.Hom.support_ker]
      exact subset_closure hx
    rw [Scheme.Hom.support_ker, mt.isClosedEmbedding.isClosed_range.closure_eq] at h1
    exact h1
  have hbase_t (c : Spec (.of K) ⟶ Ft.curve.total)
      (hc : c ≫ Ft.curve.toBase = 𝟙 _) :
      (c ≫ g) ≫ F.curve.toBase = t := by
    have h1 : g ≫ F.curve.toBase = Ft.curve.toBase ≫ t := pullback.condition
    rw [Category.assoc, h1, ← Category.assoc, hc, Category.id_comp]
  have haB : F.curve.toBase (a (IsLocalRing.closedPoint K)) ∈ B := by
    change (a ≫ F.curve.toBase) (IsLocalRing.closedPoint K) ∈ B
    rw [show a ≫ F.curve.toBase = t from hbase_t at' habase]
    exact htB
  have hbB : F.curve.toBase (b (IsLocalRing.closedPoint K)) ∈ B := by
    change (b ≫ F.curve.toBase) (IsLocalRing.closedPoint K) ∈ B
    rw [show b ≫ F.curve.toBase = t from hbase_t bt' hbbase]
    exact htB
  have haD : a (IsLocalRing.closedPoint K) ∈ D := hPD trivial
  have hbD : b (IsLocalRing.closedPoint K) ∈ D := hQD trivial
  have hoff : ∀ (c : Spec (.of K) ⟶ Ft.curve.total),
      (c ≫ g) (IsLocalRing.closedPoint K) ∈ D →
      F.curve.toBase ((c ≫ g) (IsLocalRing.closedPoint K)) ∈ B →
      c (IsLocalRing.closedPoint K) ∉ Set.range mt := by
    rintro c hcD hcB ⟨y, hy⟩
    apply (hD _ hcB).1 hcD
    refine ⟨t (IsLocalRing.closedPoint K), ?_⟩
    change (t ≫ F.curve.marking 0) (IsLocalRing.closedPoint K) =
      (c ≫ g) (IsLocalRing.closedPoint K)
    rw [← hmtg]
    change g (mt (IsLocalRing.closedPoint K)) = g (c (IsLocalRing.closedPoint K))
    rw [← hy, hpt y]
  have haE : at' (IsLocalRing.closedPoint K) ∈ E := hPE
  have hbE : bt' (IsLocalRing.closedPoint K) ∈ E := hQE
  have hmtE : mt (IsLocalRing.closedPoint K) ∈ E := hm
  have : IsNoetherian Ft.curve.total := by
    have : IsLocallyNoetherian Ft.curve.total :=
      LocallyOfFiniteType.isLocallyNoetherian Ft.curve.toBase
    have : CompactSpace Ft.curve.total :=
      QuasiCompact.compactSpace_of_compactSpace Ft.curve.toBase
    exact {}
  have hEirr := hE
  obtain ⟨e, mC, hmC, heb, hmCe⟩ := exists_iso_projectiveLine_of_irreducibleComponent
    Ft.curve.toBase (hF K t) hEirr mt hmtbase hmtE
  set ι := Ft.curve.total.irreducibleComponentι E hEirr with hι
  let j : projectiveLine K ⟶ Ft.curve.total := e.inv ≫ ι
  have hj : projectiveLine.infinitySection K ≫ j = mt := by
    rw [← projectiveLine.polynomialPoint_zero, ← hmCe]
    simp only [j, Category.assoc, Iso.hom_inv_id_assoc]
    exact hmC
  have hjcl : IsClosedImmersion j := by
    have : IsClosedImmersion ι := by
      rw [hι]
      exact inferInstanceAs (IsClosedImmersion
        (Ft.curve.total.irreducibleComponentIdeal E hEirr).subschemeι)
    exact inferInstanceAs (IsClosedImmersion (e.inv ≫ ι))
  -- the simple pole on the fibre
  set x := F.curve.marking 0 (t (IsLocalRing.closedPoint K)) with hx
  have hgm : g (mt (IsLocalRing.closedPoint K)) = x := by
    change (mt ≫ g) (IsLocalRing.closedPoint K) =
      (t ≫ F.curve.marking 0) (IsLocalRing.closedPoint K)
    rw [hmtg]
  have hxB : F.curve.toBase x ∈ B := by
    have h1 : F.curve.toBase x = t (IsLocalRing.closedPoint K) := by
      change (F.curve.marking 0 ≫ F.curve.toBase) (t (IsLocalRing.closedPoint K)) = _
      rw [F.curve.marking_comp_toBase 0]
      rfl
    rw [h1]
    exact htB
  obtain ⟨N, hNW, hxN, hNker⟩ := hSP x ⟨_, rfl⟩ hxB
  have hmtN : mt (IsLocalRing.closedPoint K) ∈ g ⁻¹ᵁ (N : F.curve.total.Opens) := by
    show g (mt (IsLocalRing.closedPoint K)) ∈ (N : F.curve.total.Opens)
    rw [hgm]
    exact hxN
  obtain ⟨Nt, hNt, hmNt, hNtN⟩ :=
    (Opens.isBasis_iff_nbhd.mp Ft.curve.total.isBasis_affineOpens) hmtN
  have hNtN' : Nt ≤ g ⁻¹ᵁ (N : F.curve.total.Opens) := hNtN
  set Dt : Ft.curve.total.Opens := g ⁻¹ᵁ D with hDt
  set ft : Γ(Ft.curve.total, Dt) := g.app D f with hft
  set ut : Γ(Ft.curve.total, Nt) :=
    g.appLE N Nt hNtN' (F.curve.total.presheaf.map (homOfLE hNW).op u) with hut
  have hjD : chartOpen K 0 ≤ j ⁻¹ᵁ Dt := by
    intro z hz
    show g (j z) ∈ D
    have hjz : F.curve.toBase (g (j z)) ∈ B := by
      have h1 : g ≫ F.curve.toBase = Ft.curve.toBase ≫ t := pullback.condition
      change (g ≫ F.curve.toBase) (j z) ∈ B
      rw [h1]
      change t (Ft.curve.toBase (j z)) ∈ B
      rw [hpt (Ft.curve.toBase (j z))]
      exact htB
    refine (hD _ hjz).2 fun h => ?_
    obtain ⟨y, hy⟩ := hrange _ h
    have h2 : projectiveLine.infinitySection K (IsLocalRing.closedPoint K) = z := by
      apply j.isClosedEmbedding.injective
      change (projectiveLine.infinitySection K ≫ j) (IsLocalRing.closedPoint K) = j z
      rw [hj, ← hy, hpt y]
    have hchart : chartOpen K 0 = (projectiveLine.polynomialChartι K 0).opensRange := by
      rw [chartOpen, Scheme.Hom.image_top_eq_opensRange,
        projectiveLine.opensRange_polynomialChartι, ← projectiveLine.image_awayι_top,
        ← Scheme.Hom.image_top_eq_opensRange]
    rw [← h2, hchart] at hz
    exact projectiveLine.infinitySection_notMem_range_polynomialChartι K _ hz
  have hinfN : j (projectiveLine.infinitySection K (IsLocalRing.closedPoint K)) ∈ Nt := by
    change (projectiveLine.infinitySection K ≫ j) (IsLocalRing.closedPoint K) ∈ Nt
    rw [hj]
    exact hmNt
  have hkerN : (projectiveLine.infinitySection K ≫ j).ker.ideal ⟨Nt, hNt⟩ = Ideal.span {ut} := by
    rw [hj, hker, Scheme.IdealSheafData.ideal_comap_of_le _ g N ⟨Nt, hNt⟩ hNtN', hNker,
      Ideal.map_span, Set.image_singleton]
  have hone : (projectiveLine.infinitySection K ≫ j).app Nt 1 ≠ 0 := by
    have : Nonempty ((projectiveLine.infinitySection K ≫ j) ⁻¹ᵁ Nt) :=
      ⟨⟨IsLocalRing.closedPoint K, hinfN⟩⟩
    rw [map_one]
    exact one_ne_zero
  have hrel : Ft.curve.total.presheaf.map (homOfLE (inf_le_right : Dt ⊓ Nt ≤ Nt)).op ut *
        Ft.curve.total.presheaf.map (homOfLE (inf_le_left : Dt ⊓ Nt ≤ Dt)).op ft =
      Ft.curve.total.presheaf.map (homOfLE (inf_le_right : Dt ⊓ Nt ≤ Nt)).op 1 := by
    have hZ : Dt ⊓ Nt ≤ g ⁻¹ᵁ (D ⊓ W) := fun z hz => ⟨hz.1, hNW (hNtN' hz.2)⟩
    have h := congrArg (g.appLE (D ⊓ W) (Dt ⊓ Nt) hZ) huf
    rw [map_mul, map_one, appLE_restrict_eq g inf_le_left hZ (inf_le_left),
      appLE_restrict_eq g inf_le_right hZ (inf_le_right.trans (hNtN'.trans (g.preimage_mono hNW)))]
      at h
    have e1 : Ft.curve.total.presheaf.map (homOfLE (inf_le_right : Dt ⊓ Nt ≤ Nt)).op ut =
        g.appLE W (Dt ⊓ Nt) (inf_le_right.trans (hNtN'.trans (g.preimage_mono hNW))) u := by
      rw [hut, ← CommRingCat.comp_apply, Scheme.Hom.appLE_map]
      exact appLE_restrict_eq g hNW _ _ u
    have e2 : Ft.curve.total.presheaf.map (homOfLE (inf_le_left : Dt ⊓ Nt ≤ Dt)).op ft =
        g.appLE D (Dt ⊓ Nt) inf_le_left f := rfl
    rw [e1, e2, map_one, mul_comm]
    exact h
  have hinjf := eval_injective_of_closedImmersion_simple_pole K j Dt Nt hNt hjD hinfN ut 1 ft
    hkerN hone hrel
  -- both points are points of the affine line of the component
  have hchartpt : ∀ (c : Spec (.of K) ⟶ Ft.curve.total), c ≫ Ft.curve.toBase = 𝟙 _ →
      c (IsLocalRing.closedPoint K) ∈ E → c (IsLocalRing.closedPoint K) ∉ Set.range mt →
      ∃ y : K, projectiveLine.polynomialPoint K (RingHom.id K) 0 y ≫ j = c := by
    intro c hc hcE hcm
    obtain ⟨cC, hcC⟩ := exists_factor_irreducibleComponent_of_mem hEirr c hcE
    let α : Spec (.of K) ⟶ projectiveLine K := cC ≫ e.hom
    have hαj : α ≫ j = c := by
      simp only [α, j, Category.assoc, Iso.hom_inv_id_assoc]
      exact hcC
    have hαstr : α ≫ (projectiveLine K ↘ Spec (.of K)) = 𝟙 _ := by
      simp only [α, Category.assoc, heb]
      rw [← hc, ← hcC, Category.assoc]
    have hα : Set.range α ⊆ Set.range (projectiveLine.polynomialChartι K 0) := by
      rintro _ ⟨z, rfl⟩
      rw [hpt z]
      by_contra h
      have h' : α (IsLocalRing.closedPoint K) ∈
          Set.range (projectiveLine.infinitySection K) := by
        rw [projectiveLine.range_infinitySection]
        exact h
      obtain ⟨y, hy⟩ := h'
      apply hcm
      refine ⟨IsLocalRing.closedPoint K, ?_⟩
      rw [← hj, ← hαj]
      change j (projectiveLine.infinitySection K (IsLocalRing.closedPoint K)) =
        j (α (IsLocalRing.closedPoint K))
      rw [← hy, hpt y]
    let α' := IsOpenImmersion.lift (projectiveLine.polynomialChartι K 0) α hα
    have hα' : α' ≫ projectiveLine.polynomialChartι K 0 = α := IsOpenImmersion.lift_fac _ _ _
    obtain ⟨ψ, hψ⟩ : ∃ ψ : CommRingCat.of (Polynomial K) ⟶ CommRingCat.of K,
        Spec.map ψ = α' := ⟨Spec.preimage α', Spec.map_preimage α'⟩
    have hψC : ψ.hom.comp (algebraMap K (Polynomial K)) = RingHom.id K := by
      have h1 : Spec.map (CommRingCat.ofHom (algebraMap K (Polynomial K)) ≫ ψ) =
          Spec.map (𝟙 (CommRingCat.of K)) := by
        rw [Spec.map_comp, hψ, ← projectiveLine.polynomialChartι_over, ← Category.assoc, hα',
          hαstr, Spec.map_id]
      exact congrArg CommRingCat.Hom.hom (Spec.map_injective h1)
    refine ⟨ψ.hom Polynomial.X, ?_⟩
    have h2 : ψ.hom = Polynomial.eval₂RingHom (RingHom.id K) (ψ.hom Polynomial.X) := by
      apply Polynomial.ringHom_ext
      · intro z
        rw [Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C]
        exact RingHom.congr_fun hψC z
      · rw [Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X]
    rw [projectiveLine.polynomialPoint_def, ← h2, CommRingCat.ofHom_hom, hψ, hα', hαj]
  obtain ⟨ya, hya⟩ := hchartpt at' habase haE
    (hoff at' (by rw [hag]; exact haD) (by rw [hag]; exact haB))
  obtain ⟨yb, hyb⟩ := hchartpt bt' hbbase hbE
    (hoff bt' (by rw [hbg]; exact hbD) (by rw [hbg]; exact hbB))
  have haD' : ⊤ ≤ a ⁻¹ᵁ D := by
    intro z _
    show a z ∈ D
    rw [hpt z]
    exact haD
  have hbD' : ⊤ ≤ b ⁻¹ᵁ D := by
    intro z _
    show b z ∈ D
    rw [hpt z]
    exact hbD
  have hval' : ∀ (ha : ⊤ ≤ a ⁻¹ᵁ D) (hb : ⊤ ≤ b ⁻¹ᵁ D),
      a.appLE D ⊤ ha f = b.appLE D ⊤ hb f := by
    intro ha hb
    exact hval
  have heval : ∀ (y : K) (c : Spec (.of K) ⟶ Ft.curve.total)
      (d : Spec (.of K) ⟶ F.curve.total)
      (hcd : c ≫ g = d) (hd : ⊤ ≤ d ⁻¹ᵁ D),
      projectiveLine.polynomialPoint K (RingHom.id K) 0 y ≫ j = c →
      ((projectiveLine.chartSectionsEquiv K 0) (j.appLE Dt (chartOpen K 0) hjD ft)).eval y =
        (Scheme.ΓSpecIso (.of K)).hom (d.appLE D ⊤ hd f) := by
    intro y c d hcd hd hy
    rw [← chartSection_eval K 0 y]
    congr 1
    have h1 : projectiveLine.polynomialPoint K (RingHom.id K) 0 y ≫ j ≫ g = d := by
      rw [← Category.assoc, hy, hcd]
    subst h1
    have h2 : ft = g.appLE D Dt le_rfl f := by
      rw [hft, Scheme.Hom.appLE_eq_app]
    rw [h2, ← CommRingCat.comp_apply, ← CommRingCat.comp_apply, Scheme.Hom.appLE_comp_appLE,
      Scheme.Hom.appLE_comp_appLE]
    simp only [Category.assoc]
  have hyab : ya = yb := by
    apply hinjf
    change ((projectiveLine.chartSectionsEquiv K 0) (j.appLE Dt (chartOpen K 0) hjD ft)).eval ya =
      ((projectiveLine.chartSectionsEquiv K 0) (j.appLE Dt (chartOpen K 0) hjD ft)).eval yb
    rw [heval ya at' a hag haD' hya, heval yb bt' b hbg hbD' hyb, hval' haD' hbD']
  change at' = bt'
  rw [← hya, ← hyb, hyab]

/-- **Geometric points separated by the ratio.** Let `r` be a forgotten-first-mark contraction of
genus-zero prestable maps, and let `f` be a function off the first marking with a simple pole along
it, in the sense that `f * u = 1` for a local equation `u` of the marking. Then two geometric points
of the source over the same point of the target coincide if they both lie on the marking or both lie
off it with the same value of `f`. -/
theorem eq_of_contraction_eq_of_pole {V S : Scheme.{u}} {q : V ⟶ S} {n : ℕ}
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
    (K : Type u) [Field K] [IsAlgClosed K] (a b : Spec (.of K) ⟶ F.curve.total)
    (hbase : a ≫ F.curve.toBase = b ≫ F.curve.toBase)
    (haB : F.curve.toBase (a (IsLocalRing.closedPoint K)) ∈ B)
    (hrab : a ≫ r = b ≫ r)
    (hmem : a (IsLocalRing.closedPoint K) ∈ D ↔ b (IsLocalRing.closedPoint K) ∈ D)
    (hval : ∀ (ha : ⊤ ≤ a ⁻¹ᵁ D) (hb : ⊤ ≤ b ⁻¹ᵁ D),
      a.appLE D ⊤ ha f = b.appLE D ⊤ hb f) :
    a = b := by
  have hpt : ∀ x : Spec (.of K), x = IsLocalRing.closedPoint K := fun x =>
    Subsingleton.elim (α := PrimeSpectrum K) _ _
  -- pass to the geometric fibre
  set t : Spec (.of K) ⟶ S := a ≫ F.curve.toBase with ht
  set Ft := F.pullback t with hFt
  set Gt := G.pullback t with hGt
  set g : Ft.curve.total ⟶ F.curve.total := pullback.fst F.curve.toBase t with hg
  set rt : Ft.curve.total ⟶ pullback G.curve.toBase t :=
    pullback.map F.curve.toBase t G.curve.toBase t r (𝟙 _) (𝟙 _)
      (by simpa using hr.symm) (by simp) with hrt
  let at' : Spec (.of K) ⟶ Ft.curve.total :=
    pullback.lift a (𝟙 _) (by rw [Category.id_comp])
  let bt' : Spec (.of K) ⟶ Ft.curve.total :=
    pullback.lift b (𝟙 _) (by rw [Category.id_comp]; exact hbase.symm)
  have hag : at' ≫ g = a := pullback.lift_fst _ _ _
  have hbg : bt' ≫ g = b := pullback.lift_fst _ _ _
  have habase : at' ≫ Ft.curve.toBase = 𝟙 _ := pullback.lift_snd _ _ _
  have hbbase : bt' ≫ Ft.curve.toBase = 𝟙 _ := pullback.lift_snd _ _ _
  suffices at' = bt' by rw [← hag, ← hbg, this]
  set mt : Spec (.of K) ⟶ Ft.curve.total := Ft.curve.marking 0 with hmt
  have hmtbase : mt ≫ Ft.curve.toBase = 𝟙 _ := Ft.curve.marking_comp_toBase 0
  have hmtg : mt ≫ g = t ≫ F.curve.marking 0 := F.curve.pullback_marking_fst t 0
  have : PrestableFamily Ft.curve.toBase := Ft.curve.prestableFamily
  have : IsProper Ft.curve.toBase := Ft.curve.prestableFamily.toIsProper
  have : IsProper F.curve.toBase := F.curve.prestableFamily.toIsProper
  have hclosed : ∀ (T : Scheme.{u}) (P : PointedPrestableFamily T (n + 1)),
      IsClosedImmersion (P.marking 0) := by
    intro T P
    have : IsProper P.toBase := P.prestableFamily.toIsProper
    have : IsClosedImmersion (P.marking 0 ≫ P.toBase) := by
      rw [P.marking_comp_toBase 0]; infer_instance
    exact IsClosedImmersion.of_comp (P.marking 0) P.toBase
  have hmcl : IsClosedImmersion mt := hclosed _ Ft.curve
  have hmcl0 : IsClosedImmersion (F.curve.marking 0) := hclosed _ F.curve
  have hker : mt.ker = (F.curve.marking 0).ker.comap g :=
    IsPullback.ker_eq_comap_of_comp_eq_id (IsPullback.of_hasPullback F.curve.toBase t)
      (F.curve.marking_comp_toBase 0) hmtbase hmtg
  have hrange : ∀ x : Ft.curve.total,
      g x ∈ Set.range (F.curve.marking 0) → x ∈ Set.range mt := by
    intro x hx
    have h1 : x ∈ (mt.ker.support : Set Ft.curve.total) := by
      rw [hker, Scheme.IdealSheafData.support_comap]
      change g x ∈ ((F.curve.marking 0).ker.support : Set F.curve.total)
      rw [Scheme.Hom.support_ker]
      exact subset_closure hx
    rw [Scheme.Hom.support_ker, mt.isClosedEmbedding.isClosed_range.closure_eq] at h1
    exact h1
  have hax : g (at' (IsLocalRing.closedPoint K)) = a (IsLocalRing.closedPoint K) := by
    change (at' ≫ g) (IsLocalRing.closedPoint K) = a (IsLocalRing.closedPoint K)
    rw [hag]
  have hbx : g (bt' (IsLocalRing.closedPoint K)) = b (IsLocalRing.closedPoint K) := by
    change (bt' ≫ g) (IsLocalRing.closedPoint K) = b (IsLocalRing.closedPoint K)
    rw [hbg]
  have hbB : F.curve.toBase (b (IsLocalRing.closedPoint K)) ∈ B := by
    change (b ≫ F.curve.toBase) (IsLocalRing.closedPoint K) ∈ B
    rw [← hbase]
    exact haB
  by_cases haD : a (IsLocalRing.closedPoint K) ∈ D
  swap
  · -- both points lie on the marking
    have hbD : b (IsLocalRing.closedPoint K) ∉ D := fun h => haD (hmem.2 h)
    have h1 : at' (IsLocalRing.closedPoint K) ∈ Set.range mt := by
      apply hrange
      rw [hax]
      exact Classical.byContradiction fun h => haD ((hD _ haB).2 h)
    have h2 : bt' (IsLocalRing.closedPoint K) ∈ Set.range mt := by
      apply hrange
      rw [hbx]
      exact Classical.byContradiction fun h => hbD ((hD _ hbB).2 h)
    obtain ⟨y, hy⟩ := h1
    obtain ⟨z, hz⟩ := h2
    apply ext_of_apply_closedPoint_eq Ft.curve.toBase habase hbbase
    rw [← hy, ← hz, hpt y, hpt z]
  have hbD : b (IsLocalRing.closedPoint K) ∈ D := hmem.1 haD
  have hrtab : at' ≫ rt = bt' ≫ rt := by
    apply pullback.hom_ext
    · have h1 : rt ≫ pullback.fst G.curve.toBase t = g ≫ r := pullback.lift_fst _ _ _
      change (at' ≫ rt) ≫ pullback.fst G.curve.toBase t =
        (bt' ≫ rt) ≫ pullback.fst G.curve.toBase t
      rw [Category.assoc, Category.assoc, h1, ← Category.assoc, ← Category.assoc, hag, hbg]
      exact hrab
    · have h2 : rt ≫ pullback.snd G.curve.toBase t = Ft.curve.toBase := by
        refine (pullback.lift_snd _ _ _).trans ?_
        exact Category.comp_id _
      change (at' ≫ rt) ≫ pullback.snd G.curve.toBase t =
        (bt' ≫ rt) ≫ pullback.snd G.curve.toBase t
      rw [Category.assoc, Category.assoc, h2, habase, hbbase]
  have hoff : ∀ (c : Spec (.of K) ⟶ Ft.curve.total),
      (c ≫ g) (IsLocalRing.closedPoint K) ∈ D →
      F.curve.toBase ((c ≫ g) (IsLocalRing.closedPoint K)) ∈ B →
      c (IsLocalRing.closedPoint K) ∉ Set.range mt := by
    rintro c hcD hcB ⟨y, hy⟩
    apply (hD _ hcB).1 hcD
    refine ⟨t (IsLocalRing.closedPoint K), ?_⟩
    change (t ≫ F.curve.marking 0) (IsLocalRing.closedPoint K) =
      (c ≫ g) (IsLocalRing.closedPoint K)
    rw [← hmtg]
    change g (mt (IsLocalRing.closedPoint K)) = g (c (IsLocalRing.closedPoint K))
    rw [← hy, hpt y]
  obtain ⟨hcases, -, hex⟩ :=
    (isForgottenMarkFiberContraction_iff F G 0 r hr).1 hfib K t
  change (IsIso rt ∨ ∃ (E : Set Ft.curve.total) (hE : Ft.IsContractedComponent E),
    {mt (IsLocalRing.closedPoint K)} ⊆ E ∧
    specialPointCount Ft.curve hE.mem_irreducibleComponents.1.genericPoint = 3) at hcases
  rcases hcases with hiso | ⟨E, hE, hmE, hsp⟩
  · exact (cancel_mono rt).1 hrtab
  obtain ⟨p, hp, hpre, -, hisoU⟩ := hex E hE hmE hsp
  change rt ⁻¹' {p} = E at hpre
  by_cases hrp : rt (at' (IsLocalRing.closedPoint K)) = p
  swap
  · -- away from the contracted component the map is an isomorphism
    let U : Gt.curve.total.Opens := ⟨{p}ᶜ, hp.isOpen_compl⟩
    have : IsIso (pullback.snd rt U.ι) := hisoU
    have hU : Set.range (at' ≫ rt) ⊆ Set.range U.ι := by
      rintro _ ⟨y, rfl⟩
      rw [hpt y]
      exact ⟨⟨rt (at' (IsLocalRing.closedPoint K)), hrp⟩, rfl⟩
    let w := IsOpenImmersion.lift U.ι (at' ≫ rt) hU
    have hw : w ≫ U.ι = at' ≫ rt := IsOpenImmersion.lift_fac _ _ _
    let a1 : Spec (.of K) ⟶ pullback rt U.ι := pullback.lift at' w hw.symm
    let b1 : Spec (.of K) ⟶ pullback rt U.ι := pullback.lift bt' w (hrtab.symm.trans hw.symm)
    have h1 : a1 = b1 := by
      rw [← cancel_mono (pullback.snd rt U.ι)]
      exact (pullback.lift_snd _ _ _).trans (pullback.lift_snd _ _ _).symm
    have h2 := congrArg (· ≫ pullback.fst rt U.ι) h1
    exact (pullback.lift_fst _ _ _).symm.trans (h2.trans (pullback.lift_fst _ _ _))
  -- both points lie on the contracted component
  have haE : at' (IsLocalRing.closedPoint K) ∈ E := by
    rw [← hpre]
    exact hrp
  have hbE : bt' (IsLocalRing.closedPoint K) ∈ E := by
    rw [← hpre]
    change (bt' ≫ rt) (IsLocalRing.closedPoint K) = p
    rw [← hrtab]
    exact hrp
  have hmtE : mt (IsLocalRing.closedPoint K) ∈ E := Set.singleton_subset_iff.mp hmE
  have haD' : ⊤ ≤ (at' ≫ pullback.fst F.curve.toBase t) ⁻¹ᵁ D := by
    intro z _
    show (at' ≫ g) z ∈ D
    rw [hpt z, hag]
    exact haD
  have hbD' : ⊤ ≤ (bt' ≫ pullback.fst F.curve.toBase t) ⁻¹ᵁ D := by
    intro z _
    show (bt' ≫ g) z ∈ D
    rw [hpt z, hbg]
    exact hbD
  have hag' : at' ≫ pullback.fst F.curve.toBase t = a := by
    simpa only [hg] using hag
  have hbg' : bt' ≫ pullback.fst F.curve.toBase t = b := by
    simpa only [hg] using hbg
  apply eq_of_mem_component_eq_of_pole hF B D W u f hD hSP huf K t haB
    hE.mem_irreducibleComponents hmtE at' bt' habase hbbase haE hbE haD' hbD'
  simp only [hag', hbg']
  exact hval _ _

/-- **Step (1) of the local uniqueness route.** For a forgotten-first-mark contraction
`r : F ⟶ G` of genus-zero prestable maps, the complement of the first marking in the source curve
is affine over the target curve. -/
theorem isAffineHom_compl_marking_of_contraction {V S : Scheme.{u}} {q : V ⟶ S} {n : ℕ}
    {F : PrestableMap q (n + 1)} {G : PrestableMap q n}
    {r : F.curve.total ⟶ G.curve.total} {hr : r ≫ G.curve.toBase = F.curve.toBase}
    (hfib : IsForgottenMarkFiberContraction F G 0 r hr)
    (hF : Stack.GenusZero F.curve.toBase)
    (Um : F.curve.total.Opens) (hUm : ∀ x, x ∈ Um ↔ x ∉ Set.range (F.curve.marking 0)) :
    IsAffineHom (Um.ι ≫ r) := by
  have : IsProper F.curve.toBase := F.curve.prestableFamily.toIsProper
  have : IsProper G.curve.toBase := G.curve.prestableFamily.toIsProper
  have : IsProper (r ≫ G.curve.toBase) := by rw [hr]; infer_instance
  have : IsProper r := IsProper.of_comp r G.curve.toBase
  have hmcl : IsClosedImmersion (F.curve.marking 0) := by
    have : IsClosedImmersion (F.curve.marking 0 ≫ F.curve.toBase) := by
      rw [F.curve.marking_comp_toBase 0]; infer_instance
    exact IsClosedImmersion.of_comp (F.curve.marking 0) F.curve.toBase
  obtain ⟨σ, hσ, hbasis⟩ := exists_affine_basis_first_markingSection F.curve 0 hF
  obtain ⟨⟨hfree, -⟩, -, hepi⟩ := pushforward_markingSectionLineBundle F.curve 0 hF
  have : ((Scheme.Modules.pushforward F.curve.toBase).obj
      (markingSectionLineBundle F.curve 0).obj).IsQuasicoherent :=
    Scheme.Modules.isQuasicoherent_of_isFiniteLocallyFree _ hfree
  refine isAffineHom_of_forall_exists_isAffineOpen _ fun y => ?_
  obtain ⟨B, hB, hyB, b, hb0⟩ := hbasis (G.curve.toBase y)
  obtain ⟨A, hA, hyA, hAB'⟩ :=
    (Opens.isBasis_iff_nbhd.mp G.curve.total.isBasis_affineOpens)
      (show y ∈ G.curve.toBase ⁻¹ᵁ B from hyB)
  refine ⟨A, hyA, hA, ?_⟩
  obtain ⟨W, uW, f0, hWP, huf, hSP, hbasic_u, hbasic_f, hregular⟩ :=
    exists_pole_chart_data F.curve 0 σ hσ B hB b hb0 hF Um hUm
  let P : F.curve.total.Opens := F.curve.toBase ⁻¹ᵁ B
  let D : F.curve.total.Opens := P ⊓ Um
  -- assemble over the affine open `A`
  let X : F.curve.total.Opens := r ⁻¹ᵁ A
  have hXP : X ≤ P := by
    intro z hz
    show F.curve.toBase z ∈ B
    rw [← hr, Scheme.Hom.comp_apply]
    exact hAB' hz
  have : IsAffine (Scheme.Opens.toScheme A) := hA
  have : IsProper (r ∣_ A) := MorphismProperty.of_isPullback (P := @IsProper)
    (isPullback_morphismRestrict r A).flip inferInstance
  set D' : X.toScheme.Opens := X.ι ⁻¹ᵁ D with hD'
  set W' : X.toScheme.Opens := X.ι ⁻¹ᵁ W with hW'
  let u' : Γ(X.toScheme, W') := X.ι.app W uW
  let f' : Γ(X.toScheme, D') := X.ι.app D f0
  have hcov : D' ⊔ W' = ⊤ := by
    rw [eq_top_iff]
    intro z _
    by_cases hz : X.ι z ∈ Set.range (F.curve.marking 0)
    · right
      obtain ⟨N, hN, hzN, -⟩ := hSP (X.ι z) hz (hXP z.2)
      exact hN hzN
    · left
      exact ⟨hXP z.2, (hUm _).mpr hz⟩
  have huf' : X.toScheme.presheaf.map (homOfLE (inf_le_left : D' ⊓ W' ≤ D')).op f' *
      X.toScheme.presheaf.map (homOfLE (inf_le_right : D' ⊓ W' ≤ W')).op u' = 1 := by
    have hZ : D' ⊓ W' ≤ X.ι ⁻¹ᵁ (D ⊓ W) := le_rfl
    have h1 := congrArg (X.ι.appLE (D ⊓ W) (D' ⊓ W') hZ) huf
    rw [map_mul, map_one, appLE_restrict_eq X.ι inf_le_left hZ inf_le_left,
      appLE_restrict_eq X.ι inf_le_right hZ inf_le_right] at h1
    have e1 : X.toScheme.presheaf.map (homOfLE (inf_le_left : D' ⊓ W' ≤ D')).op f' =
        X.ι.appLE D (D' ⊓ W') inf_le_left f0 := rfl
    have e2 : X.toScheme.presheaf.map (homOfLE (inf_le_right : D' ⊓ W' ≤ W')).op u' =
        X.ι.appLE W (D' ⊓ W') inf_le_right uW := rfl
    rw [e1, e2]
    exact h1
  have huD : X.toScheme.basicOpen u' ≤ D' := by
    intro z hz
    have hz' : X.ι z ∈ F.curve.total.basicOpen uW := by
      have h1 : X.ι ⁻¹ᵁ F.curve.total.basicOpen uW = X.toScheme.basicOpen u' :=
        Scheme.preimage_basicOpen X.ι uW
      rw [← h1] at hz
      exact hz
    refine ⟨hXP z.2, (hUm _).mpr fun hm => ?_⟩
    obtain ⟨N, hNW, hzN, hker⟩ := hSP (X.ι z) hm (hXP z.2)
    obtain ⟨s0, hs0⟩ := hm
    set uN := F.curve.total.presheaf.map (homOfLE hNW).op uW with huN
    have h0 : (F.curve.marking 0).app N uN = 0 := by
      have h1 : uN ∈ (F.curve.marking 0).ker.ideal N := by
        rw [hker]
        exact Ideal.mem_span_singleton_self _
      rw [Scheme.Hom.ker_apply] at h1
      exact h1
    have h2 : X.ι z ∈ F.curve.total.basicOpen uN := by
      rw [huN, Scheme.basicOpen_res]
      exact ⟨hzN, hz'⟩
    have h3 : s0 ∈ (F.curve.marking 0) ⁻¹ᵁ F.curve.total.basicOpen uN := by
      show F.curve.marking 0 s0 ∈ F.curve.total.basicOpen uN
      rw [hs0]; exact h2
    rw [Scheme.preimage_basicOpen, h0, Scheme.basicOpen_zero] at h3
    exact h3
  have haff : IsAffineOpen D' := by
    refine isAffineOpen_of_simple_pole_ratio (r ∣_ A) D' W' hcov u' f' huf' huD ?_
    intro K _ _ a b hab hmem hval
    have hr' : (a ≫ X.ι) ≫ r = (b ≫ X.ι) ≫ r := by
      rw [Category.assoc, Category.assoc, ← morphismRestrict_ι r A, ← Category.assoc,
        ← Category.assoc, hab]
    have hbase : (a ≫ X.ι) ≫ F.curve.toBase = (b ≫ X.ι) ≫ F.curve.toBase := by
      rw [← hr, ← Category.assoc, ← Category.assoc, hr']
    have key : a ≫ X.ι = b ≫ X.ι := by
      refine eq_of_contraction_eq_of_pole hfib hF B D W uW f0
        (fun z hzB => ⟨fun hz => (hUm z).mp hz.2, fun hz => ⟨hzB, (hUm z).mpr hz⟩⟩)
        hSP huf K _ _ hbase ?_ hr' hmem ?_
      · exact hXP (a (IsLocalRing.closedPoint K)).2
      · intro ha hb
        have h := hval ha hb
        have e : ∀ (c : Spec (.of K) ⟶ X.toScheme) (hc : ⊤ ≤ (c ≫ X.ι) ⁻¹ᵁ D),
            (c ≫ X.ι).appLE D ⊤ hc f0 = c.appLE D' ⊤ hc f' := by
          intro c hc
          rw [Scheme.Hom.comp_appLE]
          rfl
        rw [e a ha, e b hb]
        exact h
    exact (cancel_mono X.ι).1 key
  have himg : X.ι ''ᵁ D' = Um.ι ''ᵁ ((Um.ι ≫ r) ⁻¹ᵁ A) := by
    rw [hD', Scheme.Hom.image_preimage_eq_opensRange_inf, Scheme.Opens.opensRange_ι,
      Scheme.Hom.comp_preimage, Scheme.Hom.image_preimage_eq_opensRange_inf,
      Scheme.Opens.opensRange_ι]
    apply le_antisymm
    · exact fun z hz => ⟨hz.2.2, hz.1⟩
    · exact fun z hz => ⟨hz.2, hXP hz.2, hz.1⟩
  have h1 := (X.ι.isAffineOpen_iff_of_isOpenImmersion).mpr haff
  rw [himg] at h1
  exact (Um.ι.isAffineOpen_iff_of_isOpenImmersion).mp h1

end HodgeAtoms
