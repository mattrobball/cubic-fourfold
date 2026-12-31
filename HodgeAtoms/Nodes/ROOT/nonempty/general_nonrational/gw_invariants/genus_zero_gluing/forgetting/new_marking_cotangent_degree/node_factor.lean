module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.stabilization_models_public.extraMarkFiberDescription
public import HodgeAtoms.Nodes.Concepts.prestable_marked_cotangent_bundle.cotangent_base
public import HodgeAtoms.Nodes.Concepts.GwMarkedSectionCotangentLine
public import TauCeti.AlgebraicGeometry.LineBundle.Degree
public import HodgeAtoms.Nodes.«def».stack_layer.genus_zero
public import Other.AlgebraicGeometry.SmoothProjectiveVariety

public import Mathlib.AlgebraicGeometry.Normalization
public import Mathlib.Analysis.Complex.Polynomial.Basic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.forgetting.new_marking_cotangent_degree.node_branch_coordinate
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.forgetting.new_marking_cotangent_degree.diagonal_fibre_description
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.forgetting.new_marking_cotangent_degree.lifted_branch_attachment
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.forgetting.new_marking_cotangent_degree.exists_contraction_quotient
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.forgetting.new_marking_cotangent_degree.smooth_fibre_parameter_prime
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.forgetting.new_marking_cotangent_degree.node_quotient_nonvanishing
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.forgetting.new_marking_cotangent_degree.exceptional_chart_stalk
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.forgetting.new_marking_cotangent_degree.special_point_setup
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.forgetting.new_marking_cotangent_degree.normalization_component_basic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.qstab2_expansion_stable_helpers
import HodgeAtoms.Nodes.«def».stack_layer.genus_zero.pullback
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.stable_reduction_existence.forget_one_stabilization.special_points
import StacksFrontier.AlgebraicGeometry.ComponentDegreeReduction.Basic
import StacksFrontier.AlgebraicGeometry.Intersection.Projections.MovingFamilyConstant
import StacksFrontier.AlgebraicGeometry.Morphisms.Smooth.LocusBaseChange
public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

/-- Exceptional chart above a node with the contraction quotient restricting to a polynomial
with exactly one root. -/
@[blueprint "HodgeAtoms.Stack.contraction_factor_node"]
theorem contraction_factor_node {Y : Scheme.{0}} (sY : Y ⟶ Spec (.of ℂ)) (n : ℕ)
    (G₀ : PrestableMap sY n) (hG₀ : GenusZero G₀.curve.toBase)
    (v : Set G₀.curve.total) (hv : v ∈ irreducibleComponents G₀.curve.total) :
    let g := G₀.curve.total.fromSpecResidueField hv.1.genericPoint
    let ν : g.normalization ⟶ G₀.curve.total := g.fromNormalization
    let a := ν ≫ G₀.curve.toBase
    let G := G₀.pullback a
    ∀ (F : PrestableMap (pullback.snd sY a) (n + 1)) (hF : GenusZero F.curve.toBase)
      (r : F.curve.total ⟶ G.curve.total) (hbase : r ≫ G.curve.toBase = F.curve.toBase)
      (hδ : (F.curve.marking 0 ≫ r) ≫ G.curve.toBase = 𝟙 _)
      (_h0 : F.curve.marking 0 ≫ r ≫ pullback.fst G₀.curve.toBase a = ν)
      (_hdesc : extraMarkFiberDescription (Nat.le_add_left 1 n) F G (Iso.refl _) r hbase
        (F.curve.marking 0 ≫ r) hδ)
      (p : g.normalization) (_hp : IsClosed ({p} : Set g.normalization))
      (_hspec : ν p ∉ G₀.curve.toBase.smoothLocus),
      let φ := r ≫ pullback.fst G₀.curve.toBase a
      let π := F.curve.toBase
      let z := F.curve.marking 0 p
      ∃ (U : G₀.curve.total.Opens) (x : Γ(G₀.curve.total, U)) (V : g.normalization.Opens)
        (hpV : p ∈ V) (hVU : V ≤ ν ⁻¹ᵁ U) (W : F.curve.total.Opens) (hzW : z ∈ W)
        (hWU : W ≤ φ ⁻¹ᵁ U) (hWV : W ≤ π ⁻¹ᵁ V) (h : Γ(F.curve.total, W)),
        Irreducible (g.normalization.presheaf.germ V p hpV (ν.appLE U V hVU x)) ∧
        φ.appLE U W hWU x = π.appLE V W hWV (ν.appLE U V hVU x) * h ∧
        (letI := (π.stalkMap z).hom.toAlgebra
         let A : Type := g.normalization.presheaf.stalk (π z)
         let R : Type := F.curve.total.presheaf.stalk z
         let H : R := F.curve.total.presheaf.germ W z hzW h
         IsUnit H ∧
         ∃ (S : Type) (_ : CommRing S) (_ : Nontrivial S) (_ : Algebra (Polynomial ℂ) S)
           (M : Submonoid (Polynomial ℂ)) (_ : IsLocalization M S)
           (i : ℂ →+* A) (ε : R →+* ℂ) (_ : IsLocalHom ε),
           (ε.comp (algebraMap A R)).comp i = RingHom.id ℂ ∧
           ∃ (ρ : R →+* S) (_ : IsLocalHom ρ), Function.Surjective ρ ∧
             (ρ.comp (algebraMap A R)).comp i = (algebraMap (Polynomial ℂ) S).comp Polynomial.C ∧
             ∃ b : A, RingHom.ker ρ = Ideal.span {algebraMap A R b} ∧
             ∃ (q : Polynomial ℂ) (a : ℂ), (∀ z : ℂ, q.eval z = 0 ↔ z = a) ∧
               ρ H = algebraMap (Polynomial ℂ) S q) := by
  classical
  intro g ν a G F hF r hbase hδ h0 hdesc p hp hn φ π z
  have : IsFinite ν := HodgeAtoms.isFinite_fromNormalization_fromSpecResidueField ℂ G₀.curve.toBase _
  have : Smooth a := normalization_component_smooth G₀.curve.toBase v hv
  have : IsProper a := inferInstanceAs (IsProper (ν ≫ G₀.curve.toBase))
  have : IsDiscreteValuationRing (g.normalization.presheaf.stalk p) :=
    normalization_component_isDVR G₀.curve.toBase v hv p hp
  obtain ⟨s, hs, hsp⟩ := exists_section_closedPoint a p hp
  have : IsClosedImmersion s := isClosedImmersion_of_comp_eq_id a s hs
  let P := F.curve.pullback s
  let k := pullback.fst π s
  let l := IsLocalRing.closedPoint ℂ
  let y := P.marking 0 l
  have hky : k y = z := (congrArg (fun m : Spec (.of ℂ) ⟶ F.curve.total => m l)
    (F.curve.pullback_marking_fst s 0)).trans (congrArg (F.curve.marking 0) hsp)
  have hπk (u : P.total) : π (k u) = p := by
    change (pullback.fst π s ≫ π) u = p
    rw [pullback.condition]
    exact (congrArg s (Subsingleton.elim (pullback.snd π s u) l)).trans hsp
  have hzπ : π z = p := hky ▸ hπk y
  have hzc : IsClosed ({z} : Set F.curve.total) := by
    simpa only [Set.image_singleton] using (F.curve.marking 0).isClosedMap _ hp
  have : IsNoetherian (pullback π s) :=
    Stacks.AlgebraicGeometry.isNoetherian_of_isProper ℂ (pullback.snd π s)
  have : IsNoetherian P.total := Stacks.AlgebraicGeometry.isNoetherian_of_isProper ℂ P.toBase
  have hP : GenusZero P.toBase := GenusZero.of_isPullback (IsPullback.of_hasPullback π s) hF
  obtain ⟨w, hw, U, x, V, hpV, hVU, hvw, hpw, huv, hb, hgp, ht, hxv, hxw⟩ :=
    nodeBranchCoordinate G₀.curve hG₀ hv p hp hn
  let ρ := k ≫ φ
  let δ := F.curve.marking 0 ≫ r
  have hδν (t : g.normalization) : pullback.fst G₀.curve.toBase a (δ t) = ν t :=
    congrArg (fun m : g.normalization ⟶ G₀.curve.total => m t) h0
  obtain ⟨hr, hd⟩ := diagonalFibreDescription G₀ a F r hbase δ hδ hdesc s hs
  have hc : (s ≫ δ ≫ pullback.fst G₀.curve.toBase a) l = ν p :=
    (hδν (s l)).trans (congrArg ν hsp)
  have hex := hd.exceptional (Or.inl (fun h ↦ hn (hc ▸ h)))
  change ∃ E : Set P.total, ∃ hE : E ∈ irreducibleComponents P.total,
      ∃ hp' : IsClosed ({(s ≫ δ ≫ pullback.fst G₀.curve.toBase a) l} : Set G₀.curve.total), _ at hex
  rw [hc] at hex
  obtain ⟨E, hE, hp', ⟨e, he⟩, hyE, hpre, hiso, -, hcard, -⟩ := hex
  change ρ ⁻¹' ({ν p} : Set G₀.curve.total) = E at hpre
  change y ∈ E at hyE
  have hpv : ν p ∈ v := fromNormalization_range_subset G₀.curve.toBase v hv p
  obtain ⟨D, q, a₀, t, hD, hED, hqa, hA, hta, hρt, hmem⟩ :=
    existsLiftedBranchAttachment P G₀.curve hP ρ hr hE hp' hpre hiso hv hw hvw hpv hpw (hcard hn)
  have hq : q ∈ E ∩ D := hED.symm ▸ (Set.mem_singleton q)
  have hqc : IsClosed ({q} : Set P.total) := hED ▸
    (isClosed_of_mem_irreducibleComponents E hE).inter (isClosed_of_mem_irreducibleComponents D hD)
  have ha : a₀ ∈ E := by
    have ha' := (show a₀ ∈ ({q, a₀} : Set P.total) by simp)
    rw [← hA] at ha'
    exact ha'.1
  have hys : y ∈ P.toBase.smoothLocus := P.range_marking_subset_smoothLocus 0 ⟨l, rfl⟩
  have hyo : y ∈ P.total.irreducibleComponentOpen E := by
    intro hy
    obtain ⟨Z, hZ, hyZ⟩ := Set.mem_sUnion.mp hy
    exact hZ.2 (eq_of_mem_smoothLocus_irreducibleComponents P.toBase hys hZ.1 hE hyZ hyE)
  have hyq : y ≠ q := by
    intro eq
    have hyA : y ∈ ({q, a₀} : Set P.total) := Or.inl eq
    rw [← hA] at hyA
    obtain ⟨Z, hyZ⟩ := Set.mem_iUnion.mp hyA.2
    exact Z.2.2 (eq_of_mem_smoothLocus_irreducibleComponents P.toBase hys Z.2.1 hE hyZ hyE)
  let T : F.curve.total.Opens := ⟨(k '' D)ᶜ,
    (k.isClosedMap _ (isClosed_of_mem_irreducibleComponents D hD)).isOpen_compl⟩
  let W := φ ⁻¹ᵁ U ⊓ π ⁻¹ᵁ V ⊓ T
  have hWU : W ≤ φ ⁻¹ᵁ U := inf_le_left.trans inf_le_left
  have hWV : W ≤ π ⁻¹ᵁ V := inf_le_left.trans inf_le_right
  have hW (u : P.total) (hu : u ∈ E \ {q}) : k u ∈ W := by
    have hu' : φ (k u) = ν p := show u ∈ ρ ⁻¹' {ν p} from hpre.symm ▸ hu.1
    refine ⟨⟨show φ (k u) ∈ U from hu'.symm ▸ (show ν p ∈ U from hVU hpV),
      show π (k u) ∈ V from (hπk u).symm ▸ hpV⟩, ?_⟩
    rintro ⟨u', hu', heq⟩
    exact hu.2 (hED ▸ (show u ∈ E ∩ D from ⟨hu.1, k.injective heq ▸ hu'⟩))
  have hzW : z ∈ W := hky ▸ hW y ⟨hyE, hyq⟩
  have hφ (u : F.curve.total) (hu : u ∈ W) (hup : π u = p) : φ u ∉ G₀.curve.total.basicOpen x := by
    apply hxw
    rcases huv (hWU hu) with huv' | huw
    · by_cases heq : φ u = ν p
      · exact heq.symm ▸ hpw
      have hur : u ∈ Set.range (pullback.fst π s).base := by
        rw [Stacks.AlgebraicGeometry.range_pullback_fst_base]
        exact ⟨l, hsp.trans hup.symm⟩
      obtain ⟨u', hu'⟩ := hur
      change k u' = u at hu'
      subst u
      exact (hu.2 ⟨u', hmem u' huv' heq, rfl⟩).elim
    · exact huw
  obtain ⟨h, heq, hunit, hvan⟩ := existsContractionQuotient π (F.curve.marking 0) φ ν
    (F.curve.marking_comp_toBase 0) h0 x hVU hWU hWV p hpV hzW hb hgp
    (fun t h h' ↦ (ht t h h').1) hφ
  refine ⟨U, x, V, hpV, hVU, W, hzW, hWU, hWV, h, hb, heq,
    (F.curve.total.mem_basicOpen h z hzW).mp hunit, ?_⟩
  have : IsDiscreteValuationRing (g.normalization.presheaf.stalk (π z)) := by
    rw [hzπ]
    infer_instance
  refine exceptionalChartStalk a π s hs E hE e he q hq.1 hqc y ⟨hyE, hyq⟩ hyo W h hW ?_ z hky hzW hzc
  refine ⟨a₀, ⟨⟨ha, Ne.symm hqa⟩, ?_⟩, ?_⟩
  · have hwg := hw.1.isGenericPoint_genericPoint (isClosed_of_mem_irreducibleComponents w hw)
    change φ (k t) = _ at hρt
    apply hvan (k t) _ (hta.map k.continuous)
    · rw [hρt]
      change closure _ ∈ irreducibleComponents _
      rwa [hwg.def]
    · rw [hρt]
      exact hxw _ hwg.mem
  rintro u ⟨hu, hzero⟩
  by_contra hne
  have hus : u ∈ P.toBase.smoothLocus := by
    by_contra hns
    obtain ⟨Z, hZ, hZE, huZ⟩ := A2_exists_other_irreducibleComponent hP hE hu.1 hns
    have huA : u ∈ ({q, a₀} : Set P.total) := by
      rw [← hA]
      exact ⟨hu.1, Set.mem_iUnion.mpr ⟨⟨Z, hZ, hZE⟩, huZ⟩⟩
    exact huA.elim hu.2 hne
  obtain ⟨hsu, hdom, hprime⟩ := smoothFibreParameterPrime a π s u hus
  have hdZ : IsDomain (F.curve.total.presheaf.stalk z) := by
    rw [← hky]
    exact (smoothFibreParameterPrime a π s y hys).2.1
  let b := π.appLE V W hWV (ν.appLE U V hVU x)
  have hbp (t : F.curve.total) (htb : t ∈ F.curve.total.basicOpen b) : π t ≠ p := by
    rw [Scheme.basicOpen_appLE] at htb
    intro et
    have hh : π t ∈ g.normalization.basicOpen (ν.appLE U V hVU x) := htb.2
    rw [et] at hh
    exact hb.not_isUnit ((g.normalization.mem_basicOpen _ _ hpV).mp hh)
  have heg := hE.1.isGenericPoint_genericPoint (isClosed_of_mem_irreducibleComponents E hE)
  have hc' : φ (F.curve.marking 0 (genericPoint g.normalization)) = hv.1.genericPoint :=
    (hδν _).trans (fromNormalization_genericPoint G₀.curve.toBase v hv)
  have hvg := hv.1.isGenericPoint_genericPoint (isClosed_of_mem_irreducibleComponents v hv)
  apply hzero
  refine nodeQuotientNonvanishing G₀ a F r hbase δ hδ hdesc ?_ U x ?_ W hWU b h heq ?_
    p (k u) (k hE.1.genericPoint) ((heg.specializes hu.1).map k.continuous)
    (show k hE.1.genericPoint ⤳ z from hky ▸ (heg.specializes hyE).map k.continuous) (fun h ↦ hbp _ h (hπk _)) hunit
    (hW u hu) hsu (hprime _ hpV (hπk _) hb hWV (hW u hu))
  · change φ _ ∈ genericPoints _
    rw [hc']
    change closure _ ∈ irreducibleComponents _
    rwa [hvg.def]
  · change ∀ t ∈ U, t ∈ closure {φ (F.curve.marking 0 (genericPoint g.normalization))} → _
    rw [hc', hvg.def]
    exact hxv
  · intro t htb
    have hh := (ht (π t) (hWV (F.curve.total.basicOpen_le b htb)) (hbp t htb)).2
    constructor
    · change δ (π t) ∈ (pullback.snd G₀.curve.toBase a).smoothLocus
      rw [Stacks.AlgebraicGeometry.Scheme.Hom.smoothLocus_eq_preimage_of_isPullback
        (IsPullback.of_hasPullback G₀.curve.toBase a) (.inl inferInstance)]
      change pullback.fst G₀.curve.toBase a (δ (π t)) ∈ G₀.curve.toBase.smoothLocus
      rw [hδν]
      exact hh.1
    · rintro i ⟨t', e'⟩
      apply hh.2 i
      refine ⟨a t', ?_⟩
      rw [← hδν, ← e']
      exact congrArg (fun m : g.normalization ⟶ G₀.curve.total => m t')
        (G₀.curve.pullback_marking_fst a i).symm

end HodgeAtoms.Stack
