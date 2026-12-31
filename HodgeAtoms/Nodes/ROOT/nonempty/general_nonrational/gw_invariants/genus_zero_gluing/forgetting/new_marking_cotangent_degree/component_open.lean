module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.stabilization_models_public.extraMarkFiberDescription
public import HodgeAtoms.Nodes.Concepts.prestable_marked_cotangent_bundle.cotangent_base
public import TauCeti.AlgebraicGeometry.LineBundle.Degree
public import Other.AlgebraicGeometry.SmoothProjectiveVariety

public import Mathlib.AlgebraicGeometry.Normalization
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import TauCeti.AlgebraicGeometry.Modules.Pullback.Sections
public import TauCeti.AlgebraicGeometry.Modules.Differentials.Rank
public import TauCeti.AlgebraicGeometry.Modules.RationalEmbedding
public import TauCeti.AlgebraicGeometry.Scheme.CodimensionOnePoint
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.forgetting.new_marking_cotangent_degree.component_fibre
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.forgetting.new_marking_cotangent_degree.normalization_component_basic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.bounded_polarization_embedding.fiber_degree.nodal_dualizing_pullback_component_degree.smooth_locus_open_immersion
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.stabilization_models_public.extraMarkFiberDescription.api
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.Locus.Basic
import TauCeti.AlgebraicGeometry.Curves.Node.Reduced
import Hironaka.Resolution.Algebraic.Kol07.Thm36.ReducedComponents

public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
namespace HodgeAtoms.Stack

theorem newMarkingLine_ordinary_open {n : ℕ}
    (P : PointedPrestableFamily (Spec (.of ℂ)) n)
    (v : Set P.total) (hv : v ∈ irreducibleComponents P.total) :
    let g := P.total.fromSpecResidueField hv.1.genericPoint
    let ν := g.fromNormalization
    ∃ U : g.normalization.Opens, Nonempty U ∧ IsOpenImmersion (U.ι ≫ ν) ∧
      ∀ p : g.normalization, p ∈ U ↔ ¬ (ν p ∉ P.toBase.smoothLocus ∨
        ∃ i : Fin n, ν p ∈ Set.range (P.marking i)) := by
  classical
  let : P.total.Over (Spec (.of ℂ)) := ⟨P.toBase⟩
  let η := hv.1.genericPoint
  let g := P.total.fromSpecResidueField η
  let ν := g.fromNormalization
  have : IsIntegral g.normalization := inferInstance
  have hνξ : ν (genericPoint g.normalization) = η := fromNormalization_genericPoint P.toBase v hv
  have hnot : ¬ IsClosed ({η} : Set P.total) := by
    intro hclosedη
    have hdimv : topologicalKrullDim v = 1 := by
      have h1 := topologicalKrullDim_eq_one_and_equidimensional_of_prestableFamily P.toBase
      have h2 := h1.2.topologicalKrullDim_eq_of_mem_irreducibleComponents hv
      rw [h2]
      exact h1.1
    have hveq : v = {η} := by
      rw [← hv.1.closure_genericPoint (isClosed_of_mem_irreducibleComponents v hv),
        hclosedη.closure_eq]
    rw [hveq, Stacks.AlgebraicGeometry.topologicalKrullDim_singleton] at hdimv
    exact absurd hdimv (by decide)
  have hηsmooth : η ∈ P.toBase.smoothLocus := by
    haveI : IsNoetherian P.total := {
      __ := LocallyOfFiniteType.isLocallyNoetherian P.toBase
      __ := QuasiCompact.compactSpace_of_compactSpace P.toBase }
    haveI : IsReduced P.total := P.prestableFamily.atWorstNodalOfRelativeDimensionOne.isReduced
    haveI : LocallyOfFiniteType (P.total ↘ Spec (.of ℂ)) :=
      inferInstanceAs (LocallyOfFiniteType P.toBase)
    obtain ⟨q, hq, hqs⟩ : ∃ q : P.total, IsGenericPoint q v ∧ q ∈ P.toBase.smoothLocus :=
      Hironaka.Resolution.exists_isGenericPoint_mem_smoothLocus v hv
    rwa [show q = η from hq.eq (hv.1.isGenericPoint_genericPoint
      (isClosed_of_mem_irreducibleComponents v hv))] at hqs
  let Z : Set P.total := ⋃ i : Fin n, Set.range (P.marking i)
  have hZ : IsClosed Z := isClosed_iUnion_of_finite fun i => (P.marking i).isClosedMap.isClosed_range
  let V : P.total.Opens := ⟨Zᶜ, hZ.isOpen_compl⟩
  let W := ν ⁻¹ᵁ P.toBase.smoothLocus
  let U := W ⊓ ν ⁻¹ᵁ V
  have hle : U ≤ W := inf_le_left
  have hmem (p : g.normalization) : p ∈ U ↔ ¬ (ν p ∉ P.toBase.smoothLocus ∨
      ∃ i : Fin n, ν p ∈ Set.range (P.marking i)) := by
    change (ν p ∈ P.toBase.smoothLocus ∧ ν p ∉ Z) ↔ _
    simp only [Z, Set.mem_iUnion, not_or, not_not]
  refine ⟨U, ⟨⟨genericPoint g.normalization, (hmem _).mpr ?_⟩⟩, ?_, hmem⟩
  · rw [hνξ]
    rintro (h | ⟨i, t, ht⟩)
    · exact h hηsmooth
    · apply hnot
      have hh := (P.marking i).isClosedMap _ (isClosed_discrete ({t} : Set (Spec (.of ℂ))))
      rwa [Set.image_singleton, ht] at hh
  · have : IsOpenImmersion (ν ∣_ P.toBase.smoothLocus) :=
      componentNormalization_isOpenImmersion_smoothLocus ℂ P.total P.toBase v hv
    have : IsOpenImmersion (W.ι ≫ ν) := by
      unfold W
      rw [← morphismRestrict_ι]
      infer_instance
    rw [← g.normalization.homOfLE_ι hle, Category.assoc]
    infer_instance

theorem newMarkingLine_ordinary_square {Y : Scheme.{0}} (sY : Y ⟶ Spec (.of ℂ)) (n : ℕ)
    (G₀ : PrestableMap sY n)
    (v : Set G₀.curve.total) (hv : v ∈ irreducibleComponents G₀.curve.total) :
    let g := G₀.curve.total.fromSpecResidueField hv.1.genericPoint
    let ν : g.normalization ⟶ G₀.curve.total := g.fromNormalization
    let a := ν ≫ G₀.curve.toBase
    let G := G₀.pullback a
    ∀ (F : PrestableMap (pullback.snd sY a) (n + 1))
      (r : F.curve.total ⟶ G.curve.total) (hbase : r ≫ G.curve.toBase = F.curve.toBase)
      (hδ : (F.curve.marking 0 ≫ r) ≫ G.curve.toBase = 𝟙 _)
      (_h0 : F.curve.marking 0 ≫ r ≫ pullback.fst G₀.curve.toBase a = ν)
      (_hdesc : extraMarkFiberDescription (Nat.le_add_left 1 n) F G (Iso.refl _) r hbase
        (F.curve.marking 0 ≫ r) hδ),
      ∃ U : g.normalization.Opens, Nonempty U ∧ IsOpenImmersion (U.ι ≫ ν) ∧
        (∀ p : g.normalization, p ∈ U ↔ ¬ (ν p ∉ G₀.curve.toBase.smoothLocus ∨
          ∃ i : Fin n, ν p ∈ Set.range (G₀.curve.marking i))) ∧
        IsPullback (pullback.fst F.curve.toBase U.ι ≫ r ≫ pullback.fst G₀.curve.toBase a)
          (pullback.snd F.curve.toBase U.ι) G₀.curve.toBase (U.ι ≫ a) := by
  let g := G₀.curve.total.fromSpecResidueField hv.1.genericPoint
  let ν := g.fromNormalization
  let a := ν ≫ G₀.curve.toBase
  let G := G₀.pullback a
  refine fun F r hbase hδ h0 hdesc => ?_
  obtain ⟨U, hU, ho, hmem⟩ := newMarkingLine_ordinary_open G₀.curve v hv
  refine ⟨U, hU, ho, hmem, ?_⟩
  let π := F.curve.toBase
  let q := G.curve.toBase
  let δ := F.curve.marking 0 ≫ r
  let R := pullback.map π U.ι q U.ι r (𝟙 _) (𝟙 _) (by rw [Category.comp_id, hbase]) (by simp)
  have paste {A B C D : Scheme.{0}} {x : A ⟶ B} {y : B ⟶ C} {z : C ⟶ D}
      {w : A ⟶ C} (h : x ≫ y = w) : x ≫ y ≫ z = w ≫ z :=
    (Category.assoc x y z).symm.trans (congrArg (· ≫ z) h)
  have hR : IsIso R := by
    apply newMarkingLine_fibre_criterion π q r hbase U.ι
    intro K _ _ s
    let t := s ≫ U.ι
    let k := IsLocalRing.closedPoint K
    let δt := pullback.lift (t ≫ δ) (𝟙 _) (show (t ≫ δ) ≫ q = 𝟙 _ ≫ t by
      rw [Category.assoc, show δ ≫ q = _ from hδ, Category.comp_id, Category.id_comp])
    have hf := ((extraMarkFiberDescription_iff (Nat.le_add_left 1 n) F G (Iso.refl _) r
      hbase δ hδ).mp hdesc).2.2.2.2 K t
    apply hf.isIso_of_smooth_unmarked
    have hpt : pullback.fst G₀.curve.toBase a (pullback.fst q t (δt k)) = ν (t k) := by
      have hδt : δt ≫ pullback.fst q t ≫ pullback.fst G₀.curve.toBase a = t ≫ ν := by
        have h1 : δt ≫ pullback.fst q t = t ≫ δ := pullback.lift_fst _ _ _
        have h2 : δ ≫ pullback.fst G₀.curve.toBase a = ν := (Category.assoc _ _ _).trans h0
        exact (paste h1).trans ((Category.assoc t δ _).trans (congrArg (t ≫ ·) h2))
      exact congrArg (fun j : Spec (.of K) ⟶ G₀.curve.total => j k) hδt
    have hn := (hmem (t k)).mp (s k).2
    constructor
    · apply Scheme.Hom.preimage_smoothLocus_le_smoothLocus_pullback_snd q t
      apply Scheme.Hom.preimage_smoothLocus_le_smoothLocus_pullback_snd G₀.curve.toBase a
      change pullback.fst G₀.curve.toBase a (pullback.fst q t (δt k)) ∈ G₀.curve.toBase.smoothLocus
      rw [hpt]
      exact of_not_not (fun h => hn (Or.inl h))
    · rintro ⟨i, hi⟩
      apply hn
      refine Or.inr ⟨i, a (t k), ?_⟩
      have hm : (G.curve.pullback t).marking i ≫ pullback.fst q t ≫
          pullback.fst G₀.curve.toBase a = t ≫ a ≫ G₀.curve.marking i := by
        have h1 := G.curve.pullback_marking_fst t i
        have h2 : G.curve.marking i ≫ pullback.fst G₀.curve.toBase a = a ≫ G₀.curve.marking i :=
          G₀.curve.pullback_marking_fst a i
        exact (paste h1).trans ((Category.assoc t (G.curve.marking i) _).trans (congrArg (t ≫ ·) h2))
      change (G.curve.pullback t).marking i k = δt k at hi
      rw [← hpt, ← hi]
      exact congrArg (fun j : Spec (.of K) ⟶ G₀.curve.total => j k) hm.symm
  have h1 : IsPullback R (pullback.snd π U.ι) (pullback.snd q U.ι) (𝟙 _) :=
    IsPullback.of_horiz_isIso ⟨by simp [R]⟩
  have h3 : IsPullback (pullback.fst q U.ι ≫ pullback.fst G₀.curve.toBase a)
      (pullback.snd q U.ι) G₀.curve.toBase (U.ι ≫ a) :=
    (IsPullback.of_hasPullback q U.ι).paste_horiz (IsPullback.of_hasPullback G₀.curve.toBase a)
  have hh := h1.paste_horiz h3
  have h1' : R ≫ pullback.fst q U.ι = pullback.fst π U.ι ≫ r := by simp [R]
  have he : R ≫ pullback.fst q U.ι ≫ pullback.fst G₀.curve.toBase a =
      pullback.fst π U.ι ≫ r ≫ pullback.fst G₀.curve.toBase a :=
    (paste h1').trans (Category.assoc _ _ _)
  rw [Category.id_comp, he] at hh
  exact hh

end HodgeAtoms.Stack
