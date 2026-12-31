module
import Oka.AlgebraicGeometry.ProjectiveSpace.Basic

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».concept.stable_map_polarization.data_leaf1
import HodgeAtoms.Nodes.«def».stack_layer.is_stable_map.genus_zero_iff
public import Mathlib.FieldTheory.IsAlgClosed.Basic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.stable_map_groupoid.nodal_families
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.degree_one_map_comparison.field_irreducible.component_degree_sum_eq_one
import Hironaka.Algebra.RegularSmooth.Stalk
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.degree_one_map_comparison.field_irreducible.noncontracted_component_degree_pos
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.degree_one_map_comparison.field_irreducible.reducible_genus_zero_two_marks
import TauCeti.AlgebraicGeometry.Curves.StableMaps.Degree
import TauCeti.Topology.NoetherianSpace.IrreducibleComponents
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.hilbert_locus.hilbert_graph_rigidified_cut_exists_public.fiberEulerDegree
public import HodgeAtoms.Nodes.«def».stack_layer.genus_zero
import Hironaka.AnalyticSpace.KSpace
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Mathlib.LinearAlgebra.TensorPower.Basic
import Mathlib.RingTheory.PicardGroup
public import Mathlib.Topology.AlexandrovDiscrete
public import Mathlib.Topology.ContinuousMap.Ordered
public import TauCeti.AlgebraicGeometry.Curves.StableMaps.Stable.Basic
public import TauCeti.AlgebraicGeometry.Curves.StableMaps.Stable.Descent
public import TauCeti.AlgebraicGeometry.Morphisms.ClosedImmersion.Basic
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.Integral
public import TauCeti.CategoryTheory.Comma.Over
public import TauCeti.RingTheory.Ideal.AssociatedGraded

public section

open CategoryTheory AlgebraicGeometry Limits Opposite
open HodgeAtoms.Stack

namespace HodgeAtoms

attribute [local instance] MvPolynomial.gradedAlgebra

/-- A geometric fiber of a genus-zero two-pointed stable map into a projective complex scheme `V`
with `O(1)`-degree `1` and no contracted closed subset containing both markings is irreducible. -/
@[blueprint "degree_one_stable_map_field_irreducible_geometric_fiber"]
theorem geometricFiberIrreducible
    (N : ℕ) (V : Over (Spec (CommRingCat.of ℂ)))
    (i : V ⟶ (standardProjectiveO1 N).1) [IsClosedImmersion i.left]
    (S : Over (Spec (CommRingCat.of ℂ)))
    (f : TauCeti.AlgebraicGeometry.PrestableMap (pullback.snd V.hom S.hom) 2)
    (hGenusZero : Stack.GenusZero f.curve.toBase)
    (hStab : TauCeti.AlgebraicGeometry.PrestableMap.IsStableMap f)
    (Ω : Type) [Field Ω] [IsAlgClosed Ω]
    (g : Spec (CommRingCat.of Ω) ⟶ S.left)
    (h_fiber_deg :
      HilbertGraph.fiberEulerDegree f.curve.toBase
        (f.map ≫ pullback.fst V.hom S.hom)
        ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback i.left).obj (standardProjectiveO1 N).2)
        Ω g = 1)
    (h_no_both_marks :
      ∀ (E₁ : TopologicalSpace.Closeds (f.pullback g).curve.total)
        (σ : Spec (CommRingCat.of Ω) ⟶ pullback (pullback.snd V.hom S.hom) g),
        (Scheme.IdealSheafData.vanishingIdeal E₁).subschemeι ≫ (f.pullback g).map =
          (Scheme.IdealSheafData.vanishingIdeal E₁).subschemeι ≫
            (f.pullback g).curve.toBase ≫ σ →
        (∀ j : Fin 2, (f.pullback g).curve.marking j default ∈ (E₁ : Set (f.pullback g).curve.total)) →
        False) :
    IrreducibleSpace (f.pullback g).curve.total := by
  classical
  have : IsProper (standardProjectiveO1 N).1.hom := by
    change IsProper (Proj.toSpecCoeff (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) ℂ))
    rw [Proj.toSpecCoeff_def]
    exact inferInstanceAs (IsProper (AlgebraicGeometry.ProjectiveSpace.toSpec N ℂ))
  have : IsProper V.hom := by
    rw [← Over.w i]
    infer_instance
  let FΩ := f.pullback g
  let H : TauCeti.AlgebraicGeometry.InvertibleSheaf V.left :=
    (TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback i.left).obj (standardProjectiveO1 N).2
  have : IsLocallyNoetherian (Spec (CommRingCat.of Ω)) :=
    inferInstanceAs (IsLocallyNoetherian (Spec (CommRingCat.of Ω)))
  have : IsLocallyNoetherian FΩ.curve.total :=
    LocallyOfFiniteType.isLocallyNoetherian FΩ.curve.toBase
  have : CompactSpace FΩ.curve.total :=
    QuasiCompact.compactSpace_of_compactSpace FΩ.curve.toBase
  have : IsNoetherian FΩ.curve.total := {}
  have hFinIrr : (irreducibleComponents FΩ.curve.total).Finite :=
    TopologicalSpace.NoetherianSpace.finite_irreducibleComponents
  let s : Finset (TopologicalSpace.Closeds FΩ.curve.total) :=
    hFinIrr.toFinset.attach.image fun E =>
      ⟨E.1, isClosed_of_mem_irreducibleComponents E.1 (hFinIrr.mem_toFinset.mp E.2)⟩
  have hs_mem : ∀ E : TopologicalSpace.Closeds FΩ.curve.total,
      E ∈ s ↔ (E : Set FΩ.curve.total) ∈ irreducibleComponents FΩ.curve.total := by
    intro E
    simp only [s, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists,
      Set.Finite.mem_toFinset]
    constructor
    · rintro ⟨Z, hZ, hEq⟩; cases E; cases hEq; exact hZ
    · intro hE; exact ⟨E.1, hE, by cases E; rfl⟩
  have hs_nonempty : s.Nonempty := by
    obtain ⟨x⟩ : Nonempty FΩ.curve.total := FΩ.curve.toBase.surjective.nonempty
    let Z := irreducibleComponent x
    have hZ : Z ∈ irreducibleComponents FΩ.curve.total :=
      irreducibleComponent_mem_irreducibleComponents x
    exact ⟨⟨Z, isClosed_of_mem_irreducibleComponents Z hZ⟩, (hs_mem _).mpr hZ⟩
  have hs_cover : s.sup id = ⊤ := by
    apply top_unique
    intro x _
    let Z := irreducibleComponent x
    have hZ : Z ∈ irreducibleComponents FΩ.curve.total :=
      irreducibleComponent_mem_irreducibleComponents x
    let Zc : TopologicalSpace.Closeds FΩ.curve.total :=
      ⟨Z, isClosed_of_mem_irreducibleComponents Z hZ⟩
    exact (Finset.le_sup (f := id) ((hs_mem Zc).mpr hZ)) (mem_irreducibleComponent : x ∈ Z)
  have h_nodal :=
    HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.stable_map_groupoid.prestableFamily_geometricFiber_nodal
      f.curve.toBase Ω g
  have hRedD : AlgebraicGeometry.IsReduced FΩ.curve.total := h_nodal.1
  have hDimD : ∀ Z ∈ irreducibleComponents FΩ.curve.total,
      topologicalKrullDim {x : FΩ.curve.total // x ∈ Z} = 1 := h_nodal.2.1
  have hCompletedD : ∀ (x : FΩ.curve.total), IsClosed ({x} : Set FΩ.curve.total) →
      ∀ [_hPrime : (FΩ.curve.toBase x).asIdeal.IsPrime]
        [A : Algebra Ω (FΩ.curve.total.presheaf.stalk x)],
      A = RingHom.toAlgebra ((FΩ.curve.toBase.stalkMap x).hom.comp
        ((Spec.stalkIso (CommRingCat.of Ω) (FΩ.curve.toBase x)).inv.hom.comp
          (algebraMap Ω (Localization.AtPrime (FΩ.curve.toBase x).asIdeal)))) →
      (Nonempty (AlgEquiv Ω
          (AdicCompletion (IsLocalRing.maximalIdeal (FΩ.curve.total.presheaf.stalk x))
            (FΩ.curve.total.presheaf.stalk x)) (PowerSeries Ω)) ∨
        Nonempty (AlgEquiv Ω
          (AdicCompletion (IsLocalRing.maximalIdeal (FΩ.curve.total.presheaf.stalk x))
            (FΩ.curve.total.presheaf.stalk x))
          (MvPowerSeries (Fin 2) Ω ⧸
            Ideal.span
              ({MvPowerSeries.X (σ := Fin 2) (R := Ω) 0 *
                MvPowerSeries.X (σ := Fin 2) (R := Ω) 1} :
                Set (MvPowerSeries (Fin 2) Ω))))) := by
    intro x hx _ A hA; subst hA; exact h_nodal.2.2 x hx
  have hCompletedNew : ∀ (x : FΩ.curve.total),
      (x ∈ Set.range (fun q : «def.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.stable_map_groupoid.genus_zero_normalization.normalization_exact_sequence.concept_ordinary_node_locus» Ω FΩ.curve.total FΩ.curve.toBase => (q.1 : FΩ.curve.total))) ∨
      (IsClosed ({x} : Set FΩ.curve.total) →
        letI := FΩ.curve.toBase.stalkAlgebra x
        Nonempty (AlgEquiv Ω
          (AdicCompletion (IsLocalRing.maximalIdeal (FΩ.curve.total.presheaf.stalk x))
            (FΩ.curve.total.presheaf.stalk x)) (PowerSeries Ω))) := by
    intro x
    by_cases hmem : x ∈ Set.range (fun q : «def.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.stable_map_groupoid.genus_zero_normalization.normalization_exact_sequence.concept_ordinary_node_locus» Ω FΩ.curve.total FΩ.curve.toBase => (q.1 : FΩ.curve.total))
    · exact Or.inl hmem
    · refine Or.inr fun hx => ?_
      have hPrime : (FΩ.curve.toBase x).asIdeal.IsPrime := (FΩ.curve.toBase x).isPrime
      let _hPrime : (FΩ.curve.toBase x).asIdeal.IsPrime := hPrime
      let _hAlg : Algebra Ω (FΩ.curve.total.presheaf.stalk x) :=
        RingHom.toAlgebra ((FΩ.curve.toBase.stalkMap x).hom.comp
          ((Spec.stalkIso (CommRingCat.of Ω) (FΩ.curve.toBase x)).inv.hom.comp
            (algebraMap Ω (Localization.AtPrime (FΩ.curve.toBase x).asIdeal))))
      have hEq : FΩ.curve.toBase.stalkAlgebra x =
          RingHom.toAlgebra ((FΩ.curve.toBase.stalkMap x).hom.comp
            ((Spec.stalkIso (CommRingCat.of Ω) (FΩ.curve.toBase x)).inv.hom.comp
              (algebraMap Ω (Localization.AtPrime (FΩ.curve.toBase x).asIdeal)))) := by
        apply Algebra.algebra_ext
        intro r
        rw [AlgebraicGeometry.Scheme.Hom.algebraMap_stalkAlgebra]
        have hcomp :
            CommRingCat.ofHom (algebraMap Ω (Localization.AtPrime (FΩ.curve.toBase x).asIdeal)) ≫
              (Spec.stalkIso (CommRingCat.of Ω) (FΩ.curve.toBase x)).inv ≫
                FΩ.curve.toBase.stalkMap x =
            (Scheme.ΓSpecIso (CommRingCat.of Ω)).inv ≫ FΩ.curve.toBase.app ⊤ ≫
              FΩ.curve.total.presheaf.germ (FΩ.curve.toBase ⁻¹ᵁ ⊤) x trivial :=
          (Spec.algebraMap_stalkIso_inv_assoc (R := CommRingCat.of Ω) (FΩ.curve.toBase x)
            (FΩ.curve.toBase.stalkMap x)).trans
            (congrArg ((Scheme.ΓSpecIso (CommRingCat.of Ω)).inv ≫ ·)
              (Scheme.Hom.germ_stalkMap FΩ.curve.toBase ⊤ x trivial))
        exact (congrArg (fun f => f.hom r) hcomp).symm
      rcases hCompletedD x hx rfl with hsmooth | hnode
      · exact hEq.symm ▸ hsmooth
      · exact False.elim (hmem ⟨⟨x, hx, hnode⟩, rfl⟩)
  let aΩ : TauCeti.AlgebraicGeometry.LineBundleClass
      (pullback (pullback.snd V.hom S.hom) g) :=
    TauCeti.AlgebraicGeometry.LineBundleClass.pullback
      (pullback.fst (pullback.snd V.hom S.hom) g ≫ pullback.fst V.hom S.hom)
      (TauCeti.AlgebraicGeometry.LineBundleClass.mk H)
  have hFΩ_deg : FΩ.degree Ω aΩ = 1 := by
    rw [TauCeti.AlgebraicGeometry.PrestableMap.degree_def]
    have hmap : FΩ.map ≫ pullback.fst (pullback.snd V.hom S.hom) g ≫
        pullback.fst V.hom S.hom =
        pullback.fst f.curve.toBase g ≫ f.map ≫ pullback.fst V.hom S.hom := by
      dsimp only [FΩ]
      rw [← Category.assoc, TauCeti.AlgebraicGeometry.PrestableMap.pullback_map_fst]
      exact Category.assoc (pullback.fst f.curve.toBase g) f.map (pullback.fst V.hom S.hom)
    have hpb :
        TauCeti.AlgebraicGeometry.LineBundleClass.pullback FΩ.map aΩ =
          TauCeti.AlgebraicGeometry.LineBundleClass.mk
            ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback
              (pullback.fst f.curve.toBase g ≫ f.map ≫ pullback.fst V.hom S.hom)).obj H) := by
      dsimp only [aΩ]
      rw [TauCeti.AlgebraicGeometry.LineBundleClass.pullback_comp, hmap]
      exact TauCeti.AlgebraicGeometry.LineBundleClass.pullback_mk _ H
    rw [hpb]
    exact (TauCeti.AlgebraicGeometry.LineBundleClass.eulerDegree_mk Ω _).trans h_fiber_deg
  have h_comp_sum : ∑ E ∈ s, FΩ.componentDegree Ω E aΩ = 1 :=
    (componentDegreeSumEqTotal Ω FΩ hDimD hCompletedNew s hs_mem hs_nonempty hs_cover aΩ).trans hFΩ_deg
  have h_comp_pos : ∀ E ∈ s, ¬ FΩ.IsContractedComponent (E : Set FΩ.curve.total) →
      1 ≤ FΩ.componentDegree Ω E aΩ := by
    intro E hE hEnc
    have hEirr := (hs_mem E).mp hE
    let baseΩ : Spec (CommRingCat.of Ω) ⟶ Spec (CommRingCat.of ℂ) := g ≫ S.hom
    let eV : pullback (pullback.snd V.hom S.hom) g ≅ pullback V.hom baseΩ :=
      pullbackLeftPullbackSndIso V.hom S.hom g
    have heV_snd : eV.hom ≫ pullback.snd V.hom baseΩ =
        pullback.snd (pullback.snd V.hom S.hom) g :=
      pullbackLeftPullbackSndIso_hom_snd V.hom S.hom g
    let FΩ' := FΩ.postcomp eV.hom heV_snd
    have hEnc' : ¬ FΩ'.IsContractedComponent (E.1 : Set FΩ'.curve.total) := by
      rwa [TauCeti.AlgebraicGeometry.PrestableMap.isContractedComponent_postcomp_iff]
    have hpos := noncontractedComponentDegreePos N V i Ω baseΩ FΩ' E hEirr (hDimD E.1 hEirr) hEnc'
    have hdeg_eq : FΩ'.componentDegree Ω E
        (TauCeti.AlgebraicGeometry.LineBundleClass.pullback
          (pullback.fst V.hom baseΩ ≫ i.left)
          (TauCeti.AlgebraicGeometry.LineBundleClass.mk (standardProjectiveO1 N).2)) =
        FΩ.componentDegree Ω E aΩ := by
      rw [TauCeti.AlgebraicGeometry.PrestableMap.componentDegree_postcomp]
      congr 1
      dsimp only [aΩ, H]
      rw [TauCeti.AlgebraicGeometry.LineBundleClass.pullback_comp,
        ← TauCeti.AlgebraicGeometry.LineBundleClass.pullback_mk,
        TauCeti.AlgebraicGeometry.LineBundleClass.pullback_comp]
      congr 1
      dsimp only [eV, baseΩ]
      exact (pullbackLeftPullbackSndIso_hom_fst_assoc V.hom S.hom g i.left).trans
        (Category.assoc _ _ _).symm
    rwa [hdeg_eq] at hpos
  have h_comp_zero : ∀ E ∈ s, FΩ.IsContractedComponent (E : Set FΩ.curve.total) →
      FΩ.componentDegree Ω E aΩ = 0 := fun E _ hE =>
    TauCeti.AlgebraicGeometry.PrestableMap.IsContractedComponent.componentDegree_eq_zero Ω FΩ hE aΩ
  have h_unique_noncontracted :
      ∃ E₀ ∈ s, ∀ E ∈ s, E ≠ E₀ → FΩ.IsContractedComponent (E : Set FΩ.curve.total) := by
    have hnonneg : ∀ E ∈ s, 0 ≤ FΩ.componentDegree Ω E aΩ := by
      intro E hE
      by_cases hc : FΩ.IsContractedComponent (E : Set FΩ.curve.total)
      · rw [h_comp_zero E hE hc]
      · linarith [h_comp_pos E hE hc]
    have hex : ∃ E₀ ∈ s, ¬ FΩ.IsContractedComponent (E₀ : Set FΩ.curve.total) := by
      by_contra hall
      push Not at hall
      have h0 : ∑ E ∈ s, FΩ.componentDegree Ω E aΩ = 0 :=
        Finset.sum_eq_zero fun E hE => h_comp_zero E hE (hall E hE)
      linarith
    obtain ⟨E₀, hE₀s, hE₀nc⟩ := hex
    refine ⟨E₀, hE₀s, fun E hEs hne => ?_⟩
    by_contra hEnc
    have h1 := h_comp_pos E₀ hE₀s hE₀nc
    have h2 := h_comp_pos E hEs hEnc
    have hsum1 : ∑ E' ∈ s, FΩ.componentDegree Ω E' aΩ =
        FΩ.componentDegree Ω E₀ aΩ + ∑ E' ∈ s.erase E₀, FΩ.componentDegree Ω E' aΩ :=
      (Finset.add_sum_erase s _ hE₀s).symm
    have hE_erase : E ∈ s.erase E₀ := Finset.mem_erase.mpr ⟨hne, hEs⟩
    have hsum2 : ∑ E' ∈ s.erase E₀, FΩ.componentDegree Ω E' aΩ =
        FΩ.componentDegree Ω E aΩ +
          ∑ E' ∈ (s.erase E₀).erase E, FΩ.componentDegree Ω E' aΩ :=
      (Finset.add_sum_erase (s.erase E₀) _ hE_erase).symm
    have hrest : 0 ≤ ∑ E' ∈ (s.erase E₀).erase E, FΩ.componentDegree Ω E' aΩ :=
      Finset.sum_nonneg fun E' hE' => hnonneg E' (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hE'))
    linarith
  have h_card_lt : s.card < 2 := by
    by_contra h
    have hcard2 : 2 ≤ s.card := Nat.le_of_not_lt h
    obtain ⟨E₀, hE₀s, hE₀rest⟩ := h_unique_noncontracted
    let _ : Algebra ℂ Ω :=
      (((Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv ≫ (g ≫ S.hom).appTop ≫
        (Scheme.ΓSpecIso (CommRingCat.of Ω)).hom).hom).toAlgebra
    have : ConnectedSpace FΩ.curve.total :=
      AlgebraicGeometry.GeometricallyConnected.connectedSpace_of_subsingleton (f := FΩ.curve.toBase)
    obtain ⟨E₁, _, hE₁c, hE₁m⟩ :=
      reducibleGenusZeroTwoMarks Ω FΩ hDimD hCompletedD (hGenusZero Ω g)
        (fun E hE => (isStableMap_iff_of_genusZero f hGenusZero).mp hStab Ω g E hE)
        s hs_mem E₀ hE₀s hE₀rest hcard2
    obtain ⟨σ, _, hσ_eq⟩ :=
      (FΩ.isContractedComponent_iff_exists_subschemeι_comp_eq_section
        (E := E₁) hE₁c.mem_irreducibleComponents).mp hE₁c
    exact h_no_both_marks E₁ σ hσ_eq hE₁m
  have h_card_eq : s.card = 1 := by
    have hpos : 0 < s.card := Finset.Nonempty.card_pos hs_nonempty
    omega
  obtain ⟨E, hE_eq⟩ := Finset.card_eq_one.mp h_card_eq
  have hE_mem : E ∈ s := by rw [hE_eq]; exact Finset.mem_singleton_self E
  have hE_top : E = ⊤ := by
    have := hs_cover
    rw [hE_eq, Finset.sup_singleton, id_eq] at this
    exact this
  have hE_irr : IsIrreducible (Set.univ : Set FΩ.curve.total) := by
    have h := ((hs_mem E).mp hE_mem).1
    rwa [hE_top] at h
  exact @IrreducibleSpace.mk _ _ ⟨hE_irr.2⟩ ⟨hE_irr.1.some⟩

end HodgeAtoms
