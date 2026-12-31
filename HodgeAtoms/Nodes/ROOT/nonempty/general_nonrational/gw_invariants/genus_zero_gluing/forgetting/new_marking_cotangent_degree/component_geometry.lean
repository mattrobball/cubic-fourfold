module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.def.stack_layer.genus_zero
public import HodgeAtoms.Nodes.def.stack_layer.special_point_count
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.bounded_polarization_embedding.fiber_degree.nodal_dualizing_pullback_component_degree
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.forgetting.new_marking_cotangent_degree.normalization_component_basic
import HodgeAtoms.Nodes.def.stack_layer.is_stable_map.genus_zero_component_h1
import HodgeAtoms.Nodes.def.stack_layer.is_stable_map.fibre_iso.cohomology_iso
import TauCeti.AlgebraicGeometry.Curves.Node.FiniteEtale
import TauCeti.AlgebraicGeometry.Curves.Node.Reduced
import TauCeti.AlgebraicGeometry.Geometrically.Connected
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.RelativeDimension
import TauCeti.AlgebraicGeometry.Scheme.LocalDimension
import TauCeti.Topology.KrullDimension.Basic
import Hironaka.Algebra.Util.JacobsonCover
import Hironaka.Resolution.Algebraic.Kol07.Thm36.ReducedComponents
import StacksFrontier.AlgebraicGeometry.Properties.Specialization

public noncomputable section
open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

theorem newMarkingLine_degree_of_comparison
    {n : ℕ} (P : PointedPrestableFamily (Spec (.of ℂ)) n)
    (hgenus : GenusZero P.toBase) (v : Set P.total) (hv : v ∈ irreducibleComponents P.total) :
    let g := P.total.fromSpecResidueField hv.1.genericPoint
    let ν := g.fromNormalization
    letI : g.normalization.Over (Spec (.of ℂ)) := ⟨ν ≫ P.toBase⟩
    ∀ M : InvertibleSheaf g.normalization,
    (∀ [IsIntegral g.normalization] [IsNoetherian g.normalization]
       [SmoothOfRelativeDimension 1 (g.normalization ↘ Spec (.of ℂ))]
       [∀ y : CodimensionOnePoint g.normalization,
         IsDiscreteValuationRing (g.normalization.presheaf.stalk (y : g.normalization))]
       (h : ∀ y : g.normalization, Order.coheight y ≤ 1)
       (B : Finset (CodimensionOnePoint g.normalization)),
       (∀ y : CodimensionOnePoint g.normalization, IsClosed ({(y : g.normalization)} : Set g.normalization)) →
       (∀ y : CodimensionOnePoint g.normalization, y ∈ B ↔
          ν (y : g.normalization) ∉ P.toBase.smoothLocus ∨
          ∃ i : Fin n, ν (y : g.normalization) ∈ Set.range (P.marking i)) →
       Nonempty (M.obj ≅ (InvertibleSheaf.tensorProduct
         (InvertibleSheaf.relativeDifferentials ℂ g.normalization)
         (SchemeWeilDivisor.toInvertibleSheaf h (∑ x ∈ B, WeilDivisor.ofPoint x))).obj)) →
    M.eulerDegree ℂ = -2 + (HodgeAtoms.specialPointCount P hv.1.genericPoint : ℤ) := by
  classical
  let η := hv.1.genericPoint
  let g := P.total.fromSpecResidueField η
  let ν := g.fromNormalization
  let : g.normalization.Over (Spec (.of ℂ)) := ⟨ν ≫ P.toBase⟩
  refine fun M compare => ?_
  let : P.total.Over (Spec (.of ℂ)) := ⟨P.toBase⟩
  have : IsProper (P.total ↘ Spec (.of ℂ)) := inferInstanceAs (IsProper P.toBase)
  have : IsFinite ν := isFinite_fromNormalization_fromSpecResidueField ℂ P.toBase η
  have : IsIntegral g.normalization := inferInstance
  have : IsNoetherian g.normalization := {
    __ := LocallyOfFiniteType.isLocallyNoetherian (ν ≫ P.toBase)
    __ := QuasiCompact.compactSpace_of_compactSpace (ν ≫ P.toBase) }
  have : IsProper (g.normalization ↘ Spec (.of ℂ)) :=
    inferInstanceAs (IsProper (ν ≫ P.toBase))
  have : LocallyOfFiniteType (g.normalization ↘ Spec (.of ℂ)) :=
    inferInstanceAs (LocallyOfFiniteType (ν ≫ P.toBase))
  have hdimle : topologicalKrullDim g.normalization ≤ 1 :=
    normalization_component_dim_le_one P.toBase v hv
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
  have : JacobsonSpace g.normalization :=
    AlgebraicGeometry.LocallyOfFiniteType.jacobsonSpace (ν ≫ P.toBase)
  obtain ⟨p, hpclosed, -, -⟩ := exists_isClosed_singleton_mem_specializes (S := Set.univ)
    isClosed_univ (x := genericPoint g.normalization) (Set.mem_univ _)
  obtain ⟨s, hs, -⟩ := exists_section_closedPoint (ν ≫ P.toBase) p hpclosed
  have : GeometricallyConnected (g.normalization ↘ Spec (.of ℂ)) :=
    TauCeti.geometricallyConnected_of_section hs
  have hpne : p ≠ genericPoint g.normalization := by
    intro he
    apply hnot
    have hh := ν.isClosedMap _ hpclosed
    rwa [Set.image_singleton, he, hνξ] at hh
  have hcohp : Order.coheight p = 1 :=
    (TauCeti.AlgebraicGeometry.Scheme.coheight_eq_one_iff_ne_genericPoint
      hdimle).mpr hpne
  have hdim := TauCeti.AlgebraicGeometry.coheight_add_height_eq_topologicalKrullDim ℂ p
  rw [hcohp] at hdim
  have hheight : (Order.height p : WithBot ℕ∞) = 0 := by
    rw [TauCeti.height_eq_topologicalKrullDim_closure_singleton, hpclosed.closure_eq,
      Stacks.AlgebraicGeometry.topologicalKrullDim_singleton]
  rw [hheight] at hdim
  have : Smooth (ν ≫ P.toBase) := normalization_component_smooth P.toBase v hv
  have : SmoothOfRelativeDimension 1 (g.normalization ↘ Spec (.of ℂ)) :=
    smoothOfRelativeDimension_of_topologicalKrullDim_eq (ν ≫ P.toBase) (by simpa using hdim.symm)
  have hle : ∀ z : g.normalization, Order.coheight z ≤ 1 := by
    intro z
    exact_mod_cast (TauCeti.coheight_le_topologicalKrullDim z).trans hdimle
  have hclosed : ∀ y : CodimensionOnePoint g.normalization,
      IsClosed ({(y : g.normalization)} : Set g.normalization) := by
    intro y
    rw [← closure_eq_iff_isClosed]
    apply Set.Subset.antisymm _ subset_closure
    intro z hz
    rw [Set.mem_singleton_iff]
    by_contra hne'
    have hsp : (y : g.normalization) ⤳ z := specializes_iff_mem_closure.mpr hz
    have hlt := Stacks.AlgebraicGeometry.coheight_lt_coheight_of_specializes
      g.normalization hsp (Ne.symm hne')
    have h1 : Order.coheight (y : g.normalization) = 1 := y.2
    rw [h1] at hlt
    exact (not_lt_of_ge (hle z)) hlt
  have : ∀ y : CodimensionOnePoint g.normalization,
      IsDiscreteValuationRing (g.normalization.presheaf.stalk (y : g.normalization)) :=
    fun y => normalization_component_isDVR P.toBase v hv _ (hclosed y)
  have : FiniteDimensional ℂ
      (Scheme.Modules.Cohomology (InvertibleSheaf.trivial g.normalization).obj 1) :=
    finiteDimensional_cohomology_one_normalization_fromSpecResidueField ℂ P.toBase η
  have hgenus0 : (g.normalization.genus ℂ : ℤ) = 0 := by
    have hZ : Subsingleton (Scheme.Modules.Cohomology
        (SheafOfModules.unit
          (Limits.pullback P.toBase (𝟙 (Spec (.of ℂ)))).ringCatSheaf) 1) :=
      hgenus ℂ (𝟙 (Spec (.of ℂ)))
    haveI : IsIso (Limits.pullback.fst P.toBase (𝟙 (Spec (.of ℂ)))) := inferInstance
    letI : (Limits.pullback P.toBase (𝟙 (Spec (.of ℂ)))).Over (Spec (.of ℂ)) :=
      ⟨Limits.pullback.snd _ _⟩
    let φ : Limits.pullback P.toBase (𝟙 (Spec (.of ℂ))) ≅ P.total :=
      asIso (Limits.pullback.fst _ _)
    haveI : φ.hom.IsOver (Spec (.of ℂ)) := ⟨by
      show Limits.pullback.fst P.toBase (𝟙 (Spec (.of ℂ))) ≫ P.toBase =
        Limits.pullback.snd P.toBase (𝟙 (Spec (.of ℂ)))
      rw [Limits.pullback.condition]
      simp⟩
    obtain ⟨e⟩ := nonempty_cohomology_trivial_linearEquiv_of_iso ℂ φ 1
    haveI hZtriv : Subsingleton (Scheme.Modules.Cohomology
        (InvertibleSheaf.trivial (Limits.pullback P.toBase (𝟙 (Spec (.of ℂ))))).obj 1) := by
      rw [InvertibleSheaf.trivial_obj]
      exact (Scheme.Modules.subsingleton_cohomology_congr
        (TauCeti.SheafOfModules.freePUnitIsoUnit
          (Limits.pullback P.toBase (𝟙 (Spec (.of ℂ)))).ringCatSheaf) 1).mpr hZ
    haveI hPtriv : Subsingleton (Scheme.Modules.Cohomology
        (InvertibleSheaf.trivial P.total).obj 1) :=
      ⟨fun a b ↦ by
        have hab : e.symm a = e.symm b := Subsingleton.elim _ _
        calc a = e (e.symm a) := (LinearEquiv.apply_symm_apply e a).symm
          _ = e (e.symm b) := by rw [hab]
          _ = b := LinearEquiv.apply_symm_apply e b⟩
    have hPunit : Subsingleton (Scheme.Modules.Cohomology
        (SheafOfModules.unit P.total.ringCatSheaf) 1) := by
      have h := hPtriv
      rw [InvertibleSheaf.trivial_obj] at h
      exact (Scheme.Modules.subsingleton_cohomology_congr
        (TauCeti.SheafOfModules.freePUnitIsoUnit P.total.ringCatSheaf) 1).mp h
    have hsub := subsingleton_cohomology_one_normalization_of_irreducibleComponent
      ℂ P.toBase hPunit hv
    have h0 : g.normalization.genus ℂ = 0 := by
      rw [Scheme.genus_def, InvertibleSheaf.trivial_obj,
        Scheme.Modules.finrank_cohomology_congr ℂ
          (TauCeti.SheafOfModules.freePUnitIsoUnit g.normalization.ringCatSheaf) 1]
      let := Scheme.Modules.cohomologyBaseModule ℂ g.normalization
        (SheafOfModules.unit g.normalization.ringCatSheaf) 1
      haveI := hsub
      exact Module.finrank_zero_of_subsingleton
    rw [h0]
    simp
  let A : Set g.normalization := {x : g.normalization | ν x ∉ P.toBase.smoothLocus}
  let B : Set g.normalization :=
    {x : g.normalization | ∃ j : Fin n, ν x ∈ Set.range (P.marking j)}
  have hfinA : A.Finite := by
    have hfinC : ((P.toBase.smoothLocus : Set P.total)ᶜ).Finite :=
      Scheme.finite_compl_smoothLocus P.total
        P.prestableFamily.atWorstNodalOfRelativeDimensionOne
    have hAeq : A = ν ⁻¹' ((P.toBase.smoothLocus : Set P.total)ᶜ) := rfl
    rw [hAeq]
    exact ν.finite_preimage hfinC
  have hfinB : B.Finite := by
    have hfinRange : (⋃ j : Fin n, Set.range (P.marking j)).Finite :=
      Set.finite_iUnion fun j ↦ Set.finite_range _
    have hsub : B ⊆ ν ⁻¹' (⋃ j : Fin n, Set.range (P.marking j)) := by
      rintro x ⟨j, hj⟩
      exact Set.mem_iUnion_of_mem j hj
    exact (ν.finite_preimage hfinRange).subset hsub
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
  let S := A ∪ B
  have hfin : S.Finite := hfinA.union hfinB
  let T := hfin.toFinset.subtype (fun x => Order.coheight x = 1)
  have hall : ∀ x ∈ hfin.toFinset, Order.coheight x = 1 := by
    intro x hx
    apply (TauCeti.AlgebraicGeometry.Scheme.coheight_eq_one_iff_ne_genericPoint hdimle).mpr
    rintro rfl
    rcases hfin.mem_toFinset.mp hx with ha | ⟨i, t, ht⟩
    · exact ha (hνξ.symm ▸ hηsmooth)
    · apply hnot
      have hh := (P.marking i).isClosedMap _ (isClosed_discrete ({t} : Set (Spec (.of ℂ))))
      rwa [Set.image_singleton, ht, hνξ] at hh
  have hcard : T.card = S.ncard := by
    unfold T
    rw [Finset.card_subtype, Finset.filter_eq_self.mpr hall, Set.ncard_eq_toFinset_card _ hfin]
  obtain ⟨e⟩ := compare hle T hclosed (fun y => Finset.mem_subtype.trans hfin.mem_toFinset)
  have he := eulerDegree_of_iso_tensor_canonical_weilSum ℂ g.normalization hle T
    (fun y _ => hclosed y) M e
  rw [hgenus0, hcard, mul_zero, zero_sub] at he
  exact he

end HodgeAtoms.Stack
