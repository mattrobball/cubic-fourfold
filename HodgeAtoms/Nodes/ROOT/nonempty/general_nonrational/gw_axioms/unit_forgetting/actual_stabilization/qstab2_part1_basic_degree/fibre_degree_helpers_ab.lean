module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.def.concept.gw.marked_map_fibre_degree_eq_of_source_curve_iso
public import HodgeAtoms.Nodes.def.concept.gw.marked_map_fibre_degree.api
public import HodgeAtoms.Nodes.def.concept.gw.chart_normalized_class_pushforward_sq_fundamental
public import HodgeAtoms.Nodes.def.concept.gw.chart_normalized_class_pushforward_sq
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.integral_homology_and_kronecker_pairing_public.integralHomologyMap
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.integral_homology_and_kronecker_pairing_public.integralHomologyMap.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.stable_map_groupoid.genus_zero_normalization.normalization_exact_sequence.finite_normalization_geometry.component_bijection
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.stable_map_groupoid.genus_zero_normalization.normalization_exact_sequence.finite_normalization_geometry.component_inclusion_open
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.bounded_polarization_embedding.fiber_degree.component_normalization_iso
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.blowup_steps.normal_components
public import StacksFrontier.AlgebraicGeometry.Morphisms.Normalization.Functorial
public import StacksFrontier.AlgebraicGeometry.Morphisms.Normalization.FunctorialComposition
public import StacksFrontier.AlgebraicGeometry.Morphisms.Normalization.RelativeSmoothBaseChange
public import StacksFrontier.AlgebraicGeometry.Morphisms.Normalization.BirationalIsIso
public import StacksFrontier.AlgebraicGeometry.Morphisms.Normalization.ResidueField
public import StacksFrontier.AlgebraicGeometry.Morphisms.Birational.Basic
public import StacksFrontier.AlgebraicGeometry.Morphisms.Birational.Stability
public import StacksFrontier.AlgebraicGeometry.Morphisms.Birational.IrreducibleCriterion
public import StacksFrontier.AlgebraicGeometry.Curves.GenusCurve.BirationalGenus
public import StacksFrontier.AlgebraicGeometry.Morphisms.ImmersionsAndAffine.SectionGraphClosure
public import StacksFrontier.AlgebraicGeometry.Morphisms.ResidueFieldMapIsIso
public import StacksFrontier.AlgebraicGeometry.Descent.PreimageOpenOfIsPullback
public import StacksFrontier.AlgebraicGeometry.Chow.RelativeCycles.CompletelyDecomposedCover
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.TopologicalInvarianceGlue
public import StacksFrontier.AlgebraicGeometry.Morphisms.Misc.PointFactorization
public import StacksFrontier.AlgebraicGeometry.Spaces.ReducedClosedSubspace
public import StacksFrontier.AlgebraicGeometry.DerivedVarieties.NoDeformations.RationalPointFibre
public import StacksFrontier.AlgebraicGeometry.LocalCohomology.CoherentPushforwardCriterion.NormalizationStalkDimension
public import StacksFrontier.AlgebraicGeometry.Variety.Curve.SmoothRelativeDimension
public import StacksFrontier.AlgebraicGeometry.ResolutionsAndBounds.PerfectFibreBands
public import StacksFrontier.AlgebraicGeometry.Morphisms.DifferentialsAndValuative.UnramifiedLocalEquality
public import StacksFrontier.AlgebraicGeometry.Curves.Models.ContractExceptionalComponentFibre
public import StacksFrontier.AlgebraicGeometry.FibreDimension.AffineComponents
public import StacksFrontier.Topology.Irreducible.IsolatedGenericPoint
public import StacksFrontier.AlgebraicGeometry.Limits.ChowLemmaNoetherian0200
public import TauCeti.AlgebraicGeometry.Curves.Category
public import TauCeti.AlgebraicGeometry.ResidueField
public import TauCeti.Topology.Irreducible

open CategoryTheory AlgebraicGeometry Limits Opposite
open TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry

public section

namespace HodgeAtoms

universe u

/-- Normalization data attached to a single genus-zero marked map over `Spec ℂ`: the
normalizations of the source curve, their irreducible components, and the identification of each
component with the normalization of the corresponding curve component. -/
theorem markedMapNormalizationData
    (Y : Scheme.{0}) (sY : Y ⟶ Spec (.of ℂ)) (n : ℕ)
    (η : Stack.MarkedMapObject sY (𝟙 (Spec (.of ℂ))) n) :
    let C : Over (Spec (.of ℂ)) := Over.mk η.of.obj.curve.toBase
    let g : (∐ fun (Z : irreducibleComponents C.left) =>
        Spec (C.left.residueField Z.property.1.genericPoint)) ⟶ C.left :=
      Limits.Sigma.desc (fun Z => C.left.fromSpecResidueField Z.property.1.genericPoint)
    let insts := Stack.markedMapFibreNodalAndNormalizationComponents ℂ sY n η
    let hqc : QuasiCompact g := insts.2.2.2.2.1
    let hqs : QuasiSeparated g := insts.2.2.2.2.2.1
    letI hredCInst : IsReduced C.left := insts.2.2.1
    letI preInst : PrestableFamily η.of.obj.curve.toBase := inferInstance
    let N := @Scheme.Hom.normalization _ _ g hqc hqs
    let hNoeth : IsNoetherian N := insts.2.2.2.2.2.2.1 hqc hqs
    letI hNoethInst : IsNoetherian N := hNoeth
    let ν : N ⟶ C.left := @Scheme.Hom.fromNormalization _ _ g hqc hqs
    let D (W : irreducibleComponents N) : Over (Spec (.of ℂ)) :=
      Over.mk ((N.irreducibleComponentι W.1 W.2 ≫ ν) ≫ η.of.obj.curve.toBase)
    let i (W : irreducibleComponents N) : D W ⟶ C :=
      Over.homMk (N.irreducibleComponentι W.1 W.2 ≫ ν) rfl
    letI hIrrDInst : ∀ W : irreducibleComponents N, IrreducibleSpace (D W).left :=
      fun W => inferInstanceAs (IrreducibleSpace (N.irreducibleComponent W.1 W.2))
    IsNoetherian N ∧ IsReduced C.left ∧ IsProjective C.hom ∧
    (∀ W : irreducibleComponents N,
      SmoothOfRelativeDimension 1 (D W).hom ∧ IsProjective (D W).hom ∧
        ConnectedSpace (D W).left) ∧
    ∃ hZmem : ∀ W : irreducibleComponents N,
        closure (ν '' W.1) ∈ irreducibleComponents C.left,
      (∀ W : irreducibleComponents N,
        (i W).left (genericPoint (D W).left) =
          IsIrreducible.genericPoint (hZmem W).1) ∧
      (∀ W : irreducibleComponents N,
        ∃ ψ : (C.left.fromSpecResidueField
              (IsIrreducible.genericPoint (hZmem W).1)).normalization ≅ (D W).left,
          ψ.hom ≫ (i W).left =
            (C.left.fromSpecResidueField
              (IsIrreducible.genericPoint (hZmem W).1)).fromNormalization) := by
  classical
  intro C g insts hqc hqs N hNoeth ν D i
  haveI : QuasiCompact g := hqc
  haveI : QuasiSeparated g := hqs
  haveI : IsReduced C.left := insts.2.2.1
  haveI : PrestableFamily η.of.obj.curve.toBase := inferInstance
  haveI : IsNoetherian N := hNoeth
  haveI hIrrD : ∀ W : irreducibleComponents N, IrreducibleSpace (D W).left :=
    fun W => inferInstanceAs (IrreducibleSpace (N.irreducibleComponent W.1 W.2))
  have hDdata : ∀ W : irreducibleComponents N,
      SmoothOfRelativeDimension 1 (D W).hom ∧ IsProjective (D W).hom ∧
        ConnectedSpace (D W).left :=
    fun W => insts.2.2.2.2.2.2.2 hqc hqs hNoeth W
  have hZmem : ∀ W : irreducibleComponents N,
      closure (ν '' W.1) ∈ irreducibleComponents C.left :=
    fun W => (normalization_component_bijection ℂ C.left η.of.obj.curve.toBase).1 W.2
  have hi_gen : ∀ W : irreducibleComponents N,
      (i W).left (genericPoint (D W).left) =
        IsIrreducible.genericPoint (hZmem W).1 := by
    intro W
    let P : Scheme.{0} := N.irreducibleComponent W.1 W.2
    haveI : IrreducibleSpace (D W).left :=
      inferInstanceAs (IrreducibleSpace P)
    have hgP : IsGenericPoint (genericPoint P) Set.univ := by
      rw [← genericPoint_closure P]
      exact isGenericPoint_closure
    have himg := hgP.image (N.irreducibleComponentι W.1 W.2).continuous
    have hrange : Set.range (N.irreducibleComponentι W.1 W.2).base = W.1 := by
      rw [Scheme.irreducibleComponentι]
      refine (Scheme.IdealSheafData.range_subschemeι (I := N.irreducibleComponentIdeal W.1 W.2)).trans ?_
      rfl
    have hcl : closure (Set.range (N.irreducibleComponentι W.1 W.2).base) = W.1 := by
      rw [hrange, (isClosed_of_mem_irreducibleComponents _ W.2).closure_eq]
    have hgW : IsGenericPoint
        ((N.irreducibleComponentι W.1 W.2).base (genericPoint P)) W.1 := by
      have := himg
      rw [Set.image_univ, hcl] at this
      exact this
    have hgW' : IsGenericPoint
        (ν ((N.irreducibleComponentι W.1 W.2).base (genericPoint P)))
        (closure (ν '' W.1)) := hgW.image ν.continuous
    have hmem := hZmem W
    have heq := IsGenericPoint.eq hgW'
      (hmem.1.isGenericPoint_genericPoint
        (isClosed_of_mem_irreducibleComponents _ hmem))
    change ν ((N.irreducibleComponentι W.1 W.2) (genericPoint P)) =
      IsIrreducible.genericPoint (hZmem W).1
    exact heq
  have hOpenComp : ∀ W : irreducibleComponents N, IsOpen W.1 := by
    intro W
    haveI : IsOpenImmersion (N.irreducibleComponentι W.1 W.2) :=
      component_inclusion_open ℂ C.left η.of.obj.curve.toBase W.1 W.2
    have hrange1 : Set.range (⇑(N.irreducibleComponentι W.1 W.2)) = W.1 := by
      rw [Scheme.irreducibleComponentι]
      exact (Scheme.IdealSheafData.range_subschemeι
        (I := N.irreducibleComponentIdeal W.1 W.2)).trans rfl
    rw [← hrange1]
    exact IsOpenImmersion.isOpen_range _
  have hOpenEq : ∀ W : irreducibleComponents N,
      (N.irreducibleComponentOpen W.1 : Set N) = W.1 := by
    intro W
    ext x
    constructor
    · intro hx
      change x ∉ (⋃₀ (irreducibleComponents N \ {W.1}) : Set N) at hx
      by_contra hxW
      have hxS : x ∈ ⋃₀ irreducibleComponents N := by
        rw [sUnion_irreducibleComponents]; trivial
      rcases Set.mem_sUnion.mp hxS with ⟨W', hW'c, hxW'⟩
      have hne : W' ≠ W.1 := by rintro rfl; exact hxW hxW'
      exact hx (Set.mem_sUnion.mpr ⟨W', ⟨hW'c, hne⟩, hxW'⟩)
    · intro hxW
      change x ∉ (⋃₀ (irreducibleComponents N \ {W.1}) : Set N)
      intro hx
      rcases Set.mem_sUnion.mp hx with ⟨W', ⟨hW'c, hne⟩, hxW'⟩
      have hopenW : IsOpen W.1 := hOpenComp W
      have hclosedW : IsClosed W.1 := isClosed_of_mem_irreducibleComponents _ W.2
      have hsub : W' ⊆ W.1 := by
        have hdense := subset_closure_inter_of_isPreirreducible_of_isOpen
          hW'c.1.2 hopenW ⟨x, hxW', hxW⟩
        calc W' ⊆ closure (W' ∩ W.1) := hdense
          _ ⊆ closure W.1 := closure_mono Set.inter_subset_right
          _ = W.1 := hclosedW.closure_eq
      have hsub' : W.1 ⊆ W' := hW'c.2 W.2.1 hsub
      exact hne (le_antisymm hsub hsub')
  have hClosedOpen : ∀ W : irreducibleComponents N,
      ∃ e : N.irreducibleComponent W.1 W.2 ≅ (N.irreducibleComponentOpen W.1).toScheme,
        e.hom ≫ (N.irreducibleComponentOpen W.1).ι = N.irreducibleComponentι W.1 W.2 := by
    intro W
    haveI : IsOpenImmersion (N.irreducibleComponentι W.1 W.2) :=
      component_inclusion_open ℂ C.left η.of.obj.curve.toBase W.1 W.2
    have hrange1 : Set.range (⇑(N.irreducibleComponentι W.1 W.2)) = W.1 := by
      rw [Scheme.irreducibleComponentι]
      exact (Scheme.IdealSheafData.range_subschemeι
        (I := N.irreducibleComponentIdeal W.1 W.2)).trans rfl
    have hrange2 : Set.range (⇑(N.irreducibleComponentOpen W.1).ι) = W.1 := by
      rw [Scheme.Opens.range_ι]
      exact hOpenEq W
    let hr : Set.range (⇑(N.irreducibleComponentι W.1 W.2)) =
        Set.range (⇑(N.irreducibleComponentOpen W.1).ι) := hrange1.trans hrange2.symm
    let e := IsOpenImmersion.isoOfRangeEq (N.irreducibleComponentι W.1 W.2)
      (N.irreducibleComponentOpen W.1).ι hr
    exact ⟨e, IsOpenImmersion.isoOfRangeEq_hom_fac _ _ hr⟩
  have hNormIso : ∀ W : irreducibleComponents N,
      ∃ ψ : (C.left.fromSpecResidueField (IsIrreducible.genericPoint (hZmem W).1)).normalization ≅
          (D W).left,
        ψ.hom ≫ (i W).left =
          (C.left.fromSpecResidueField (IsIrreducible.genericPoint (hZmem W).1)).fromNormalization := by
    intro W
    obtain ⟨ψ, hψ⟩ := component_normalization_iso ℂ C.left η.of.obj.curve.toBase
      (closure (ν '' W.1)) (hZmem W) W.1 W.2 rfl
    obtain ⟨e, hefac⟩ := hClosedOpen W
    refine ⟨ψ ≪≫ e.symm, ?_⟩
    have he : e.symm.hom ≫ N.irreducibleComponentι W.1 W.2 =
        (N.irreducibleComponentOpen W.1).ι := by
      calc e.symm.hom ≫ N.irreducibleComponentι W.1 W.2
          = e.symm.hom ≫ (e.hom ≫ (N.irreducibleComponentOpen W.1).ι) := by rw [hefac]
        _ = (e.symm.hom ≫ e.hom) ≫ (N.irreducibleComponentOpen W.1).ι :=
            (Category.assoc _ _ _).symm
        _ = (N.irreducibleComponentOpen W.1).ι := by
            rw [e.symm_hom, e.inv_hom_id, Category.id_comp]
    calc (ψ ≪≫ e.symm).hom ≫ (i W).left
        = ψ.hom ≫ (e.symm.hom ≫ (N.irreducibleComponentι W.1 W.2 ≫ ν)) := by
            change (ψ.hom ≫ e.symm.hom) ≫
              (N.irreducibleComponentι W.1 W.2 ≫ ν) = _
            simp only [Category.assoc]
      _ = ψ.hom ≫ ((e.symm.hom ≫ N.irreducibleComponentι W.1 W.2) ≫ ν) := by
            simp only [Category.assoc]
      _ = ψ.hom ≫ ((N.irreducibleComponentOpen W.1).ι ≫ ν) := by rw [he]
      _ = (C.left.fromSpecResidueField (IsIrreducible.genericPoint (hZmem W).1)).fromNormalization :=
            hψ
  exact ⟨hNoeth, insts.2.2.1, insts.1, hDdata, hZmem, hi_gen, hNormIso⟩


/-- Fibre geometry of the forgotten-mark contraction: the complement of the marked
point is dense, and every component of the second curve is matched with a unique non-contracted
normalization component of the first curve. -/
theorem markedMapFibreMatchingData
    (Y : Scheme.{0}) (sY : Y ⟶ Spec (.of ℂ)) (n n' : ℕ)
    {η : Stack.MarkedMapObject sY (𝟙 (Spec (.of ℂ))) n}
    {η' : Stack.MarkedMapObject sY (𝟙 (Spec (.of ℂ))) n'}
    (r : η.of.obj.curve.total ⟶ η'.of.obj.curve.total)
    (hr : r ≫ η'.of.obj.curve.toBase = η.of.obj.curve.toBase)
    (p : Spec (.of ℂ) ⟶ η'.of.obj.curve.total)
    (U : η'.of.obj.curve.total.Opens)
    (hU : (U : Set η'.of.obj.curve.total) = (Set.range p)ᶜ)
    (hIsoU : IsIso (pullback.snd r U.ι)) :
    let C : Over (Spec (.of ℂ)) := Over.mk η.of.obj.curve.toBase
    let C' : Over (Spec (.of ℂ)) := Over.mk η'.of.obj.curve.toBase
    let r_over : C ⟶ C' := Over.homMk r hr
    let g : (∐ fun (Z : irreducibleComponents C.left) =>
        Spec (C.left.residueField Z.property.1.genericPoint)) ⟶ C.left :=
      Limits.Sigma.desc (fun Z => C.left.fromSpecResidueField Z.property.1.genericPoint)
    let insts := Stack.markedMapFibreNodalAndNormalizationComponents ℂ sY n η
    let hqc : QuasiCompact g := insts.2.2.2.2.1
    let hqs : QuasiSeparated g := insts.2.2.2.2.2.1
    letI hredCInst : IsReduced C.left := insts.2.2.1
    letI preInst : PrestableFamily η.of.obj.curve.toBase := inferInstance
    let N := @Scheme.Hom.normalization _ _ g hqc hqs
    let hNoeth : IsNoetherian N := insts.2.2.2.2.2.2.1 hqc hqs
    letI hNoethInst : IsNoetherian N := hNoeth
    let ν : N ⟶ C.left := @Scheme.Hom.fromNormalization _ _ g hqc hqs
    let D (W : irreducibleComponents N) : Over (Spec (.of ℂ)) :=
      Over.mk ((N.irreducibleComponentι W.1 W.2 ≫ ν) ≫ η.of.obj.curve.toBase)
    let i (W : irreducibleComponents N) : D W ⟶ C :=
      Over.homMk (N.irreducibleComponentι W.1 W.2 ≫ ν) rfl
    letI hIrrDInst : ∀ W : irreducibleComponents N, IrreducibleSpace (D W).left :=
      fun W => inferInstanceAs (IrreducibleSpace (N.irreducibleComponent W.1 W.2))
    let g' : (∐ fun (Z : irreducibleComponents C'.left) =>
        Spec (C'.left.residueField Z.property.1.genericPoint)) ⟶ C'.left :=
      Limits.Sigma.desc (fun Z => C'.left.fromSpecResidueField Z.property.1.genericPoint)
    let insts' := Stack.markedMapFibreNodalAndNormalizationComponents ℂ sY n' η'
    let hqc' : QuasiCompact g' := insts'.2.2.2.2.1
    let hqs' : QuasiSeparated g' := insts'.2.2.2.2.2.1
    letI hredC'Inst : IsReduced C'.left := insts'.2.2.1
    letI pre'Inst : PrestableFamily η'.of.obj.curve.toBase := inferInstance
    let N' := @Scheme.Hom.normalization _ _ g' hqc' hqs'
    let hNoeth' : IsNoetherian N' := insts'.2.2.2.2.2.2.1 hqc' hqs'
    letI hNoeth'Inst : IsNoetherian N' := hNoeth'
    let ν' : N' ⟶ C'.left := @Scheme.Hom.fromNormalization _ _ g' hqc' hqs'
    let D' (W : irreducibleComponents N') : Over (Spec (.of ℂ)) :=
      Over.mk ((N'.irreducibleComponentι W.1 W.2 ≫ ν') ≫ η'.of.obj.curve.toBase)
    let i' (W : irreducibleComponents N') : D' W ⟶ C' :=
      Over.homMk (N'.irreducibleComponentι W.1 W.2 ≫ ν') rfl
    letI hIrrD'Inst : ∀ W : irreducibleComponents N', IrreducibleSpace (D' W).left :=
      fun W => inferInstanceAs (IrreducibleSpace (N'.irreducibleComponent W.1 W.2))
    let p0 : η'.of.obj.curve.total := p.base (IsLocalRing.closedPoint (CommRingCat.of ℂ))
    let I := {W : irreducibleComponents N //
      r ((i W).left (genericPoint (D W).left)) ≠ p0}
    (hZmem : ∀ W : irreducibleComponents N,
        closure (ν '' W.1) ∈ irreducibleComponents C.left) →
    (hi_gen : ∀ W : irreducibleComponents N,
        (i W).left (genericPoint (D W).left) =
          IsIrreducible.genericPoint (hZmem W).1) →
    (hZ'mem : ∀ W : irreducibleComponents N',
        closure (ν' '' W.1) ∈ irreducibleComponents C'.left) →
    ∃ (hUeq : (U : Set η'.of.obj.curve.total) = ({p0} : Set η'.of.obj.curve.total)ᶜ)
      (hClosedP : IsClosed ({p0} : Set η'.of.obj.curve.total))
      (σ : I ≃ irreducibleComponents N'),
      ∀ W : I,
        closure (ν' '' ((σ W).1)) =
          closure ({r (IsIrreducible.genericPoint (hZmem W.1).1)} : Set η'.of.obj.curve.total) := by
  classical
  intro C C' r_over g insts hqc hqs N hNoeth ν D i g' insts' hqc' hqs' N' hNoeth' ν' D' i' p0 I
    hZmem hi_gen hZ'mem
  haveI : IsReduced C.left := insts.2.2.1
  haveI : PrestableFamily η.of.obj.curve.toBase := inferInstance
  haveI : IsReduced C'.left := insts'.2.2.1
  haveI : PrestableFamily η'.of.obj.curve.toBase := inferInstance
  haveI : IsNoetherian N := hNoeth
  haveI : IsNoetherian N' := hNoeth'
  haveI hIrrD : ∀ W : irreducibleComponents N, IrreducibleSpace (D W).left :=
    fun W => inferInstanceAs (IrreducibleSpace (N.irreducibleComponent W.1 W.2))
  haveI hIrrD' : ∀ W : irreducibleComponents N', IrreducibleSpace (D' W).left :=
    fun W => inferInstanceAs (IrreducibleSpace (N'.irreducibleComponent W.1 W.2))
  have hRangeP : Set.range (⇑p : Spec (.of ℂ) → η'.of.obj.curve.total) = {p0} := by
    ext x
    constructor
    · rintro ⟨t, rfl⟩
      have ht : t = IsLocalRing.closedPoint (CommRingCat.of ℂ) := Subsingleton.elim _ _
      subst ht
      rfl
    · rintro rfl
      exact ⟨IsLocalRing.closedPoint (CommRingCat.of ℂ), rfl⟩
  have hRangeEqCompl : Set.range (⇑p : Spec (.of ℂ) → η'.of.obj.curve.total) =
      (U : Set η'.of.obj.curve.total)ᶜ := by
    rw [hU, compl_compl]
  have hClosedP : IsClosed ({p0} : Set η'.of.obj.curve.total) := by
    rw [← hRangeP, hRangeEqCompl]
    exact U.isOpen.isClosed_compl
  -- Pure dimensionality of the second curve rules out a component equal to `{p0}`.
  have hPureRel' : PureRelativeDimension 1 η'.of.obj.curve.toBase := inferInstance
  have hdimC' : ∀ Z ∈ irreducibleComponents η'.of.obj.curve.total,
      topologicalKrullDim Z = 1 := by
    have hpure' : TauCeti.IsPureDimensional 1 η'.of.obj.curve.total :=
      ((TauCeti.AlgebraicGeometry.pureRelativeDimension_iff_of_field
        η'.of.obj.curve.toBase).mp hPureRel').2
    exact TauCeti.isPureDimensional_iff.mp hpure'
  have hUeq : (U : Set η'.of.obj.curve.total) =
      ({p0} : Set η'.of.obj.curve.total)ᶜ := by
    rw [← hRangeP, hRangeEqCompl, compl_compl]
  let V : η.of.obj.curve.total.Opens := r ⁻¹ᵁ U
  have hisoR : IsIso (morphismRestrict r U) :=
    (Stacks.AlgebraicGeometry.isIso_morphismRestrict_iff_isIso_pullback_snd r U).mpr hIsoU
  let eRU : V.toScheme ≅ U.toScheme := asIso (morphismRestrict r U)
  have hRU_y : ∀ (x : η.of.obj.curve.total) (hx : x ∈ (V : Set η.of.obj.curve.total)),
      ((Scheme.homeoOfIso eRU ⟨x, hx⟩ : U.toScheme).val) = r x := by
    intro x hx
    have h := Scheme.homeoOfIso_apply eRU ⟨x, hx⟩
    exact (congrArg Subtype.val h).trans (morphismRestrict_base_coe r U ⟨x, hx⟩)
  -- A non-contracted component of the first curve has image closure a component of
  -- the second curve.
  have hcomp_mem : ∀ (Z : irreducibleComponents C.left),
      r (IsIrreducible.genericPoint Z.2.1) ≠ p0 →
        closure ({r (IsIrreducible.genericPoint Z.2.1)} : Set η'.of.obj.curve.total) ∈
          irreducibleComponents C'.left := by
    intro Z hnc
    set y : C.left := IsIrreducible.genericPoint Z.2.1 with hy_def
    set y' : η'.of.obj.curve.total := r y with hy'_def
    have hyU : y' ∈ (U : Set η'.of.obj.curve.total) := by
      rw [hUeq]
      exact Set.mem_compl_singleton_iff.mpr hnc
    have hyV : y ∈ (V : Set η.of.obj.curve.total) := by
      change r y ∈ (U : Set η'.of.obj.curve.total)
      exact hyU
    let yV : V.toScheme := ⟨y, hyV⟩
    let y'U : U.toScheme := ⟨y', hyU⟩
    have hyZ : y ∈ Z.1 := by
      have hcl : closure ({y} : Set C.left) = Z.1 :=
        Z.2.1.closure_genericPoint (isClosed_of_mem_irreducibleComponents _ Z.2)
      rw [← hcl]
      exact subset_closure (Set.mem_singleton y)
    have hS : ((⇑(V.ι : V.toScheme ⟶ C.left)) ⁻¹' Z.1) ∈
        irreducibleComponents V.toScheme := by
      refine preimage_mem_irreducibleComponents Z.2 V.ι.isOpenEmbedding ?_
      exact ⟨y, hyZ, ⟨yV, rfl⟩⟩
    have hclV : closure ({yV} : Set V.toScheme) =
        ((⇑(V.ι : V.toScheme ⟶ C.left)) ⁻¹' Z.1) := by
      have hemb : Topology.IsEmbedding (⇑(V.ι : V.toScheme ⟶ C.left)) :=
        V.ι.isOpenEmbedding.isEmbedding
      rw [hemb.closure_eq_preimage_closure_image, Set.image_singleton]
      congr 1
      exact Z.2.1.closure_genericPoint (isClosed_of_mem_irreducibleComponents _ Z.2)
    let hRU : V.toScheme ≃ₜ U.toScheme := Scheme.homeoOfIso eRU
    have hRU_yV : hRU yV = y'U := by
      apply Subtype.ext
      exact hRU_y y hyV
    have hWU_mem : (hRU '' ((⇑(V.ι : V.toScheme ⟶ C.left)) ⁻¹' Z.1)) ∈
        irreducibleComponents U.toScheme :=
      Stacks.Homeomorph.image_mem_irreducibleComponents hRU hS
    have hWU_eq : (hRU '' ((⇑(V.ι : V.toScheme ⟶ C.left)) ⁻¹' Z.1)) =
        closure ({y'U} : Set U.toScheme) := by
      rw [← hclV, hRU.image_closure, Set.image_singleton, hRU_yV]
    have hclosed_mem : closure ((⇑(U.ι : U.toScheme ⟶ η'.of.obj.curve.total)) ''
        (hRU '' ((⇑(V.ι : V.toScheme ⟶ C.left)) ⁻¹' Z.1))) ∈
        irreducibleComponents C'.left :=
      Stacks.closure_image_mem_irreducibleComponents_of_isOpenEmbedding
        U.ι.isOpenEmbedding hWU_mem
    have himg_eq : closure ((⇑(U.ι : U.toScheme ⟶ η'.of.obj.curve.total)) ''
        (hRU '' ((⇑(V.ι : V.toScheme ⟶ C.left)) ⁻¹' Z.1))) = closure ({y'} : Set C'.left) := by
      rw [hWU_eq]
      have hsub : closure (U.ι '' closure {y'U}) ⊆ closure ({y'} : Set C'.left) := by
        refine (closure_mono (image_closure_subset_closure_image U.ι.continuous)).trans ?_
        rw [closure_closure]
        have himg : (U.ι '' ({y'U} : Set U.toScheme)) = ({y'} : Set C'.left) := by
          rw [Set.image_singleton]
          congr 1
        rw [himg]
      refine Set.Subset.antisymm hsub ?_
      refine closure_mono ?_
      rintro z rfl
      exact ⟨y'U, subset_closure (Set.mem_singleton y'U), rfl⟩
    rwa [himg_eq] at hclosed_mem
  -- Every component of the second curve lies over a unique non-contracted component
  -- of the first curve.
  have hcomp_pre : ∀ Z' : irreducibleComponents C'.left,
      ∃ Z : irreducibleComponents C.left,
        r (IsIrreducible.genericPoint Z.2.1) ≠ p0 ∧
          closure ({r (IsIrreducible.genericPoint Z.2.1)} : Set η'.of.obj.curve.total) = Z'.1 := by
    intro Z'
    set y' : η'.of.obj.curve.total := IsIrreducible.genericPoint Z'.2.1 with hy'_def
    have hy'not : y' ≠ p0 := by
      intro hy
      have hcl : closure ({y'} : Set η'.of.obj.curve.total) = Z'.1 :=
        Z'.2.1.closure_genericPoint (isClosed_of_mem_irreducibleComponents _ Z'.2)
      have hZsing : Z'.1 = ({p0} : Set η'.of.obj.curve.total) := by
        rw [← hcl, hy, hClosedP.closure_eq]
      have hdim : topologicalKrullDim Z'.1 = 1 := hdimC' Z'.1 Z'.2
      rw [hZsing] at hdim
      have hzero : topologicalKrullDim ({p0} : Set η'.of.obj.curve.total) = 0 :=
        Stacks.AlgebraicGeometry.topologicalKrullDim_singleton p0
      rw [hzero] at hdim
      norm_num at hdim
    have hy'U : y' ∈ (U : Set η'.of.obj.curve.total) := by
      rw [hUeq]
      exact Set.mem_compl_singleton_iff.mpr hy'not
    let y'U : U.toScheme := ⟨y', hy'U⟩
    have hy'Z : y' ∈ Z'.1 := by
      have hcl : closure ({y'} : Set η'.of.obj.curve.total) = Z'.1 :=
        Z'.2.1.closure_genericPoint (isClosed_of_mem_irreducibleComponents _ Z'.2)
      rw [← hcl]
      exact subset_closure (Set.mem_singleton y')
    have hS' : ((⇑(U.ι : U.toScheme ⟶ η'.of.obj.curve.total)) ⁻¹' Z'.1) ∈
        irreducibleComponents U.toScheme := by
      refine preimage_mem_irreducibleComponents Z'.2 U.ι.isOpenEmbedding ?_
      exact ⟨y', hy'Z, ⟨y'U, rfl⟩⟩
    have hclU : closure ({y'U} : Set U.toScheme) =
        ((⇑(U.ι : U.toScheme ⟶ η'.of.obj.curve.total)) ⁻¹' Z'.1) := by
      have hemb : Topology.IsEmbedding (⇑(U.ι : U.toScheme ⟶ η'.of.obj.curve.total)) :=
        U.ι.isOpenEmbedding.isEmbedding
      rw [hemb.closure_eq_preimage_closure_image, Set.image_singleton]
      congr 1
      exact Z'.2.1.closure_genericPoint (isClosed_of_mem_irreducibleComponents _ Z'.2)
    let hRU : V.toScheme ≃ₜ U.toScheme := Scheme.homeoOfIso eRU
    let yV : V.toScheme := hRU.symm y'U
    have hWU_mem : ((⇑(U.ι : U.toScheme ⟶ η'.of.obj.curve.total)) ⁻¹' Z'.1) ∈
        irreducibleComponents U.toScheme := hS'
    have hWV_mem : (hRU.symm '' ((⇑(U.ι : U.toScheme ⟶ η'.of.obj.curve.total)) ⁻¹' Z'.1)) ∈
        irreducibleComponents V.toScheme :=
      Stacks.Homeomorph.image_mem_irreducibleComponents hRU.symm hS'
    have hWV_eq : (hRU.symm '' ((⇑(U.ι : U.toScheme ⟶ η'.of.obj.curve.total)) ⁻¹' Z'.1)) =
        closure ({yV} : Set V.toScheme) := by
      rw [← hclU, hRU.symm.image_closure, Set.image_singleton]
    have hclosedV_mem : closure ((⇑(V.ι : V.toScheme ⟶ C.left)) ''
        (hRU.symm '' ((⇑(U.ι : U.toScheme ⟶ η'.of.obj.curve.total)) ⁻¹' Z'.1))) ∈
        irreducibleComponents C.left :=
      Stacks.closure_image_mem_irreducibleComponents_of_isOpenEmbedding
        V.ι.isOpenEmbedding hWV_mem
    let Z : irreducibleComponents C.left :=
      ⟨closure ((⇑(V.ι : V.toScheme ⟶ C.left)) ''
        (hRU.symm '' ((⇑(U.ι : U.toScheme ⟶ η'.of.obj.curve.total)) ⁻¹' Z'.1))), hclosedV_mem⟩
    have hz_gen : IsGenericPoint (V.ι yV) Z.1 := by
      have hgenW : IsGenericPoint yV
          (hRU.symm '' ((⇑(U.ι : U.toScheme ⟶ η'.of.obj.curve.total)) ⁻¹' Z'.1)) := by
        rw [hWV_eq]
        exact isGenericPoint_closure
      have := hgenW.image V.ι.continuous
      rwa [show closure ((⇑(V.ι : V.toScheme ⟶ C.left)) ''
          (hRU.symm '' ((⇑(U.ι : U.toScheme ⟶ η'.of.obj.curve.total)) ⁻¹' Z'.1))) = Z.1 from rfl]
        at this
    have hgenZ : IsGenericPoint (V.ι yV) Z.1 := hz_gen
    have hgenZ_eq : IsIrreducible.genericPoint Z.2.1 = V.ι yV :=
      hgenZ.eq (Z.2.1.isGenericPoint_genericPoint
        (isClosed_of_mem_irreducibleComponents _ Z.2)) |>.symm
    have hrZV : r (V.ι yV) = y' := by
      have h1 : (hRU yV : U.toScheme).val = y' := by
        have hap : hRU yV = y'U := hRU.apply_symm_apply y'U
        exact congrArg Subtype.val hap
      have h2 : (hRU yV : U.toScheme).val = r (V.ι yV) := hRU_y yV.1 yV.2
      exact h2.symm.trans h1
    have hZ_nc : r (IsIrreducible.genericPoint Z.2.1) ≠ p0 := by
      rw [hgenZ_eq, hrZV]
      exact hy'not
    have hZ_cl : closure ({r (IsIrreducible.genericPoint Z.2.1)} : Set η'.of.obj.curve.total) =
        Z'.1 := by
      rw [hgenZ_eq, hrZV]
      exact Z'.2.1.closure_genericPoint (isClosed_of_mem_irreducibleComponents _ Z'.2)
    exact ⟨Z, hZ_nc, hZ_cl⟩
  let toC : {Z : irreducibleComponents C.left // r (IsIrreducible.genericPoint Z.2.1) ≠ p0} →
      irreducibleComponents C'.left :=
    fun Z => ⟨closure ({r (IsIrreducible.genericPoint Z.1.2.1)} : Set η'.of.obj.curve.total),
      hcomp_mem Z.1 Z.2⟩
  have htoC_bij : Function.Bijective toC := by
    constructor
    · intro Z1 Z2 h
      apply Subtype.ext
      apply Subtype.ext
      have hv : closure ({r (IsIrreducible.genericPoint Z1.1.2.1)} : Set η'.of.obj.curve.total) =
          closure ({r (IsIrreducible.genericPoint Z2.1.2.1)} : Set η'.of.obj.curve.total) :=
        congrArg Subtype.val h
      have hry : r (IsIrreducible.genericPoint Z1.1.2.1) =
          r (IsIrreducible.genericPoint Z2.1.2.1) := by
        have hgen1 : IsGenericPoint (r (IsIrreducible.genericPoint Z1.1.2.1))
            (closure ({r (IsIrreducible.genericPoint Z1.1.2.1)} : Set η'.of.obj.curve.total)) :=
          isGenericPoint_closure
        have hgen2 : IsGenericPoint (r (IsIrreducible.genericPoint Z1.1.2.1))
            (closure ({r (IsIrreducible.genericPoint Z2.1.2.1)} : Set η'.of.obj.curve.total)) := by
          rwa [← hv]
        exact hgen2.eq isGenericPoint_closure
      have hmemV1 : IsIrreducible.genericPoint Z1.1.2.1 ∈ (V : Set η.of.obj.curve.total) := by
        change r (IsIrreducible.genericPoint Z1.1.2.1) ∈ (U : Set η'.of.obj.curve.total)
        rw [hUeq]
        exact Set.mem_compl_singleton_iff.mpr Z1.2
      have hmemV2 : IsIrreducible.genericPoint Z2.1.2.1 ∈ (V : Set η.of.obj.curve.total) := by
        change r (IsIrreducible.genericPoint Z2.1.2.1) ∈ (U : Set η'.of.obj.curve.total)
        rw [hUeq]
        exact Set.mem_compl_singleton_iff.mpr Z2.2
      have hpt : (⟨IsIrreducible.genericPoint Z1.1.2.1, hmemV1⟩ : V.toScheme) =
          ⟨IsIrreducible.genericPoint Z2.1.2.1, hmemV2⟩ := by
        apply (Scheme.homeoOfIso eRU).injective
        apply Subtype.ext
        have hRU1 := hRU_y (IsIrreducible.genericPoint Z1.1.2.1) hmemV1
        have hRU2 := hRU_y (IsIrreducible.genericPoint Z2.1.2.1) hmemV2
        exact hRU1.trans (hry.trans hRU2.symm)
      have hxy : IsIrreducible.genericPoint Z1.1.2.1 =
          IsIrreducible.genericPoint Z2.1.2.1 := congrArg Subtype.val hpt
      rw [← Z1.1.2.1.closure_genericPoint (isClosed_of_mem_irreducibleComponents _ Z1.1.2),
        ← Z2.1.2.1.closure_genericPoint (isClosed_of_mem_irreducibleComponents _ Z2.1.2), hxy]
    · intro Z'
      obtain ⟨Z, hnc, hcl⟩ := hcomp_pre Z'
      exact ⟨⟨Z, hnc⟩, Subtype.ext hcl⟩
  let eC : {Z : irreducibleComponents C.left // r (IsIrreducible.genericPoint Z.2.1) ≠ p0} ≃
      irreducibleComponents C'.left := Equiv.ofBijective toC htoC_bij
  -- Component bijections for the two normalizations, and the induced matching of the
  -- non-contracted normalization components of the two curves.
  let toComp : irreducibleComponents N → irreducibleComponents C.left :=
    fun W => ⟨closure (ν '' W.1), hZmem W⟩
  have htoComp_bij : Function.Bijective toComp := by
    constructor
    · intro W1 W2 h
      apply Subtype.ext
      have hsets : closure (ν '' W1.1) = closure (ν '' W2.1) := congrArg Subtype.val h
      exact (normalization_component_bijection ℂ C.left η.of.obj.curve.toBase).2.1
        W1.2 W2.2 hsets
    · intro Z
      obtain ⟨S, hS, hSZ⟩ :=
        (normalization_component_bijection ℂ C.left η.of.obj.curve.toBase).2.2 Z.2
      refine ⟨⟨S, hS⟩, ?_⟩
      apply Subtype.ext
      exact hSZ
  let eN : irreducibleComponents N ≃ irreducibleComponents C.left :=
    Equiv.ofBijective toComp htoComp_bij
  let toComp' : irreducibleComponents N' → irreducibleComponents C'.left :=
    fun W => ⟨closure (ν' '' W.1), hZ'mem W⟩
  have htoComp'_bij : Function.Bijective toComp' := by
    constructor
    · intro W1 W2 h
      apply Subtype.ext
      have hsets : closure (ν' '' W1.1) = closure (ν' '' W2.1) := congrArg Subtype.val h
      exact (normalization_component_bijection ℂ C'.left η'.of.obj.curve.toBase).2.1
        W1.2 W2.2 hsets
    · intro Z
      obtain ⟨S, hS, hSZ⟩ :=
        (normalization_component_bijection ℂ C'.left η'.of.obj.curve.toBase).2.2 Z.2
      refine ⟨⟨S, hS⟩, ?_⟩
      apply Subtype.ext
      exact hSZ
  let eN' : irreducibleComponents N' ≃ irreducibleComponents C'.left :=
    Equiv.ofBijective toComp' htoComp'_bij
  let toIZ : I → {Z : irreducibleComponents C.left // r (IsIrreducible.genericPoint Z.2.1) ≠ p0} :=
    fun W => ⟨eN W.1, by
      change r (IsIrreducible.genericPoint (hZmem W.1).1) ≠ p0
      rw [← hi_gen W.1]
      exact W.2⟩
  have htoIZ_bij : Function.Bijective toIZ := by
    constructor
    · intro W1 W2 h
      apply Subtype.ext
      apply eN.injective
      exact congrArg Subtype.val h
    · intro Z
      let W0 : irreducibleComponents N := eN.symm Z.1
      have hW0_prop : r ((i W0).left (genericPoint (D W0).left)) ≠ p0 := by
        change r ((i (eN.symm Z.1)).left (genericPoint (D (eN.symm Z.1)).left)) ≠ p0
        rw [hi_gen (eN.symm Z.1)]
        have hset : IsIrreducible.genericPoint (hZmem (eN.symm Z.1)).1 =
            IsIrreducible.genericPoint Z.1.2.1 := by
          have he : eN (eN.symm Z.1) = Z.1 := eN.apply_symm_apply Z.1
          exact congrArg (fun T : irreducibleComponents C.left =>
            IsIrreducible.genericPoint T.2.1) he
        rw [hset]
        exact Z.2
      refine ⟨⟨W0, hW0_prop⟩, ?_⟩
      apply Subtype.ext
      change eN W0 = Z.1
      exact eN.apply_symm_apply Z.1
  let σ : I ≃ irreducibleComponents N' :=
    (Equiv.ofBijective toIZ htoIZ_bij).trans (eC.trans eN'.symm)
  have hσ_apply : ∀ W : I, eN' (σ W) = eC (toIZ W) := by
    intro W
    change eN' (eN'.symm (eC (toIZ W))) = eC (toIZ W)
    exact eN'.apply_symm_apply (eC (toIZ W))
  have hσ_set : ∀ W : I,
      closure (ν' '' ((σ W).1)) =
        closure ({r (IsIrreducible.genericPoint (hZmem W.1).1)} : Set η'.of.obj.curve.total) := by
    intro W
    have h := congrArg (fun T : irreducibleComponents C'.left => T.1) (hσ_apply W)
    simpa [eC, toC, eN', toComp', toIZ, eN, toComp] using h
  exact ⟨hUeq, hClosedP, σ, hσ_set⟩


