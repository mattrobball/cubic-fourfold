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
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.qstab2_part1_basic_degree.fibre_degree_helpers_ab
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.qstab2_part1_basic_degree.fibre_degree_helpers_cd

open CategoryTheory AlgebraicGeometry Limits Opposite
open TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry


public section

namespace HodgeAtoms

universe u

/-- The fibre degree of a marked map over `Spec ℂ` is preserved by a morphism of source
curves which is an isomorphism away from one point and maps the remaining exceptional
locus to points. -/
theorem markedMapFibreDegree_eq_of_isIso_off_point
    (Y : Scheme.{0}) (sY : Y ⟶ Spec (.of ℂ)) (n n' : ℕ)
    {η : Stack.MarkedMapObject sY (𝟙 (Spec (.of ℂ))) n}
    {η' : Stack.MarkedMapObject sY (𝟙 (Spec (.of ℂ))) n'}
    (r : η.of.obj.curve.total ⟶ η'.of.obj.curve.total)
    (hr : r ≫ η'.of.obj.curve.toBase = η.of.obj.curve.toBase)
    (hm : r ≫ η'.of.obj.map ≫ pullback.fst sY (𝟙 (Spec (.of ℂ))) =
      η.of.obj.map ≫ pullback.fst sY (𝟙 (Spec (.of ℂ))))
    (p : Spec (.of ℂ) ⟶ η'.of.obj.curve.total)
    (hp : p ≫ η'.of.obj.curve.toBase = 𝟙 (Spec (.of ℂ)))
    (U : η'.of.obj.curve.total.Opens)
    (hU : (U : Set η'.of.obj.curve.total) = (Set.range p)ᶜ)
    (hIsoU : IsIso (pullback.snd r U.ι)) :
    markedMapFibreDegree Y sY n η = markedMapFibreDegree Y sY n' η' := by
  classical
  -- Data attached to the two marked maps.
  let C : Over (Spec (.of ℂ)) := Over.mk η.of.obj.curve.toBase
  let C' : Over (Spec (.of ℂ)) := Over.mk η'.of.obj.curve.toBase
  let f : C ⟶ Over.mk sY := Over.homMk
    (η.of.obj.map ≫ Limits.pullback.fst sY (𝟙 (Spec (.of ℂ)))) (by
      change (η.of.obj.map ≫ Limits.pullback.fst sY (𝟙 (Spec (.of ℂ)))) ≫ sY =
        η.of.obj.curve.toBase
      rw [Category.assoc, Limits.pullback.condition, Category.comp_id, η.of.obj.w])
  let f' : C' ⟶ Over.mk sY := Over.homMk
    (η'.of.obj.map ≫ Limits.pullback.fst sY (𝟙 (Spec (.of ℂ)))) (by
      change (η'.of.obj.map ≫ Limits.pullback.fst sY (𝟙 (Spec (.of ℂ)))) ≫ sY =
        η'.of.obj.curve.toBase
      rw [Category.assoc, Limits.pullback.condition, Category.comp_id, η'.of.obj.w])
  let r_over : C ⟶ C' := Over.homMk r hr
  have hr_over_f' : r_over ≫ f' = f := by
    apply Over.OverMorphism.ext
    exact hm

  -- The normalizations of the two source curves.
  let g : (∐ fun (Z : irreducibleComponents C.left) =>
      Spec (C.left.residueField Z.property.1.genericPoint)) ⟶ C.left :=
    Limits.Sigma.desc (fun Z => C.left.fromSpecResidueField Z.property.1.genericPoint)
  let insts := Stack.markedMapFibreNodalAndNormalizationComponents ℂ sY n η
  let hqc : QuasiCompact g := insts.2.2.2.2.1
  let hqs : QuasiSeparated g := insts.2.2.2.2.2.1
  letI : QuasiCompact g := hqc
  letI : QuasiSeparated g := hqs
  let N := Scheme.Hom.normalization g
  let ν : N ⟶ C.left := Scheme.Hom.fromNormalization g
  let hNoeth : IsNoetherian N := insts.2.2.2.2.2.2.1 hqc hqs
  letI : IsNoetherian N := hNoeth
  let D (W : irreducibleComponents N) : Over (Spec (.of ℂ)) :=
    Over.mk ((N.irreducibleComponentι W.1 W.2 ≫ ν) ≫ η.of.obj.curve.toBase)
  let i (W : irreducibleComponents N) : D W ⟶ C :=
    Over.homMk (N.irreducibleComponentι W.1 W.2 ≫ ν) rfl
  let g' : (∐ fun (Z : irreducibleComponents C'.left) =>
      Spec (C'.left.residueField Z.property.1.genericPoint)) ⟶ C'.left :=
    Limits.Sigma.desc (fun Z => C'.left.fromSpecResidueField Z.property.1.genericPoint)
  let insts' := Stack.markedMapFibreNodalAndNormalizationComponents ℂ sY n' η'
  let hqc' : QuasiCompact g' := insts'.2.2.2.2.1
  let hqs' : QuasiSeparated g' := insts'.2.2.2.2.2.1
  letI : QuasiCompact g' := hqc'
  letI : QuasiSeparated g' := hqs'
  let N' := Scheme.Hom.normalization g'
  let ν' : N' ⟶ C'.left := Scheme.Hom.fromNormalization g'
  let hNoeth' : IsNoetherian N' := insts'.2.2.2.2.2.2.1 hqc' hqs'
  letI : IsNoetherian N' := hNoeth'
  let D' (W : irreducibleComponents N') : Over (Spec (.of ℂ)) :=
    Over.mk ((N'.irreducibleComponentι W.1 W.2 ≫ ν') ≫ η'.of.obj.curve.toBase)
  let i' (W : irreducibleComponents N') : D' W ⟶ C' :=
    Over.homMk (N'.irreducibleComponentι W.1 W.2 ≫ ν') rfl
  haveI hredC : IsReduced C.left := insts.2.2.1
  haveI hredC' : IsReduced C'.left := insts'.2.2.1
  haveI : PrestableFamily η.of.obj.curve.toBase := inferInstance
  haveI : PrestableFamily η'.of.obj.curve.toBase := inferInstance
  haveI hIrrD : ∀ W : irreducibleComponents N, IrreducibleSpace (D W).left :=
    fun W => inferInstanceAs (IrreducibleSpace (N.irreducibleComponent W.1 W.2))
  haveI hIrrD' : ∀ W : irreducibleComponents N', IrreducibleSpace (D' W).left :=
    fun W => inferInstanceAs (IrreducibleSpace (N'.irreducibleComponent W.1 W.2))
  have hDdata : ∀ W : irreducibleComponents N,
      SmoothOfRelativeDimension 1 (D W).hom ∧ IsProjective (D W).hom ∧
        ConnectedSpace (D W).left :=
    fun W => insts.2.2.2.2.2.2.2 hqc hqs hNoeth W
  have hDdata' : ∀ W : irreducibleComponents N',
      SmoothOfRelativeDimension 1 (D' W).hom ∧ IsProjective (D' W).hom ∧
        ConnectedSpace (D' W).left :=
    fun W => insts'.2.2.2.2.2.2.2 hqc' hqs' hNoeth' W
  obtain ⟨_, _, _, _, hZmem, hi_gen, hNormIso⟩ :=
    markedMapNormalizationData Y sY n η
  obtain ⟨_, _, _, _, hZ'mem, hi'_gen, hNormIso'⟩ :=
    markedMapNormalizationData Y sY n' η'
  haveI hDSmooth : ∀ W : irreducibleComponents N, SmoothOfRelativeDimension 1 (D W).hom :=
    fun W => (hDdata W).1
  haveI hDProj : ∀ W : irreducibleComponents N, IsProjective (D W).hom :=
    fun W => (hDdata W).2.1
  haveI hDConn : ∀ W : irreducibleComponents N, ConnectedSpace (D W).left :=
    fun W => (hDdata W).2.2
  haveI hDSmooth' : ∀ W : irreducibleComponents N', SmoothOfRelativeDimension 1 (D' W).hom :=
    fun W => (hDdata' W).1
  haveI hDProj' : ∀ W : irreducibleComponents N', IsProjective (D' W).hom :=
    fun W => (hDdata' W).2.1
  haveI hDConn' : ∀ W : irreducibleComponents N', ConnectedSpace (D' W).left :=
    fun W => (hDdata' W).2.2
  let p0 : η'.of.obj.curve.total := p.base (IsLocalRing.closedPoint (CommRingCat.of ℂ))
  let I := {W : irreducibleComponents N //
    r ((i W).left (genericPoint (D W).left)) ≠ p0}
  obtain ⟨hUeq, hClosedP, σ, hσ_set⟩ :=
    markedMapFibreMatchingData (η := η) (η' := η') Y sY n n' r hr p U hU hIsoU
      hZmem hi_gen hZ'mem
  have hj : ∀ W : I, ∃ j : D W.1 ≅ D' (σ W),
      j.hom ≫ i' (σ W) = i W.1 ≫ r_over :=
    markedMapComponentIso (η := η) (η' := η') Y sY n n' r hr hm p U hIsoU
      hUeq hZmem hi_gen hNormIso hZ'mem hNormIso' σ hσ_set

  haveI : Finite (irreducibleComponents N) :=
    finite_irreducibleComponents_of_isNoetherian (X := N)
  haveI : Finite (irreducibleComponents N') :=
    finite_irreducibleComponents_of_isNoetherian (X := N')
  let zN (W : irreducibleComponents N) :=
    (IntegralKronecker.homologyComparison (TopCat.of (ComplexPoint (D W))) 2).symm
      (Classical.choose (integral_complex_fundamental_class 1 (D W)))
  let uN (W : irreducibleComponents N) :=
    IntegralKronecker.integralHomologyMap 2 (complexAnalytification.map (i W)) (zN W)
  let zN' (W : irreducibleComponents N') :=
    (IntegralKronecker.homologyComparison (TopCat.of (ComplexPoint (D' W))) 2).symm
      (Classical.choose (integral_complex_fundamental_class 1 (D' W)))
  let uN' (W : irreducibleComponents N') :=
    IntegralKronecker.integralHomologyMap 2 (complexAnalytification.map (i' W)) (zN' W)
  have hdegN : markedMapFibreDegree Y sY n η =
      IntegralKronecker.integralHomologyMap 2 (complexAnalytification.map f)
        (∑ᶠ W, uN W) := by
    simpa only [uN, zN] using
      markedMapFibreDegree_eq_finsum_fundamental_choose Y sY n η
  have hdegN' : markedMapFibreDegree Y sY n' η' =
      IntegralKronecker.integralHomologyMap 2 (complexAnalytification.map f')
        (∑ᶠ W, uN' W) := by
    simpa only [uN', zN'] using
      markedMapFibreDegree_eq_finsum_fundamental_choose Y sY n' η'
  have hcompHom : ∀ {A B T : Over (Spec (.of ℂ))} (a : A ⟶ B) (b : B ⟶ T)
      (z : AlgebraicTopology.Singular.IntegralSingularHomology 2 (complexAnalytification.obj A)),
      IntegralKronecker.integralHomologyMap 2 (complexAnalytification.map (a ≫ b)) z =
        IntegralKronecker.integralHomologyMap 2 (complexAnalytification.map b)
          (IntegralKronecker.integralHomologyMap 2 (complexAnalytification.map a) z) := by
    intro A B T a b z
    rw [IntegralKronecker.integralHomologyMap_def, IntegralKronecker.integralHomologyMap_def,
      IntegralKronecker.integralHomologyMap_def, complexAnalytification.map_comp,
      CategoryTheory.Functor.map_comp]
    rfl
  have hzero : ∀ (W : irreducibleComponents N),
      ¬ (r ((i W).left (genericPoint (D W).left)) ≠ p0) →
      IntegralKronecker.integralHomologyMap 2 (complexAnalytification.map f) (uN W) = 0 := by
    intro W hnot
    have hWpt : r ((i W).left (genericPoint (D W).left)) = p0 := not_not.mp hnot
    let q : (D W).left ⟶ C'.left := (i W).left ≫ r
    have hq_gen : q (genericPoint (D W).left) = p0 := by
      change r ((i W).left (genericPoint (D W).left)) = p0
      exact hWpt
    have hClosedP' : IsClosed ({p0} : Set C'.left) := hClosedP
    have hq_range : Set.range (⇑q) ⊆ ({p0} : Set C'.left) := by
      intro z hz
      rcases hz with ⟨x, rfl⟩
      rw [Set.mem_singleton_iff]
      by_contra hne
      have hpre_open : IsOpen (q ⁻¹' ({p0} : Set C'.left)ᶜ) :=
        hClosedP'.isOpen_compl.preimage q.continuous
      have hgen : IsGenericPoint (genericPoint (D W).left) (Set.univ : Set (D W).left) :=
        genericPoint_spec _
      have hmem : genericPoint (D W).left ∈ q ⁻¹' ({p0} : Set C'.left)ᶜ :=
        (hgen.mem_open_set_iff hpre_open).mpr
          ⟨x, Set.mem_univ x, by simpa [Set.mem_compl_iff] using hne⟩
      have hmem' : q (genericPoint (D W).left) ≠ p0 := by
        simpa [Set.mem_compl_iff] using hmem
      exact hmem' hq_gen
    haveI hSmoothDW : Smooth (D W).hom := SmoothOfRelativeDimension.smooth 1 (D W).hom
    haveI : IsReduced (D W).left := Stacks.AlgebraicGeometry.isReduced_of_smooth (D W).hom
    obtain ⟨g0, hg0⟩ := Stacks.AlgebraicGeometry.exists_comp_fromSpecResidueField_eq
      q p0 hq_range
    let ψp := C'.left.descResidueField (Scheme.stalkClosedPointTo p)
    haveI hψp : IsIso ψp :=
      Stacks.AlgebraicGeometry.isIso_descResidueField_of_isSection C'.hom p
        (show p ≫ C'.hom = 𝟙 (Spec (.of ℂ)) from hp)
    have hp_fac : Spec.map ψp ≫ C'.left.fromSpecResidueField p0 = p := by
      have h := Scheme.descResidueField_stalkClosedPointTo_fromSpecResidueField
        (K := ℂ) C'.left p
      simpa [ψp, p0] using h
    have hcancel : Spec.map (CategoryTheory.inv ψp) ≫ Spec.map ψp =
        𝟙 (Spec (C'.left.residueField p0)) := by
      rw [← Spec.map_comp]
      change Spec.map (ψp ≫ CategoryTheory.inv ψp) = 𝟙 _
      rw [IsIso.hom_inv_id, Spec.map_id]
    have hfs : C'.left.fromSpecResidueField p0 =
        Spec.map (CategoryTheory.inv ψp) ≫ p := by
      calc C'.left.fromSpecResidueField p0
          = 𝟙 (Spec (C'.left.residueField p0)) ≫ C'.left.fromSpecResidueField p0 :=
              (Category.id_comp _).symm
        _ = (Spec.map (CategoryTheory.inv ψp) ≫ Spec.map ψp) ≫
              C'.left.fromSpecResidueField p0 := by rw [hcancel]
        _ = Spec.map (CategoryTheory.inv ψp) ≫
              (Spec.map ψp ≫ C'.left.fromSpecResidueField p0) := Category.assoc _ _ _
        _ = Spec.map (CategoryTheory.inv ψp) ≫ p := by rw [hp_fac]
    let g : (D W).left ⟶ Spec (.of ℂ) := g0 ≫ Spec.map (CategoryTheory.inv ψp)
    have hg_fac : g ≫ p = q := by
      calc g ≫ p = g0 ≫ (Spec.map (CategoryTheory.inv ψp) ≫ p) := Category.assoc _ _ _
        _ = g0 ≫ C'.left.fromSpecResidueField p0 := by rw [← hfs]
        _ = q := hg0
    have hq_base : q ≫ C'.hom = (D W).hom := by
      calc q ≫ C'.hom = ((i W).left ≫ r) ≫ C'.hom := rfl
        _ = (i W).left ≫ (r ≫ C'.hom) := Category.assoc _ _ _
        _ = (i W).left ≫ C.hom := by rw [show r ≫ C'.hom = C.hom from hr]
        _ = (D W).hom := rfl
    have hg_eq : g = (D W).hom := by
      calc g = g ≫ 𝟙 (Spec (.of ℂ)) := (Category.comp_id _).symm
        _ = g ≫ (p ≫ C'.hom) := by
            rw [show p ≫ C'.hom = 𝟙 (Spec (.of ℂ)) from hp]
        _ = (g ≫ p) ≫ C'.hom := (Category.assoc _ _ _).symm
        _ = q ≫ C'.hom := by rw [hg_fac]
        _ = (D W).hom := hq_base
    let terminal : Over (Spec (.of ℂ)) := Over.mk (𝟙 (Spec (.of ℂ)))
    let toTerm : D W ⟶ terminal := Over.homMk (D W).hom (by simp [terminal])
    let p_over : terminal ⟶ C' := Over.homMk p (by simpa [terminal, C'] using hp)
    have hfactor_over : i W ≫ r_over = toTerm ≫ p_over := by
      apply Over.OverMorphism.ext
      change (i W).left ≫ r = (D W).hom ≫ p
      rw [hg_eq] at hg_fac
      exact hg_fac.symm
    haveI hSubTerm : Subsingleton (ComplexPoint terminal) := by
      constructor
      intro a b
      apply Over.OverMorphism.ext
      have ha : a.left = 𝟙 (Spec (.of ℂ)) := by simpa [terminal] using a.w
      have hb : b.left = 𝟙 (Spec (.of ℂ)) := by simpa [terminal] using b.w
      rw [ha, hb]
    haveI hTD : TotallyDisconnectedSpace (complexAnalytification.obj terminal) := by
      change TotallyDisconnectedSpace (ComplexPoint terminal)
      rw [totallyDisconnectedSpace_iff_connectedComponent_subsingleton]
      intro x y _ z _
      exact Subsingleton.elim y z
    let F := (AlgebraicTopology.singularHomologyFunctor AddCommGrpCat 2).obj
      (AddCommGrpCat.of ℤ)
    have hPoint : CategoryTheory.Limits.IsZero (F.obj (complexAnalytification.obj terminal)) :=
      AlgebraicTopology.isZero_singularHomologyFunctor_of_totallyDisconnectedSpace
        AddCommGrpCat 2 (AddCommGrpCat.of ℤ) (complexAnalytification.obj terminal) (by decide)
    let b : terminal ⟶ Over.mk sY := p_over ≫ f'
    have hbzero : F.map (complexAnalytification.map b) = 0 := hPoint.eq_of_src _ _
    have hb_apply : ∀ w : AlgebraicTopology.Singular.IntegralSingularHomology 2
        (complexAnalytification.obj terminal),
        IntegralKronecker.integralHomologyMap 2 (complexAnalytification.map b) w = 0 := by
      intro w
      rw [IntegralKronecker.integralHomologyMap_def, hbzero]
      rfl
    have hfac_if : i W ≫ f = toTerm ≫ b := by
      calc i W ≫ f
          = i W ≫ (r_over ≫ f') := by rw [hr_over_f']
        _ = (i W ≫ r_over) ≫ f' := (Category.assoc _ _ _).symm
        _ = (toTerm ≫ p_over) ≫ f' := by rw [hfactor_over]
        _ = toTerm ≫ (p_over ≫ f') := Category.assoc _ _ _
    have hmap_if_zero : IntegralKronecker.integralHomologyMap 2
        (complexAnalytification.map (i W ≫ f)) (zN W) = 0 := by
      rw [hfac_if, hcompHom toTerm b (zN W), hb_apply]
    change IntegralKronecker.integralHomologyMap 2 (complexAnalytification.map f)
      (IntegralKronecker.integralHomologyMap 2 (complexAnalytification.map (i W)) (zN W)) = 0
    rw [← hcompHom (i W) f (zN W)]
    exact hmap_if_zero
  let P (W : irreducibleComponents N) :=
    IntegralKronecker.integralHomologyMap 2 (complexAnalytification.map f) (uN W)
  let inner (W : I) :=
    IntegralKronecker.integralHomologyMap 2 (complexAnalytification.map (i W.1 ≫ r_over))
      (zN W.1)
  have hfin_uN : Function.HasFiniteSupport uN := Set.toFinite _
  have hstep1 : IntegralKronecker.integralHomologyMap 2 (complexAnalytification.map f)
      (∑ᶠ W, uN W) = ∑ᶠ W, P W :=
    AddMonoidHom.map_finsum (f := uN)
      (IntegralKronecker.integralHomologyMap 2 (complexAnalytification.map f)) hfin_uN
  have hP_I : ∀ W : I, P W.1 =
      IntegralKronecker.integralHomologyMap 2 (complexAnalytification.map f') (inner W) := by
    intro W
    change IntegralKronecker.integralHomologyMap 2 (complexAnalytification.map f)
        (IntegralKronecker.integralHomologyMap 2
          (complexAnalytification.map (i W.1)) (zN W.1)) =
      IntegralKronecker.integralHomologyMap 2 (complexAnalytification.map f')
        (IntegralKronecker.integralHomologyMap 2
          (complexAnalytification.map (i W.1 ≫ r_over)) (zN W.1))
    rw [← hcompHom (i W.1) f (zN W.1)]
    have hif : i W.1 ≫ f = (i W.1 ≫ r_over) ≫ f' := by
      calc i W.1 ≫ f = i W.1 ≫ (r_over ≫ f') := by rw [hr_over_f']
        _ = (i W.1 ≫ r_over) ≫ f' := (Category.assoc _ _ _).symm
    rw [hif, hcompHom (i W.1 ≫ r_over) f' (zN W.1)]
  have hdrop : (∑ᶠ W : irreducibleComponents N, P W) = ∑ᶠ W : I, P W.1 := by
    change (∑ᶠ W : irreducibleComponents N, P W) =
      ∑ᶠ W : {W : irreducibleComponents N //
        r ((i W).left (genericPoint (D W).left)) ≠ p0}, P W.1
    rw [finsum_subtype_eq_finsum_cond (f := P)
      (p := fun W : irreducibleComponents N =>
        r ((i W).left (genericPoint (D W).left)) ≠ p0)]
    exact finsum_congr fun W => by
      by_cases hW : r ((i W).left (genericPoint (D W).left)) ≠ p0
      · simp [hW]
      · simpa [hW] using hzero W hW
  have hstep3 : (∑ᶠ W : I, P W.1) =
      ∑ᶠ W : I,
        IntegralKronecker.integralHomologyMap 2 (complexAnalytification.map f') (inner W) :=
    finsum_congr fun W => hP_I W
  have hfin_inner : Function.HasFiniteSupport inner := Set.toFinite _
  have hstep4 : (∑ᶠ W : I,
      IntegralKronecker.integralHomologyMap 2 (complexAnalytification.map f') (inner W)) =
      IntegralKronecker.integralHomologyMap 2 (complexAnalytification.map f')
        (∑ᶠ W : I, inner W) :=
    (AddMonoidHom.map_finsum (f := inner)
      (IntegralKronecker.integralHomologyMap 2 (complexAnalytification.map f'))
      hfin_inner).symm
  haveI hDSmoothI : ∀ W : I, SmoothOfRelativeDimension 1 (D W.1).hom :=
    fun W => hDSmooth W.1
  haveI hDProjI : ∀ W : I, IsProjective (D W.1).hom :=
    fun W => hDProj W.1
  haveI hDConnI : ∀ W : I, ConnectedSpace (D W.1).left :=
    fun W => hDConn W.1
  have hchart := chartNormalizedClass_pushforward_sq_fundamental
    (C := C') (C' := C') (Y := Over.mk sY)
    (f := f') (f' := f') (eC := Iso.refl C') (he := by simp)
    (σ := σ) (D := fun W : I => D W.1) (D' := D')
    (i := fun W : I => i W.1 ≫ r_over) (i' := i')
    (hj := fun W => by
      obtain ⟨j, hj⟩ := hj W
      refine ⟨j, ?_⟩
      simpa using hj)
    (hfin := hfin_inner)
  have hchart' : IntegralKronecker.integralHomologyMap 2 (complexAnalytification.map f')
      (∑ᶠ W : I, inner W) =
      IntegralKronecker.integralHomologyMap 2 (complexAnalytification.map f')
        (∑ᶠ W : irreducibleComponents N', uN' W) := by
    exact hchart
  rw [hdegN, hdegN']
  exact hstep1.trans (hdrop.trans (hstep3.trans (hstep4.trans hchart')))

end HodgeAtoms

