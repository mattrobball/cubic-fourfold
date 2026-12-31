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

/-- On every non-contracted normalization component of the first curve, the curve
morphism between the source curves is represented by an isomorphism of normalization components
over the second curve. -/
theorem markedMapComponentIso
    (Y : Scheme.{0}) (sY : Y ⟶ Spec (.of ℂ)) (n n' : ℕ)
    {η : Stack.MarkedMapObject sY (𝟙 (Spec (.of ℂ))) n}
    {η' : Stack.MarkedMapObject sY (𝟙 (Spec (.of ℂ))) n'}
    (r : η.of.obj.curve.total ⟶ η'.of.obj.curve.total)
    (hr : r ≫ η'.of.obj.curve.toBase = η.of.obj.curve.toBase)
    (hm : r ≫ η'.of.obj.map ≫ pullback.fst sY (𝟙 (Spec (.of ℂ))) =
      η.of.obj.map ≫ pullback.fst sY (𝟙 (Spec (.of ℂ))))
    (p : Spec (.of ℂ) ⟶ η'.of.obj.curve.total)
    (U : η'.of.obj.curve.total.Opens)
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
    (hUeq : (U : Set η'.of.obj.curve.total) = ({p0} : Set η'.of.obj.curve.total)ᶜ) →
    (hZmem : ∀ W : irreducibleComponents N,
        closure (ν '' W.1) ∈ irreducibleComponents C.left) →
    (hi_gen : ∀ W : irreducibleComponents N,
        (i W).left (genericPoint (D W).left) =
          IsIrreducible.genericPoint (hZmem W).1) →
    (hNormIso : ∀ W : irreducibleComponents N,
        ∃ ψ : (C.left.fromSpecResidueField
              (IsIrreducible.genericPoint (hZmem W).1)).normalization ≅ (D W).left,
          ψ.hom ≫ (i W).left =
            (C.left.fromSpecResidueField
              (IsIrreducible.genericPoint (hZmem W).1)).fromNormalization) →
    (hZ'mem : ∀ W : irreducibleComponents N',
        closure (ν' '' W.1) ∈ irreducibleComponents C'.left) →
    (hNormIso' : ∀ W : irreducibleComponents N',
        ∃ ψ : (C'.left.fromSpecResidueField
              (IsIrreducible.genericPoint (hZ'mem W).1)).normalization ≅ (D' W).left,
          ψ.hom ≫ (i' W).left =
            (C'.left.fromSpecResidueField
              (IsIrreducible.genericPoint (hZ'mem W).1)).fromNormalization) →
    (σ : I → irreducibleComponents N') →
    (hσ_set : ∀ W : I,
        closure (ν' '' ((σ W).1)) =
          closure ({r (IsIrreducible.genericPoint (hZmem W.1).1)} : Set η'.of.obj.curve.total)) →
    ∀ W : I, ∃ j : D W.1 ≅ D' (σ W),
      j.hom ≫ i' (σ W) = i W.1 ≫ r_over := by
  classical
  intro C C' r_over g insts hqc hqs N hNoeth ν D i g' insts' hqc' hqs' N' hNoeth' ν' D' i' p0 I
    hUeq hZmem hi_gen hNormIso hZ'mem hNormIso' σ hσ_set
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
  let V : η.of.obj.curve.total.Opens := r ⁻¹ᵁ U
  have hisoR : IsIso (morphismRestrict r U) :=
    (Stacks.AlgebraicGeometry.isIso_morphismRestrict_iff_isIso_pullback_snd r U).mpr hIsoU
  have hDdata : ∀ W : irreducibleComponents N,
      SmoothOfRelativeDimension 1 (D W).hom ∧ IsProjective (D W).hom ∧
        ConnectedSpace (D W).left :=
    fun W => insts.2.2.2.2.2.2.2 hqc hqs hNoeth W
  have hDdata' : ∀ W : irreducibleComponents N',
      SmoothOfRelativeDimension 1 (D' W).hom ∧ IsProjective (D' W).hom ∧
        ConnectedSpace (D' W).left :=
    fun W => insts'.2.2.2.2.2.2.2 hqc' hqs' hNoeth' W
  haveI hDSmooth : ∀ W : irreducibleComponents N,
      SmoothOfRelativeDimension 1 (D W).hom := fun W => (hDdata W).1
  haveI hDProj : ∀ W : irreducibleComponents N,
      IsProjective (D W).hom := fun W => (hDdata W).2.1
  haveI hDConn : ∀ W : irreducibleComponents N,
      ConnectedSpace (D W).left := fun W => (hDdata W).2.2
  haveI hDSmooth' : ∀ W : irreducibleComponents N',
      SmoothOfRelativeDimension 1 (D' W).hom := fun W => (hDdata' W).1
  haveI hDProj' : ∀ W : irreducibleComponents N',
      IsProjective (D' W).hom := fun W => (hDdata' W).2.1
  haveI hDConn' : ∀ W : irreducibleComponents N',
      ConnectedSpace (D' W).left := fun W => (hDdata' W).2.2
  intro Wi
  let W : irreducibleComponents N := Wi.1
  let W' : irreducibleComponents N' := σ Wi
  let y : C.left := IsIrreducible.genericPoint (hZmem W).1
  let y' : C'.left := IsIrreducible.genericPoint (hZ'mem W').1
  have hgen1 : IsGenericPoint y' (closure (ν' '' W'.1)) := by
    have h := (hZ'mem W').1.isGenericPoint_genericPoint_closure
    simpa [closure_closure] using h
  have hgen2 : IsGenericPoint (r y) (closure (ν' '' W'.1)) := by
    rw [hσ_set Wi]
    exact isGenericPoint_closure
  have hry : r y = y' := hgen2.eq hgen1
  have hry_not : r y ≠ p0 := by
    intro h
    apply Wi.2
    rw [hi_gen W]
    exact h
  have hy'not : y' ≠ p0 := fun h => hry_not (hry.trans h)
  have hy'U : y' ∈ (U : Set η'.of.obj.curve.total) := by
    rw [hUeq]
    exact Set.mem_compl_singleton_iff.mpr hy'not
  have hyV : y ∈ (V : Set η.of.obj.curve.total) := by
    change r y ∈ (U : Set η'.of.obj.curve.total)
    rw [hry]
    exact hy'U
  let fY : Spec (C.left.residueField y) ⟶ C.left := C.left.fromSpecResidueField y
  let fY' : Spec (C'.left.residueField y') ⟶ C'.left := C'.left.fromSpecResidueField y'
  let eField : C'.left.residueField (r y) ≅ C'.left.residueField y' :=
    C'.left.residueFieldCongr hry
  let gY : Spec (C.left.residueField y) ⟶ Spec (C'.left.residueField y') :=
    Spec.map (eField.inv ≫ r.residueFieldMap y)
  have hcomp1 : Spec.map eField.inv ≫ Spec.map eField.hom =
      𝟙 (Spec (C'.left.residueField (r y))) := by
    rw [← Spec.map_comp, eField.hom_inv_id, Spec.map_id]
  have hSpecInv : Spec.map eField.inv ≫ C'.left.fromSpecResidueField y' =
      C'.left.fromSpecResidueField (r y) := by
    calc Spec.map eField.inv ≫ C'.left.fromSpecResidueField y'
        = Spec.map eField.inv ≫
            (Spec.map eField.hom ≫ C'.left.fromSpecResidueField (r y)) := by
            have h := Scheme.residueFieldCongr_fromSpecResidueField hry
            simpa [eField, C'] using
              (congrArg (fun t => Spec.map eField.inv ≫ t) h.symm)
      _ = (Spec.map eField.inv ≫ Spec.map eField.hom) ≫
            C'.left.fromSpecResidueField (r y) := (Category.assoc _ _ _).symm
      _ = C'.left.fromSpecResidueField (r y) := by rw [hcomp1, Category.id_comp]
  have hsq : gY ≫ fY' = fY ≫ r := by
    calc Spec.map (eField.inv ≫ r.residueFieldMap y) ≫ C'.left.fromSpecResidueField y'
        = (Spec.map (r.residueFieldMap y) ≫ Spec.map eField.inv) ≫
            C'.left.fromSpecResidueField y' := by rw [Spec.map_comp]
      _ = Spec.map (r.residueFieldMap y) ≫
            (Spec.map eField.inv ≫ C'.left.fromSpecResidueField y') := by rw [Category.assoc]
      _ = Spec.map (r.residueFieldMap y) ≫ C'.left.fromSpecResidueField (r y) := by rw [hSpecInv]
      _ = C.left.fromSpecResidueField y ≫ r :=
          Scheme.Hom.SpecMap_residueFieldMap_fromSpecResidueField r y
  let m : (fY).normalization ⟶ (fY').normalization :=
    Stacks.AlgebraicGeometry.Scheme.Hom.normalizationMap fY' fY gY r hsq
  have hsubV : Set.range (⇑fY) ⊆ Set.range (⇑(V.ι : V.toScheme ⟶ C.left)) := by
    rw [Scheme.range_fromSpecResidueField]
    intro z hz
    rw [Set.mem_singleton_iff] at hz
    subst z
    exact ⟨⟨y, hyV⟩, rfl⟩
  have hsubU : Set.range (⇑fY') ⊆ Set.range (⇑(U.ι : U.toScheme ⟶ C'.left)) := by
    rw [Scheme.range_fromSpecResidueField]
    intro z hz
    rw [Set.mem_singleton_iff] at hz
    subst z
    exact ⟨⟨y', hy'U⟩, rfl⟩
  let fYV : Spec (C.left.residueField y) ⟶ V.toScheme :=
    IsOpenImmersion.lift V.ι fY hsubV
  have hfYV : fYV ≫ V.ι = fY := IsOpenImmersion.lift_fac V.ι fY hsubV
  let fYU : Spec (C'.left.residueField y') ⟶ U.toScheme :=
    IsOpenImmersion.lift U.ι fY' hsubU
  have hfYU : fYU ≫ U.ι = fY' := IsOpenImmersion.lift_fac U.ι fY' hsubU
  haveI : IsIso (morphismRestrict r U) := hisoR
  have hrResIso : IsIso (r.residueFieldMap y) :=
    Stacks.AlgebraicGeometry.isIso_residueFieldMap_of_mem_isIso_morphismRestrict
      r U y (by
        change r y ∈ (U : Set η'.of.obj.curve.total)
        rw [hry]
        exact hy'U)
  haveI : IsIso (r.residueFieldMap y) := hrResIso
  haveI : IsIso (eField.inv ≫ r.residueFieldMap y) := inferInstance
  haveI : IsIso gY := by
    dsimp [gY]
    infer_instance
  have hsq' : gY ≫ fYU = fYV ≫ morphismRestrict r U := by
    apply (cancel_mono U.ι).mp
    calc
      (gY ≫ fYU) ≫ U.ι = gY ≫ (fYU ≫ U.ι) := Category.assoc _ _ _
      _ = gY ≫ fY' := by rw [hfYU]
      _ = fY ≫ r := hsq
      _ = (fYV ≫ V.ι) ≫ r := by rw [hfYV]
      _ = fYV ≫ (V.ι ≫ r) := Category.assoc _ _ _
      _ = fYV ≫ (morphismRestrict r U ≫ U.ι) := by rw [morphismRestrict_ι r U]
      _ = (fYV ≫ morphismRestrict r U) ≫ U.ι := (Category.assoc _ _ _).symm
  let m' : (fYV).normalization ⟶ (fYU).normalization :=
    Stacks.AlgebraicGeometry.Scheme.Hom.normalizationMap fYU fYV gY (morphismRestrict r U) hsq'
  have hm'Iso : IsIso m' :=
    Stacks.AlgebraicGeometry.Scheme.Hom.isIso_normalizationMap fYU fYV gY
      (morphismRestrict r U) hsq'
  have hsqV : IsPullback (𝟙 (Spec (C.left.residueField y))) fYV fY
      (V.ι : V.toScheme ⟶ C.left) :=
    (IsOpenImmersion.isPullback_lift_id fY (V.ι : V.toScheme ⟶ C.left) hsubV).flip
  have hpbV := Stacks.AlgebraicGeometry.isPullback_normalizationMap_of_smooth fY
    (V.ι : V.toScheme ⟶ C.left) hsqV
  let νY : (fYV).normalization ⟶ (fY).normalization :=
    Stacks.AlgebraicGeometry.Scheme.Hom.normalizationMap fY fYV (𝟙 _) V.ι hsqV.w
  let eYV := Stacks.AlgebraicGeometry.isoPreimageOpensRange_of_isPullback hpbV.flip
  have heYV : eYV.hom ≫ (fY.fromNormalization ⁻¹ᵁ V.ι.opensRange).ι = νY :=
    Stacks.AlgebraicGeometry.isoPreimageOpensRange_of_isPullback_hom_ι hpbV.flip
  have hsqU : IsPullback (𝟙 (Spec (C'.left.residueField y'))) fYU fY'
      (U.ι : U.toScheme ⟶ C'.left) :=
    (IsOpenImmersion.isPullback_lift_id fY' (U.ι : U.toScheme ⟶ C'.left) hsubU).flip
  have hpbU := Stacks.AlgebraicGeometry.isPullback_normalizationMap_of_smooth fY'
    (U.ι : U.toScheme ⟶ C'.left) hsqU
  let νY' : (fYU).normalization ⟶ (fY').normalization :=
    Stacks.AlgebraicGeometry.Scheme.Hom.normalizationMap fY' fYU (𝟙 _) U.ι hsqU.w
  let eYU := Stacks.AlgebraicGeometry.isoPreimageOpensRange_of_isPullback hpbU.flip
  have heYU : eYU.hom ≫ (fY'.fromNormalization ⁻¹ᵁ U.ι.opensRange).ι = νY' :=
    Stacks.AlgebraicGeometry.isoPreimageOpensRange_of_isPullback_hom_ι hpbU.flip
  have hsqComp : gY ≫ fY' = fYV ≫ ((V.ι : V.toScheme ⟶ C.left) ≫ r) := by
    rw [← Category.assoc, hfYV]
    exact hsq
  have htop1 : fYV.toNormalization ≫ (νY ≫ m) = gY ≫ fY'.toNormalization := by
    calc fYV.toNormalization ≫ (νY ≫ m)
        = (fYV.toNormalization ≫ νY) ≫ m := (Category.assoc _ _ _).symm
      _ = (𝟙 _ ≫ fY.toNormalization) ≫ m := by
          rw [Stacks.AlgebraicGeometry.Scheme.Hom.toNormalization_normalizationMap]
      _ = fY.toNormalization ≫ m := by rw [Category.id_comp]
      _ = gY ≫ fY'.toNormalization :=
          Stacks.AlgebraicGeometry.Scheme.Hom.toNormalization_normalizationMap fY' fY gY r hsq
  have hbot1 : (νY ≫ m) ≫ fY'.fromNormalization =
      fYV.fromNormalization ≫ ((V.ι : V.toScheme ⟶ C.left) ≫ r) := by
    calc (νY ≫ m) ≫ fY'.fromNormalization
        = νY ≫ (m ≫ fY'.fromNormalization) := Category.assoc _ _ _
      _ = νY ≫ (fY.fromNormalization ≫ r) := by
          rw [Stacks.AlgebraicGeometry.Scheme.Hom.normalizationMap_fromNormalization]
      _ = (νY ≫ fY.fromNormalization) ≫ r := (Category.assoc _ _ _).symm
      _ = (fYV.fromNormalization ≫ (V.ι : V.toScheme ⟶ C.left)) ≫ r := by
          rw [Stacks.AlgebraicGeometry.Scheme.Hom.normalizationMap_fromNormalization]
      _ = fYV.fromNormalization ≫ ((V.ι : V.toScheme ⟶ C.left) ≫ r) :=
          Category.assoc _ _ _
  have htop2 : fYV.toNormalization ≫ (m' ≫ νY') = gY ≫ fY'.toNormalization := by
    calc fYV.toNormalization ≫ (m' ≫ νY')
        = (fYV.toNormalization ≫ m') ≫ νY' := (Category.assoc _ _ _).symm
      _ = (gY ≫ fYU.toNormalization) ≫ νY' := by
          rw [Stacks.AlgebraicGeometry.Scheme.Hom.toNormalization_normalizationMap]
      _ = gY ≫ (fYU.toNormalization ≫ νY') := Category.assoc _ _ _
      _ = gY ≫ (𝟙 _ ≫ fY'.toNormalization) := by
          rw [Stacks.AlgebraicGeometry.Scheme.Hom.toNormalization_normalizationMap]
      _ = gY ≫ fY'.toNormalization := by rw [Category.id_comp]
  have hbot2 : (m' ≫ νY') ≫ fY'.fromNormalization =
      fYV.fromNormalization ≫ ((V.ι : V.toScheme ⟶ C.left) ≫ r) := by
    calc (m' ≫ νY') ≫ fY'.fromNormalization
        = m' ≫ (νY' ≫ fY'.fromNormalization) := Category.assoc _ _ _
      _ = m' ≫ (fYU.fromNormalization ≫ U.ι) := by
          rw [Stacks.AlgebraicGeometry.Scheme.Hom.normalizationMap_fromNormalization]
      _ = (m' ≫ fYU.fromNormalization) ≫ U.ι := (Category.assoc _ _ _).symm
      _ = (fYV.fromNormalization ≫ morphismRestrict r U) ≫ U.ι := by
          rw [Stacks.AlgebraicGeometry.Scheme.Hom.normalizationMap_fromNormalization]
      _ = fYV.fromNormalization ≫ (morphismRestrict r U ≫ U.ι) :=
          Category.assoc _ _ _
      _ = fYV.fromNormalization ≫ ((V.ι : V.toScheme ⟶ C.left) ≫ r) := by
          rw [morphismRestrict_ι r U]
  have hcompat : νY ≫ m = m' ≫ νY' := by
    exact (Stacks.AlgebraicGeometry.Scheme.Hom.normalizationMap_unique fY' fYV gY
        ((V.ι : V.toScheme ⟶ C.left) ≫ r) hsqComp (νY ≫ m) htop1 hbot1).trans
      (Stacks.AlgebraicGeometry.Scheme.Hom.normalizationMap_unique fY' fYV gY
        ((V.ι : V.toScheme ⟶ C.left) ≫ r) hsqComp (m' ≫ νY') htop2 hbot2).symm
  let φV : (fY).normalization.Opens := fY.fromNormalization ⁻¹ᵁ V.ι.opensRange
  let φU : (fY').normalization.Opens := fY'.fromNormalization ⁻¹ᵁ U.ι.opensRange
  have hpre_mφ : m ⁻¹ᵁ φU = φV := by
    change m ⁻¹ᵁ (fY'.fromNormalization ⁻¹ᵁ U.ι.opensRange) =
      fY.fromNormalization ⁻¹ᵁ V.ι.opensRange
    calc m ⁻¹ᵁ (fY'.fromNormalization ⁻¹ᵁ U.ι.opensRange)
        = (m ≫ fY'.fromNormalization) ⁻¹ᵁ U.ι.opensRange :=
            (Scheme.Hom.comp_preimage m fY'.fromNormalization U.ι.opensRange).symm
      _ = (fY.fromNormalization ≫ r) ⁻¹ᵁ U.ι.opensRange := by
          rw [Stacks.AlgebraicGeometry.Scheme.Hom.normalizationMap_fromNormalization]
      _ = fY.fromNormalization ⁻¹ᵁ (r ⁻¹ᵁ U.ι.opensRange) :=
          Scheme.Hom.comp_preimage fY.fromNormalization r U.ι.opensRange
      _ = fY.fromNormalization ⁻¹ᵁ V.ι.opensRange := by
          simp [V, Scheme.Opens.opensRange_ι]
  haveI : IsIso m' := hm'Iso
  let jcomp : φV.toScheme ≅ φU.toScheme := eYV.symm ≪≫ asIso m' ≪≫ eYU
  have hjfac : jcomp.hom ≫ φU.ι = φV.ι ≫ m := by
    have h := hcompat
    rw [← heYV, ← heYU] at h
    calc jcomp.hom ≫ φU.ι
        = (eYV.inv ≫ m' ≫ eYU.hom) ≫ φU.ι := by
            simp [jcomp, Iso.symm_hom, Category.assoc]
      _ = eYV.inv ≫ (m' ≫ (eYU.hom ≫ φU.ι)) := by simp [Category.assoc]
      _ = eYV.inv ≫ ((eYV.hom ≫ φV.ι) ≫ m) := by rw [h]
      _ = (eYV.inv ≫ eYV.hom) ≫ (φV.ι ≫ m) := by simp [Category.assoc]
      _ = φV.ι ≫ m := by rw [eYV.inv_hom_id, Category.id_comp]
  have hm_restrict_iso : IsIso (morphismRestrict m φU) := by
    have hpre : m ⁻¹ᵁ φU = φV.ι.opensRange := by
      rw [Scheme.Opens.opensRange_ι]
      exact hpre_mφ
    exact Stacks.AlgebraicGeometry.Scheme.isIso_morphismRestrict_of_opensRange
      m φU φV.ι jcomp hpre hjfac.symm
  have htoGenY : fY.toNormalization ((default : Spec (C.left.residueField y))) =
      genericPoint (fY).normalization := by
    haveI : IrreducibleSpace (Spec (C.left.residueField y)) := inferInstance
    have hrange : Set.range (⇑fY.toNormalization) =
        {fY.toNormalization ((default : Spec (C.left.residueField y)))} := by
      ext z
      constructor
      · rintro ⟨w, rfl⟩
        rw [Set.mem_singleton_iff]
        congr 1
        exact Subsingleton.elim w _
      · intro hz
        rw [Set.mem_singleton_iff] at hz
        subst z
        exact ⟨_, rfl⟩
    have hd : IsGenericPoint
        (fY.toNormalization (default : Spec (C.left.residueField y))) Set.univ := by
      change closure ({fY.toNormalization (default : Spec (C.left.residueField y))} :
        Set (fY).normalization) = Set.univ
      rw [← hrange]
      exact fY.toNormalization.denseRange.closure_range
    exact hd.eq (genericPoint_spec _)
  have htoGenY' : fY'.toNormalization ((default : Spec (C'.left.residueField y'))) =
      genericPoint (fY').normalization := by
    haveI : IrreducibleSpace (Spec (C'.left.residueField y')) := inferInstance
    have hrange : Set.range (⇑fY'.toNormalization) =
        {fY'.toNormalization ((default : Spec (C'.left.residueField y')))} := by
      ext z
      constructor
      · rintro ⟨w, rfl⟩
        rw [Set.mem_singleton_iff]
        congr 1
        exact Subsingleton.elim w _
      · intro hz
        rw [Set.mem_singleton_iff] at hz
        subst z
        exact ⟨_, rfl⟩
    have hd : IsGenericPoint
        (fY'.toNormalization (default : Spec (C'.left.residueField y'))) Set.univ := by
      change closure ({fY'.toNormalization (default : Spec (C'.left.residueField y'))} :
        Set (fY').normalization) = Set.univ
      rw [← hrange]
      exact fY'.toNormalization.denseRange.closure_range
    exact hd.eq (genericPoint_spec _)
  have hfromGenY : fY.fromNormalization (genericPoint (fY).normalization) = y := by
    rw [← htoGenY]
    have h := congrArg (fun t => t (default : Spec (C.left.residueField y)))
      (Scheme.Hom.toNormalization_fromNormalization fY)
    rw [Scheme.Hom.comp_apply] at h
    exact h.trans (Scheme.fromSpecResidueField_apply y default)
  have hfromGenY' : fY'.fromNormalization (genericPoint (fY').normalization) = y' := by
    rw [← htoGenY']
    have h := congrArg (fun t => t (default : Spec (C'.left.residueField y')))
      (Scheme.Hom.toNormalization_fromNormalization fY')
    rw [Scheme.Hom.comp_apply] at h
    exact h.trans (Scheme.fromSpecResidueField_apply y' default)
  have hYgen : genericPoint (fY').normalization ∈ φU := by
    change fY'.fromNormalization (genericPoint (fY').normalization) ∈
      (U.ι.opensRange : Set η'.of.obj.curve.total)
    rw [Scheme.Opens.opensRange_ι, hfromGenY']
    exact hy'U
  have hXgen : genericPoint (fY).normalization ∈ φV := by
    change fY.fromNormalization (genericPoint (fY).normalization) ∈
      (V.ι.opensRange : Set η.of.obj.curve.total)
    rw [Scheme.Opens.opensRange_ι, hfromGenY]
    exact hyV
  have hgen_m : m (genericPoint (fY).normalization) =
      genericPoint (fY').normalization := by
    have htop := Stacks.AlgebraicGeometry.Scheme.Hom.toNormalization_normalizationMap
      fY' fY gY r hsq
    calc m (genericPoint (fY).normalization)
        = m (fY.toNormalization ((default : Spec (C.left.residueField y)))) := by
            rw [htoGenY]
      _ = fY'.toNormalization (gY ((default : Spec (C.left.residueField y)))) := by
            simpa using congrArg
              (fun t => t ((default : Spec (C.left.residueField y)))) htop
      _ = fY'.toNormalization ((default : Spec (C'.left.residueField y'))) := by
            congr 1
            exact Subsingleton.elim _ _
      _ = genericPoint (fY').normalization := htoGenY'
  have hbir : Stacks.AlgebraicGeometry.IsBirational m := by
    refine Stacks.AlgebraicGeometry.isBirational_of_isIso_morphismRestrict m φU
      hm_restrict_iso ?_ ?_
    · intro x hx
      have hx_eq : x = genericPoint (fY).normalization := by
        have hset : genericPoints (fY).normalization = {genericPoint (fY).normalization} :=
          genericPoints_eq_singleton
        simpa [hset] using hx
      rw [hx_eq, hgen_m]
      exact hYgen
    · intro z hz
      have hz_eq : z = genericPoint (fY').normalization := by
        have hset : genericPoints (fY').normalization = {genericPoint (fY').normalization} :=
          genericPoints_eq_singleton
        simpa [hset] using hz
      rw [hz_eq]
      exact hYgen
  obtain ⟨ψy, hψy_raw⟩ := hNormIso W
  obtain ⟨ψy', hψy'_raw⟩ := hNormIso' W'
  have hψy : ψy.hom ≫ (i W).left = fY.fromNormalization := hψy_raw
  have hψy' : ψy'.hom ≫ (i' W').left = fY'.fromNormalization := hψy'_raw
  let baseY : (fY).normalization ⟶ Spec (.of ℂ) := fY.fromNormalization ≫ C.hom
  let baseY' : (fY').normalization ⟶ Spec (.of ℂ) := fY'.fromNormalization ≫ C'.hom
  have hbaseY : ψy.hom ≫ (D W).hom = baseY := by
    calc ψy.hom ≫ (D W).hom
        = ψy.hom ≫ ((i W).left ≫ C.hom) := rfl
      _ = (ψy.hom ≫ (i W).left) ≫ C.hom := (Category.assoc _ _ _).symm
      _ = fY.fromNormalization ≫ C.hom := by rw [hψy]
  have hbaseY' : ψy'.hom ≫ (D' W').hom = baseY' := by
    calc ψy'.hom ≫ (D' W').hom
        = ψy'.hom ≫ ((i' W').left ≫ C'.hom) := rfl
      _ = (ψy'.hom ≫ (i' W').left) ≫ C'.hom := (Category.assoc _ _ _).symm
      _ = fY'.fromNormalization ≫ C'.hom := by rw [hψy']
  haveI hpropDW : IsProper (D W).hom := inferInstance
  haveI hpropDW' : IsProper (D' W').hom := inferInstance
  have hproperBaseY : IsProper baseY := by
    rw [← hbaseY]
    infer_instance
  have hproperBaseY' : IsProper baseY' := by
    rw [← hbaseY']
    infer_instance
  have hmbase : m ≫ baseY' = baseY := by
    calc m ≫ (fY'.fromNormalization ≫ C'.hom)
        = (m ≫ fY'.fromNormalization) ≫ C'.hom := (Category.assoc _ _ _).symm
      _ = (fY.fromNormalization ≫ r) ≫ C'.hom := by
          rw [Stacks.AlgebraicGeometry.Scheme.Hom.normalizationMap_fromNormalization]
      _ = fY.fromNormalization ≫ (r ≫ C'.hom) := Category.assoc _ _ _
      _ = fY.fromNormalization ≫ C.hom := by
          rw [show r ≫ C'.hom = C.hom from hr]
  haveI : IsProper (m ≫ baseY') := by
    rw [hmbase]
    exact hproperBaseY
  haveI : IsSeparated baseY' := inferInstance
  have hproper_m : IsProper m := IsProper.of_comp m baseY'
  haveI hOpenCompD : IsOpenImmersion (N'.irreducibleComponentι W'.1 W'.2) :=
    component_inclusion_open ℂ C'.left η'.of.obj.curve.toBase W'.1 W'.2
  haveI : IsLocallyNoetherian N' := inferInstance
  haveI : IsLocallyNoetherian (D' W').left :=
    isLocallyNoetherian_of_isOpenImmersion (N'.irreducibleComponentι W'.1 W'.2)
  haveI : IsLocallyNoetherian (fY').normalization :=
    isLocallyNoetherian_of_isOpenImmersion ψy'.hom
  have hdimDW' : topologicalKrullDim (D' W').left = 1 :=
    Stacks.AlgebraicGeometry.topologicalKrullDim_eq_of_smoothOfRelativeDimension
      (D' W').hom 1
  have hdim_base : topologicalKrullDim (fY').normalization =
      topologicalKrullDim (D' W').left :=
    IsHomeomorph.topologicalKrullDim_eq (⇑(Scheme.homeoOfIso ψy'))
      (Scheme.homeoOfIso ψy').isHomeomorph
  have hdimF' : topologicalKrullDim (fY').normalization ≤ 1 := by
    rw [hdim_base, hdimDW']
  haveI : IsIntegral (fY).normalization :=
    Stacks.AlgebraicGeometry.isIntegral_normalization_fromSpecResidueField y
  haveI : IsIntegral (fY').normalization :=
    Stacks.AlgebraicGeometry.isIntegral_normalization_fromSpecResidueField y'
  haveI : Stacks.AlgebraicGeometry.IsNormal (fY').normalization :=
    Stacks.AlgebraicGeometry.isNormal_normalization_fromSpecResidueField y'
  haveI : IsProper m := hproper_m
  haveI : IsFinite m :=
    Stacks.AlgebraicGeometry.isFinite_of_isProper_of_isBirational m hbir hdimF'
  haveI : IsIntegralHom m := inferInstance
  have hmIso : IsIso m :=
    Stacks.AlgebraicGeometry.isIso_of_isIntegralHom_of_isBirational_of_isNormal m hbir
  haveI : IsIso m := hmIso
  let hl : (D W).left ≅ (D' W').left := ψy.symm ≪≫ asIso m ≪≫ ψy'
  have hlw : hl.hom ≫ (D' W').hom = (D W).hom := by
    calc hl.hom ≫ (D' W').hom
        = (ψy.inv ≫ m ≫ ψy'.hom) ≫ (D' W').hom := by
            simp [hl, Iso.symm_hom, Category.assoc]
      _ = ψy.inv ≫ m ≫ (ψy'.hom ≫ (D' W').hom) := by simp [Category.assoc]
      _ = ψy.inv ≫ m ≫ baseY' := by rw [hbaseY']
      _ = ψy.inv ≫ (m ≫ baseY') := by simp [Category.assoc]
      _ = ψy.inv ≫ baseY := by rw [hmbase]
      _ = ψy.inv ≫ (ψy.hom ≫ (D W).hom) := by rw [hbaseY]
      _ = (ψy.inv ≫ ψy.hom) ≫ (D W).hom := (Category.assoc _ _ _).symm
      _ = (D W).hom := by rw [ψy.inv_hom_id, Category.id_comp]
  let jOver : D W ≅ D' W' := Over.isoMk hl hlw
  refine ⟨jOver, ?_⟩
  apply Over.OverMorphism.ext
  change jOver.hom.left ≫ (i' W').left = (i W).left ≫ r
  calc jOver.hom.left ≫ (i' W').left
      = hl.hom ≫ (i' W').left := by simp [jOver]
    _ = (ψy.inv ≫ m ≫ ψy'.hom) ≫ (i' W').left := by
          simp [hl, Iso.symm_hom, Category.assoc]
    _ = ψy.inv ≫ m ≫ (ψy'.hom ≫ (i' W').left) := by simp [Category.assoc]
    _ = ψy.inv ≫ m ≫ fY'.fromNormalization := by rw [hψy']
    _ = ψy.inv ≫ (m ≫ fY'.fromNormalization) := by simp [Category.assoc]
    _ = ψy.inv ≫ (fY.fromNormalization ≫ r) := by
          rw [Stacks.AlgebraicGeometry.Scheme.Hom.normalizationMap_fromNormalization]
    _ = (ψy.inv ≫ fY.fromNormalization) ≫ r := (Category.assoc _ _ _).symm
    _ = (i W).left ≫ r := by
          congr 1
          calc ψy.inv ≫ fY.fromNormalization
              = ψy.inv ≫ (ψy.hom ≫ (i W).left) := by rw [hψy]
            _ = (ψy.inv ≫ ψy.hom) ≫ (i W).left := (Category.assoc _ _ _).symm
            _ = (i W).left := by rw [ψy.inv_hom_id, Category.id_comp]


/-- A normalization component of the first curve that is contracted to the marked point
contributes zero to the integral homology class. -/
theorem markedMapContractedComponentZero
    (Y : Scheme.{0}) (sY : Y ⟶ Spec (.of ℂ)) (n n' : ℕ)
    {η : Stack.MarkedMapObject sY (𝟙 (Spec (.of ℂ))) n}
    {η' : Stack.MarkedMapObject sY (𝟙 (Spec (.of ℂ))) n'}
    (r : η.of.obj.curve.total ⟶ η'.of.obj.curve.total)
    (hr : r ≫ η'.of.obj.curve.toBase = η.of.obj.curve.toBase)
    (hm : r ≫ η'.of.obj.map ≫ pullback.fst sY (𝟙 (Spec (.of ℂ))) =
      η.of.obj.map ≫ pullback.fst sY (𝟙 (Spec (.of ℂ))))
    (p : Spec (.of ℂ) ⟶ η'.of.obj.curve.total)
    (hp : p ≫ η'.of.obj.curve.toBase = 𝟙 (Spec (.of ℂ))) :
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
    let p0 : η'.of.obj.curve.total := p.base (IsLocalRing.closedPoint (CommRingCat.of ℂ))
    (hDdata : ∀ W : irreducibleComponents N,
      SmoothOfRelativeDimension 1 (D W).hom ∧ IsProjective (D W).hom ∧
        ConnectedSpace (D W).left) →
    (hClosedP : IsClosed ({p0} : Set η'.of.obj.curve.total)) →
    ∀ (W : irreducibleComponents N)
      (z : AlgebraicTopology.Singular.IntegralSingularHomology 2 (complexAnalytification.obj (D W))),
      ¬ (r ((i W).left (genericPoint (D W).left)) ≠ p0) →
      IntegralKronecker.integralHomologyMap 2 (complexAnalytification.map f)
        (IntegralKronecker.integralHomologyMap 2 (complexAnalytification.map (i W)) z) = 0 := by
  classical
  intro C C' f f' r_over g insts hqc hqs N hNoeth ν D i p0
    hDdata hClosedP W z hnot
  haveI : IsReduced C.left := insts.2.2.1
  haveI : PrestableFamily η.of.obj.curve.toBase := inferInstance
  haveI : IsNoetherian N := hNoeth
  haveI hIrrD : ∀ W : irreducibleComponents N, IrreducibleSpace (D W).left :=
    fun W => inferInstanceAs (IrreducibleSpace (N.irreducibleComponent W.1 W.2))
  have hr_over_f' : r_over ≫ f' = f := by
    apply Over.OverMorphism.ext
    exact hm
  haveI : SmoothOfRelativeDimension 1 (D W).hom := (hDdata W).1
  have hcompHom : ∀ {A B T : Over (Spec (.of ℂ))} (a : A ⟶ B) (b : B ⟶ T)
      (z : AlgebraicTopology.Singular.IntegralSingularHomology 2 (complexAnalytification.obj A)),
      IntegralKronecker.integralHomologyMap 2 (complexAnalytification.map (a ≫ b)) z =
        IntegralKronecker.integralHomologyMap 2 (complexAnalytification.map b)
          (IntegralKronecker.integralHomologyMap 2 (complexAnalytification.map a) z) := by
    intro A B T a b z
    rw [complexAnalytification.map_comp]
    simp only [IntegralKronecker.integralHomologyMap_def, Functor.map_comp]
    rfl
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
  let gmap : (D W).left ⟶ Spec (.of ℂ) := g0 ≫ Spec.map (CategoryTheory.inv ψp)
  have hg_fac : gmap ≫ p = q := by
    calc gmap ≫ p = g0 ≫ (Spec.map (CategoryTheory.inv ψp) ≫ p) := Category.assoc _ _ _
      _ = g0 ≫ C'.left.fromSpecResidueField p0 := by rw [← hfs]
      _ = q := hg0
  have hq_base : q ≫ C'.hom = (D W).hom := by
    calc q ≫ C'.hom = ((i W).left ≫ r) ≫ C'.hom := rfl
      _ = (i W).left ≫ (r ≫ C'.hom) := Category.assoc _ _ _
      _ = (i W).left ≫ C.hom := by rw [show r ≫ C'.hom = C.hom from hr]
      _ = (D W).hom := rfl
  have hg_eq : gmap = (D W).hom := by
    calc gmap = gmap ≫ 𝟙 (Spec (.of ℂ)) := (Category.comp_id _).symm
      _ = gmap ≫ (p ≫ C'.hom) := by
          rw [show p ≫ C'.hom = 𝟙 (Spec (.of ℂ)) from hp]
      _ = (gmap ≫ p) ≫ C'.hom := (Category.assoc _ _ _).symm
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
      (complexAnalytification.map (i W ≫ f)) (z) = 0 := by
    rw [hfac_if, hcompHom toTerm b (z), hb_apply]
  change IntegralKronecker.integralHomologyMap 2 (complexAnalytification.map f)
    (IntegralKronecker.integralHomologyMap 2 (complexAnalytification.map (i W)) (z)) = 0
  rw [← hcompHom (i W) f (z)]
  exact hmap_if_zero

