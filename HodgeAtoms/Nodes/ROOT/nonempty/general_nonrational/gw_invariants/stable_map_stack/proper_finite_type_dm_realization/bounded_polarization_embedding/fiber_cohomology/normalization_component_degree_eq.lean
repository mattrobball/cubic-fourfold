module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.Curves.StableMaps.Stable.Basic
public import TauCeti.AlgebraicGeometry.Curves.StableMaps.Stable.Descent
public import TauCeti.AlgebraicGeometry.Curves.StableMaps.Contracted.Basic
public import Mathlib.AlgebraicGeometry.Normalization
public import TauCeti.AlgebraicGeometry.Curves.StableMaps.Degree
public import TauCeti.AlgebraicGeometry.LineBundle.Degree
import HodgeAtoms.Nodes.def.stack_layer.is_stable_map.normalization_point_finite
import StacksFrontier.AlgebraicGeometry.Morphisms.Normalization.ResidueField
import TauCeti.AlgebraicGeometry.Curves.Degree.Pullback
import TauCeti.AlgebraicGeometry.Curves.Normalization
import HodgeAtoms.Nodes.def.stack_layer.is_stable_map.component_normalization_h1_zero.component_generic_normalization_modification
import StacksFrontier.AlgebraicGeometry.Spaces.ReducedClosedSubspace
import StacksFrontier.AlgebraicGeometry.Groupoids.OverField.Morphisms.Restriction

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry

universe u

namespace HodgeAtoms

/-- The Euler-characteristic degree of the pullback of `H` to the normalization of an
irreducible component `v` of a prestable family equals the component degree of the prestable
map on `v`: the normalization map factors through the reduced component subscheme as a finite
modification, and Euler degree is invariant under finite modifications. -/
@[blueprint "normalization_component_degree_eq"]
theorem normalization_eulerDegree_eq_componentDegree
    {K : Type u} [Field K] {Y : Scheme.{u}} [Y.Over (Spec (.of K))] {n : ℕ}
    (P : PointedPrestableFamily (Spec (.of K)) n) (f : P.total ⟶ Y)
    (hf : f ≫ (Y ↘ Spec (.of K)) = P.toBase) (H : InvertibleSheaf Y)
    (v : Set P.total) (hv : v ∈ irreducibleComponents P.total) :
    let g := P.total.fromSpecResidueField hv.1.genericPoint
    let ν := g.fromNormalization
    letI : g.normalization.Over (Spec (.of K)) := ⟨ν ≫ P.toBase⟩
    InvertibleSheaf.eulerDegree K ((InvertibleSheaf.pullback (ν ≫ f)).obj H)
      = (⟨P, f, hf⟩ : PrestableMap (Y ↘ Spec (.of K)) n).componentDegree K
          ⟨v, isClosed_of_mem_irreducibleComponents v hv⟩ (LineBundleClass.mk H) := by
  classical
  dsimp only
  let η := hv.1.genericPoint
  let g := P.total.fromSpecResidueField η
  let ν := g.fromNormalization
  letI : g.normalization.Over (Spec (.of K)) := ⟨ν ≫ P.toBase⟩
  let F : PrestableMap (Y ↘ Spec (.of K)) n := ⟨P, f, hf⟩
  let E : TopologicalSpace.Closeds P.total :=
    ⟨v, isClosed_of_mem_irreducibleComponents v hv⟩
  have hηgen : IsGenericPoint η v :=
    hv.1.isGenericPoint_genericPoint (isClosed_of_mem_irreducibleComponents v hv)
  let C' : TopologicalSpace.Closeds P.total := TopologicalSpace.Closeds.closure {η}
  have hC'E : C' = E := TopologicalSpace.Closeds.ext hηgen
  let CE := (Scheme.IdealSheafData.vanishingIdeal C').subscheme
  let ιE : CE ⟶ P.total := (Scheme.IdealSheafData.vanishingIdeal C').subschemeι
  have hRange : Set.range ιE = v := by
    have h1 : Set.range ιE = (C' : Set P.total) := by
      rw [Scheme.IdealSheafData.range_subschemeι,
        Scheme.IdealSheafData.coe_support_vanishingIdeal]
    rw [hC'E] at h1
    exact h1
  have hIrrCE : IrreducibleSpace CE := by
    have hsub : IsIrreducible (Set.range ιE) := by
      rw [hRange]; exact hv.1
    have hEquiv : CE ≃ₜ Set.range ιE := ιE.isClosedEmbedding.isEmbedding.toHomeomorph
    have : IrreducibleSpace (Set.range ιE) := Subtype.irreducibleSpace hsub
    exact hEquiv.irreducibleSpace_iff.mpr inferInstance
  haveI : AlgebraicGeometry.IsIntegral CE := isIntegral_of_irreducibleSpace_of_isReduced CE
  have hProperCE : IsProper (CE ↘ Spec (.of K)) := by
    have hCEover : (CE ↘ Spec (.of K)) = ιE ≫ (P.total ↘ Spec (.of K)) := rfl
    rw [hCEover]
    infer_instance
  haveI : IsProper (CE ↘ Spec (.of K)) := hProperCE
  have hDimCE : topologicalKrullDim CE = 1 := by
    have hEquiv : CE ≃ₜ (v : Set P.total) :=
      ιE.isClosedEmbedding.isEmbedding.toHomeomorph.trans (Homeomorph.setCongr hRange)
    rw [hEquiv.isHomeomorph.topologicalKrullDim_eq]
    have hpure : TauCeti.IsPureDimensional 1 P.total :=
      ((TauCeti.AlgebraicGeometry.pureRelativeDimension_iff_of_field P.toBase).mp
        (TauCeti.AlgebraicGeometry.PureRelativeDimension.of_syntomicOfRelativeDimension
          P.toBase)).2
    exact TauCeti.isPureDimensional_iff.mp hpure v hv
  haveI : CE.IsCurveOver K := Scheme.isCurveOver_iff.mpr ⟨inferInstance, hProperCE, hDimCE⟩
  haveI : CompactSpace CE := QuasiCompact.compactSpace_of_compactSpace (CE ↘ Spec (.of K))
  haveI : RelativeDimensionLE 1 (CE ↘ Spec (.of K)) :=
    ⟨fun y => by
      have h := (Scheme.Hom.fiberHomeo (CE ↘ Spec (.of K)) y).isHomeomorph.topologicalKrullDim_eq
      rw [h]
      exact le_trans (Topology.IsInducing.topologicalKrullDim_le Topology.IsInducing.subtypeVal)
        (Scheme.IsCurveOver.topologicalKrullDim_eq_one (X := CE) K).le⟩
  let νE : g.normalization ⟶ CE := Stacks.AlgebraicGeometry.Scheme.residueFieldNormalizationToPointClosure P.total η
  have hfac : νE ≫ ιE = ν :=
    Stacks.AlgebraicGeometry.Scheme.residueFieldNormalizationToPointClosure_subschemeι P.total η
  have hνover : ν.IsOver (Spec (.of K)) := ⟨by
    have htot : (P.total ↘ Spec (.of K)) = P.toBase := rfl
    rw [htot]; exact rfl⟩
  have hfinν : IsFinite ν :=
    HodgeAtoms.isFinite_fromNormalization_fromSpecResidueField K P.toBase η
  haveI : IsFinite νE := Stacks.AlgebraicGeometry.Scheme.isFinite_residueFieldNormalizationToPointClosure η hfinν
  haveI : IsModification νE := by
    haveI : IsLocallyNoetherian P.total := LocallyOfFiniteType.isLocallyNoetherian P.toBase
    haveI : CompactSpace P.total := QuasiCompact.compactSpace_of_compactSpace P.toBase
    haveI : AlgebraicGeometry.IsNoetherian P.total := ⟨⟩
    obtain ⟨νp, hCcurve, -, -, hmodp, -, hfacp⟩ :=
      HodgeAtoms.component_generic_normalization_is_modification K P.toBase hv
    haveI : AlgebraicGeometry.IsIntegral (P.total.irreducibleComponent v hv) := hCcurve.toIsIntegral
    haveI : AlgebraicGeometry.IsReduced (P.total.irreducibleComponentIdeal v hv).subscheme := by
      show AlgebraicGeometry.IsReduced (P.total.irreducibleComponent v hv)
      infer_instance
    have hsupp : (Scheme.IdealSheafData.vanishingIdeal C').support
        = (P.total.irreducibleComponentIdeal v hv).support := by
      apply TopologicalSpace.Closeds.ext
      rw [Scheme.IdealSheafData.coe_support_vanishingIdeal]
      exact congrArg (fun Z : TopologicalSpace.Closeds P.total => (Z : Set P.total)) hC'E
    have hIdeal : Scheme.IdealSheafData.vanishingIdeal C'
        = P.total.irreducibleComponentIdeal v hv :=
      Stacks.AlgebraicGeometry.Scheme.IdealSheafData.eq_of_isReduced_subscheme_of_support_eq _ _ inferInstance
        inferInstance hsupp
    have hCEeq : P.total.irreducibleComponent v hv
        = (Scheme.IdealSheafData.vanishingIdeal C').subscheme :=
      congrArg Scheme.IdealSheafData.subscheme hIdeal.symm
    have hνpE : νE = νp ≫ eqToHom hCEeq := by
      refine (cancel_mono ιE).mp ?_
      have heq : eqToHom hCEeq ≫ ιE = P.total.irreducibleComponentι v hv :=
        Stacks.AlgebraicGeometry.Scheme.eqToHom_comp_subschemeι hIdeal.symm
      rw [hfac, Category.assoc, heq]
      exact hfacp.symm
    rw [hνpE]
    obtain ⟨U, hUd, hpre, hiso⟩ := hmodp.exists_isIso_morphismRestrict
    haveI : IsProper νp := hmodp.toIsProper
    have heqU : eqToHom hCEeq ⁻¹ᵁ (eqToHom hCEeq.symm ⁻¹ᵁ U) = U := by
      rw [← Scheme.Hom.comp_preimage]
      simp
    refine { toIsProper := inferInstance,
             exists_isIso_morphismRestrict := ⟨eqToHom hCEeq.symm ⁻¹ᵁ U, ?_, ?_, ?_⟩ }
    · set hh := (Stacks.AlgebraicGeometry.isHomeomorph_base_eqToHom hCEeq.symm).homeomorph with hhdef
      have hset : (↑(eqToHom hCEeq.symm ⁻¹ᵁ U) : Set _) = hh ⁻¹' (U : Set _) := by
        ext x
        simp [hhdef, IsHomeomorph.homeomorph_apply]
      rw [hset, dense_iff_closure_eq, ← hh.preimage_closure, hUd.closure_eq]
      exact Set.preimage_univ
    · have heqpre : (νp ≫ eqToHom hCEeq) ⁻¹ᵁ (eqToHom hCEeq.symm ⁻¹ᵁ U) = νp ⁻¹ᵁ U := by
        rw [Scheme.Hom.comp_preimage, heqU]
      rw [heqpre]
      exact hpre
    · have hIso' : IsIso (νp ∣_ (eqToHom hCEeq ⁻¹ᵁ (eqToHom hCEeq.symm ⁻¹ᵁ U))) := by
        rw [heqU]
        exact hiso
      haveI : IsIso (νp ∣_ (eqToHom hCEeq ⁻¹ᵁ (eqToHom hCEeq.symm ⁻¹ᵁ U))) := hIso'
      rw [morphismRestrict_comp]
      exact IsIso.comp_isIso' hIso' inferInstance
  haveI : νE.IsOver (Spec (.of K)) := ⟨by
    have h1 : (CE ↘ Spec (.of K)) = ιE ≫ (P.total ↘ Spec (.of K)) := rfl
    rw [h1, ← Category.assoc, hfac]
    exact hνover.comp_over⟩
  haveI : g.normalization.IsCurveOver K := Scheme.IsCurveOver.of_isModification K νE
  have key : InvertibleSheaf.eulerDegree K ((InvertibleSheaf.pullback (ν ≫ f)).obj H)
      = F.componentDegree K C' (LineBundleClass.mk H) := by
    have hFmap : F.map = f := rfl
    rw [PrestableMap.componentDegree_def, LineBundleClass.intersectionNumber_def, hFmap]
    rw [← LineBundleClass.eulerDegree_mk K ((InvertibleSheaf.pullback (ν ≫ f)).obj H),
      ← LineBundleClass.pullback_mk,
      show ν ≫ f = νE ≫ (ιE ≫ f) from by rw [← Category.assoc, hfac],
      ← LineBundleClass.pullback_comp]
    exact LineBundleClass.eulerDegree_pullback_of_isModification K νE _
  rw [hC'E] at key
  exact key

end HodgeAtoms
