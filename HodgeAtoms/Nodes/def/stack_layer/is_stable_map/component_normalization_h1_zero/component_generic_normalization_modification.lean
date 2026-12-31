module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.Curves.Prestable
public import TauCeti.AlgebraicGeometry.Curves.Normalization
public import Mathlib.AlgebraicGeometry.IdealSheaf.IrreducibleComponent
public import Mathlib.AlgebraicGeometry.Normalization
import TauCeti.AlgebraicGeometry.Curves.Node.Reduced
import TauCeti.AlgebraicGeometry.Morphisms.PureRelativeDimension
import TauCeti.AlgebraicGeometry.Morphisms.Syntomic.PureRelativeDimension
import TauCeti.AlgebraicGeometry.Morphisms.Modification.Composition
import TauCeti.AlgebraicGeometry.Normalization.Integral
import TauCeti.AlgebraicGeometry.Normalization.Basic
import StacksFrontier.AlgebraicGeometry.ComponentDegreeReduction.IrreducibleComponentStalk
import StacksFrontier.AlgebraicGeometry.SchemeTheoreticImage.Reduced
import StacksFrontier.AlgebraicGeometry.Morphisms.Birational.GenericPoint
import StacksFrontier.AlgebraicGeometry.Morphisms.Birational.GenericResidueField
import StacksFrontier.Topology.Irreducible.DisjointComponentLocus

public section

open CategoryTheory AlgebraicGeometry
open TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry

namespace HodgeAtoms

universe u

/-- The generic-point normalization of a component of a Noetherian prestable curve is a finite
modification of that component, and both schemes are proper integral curves over the field. -/
@[blueprint "stable_map_component_generic_normalization_modification"]
theorem component_generic_normalization_is_modification
    (K : Type u) [Field K] {X : Scheme.{u}} (p : X ⟶ Spec (.of K))
    [PrestableFamily p] [AlgebraicGeometry.IsNoetherian X] {E : Set X}
    (hE : E ∈ irreducibleComponents X) :
    let C := X.irreducibleComponent E hE
    letI : C.Over (Spec (.of K)) := ⟨X.irreducibleComponentι E hE ≫ p⟩
    let f := X.fromSpecResidueField hE.1.genericPoint
    letI : QuasiCompact f := by infer_instance
    letI : QuasiSeparated f := by infer_instance
    let N := f.normalization
    letI : N.Over (Spec (.of K)) := ⟨f.fromNormalization ≫ p⟩
    ∃ ν : N ⟶ C,
      Scheme.IsCurveOver (X := C) K ∧
      Scheme.IsCurveOver (X := N) K ∧
      IsFinite ν ∧ IsModification ν ∧ ν.IsOver (Spec (.of K)) ∧
      ν ≫ X.irreducibleComponentι E hE = f.fromNormalization := by
  set η : X := hE.1.genericPoint with hηdef
  set C := X.irreducibleComponent E hE with hCdef
  letI : C.Over (Spec (.of K)) := ⟨X.irreducibleComponentι E hE ≫ p⟩
  letI : (X.fromSpecResidueField η).normalization.Over (Spec (.of K)) :=
    ⟨(X.fromSpecResidueField η).fromNormalization ≫ p⟩
  haveI : QuasiCompact (X.fromSpecResidueField η) := inferInstanceAs
    (QuasiCompact (X.fromSpecResidueField hE.1.genericPoint))
  haveI : QuasiSeparated (X.fromSpecResidueField η) := inferInstanceAs
    (QuasiSeparated (X.fromSpecResidueField hE.1.genericPoint))
  -- `X` is reduced: a nodal curve over a field.
  haveI : AlgebraicGeometry.IsReduced X :=
    (PrestableFamily.atWorstNodalOfRelativeDimensionOne (f := p)).isReduced
  -- `C` is reduced: it is the scheme-theoretic image of the component open.
  haveI : AlgebraicGeometry.IsReduced C := by
    show AlgebraicGeometry.IsReduced (X.irreducibleComponentIdeal E hE).subscheme
    rw [Scheme.irreducibleComponentIdeal_def]
    exact Stacks.AlgebraicGeometry.Scheme.Hom.isReduced_image _
  haveI : AlgebraicGeometry.IsIntegral C := isIntegral_of_irreducibleSpace_of_isReduced C
  -- `C` is proper over `K`.
  haveI : IsProper (C ↘ Spec (.of K)) := by
    show IsProper (X.irreducibleComponentι E hE ≫ p)
    infer_instance
  -- `X` is pure one-dimensional, hence so is `E`, hence so is `C`.
  have hpure : TauCeti.IsPureDimensional 1 X := by
    have h1 : PureRelativeDimension 1 p := inferInstance
    exact ((pureRelativeDimension_iff_of_field p).mp h1).2
  have hdimE : topologicalKrullDim E = 1 :=
    TauCeti.isPureDimensional_iff.mp hpure E hE
  have hrange : Set.range (X.irreducibleComponentι E hE) = E := by
    have h := Stacks.AlgebraicGeometry.range_irreducibleComponentι X E hE
    simpa using h
  have hemb : Topology.IsEmbedding (X.irreducibleComponentι E hE) :=
    (IsClosedImmersion.isClosedEmbedding _).isEmbedding
  have hdimC : topologicalKrullDim C = 1 := by
    have h2 := hemb.topologicalKrullDim_preimage E
    have hpre : (X.irreducibleComponentι E hE) ⁻¹' E = Set.univ := by
      apply Set.eq_univ_of_forall
      intro c
      have hc : X.irreducibleComponentι E hE c ∈ Set.range (X.irreducibleComponentι E hE) :=
        ⟨c, rfl⟩
      rwa [hrange] at hc
    rw [hpre, hrange, Set.inter_self] at h2
    have h3 : topologicalKrullDim C = topologicalKrullDim (Set.univ : Set C) :=
      (Homeomorph.Set.univ C).isHomeomorph.topologicalKrullDim_eq.symm
    rw [h3, h2, hdimE]
  haveI : C.IsCurveOver K :=
    Scheme.isCurveOver_iff.mpr ⟨inferInstance, inferInstance, hdimC⟩
  -- The generic point `η` of `E` lies on no other component, so its stalk in `X`
  -- agrees with its stalk in `C`.
  have hηgen : IsGenericPoint η E :=
    hE.1.isGenericPoint_genericPoint (isClosed_of_mem_irreducibleComponents E hE)
  have hηopen : η ∈ X.irreducibleComponentOpen E := by
    show η ∈ (⋃₀ (irreducibleComponents X \ {E}))ᶜ
    rw [Set.mem_compl_iff, Set.mem_sUnion]
    rintro ⟨W, hW, hηW⟩
    exact hW.2 (Set.mem_singleton_iff.mpr
      (Stacks.Topology.Irreducible.eq_of_isGenericPoint_mem hE hW.1 hηgen hηW).symm)
  obtain ⟨z, hzη, hzstalk⟩ :=
    Stacks.AlgebraicGeometry.exists_bijective_stalkMap_irreducibleComponentι X E hE η hηopen
  have hzgen : IsGenericPoint z Set.univ := by
    rw [isGenericPoint_iff_specializes]
    intro c
    simp only [Set.mem_univ, iff_true]
    have hmem : X.irreducibleComponentι E hE c ∈ E := by
      have hc : X.irreducibleComponentι E hE c ∈
          Set.range (X.irreducibleComponentι E hE) := ⟨c, rfl⟩
      rwa [hrange] at hc
    have h1 : η ⤳ X.irreducibleComponentι E hE c := hηgen.specializes hmem
    rw [← hzη] at h1
    exact hemb.isInducing.specializes_iff.mp h1
  have hz_eq : z = genericPoint C := hzgen.eq (genericPoint_spec C)
  subst hz_eq
  haveI : IsIso ((X.irreducibleComponentι E hE).stalkMap (genericPoint C)) :=
    (ConcreteCategory.isIso_iff_bijective _).mpr hzstalk
  haveI : IsIso ((X.irreducibleComponentι E hE).residueFieldMap (genericPoint C)) :=
    Stacks.AlgebraicGeometry.isIso_residueFieldMap_of_isIso_stalkMap _ _
  -- The source identification `Spec κ(η) ≅ Spec 𝒪_{C,η_C}`.
  set φ : Spec (X.residueField η) ⟶ Spec (C.presheaf.stalk (genericPoint C)) :=
    Spec.map ((Stacks.AlgebraicGeometry.genericStalkResidueFieldIso C).hom ≫
      inv ((X.irreducibleComponentι E hE).residueFieldMap (genericPoint C)) ≫
        (X.residueFieldCongr hzη).hom) with hφdef
  haveI : IsIso φ := by
    rw [hφdef]
    infer_instance
  have hring : (X.irreducibleComponentι E hE).stalkMap (genericPoint C) ≫
        ((Stacks.AlgebraicGeometry.genericStalkResidueFieldIso C).hom ≫
          inv ((X.irreducibleComponentι E hE).residueFieldMap (genericPoint C)) ≫
            (X.residueFieldCongr hzη).hom) =
      X.residue (X.irreducibleComponentι E hE (genericPoint C)) ≫
        (X.residueFieldCongr hzη).hom := by
    rw [Stacks.AlgebraicGeometry.genericStalkResidueFieldIso_hom, ← Category.assoc, ← Category.assoc,
      ← Scheme.residue_residueFieldMap]
    simp [Category.assoc]
  have hφeq : φ ≫ (C.fromSpecStalk (genericPoint C) ≫ X.irreducibleComponentι E hE) =
      X.fromSpecResidueField η := by
    rw [← Scheme.SpecMap_stalkMap_fromSpecStalk, ← Category.assoc, hφdef,
      ← Spec.map_comp, hring, Spec.map_comp, Category.assoc]
    change Spec.map (X.residueFieldCongr hzη).hom ≫
        X.fromSpecResidueField (X.irreducibleComponentι E hE (genericPoint C)) =
      X.fromSpecResidueField η
    simp
  -- Compare the two normalizations: over the source iso `φ`, then over the
  -- closed immersion `C ↪ X`.
  haveI : QuasiCompact (C.fromSpecStalk (genericPoint C)) := inferInstance
  haveI : QuasiSeparated (C.fromSpecStalk (genericPoint C)) := inferInstance
  haveI : LocallyOfFiniteType (C ↘ Spec (.of K)) := by
    show LocallyOfFiniteType (X.irreducibleComponentι E hE ≫ p)
    infer_instance
  haveI : IsFinite (C.fromSpecStalk (genericPoint C)).fromNormalization :=
    isFinite_fromNormalization_fromSpecStalk_genericPoint_of_locallyOfFiniteType
      (C ↘ Spec (.of K))
  set ψ := (X.fromSpecResidueField η).normalizationMap
    (C.fromSpecStalk (genericPoint C) ≫ X.irreducibleComponentι E hE) φ hφeq with hψdef
  set ψinv := (C.fromSpecStalk (genericPoint C) ≫ X.irreducibleComponentι E hE).normalizationMap
    (X.fromSpecResidueField η) (inv φ) (by
      rw [← hφeq]
      simp) with hψinvdef
  haveI : IsIso ψ := ⟨ψinv, by
    rw [hψdef, hψinvdef, AlgebraicGeometry.Scheme.Hom.normalizationMap_comp]
    simp, by
    rw [hψdef, hψinvdef, AlgebraicGeometry.Scheme.Hom.normalizationMap_comp]
    simp⟩
  set ν0 := ψ ≫ ((C.fromSpecStalk (genericPoint C)).normalizationCompIntegralIso
    (X.irreducibleComponentι E hE)).inv with hν0def
  haveI : IsIso ν0 := by
    rw [hν0def]
    infer_instance
  set ν := ν0 ≫ (C.fromSpecStalk (genericPoint C)).fromNormalization with hνdef
  haveI : IsFinite ν := by
    rw [hνdef]
    infer_instance
  haveI : IsModification ν := by
    rw [hνdef]
    infer_instance
  have hcomp : ((C.fromSpecStalk (genericPoint C)).normalizationCompIntegralIso
        (X.irreducibleComponentι E hE)).inv ≫
      ((C.fromSpecStalk (genericPoint C)).fromNormalization ≫
        X.irreducibleComponentι E hE) =
      (C.fromSpecStalk (genericPoint C) ≫ X.irreducibleComponentι E hE).fromNormalization := by
    rw [← Scheme.Hom.normalizationCompIntegralHom_fromNormalization,
      ← Scheme.Hom.normalizationCompIntegralIso_hom]
    simp
  have hνproj : ν ≫ X.irreducibleComponentι E hE =
      (X.fromSpecResidueField η).fromNormalization := by
    calc ν ≫ X.irreducibleComponentι E hE
        = ψ ≫ (C.fromSpecStalk (genericPoint C) ≫
            X.irreducibleComponentι E hE).fromNormalization := by
          rw [hνdef, hν0def, Category.assoc, Category.assoc, hcomp]
      _ = (X.fromSpecResidueField η).fromNormalization := by
          rw [hψdef]
          exact Scheme.Hom.normalizationMap_fromNormalization _ _ φ hφeq
  haveI : ν.IsOver (Spec (.of K)) := ⟨by
    show ν ≫ (X.irreducibleComponentι E hE ≫ p) =
      (X.fromSpecResidueField η).fromNormalization ≫ p
    rw [← Category.assoc, hνproj]⟩
  haveI : (X.fromSpecResidueField η).normalization.IsCurveOver K :=
    Scheme.IsCurveOver.of_isModification K ν
  refine ⟨ν, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, ?_⟩
  exact hνproj

end HodgeAtoms
