module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».concept.polarized_degree
public import HodgeAtoms.Nodes.«def».concept.stable_map_polarization.data_leaf1
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.smooth_projective_grothendieck_projective_compatibility
public import Other.AlgebraicGeometry.SmoothProjectiveVariety
public import Mathlib.Topology.AlexandrovDiscrete
public import TauCeti.AlgebraicGeometry.LineBundle.Pullback
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.low_dimensional_property.surface_hodge_rank.ample_class_embedding_degree.positive_degree.standard_projective_o1_ample
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.low_dimensional_property.surface_hodge_rank.ample_class_embedding_degree.positive_degree.integral_hyperplane_section
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.low_dimensional_property.surface_hodge_rank.ample_class_embedding_degree.positive_degree.cartier_section_degree
import TauCeti.AlgebraicGeometry.Curves.Degree.Ample
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.RelativeDimension
import TauCeti.AlgebraicGeometry.IdealSheaf.Over
import TauCeti.Topology.KrullDimension.Irreducible
public section
open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
namespace HodgeAtoms

@[blueprint "ROOT.nonempty.general_nonrational.low_dimensional_property.surface_hodge_rank.ample_class.embedding_degree.positive_degree"]
theorem ampleEmbeddingDegree_positive
    (S : SmoothProjectiveComplexVariety)
    (hd : TopologicalSpace.dim S.scheme = 2)
    (N : ℕ)
    (i : S.over ⟶ (standardProjectiveO1 N).1)
    (hI : IsClosedImmersion i.left) :
    letI : SmoothOfRelativeDimension 2 S.over.hom := by
      have h : SmoothOfRelativeDimension (TopologicalSpace.dim S.scheme) S.structureMap := inferInstance
      rwa [hd] at h
    letI : S.scheme.Over (Spec (.of ℂ)) := CategoryTheory.OverClass.ofHom S.structureMap
    letI : IsGrothendieckProjective (S.scheme ↘ Spec ↧ℂ) :=
      Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.smoothProjectiveComplexVariety_isGrothendieckProjective S
    ∃ (deg : ℤ), 0 < deg ∧
      IsPolarizedDegree ℂ S.scheme
        ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback i.left).obj
          (standardProjectiveO1 N).2) 2 deg := by
  letI : SmoothOfRelativeDimension 2 S.structureMap := by
    have h : SmoothOfRelativeDimension (TopologicalSpace.dim S.scheme) S.structureMap := inferInstance
    rwa [hd] at h
  letI : S.scheme.Over (Spec (.of ℂ)) := CategoryTheory.OverClass.ofHom S.structureMap
  letI : IsGrothendieckProjective (S.scheme ↘ Spec ↧ℂ) :=
    Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.smoothProjectiveComplexVariety_isGrothendieckProjective S
  letI : IsProjective (S.scheme ↘ Spec (.of ℂ)) := S.projective
  letI : IsClosedImmersion i.left := hI
  let L := (InvertibleSheaf.pullback i.left).obj (standardProjectiveO1 N).2
  obtain ⟨I, hCartier, hIntegral, hdimC, hClass⟩ := surfaceIntegralHyperplaneSection S hd N i hI
  letI : AlgebraicGeometry.IsIntegral I.subscheme := hIntegral
  letI : IsProper (I.subscheme ↘ Spec (.of ℂ)) := by
    rw [I.over_eq_subschemeι_comp]
    infer_instance
  letI : RelativeDimensionLE 1 (I.subscheme ↘ Spec (.of ℂ)) :=
    (relativeDimensionLE_iff_of_field _).mpr (by exact_mod_cast hdimC.le)
  letI : Nontrivial I.subscheme := by
    apply not_subsingleton_iff_nontrivial.mp
    intro hs
    have hzero := TauCeti.topologicalKrullDim_eq_zero_iff_subsingleton.mpr hs
    rw [hdimC] at hzero
    exact one_ne_zero hzero
  have hL : (LineBundleClass.mk L).IsAmple := by
    simpa only [L, LineBundleClass.pullback_mk] using!
      (standardProjectiveO1_isAmple N).pullback i.left
  have hdimS : topologicalKrullDim S.scheme = 2 :=
    TauCeti.AlgebraicGeometry.topologicalKrullDim_eq_of_smoothOfRelativeDimension S.structureMap
  exact ⟨_, (hL.pullback I.subschemeι).eulerDegree_pos ℂ,
    polarizedSurfaceDegreeFromCartierSection S.scheme hdimS L I hCartier hdimC hClass⟩

end HodgeAtoms
