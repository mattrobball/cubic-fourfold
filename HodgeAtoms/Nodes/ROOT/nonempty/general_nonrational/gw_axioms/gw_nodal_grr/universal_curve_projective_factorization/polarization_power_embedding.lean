module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeConjecture.Definitions.AlgebraicGeometry.ProjectiveSpace
public import HodgeAtoms.Nodes.def.concept.very_ample_line_bundle
public import HodgeAtoms.Nodes.def.concept.very_ample_line_bundle.api
public import HodgeAtoms.Nodes.def.concept.stable_map_polarization.data_leaf1
public import HodgeAtoms.Nodes.def.concept.stable_map_polarization.data_leaf1.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.degree_one_map_comparison.incidence_stack_components_equivalence.p1_charts
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.bounded_polarization_embedding.evaluation_embedding.closed_immersion_proj_base_change_very_ample
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.bounded_polarization_embedding.ideal_regularity.basis_embedding.classifying_iso
public import Other.AlgebraicGeometry.SmoothProjectiveVariety
public import TauCeti.AlgebraicGeometry.LineBundle.Monoidal

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry

attribute [local instance] MvPolynomial.gradedAlgebra

namespace HodgeAtoms

universe u

/-- A smooth projective complex variety carries a very ample invertible sheaf: the pullback of
the degree-one Serre twist along the closed immersion into a base-changed projective space
underlying a projective presentation. -/
theorem exists_isVeryAmple_smoothProjectiveComplexVariety
    (Y : SmoothProjectiveComplexVariety) :
    letI : Y.scheme.Over (Spec (.of ℂ)) := ⟨Y.structureMap⟩
    ∃ H : InvertibleSheaf Y.scheme, IsVeryAmple ℂ Y.scheme H := by
  classical
  letI : Y.scheme.Over (Spec (.of ℂ)) := ⟨Y.structureMap⟩
  haveI : Nonempty Y.scheme := IsIntegral.nonempty
  obtain ⟨P⟩ := (inferInstance : AlgebraicGeometry.IsProjective Y.structureMap).nonempty_presentation
  let N := P.ambientDimension
  let j : Y.scheme ⟶ Proj (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) ℂ) :=
    P.immersion ≫ (projectiveSpaceProjIso (Fin (N + 1)) ℂ).inv
  let H : InvertibleSheaf Y.scheme :=
    (InvertibleSheaf.pullback j).obj (standardProjectiveO1 N).2
  haveI : IsClosedImmersion P.immersion := P.isClosedImmersion
  haveI : IsIso (projectiveSpaceProjIso (Fin (N + 1)) ℂ).inv :=
    inferInstanceAs (IsIso (projectiveSpaceProjIso (Fin (N + 1)) ℂ).inv)
  have hjbase : (projectiveSpaceProjIso (Fin (N + 1)) ℂ).inv ≫
      Proj.projToSpec (Fin (N + 1)) ℂ =
        ProjectiveSpace.toBase (Fin (N + 1)) (Spec (CommRingCat.of ℂ)) := by
    rw [← projectiveSpaceProjIso_hom_toBase (Fin (N + 1)) ℂ]
    simp
  have hi : j ≫ Proj.projToSpec (Fin (N + 1)) ℂ = Y.scheme ↘ Spec (.of ℂ) := by
    show P.immersion ≫ (projectiveSpaceProjIso (Fin (N + 1)) ℂ).inv ≫
      Proj.projToSpec (Fin (N + 1)) ℂ = Y.scheme ↘ Spec (.of ℂ)
    rw [hjbase]
    exact P.immersion_toBase
  have hp : IsPullback (𝟙 Y.scheme) (Y.scheme ↘ Spec (.of ℂ))
      (Y.scheme ↘ Spec (.of ℂ)) (𝟙 (Spec (.of ℂ))) :=
    IsPullback.of_horiz_isIso (CommSq.mk (by simp))
  have hL : Nonempty (H.obj ≅ (Scheme.Modules.pullback (𝟙 Y.scheme ≫ j)).obj
      (Proj.twistingSheaf (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) ℂ) 1)) := by
    have e1 : H.obj = (Scheme.Modules.pullback j).obj
        (Proj.twistingSheaf (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) ℂ) 1) := rfl
    rw [e1, Category.id_comp]
    exact ⟨Iso.refl _⟩
  refine ⟨H, ?_⟩
  exact closedImmersion_proj_baseChange_isVeryAmple (𝟙 (Spec (.of ℂ))) N j hi (𝟙 Y.scheme) hp H hL

/-- A very ample invertible sheaf is, up to isomorphism, the pullback of the degree-one Serre
twist on the standard projective space over `Spec ℂ`, along the very-ampleness closed
immersion regarded as a morphism over `Spec ℂ`. -/
theorem isVeryAmple_exists_closedImmersion_standardProjectiveO1
    (Y : SmoothProjectiveComplexVariety) (H : InvertibleSheaf Y.scheme)
    (hH : letI : Y.scheme.Over (Spec (.of ℂ)) := ⟨Y.structureMap⟩
      IsVeryAmple ℂ Y.scheme H) :
    ∃ (N : ℕ) (i : Y.over ⟶ (standardProjectiveO1 N).1),
      IsClosedImmersion i.left ∧
      Nonempty (H ≅ (InvertibleSheaf.pullback i.left).obj (standardProjectiveO1 N).2) := by
  classical
  letI : Y.scheme.Over (Spec (.of ℂ)) := ⟨Y.structureMap⟩
  obtain ⟨r, s, j, hjclosed, hjstruct, hchart⟩ := hH
  have hhom : (standardProjectiveO1 r).1.hom = Proj.projToSpec (Fin (r + 1)) ℂ :=
    standardProjectiveO1_hom_eq_projToSpec r
  have hy : CategoryTheory.over Y.scheme (Spec (.of ℂ)) { hom := Y.structureMap } =
      Y.structureMap := rfl
  rw [hy] at hjstruct
  refine ⟨r, Over.homMk j ?_, ?_, ?_⟩
  · rw [hhom]
    show j ≫ Proj.projToSpec (Fin (r + 1)) ℂ = Y.over.hom
    rw [show Proj.projToSpec (Fin (r + 1)) ℂ =
        Proj.toSpecZero (MvPolynomial.homogeneousSubmodule (Fin (r + 1)) ℂ) ≫
          Spec.map (CommRingCat.ofHom (algebraMap ℂ
            (MvPolynomial.homogeneousSubmodule (Fin (r + 1)) ℂ 0))) from rfl]
    exact hjstruct
  · exact hjclosed
  · obtain ⟨α, -⟩ := veryAmpleClassifyingIso H r (fun a ↦ s a) j hchart
    exact ⟨ObjectProperty.isoMk _ α.symm⟩

end HodgeAtoms
