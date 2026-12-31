module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.LineBundle.Degree
public import TauCeti.AlgebraicGeometry.LineBundle.Pullback
public import Mathlib.Basic.Complex.Basic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.low_dimensional_property.minimal_canonical_nef.adjunction_genus.riemann_roch_minus_curve.serre_duality_euler.surface_line_bundle_serre_duality.finite_projective_twist_resolution.graded_module_lift.chart_fin
public import Oka.Algebra.Category.ModuleCat.Sheaf.Coherent.Basic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.finite_curve_degree_projection.pushforward_generic_stalk_rank
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.blowup_steps.finite_type_ideal.locally_noetherian_qc_module_iff_coherent.qc_finite_type_is_coherent_module
public import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.Pushforward.Finite
import Oka.Algebra.Category.ModuleCat.Sheaf.Coherent.Presentation
import TauCeti.AlgebraicGeometry.Cohomology.HigherDirectImage.Affine
import TauCeti.AlgebraicGeometry.Cohomology.PushforwardAcyclic.Linear
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.low_dimensional_property.minimal_canonical_nef.integral_curve_euler_bound.proper_curve_cohomology.proper_coherent_cohomology_finite.proper_curve_h_projective
public import Mathlib.RingTheory.MvPolynomial
import Oka.Algebra.Category.ModuleCat.Sheaf.Coherent.Criterion
public import Oka.AlgebraicGeometry.ProjectiveSpace.Basic
import Oka.Geometry.RingedSpace.LocallyRingedSpace.Modules
public import TauCeti.AlgebraicGeometry.Curves.Basic
import TauCeti.AlgebraicGeometry.Curves.Degree.Pullback
import TauCeti.AlgebraicGeometry.Cohomology.Proper.Basic
import TauCeti.AlgebraicGeometry.Morphisms.RelativeDimension
import TauCeti.AlgebraicGeometry.LineBundle.Functoriality
import Mathlib.Topology.ContinuousMap.Compact

public section

open AlgebraicGeometry CategoryTheory
open TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open scoped CategoryTheory.MonoidalCategory

universe u

namespace HodgeAtoms


/-- The canonical map on function fields induced by a dominant map of integral schemes, written
as the map of local rings at the two generic points. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.finite_curve_degree_projection.function_field_pullback"]
noncomputable def functionFieldPullback
    (C D : AlgebraicGeometry.Scheme.{0}) [C.Over (AlgebraicGeometry.Spec (.of ℂ))] [D.Over (AlgebraicGeometry.Spec (.of ℂ))] [C.IsCurveOver ℂ] [D.IsCurveOver ℂ]
    (g : C ⟶ D)
    (hgen : g (genericPoint C) = genericPoint D) :
    D.functionField ⟶ C.functionField := by
  let p := congrArg (fun x : D => D.presheaf.stalk x) hgen
  exact (CategoryTheory.eqToIso p).inv ≫ g.stalkMap (genericPoint C)

/-- Finite pushforward preserves the full coherent-cohomology Euler characteristic. On these
curves, finite-dimensionality from `proper_coherent_cohomology_finite` and vanishing above degree
one from `noetherian_dim_one_cohomology_vanishes` identify this with Tau Ceti's `eulerCharBelow`
at `2`; this proposition records that equality using the same Tau Ceti cohomology modules. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.finite_curve_degree_projection.finite_pushforward_euler_characteristic"]
theorem finite_pushforward_euler_characteristic
    (C D : AlgebraicGeometry.Scheme.{0}) [C.Over (AlgebraicGeometry.Spec (.of ℂ))] [D.Over (AlgebraicGeometry.Spec (.of ℂ))] [C.IsCurveOver ℂ] [D.IsCurveOver ℂ]
    (g : C ⟶ D)
    [IsFinite g] (hover : g ≫ (D ↘ AlgebraicGeometry.Spec (.of ℂ)) = (C ↘ AlgebraicGeometry.Spec (.of ℂ)))
    (F : C.Modules) (hF : SheafOfModules.IsCoherent F) :
    Scheme.Modules.eulerCharBelow ℂ C F 2 =
      Scheme.Modules.eulerCharBelow ℂ D ((Scheme.Modules.pushforward g).obj F) 2 := by
  have := hF
  have : F.IsQuasicoherent := SheafOfModules.IsCoherent.isQuasicoherent F
  have : g.IsOver (AlgebraicGeometry.Spec (.of ℂ)) := ⟨hover⟩
  have hvan : ∀ q, Limits.IsZero ((g.higherDirectImage (q + 1)).obj F) :=
    Scheme.Hom.isZero_higherDirectImage_succ_of_isAffineHom g F
  rw [Scheme.Modules.eulerCharBelow_two, Scheme.Modules.eulerCharBelow_two,
    Scheme.Hom.finrank_cohomology_pushforward_of_isZeroHigherDirectImage g ℂ F hvan 0,
    Scheme.Hom.finrank_cohomology_pushforward_of_isZeroHigherDirectImage g ℂ F hvan 1]


/-- For a finite dominant morphism between curves (integral, proper, of dimension one), the structure-sheaf
pushforward is coherent, and its generic stalk has dimension equal to the degree of the induced
function-field extension. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.finite_curve_degree_projection.pushforward_structure_sheaf_rank"]
theorem pushforward_structure_sheaf_rank
    (C D : AlgebraicGeometry.Scheme.{0}) [C.Over (AlgebraicGeometry.Spec (.of ℂ))] [D.Over (AlgebraicGeometry.Spec (.of ℂ))] [C.IsCurveOver ℂ] [D.IsCurveOver ℂ]
    (g : C ⟶ D)
    [IsFinite g] [IsDominant g]
    (hover : g ≫ (D ↘ AlgebraicGeometry.Spec (.of ℂ)) = (C ↘ AlgebraicGeometry.Spec (.of ℂ))) :
    letI : Algebra D.functionField C.functionField :=
      (Scheme.Hom.functionFieldMap g).hom.toAlgebra
    let F := (Scheme.Modules.pushforward g).obj
      (SheafOfModules.unit C.ringCatSheaf)
    letI : Module D.functionField
        (↑(TopCat.Presheaf.stalk
          ((Scheme.Modules.toPresheafOfModules D).obj F).presheaf
          (genericPoint D))) :=
      (inferInstance : Module (D.presheaf.stalk (genericPoint D))
        (↑(TopCat.Presheaf.stalk
          (PresheafOfModules.presheaf
            (show PresheafOfModules (D.presheaf ⋙ forget₂ CommRingCat RingCat) from
              (Scheme.Modules.toPresheafOfModules D).obj F))
          (genericPoint D))))
    SheafOfModules.IsCoherent F ∧
      FiniteDimensional D.functionField C.functionField ∧
        FiniteDimensional D.functionField
          (↑(TopCat.Presheaf.stalk
            ((Scheme.Modules.toPresheafOfModules D).obj F).presheaf
            (genericPoint D))) ∧
        Module.finrank D.functionField
            (↑(TopCat.Presheaf.stalk
              ((Scheme.Modules.toPresheafOfModules D).obj F).presheaf
              (genericPoint D))) =
          Module.finrank D.functionField C.functionField := by
  intro F
  haveI : IsLocallyNoetherian D := LocallyOfFiniteType.isLocallyNoetherian (D ↘ Spec (.of ℂ))
  have hF : F.IsFinitePresentation :=
    Scheme.Modules.isFinitePresentation_pushforward_of_isFinite g _
  obtain ⟨h₁, h₂, h₃⟩ := pushforward_generic_stalk_rank g
  exact ⟨qc_finite_type_is_coherent_module F, h₁, h₂, h₃⟩

@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.finite_curve_degree_projection.curve_line_bundles_coherent.closed_embedding_into_complex_projective_space"]
theorem integral_projective_curve_closed_embedding_into_complex_projective_space
    (C : AlgebraicGeometry.Scheme.{0}) [C.Over (AlgebraicGeometry.Spec (.of ℂ))] [C.IsCurveOver ℂ] :
    ∃ (N : ℕ) (i : C ⟶
      @Proj (A := MvPolynomial (Fin (N + 1)) ℂ)
        (σ := Submodule ℂ (MvPolynomial (Fin (N + 1)) ℂ))
        (𝒜 := MvPolynomial.homogeneousSubmodule (Fin (N + 1)) ℂ)
        inferInstance inferInstance inferInstance
        (by
          letI : GradedAlgebra (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) ℂ) :=
            MvPolynomial.gradedAlgebra
          infer_instance)), IsClosedImmersion i := by
  have hdim : topologicalKrullDim C ≤ 1 :=
    (Scheme.IsCurveOver.topologicalKrullDim_eq_one (k := ℂ) (X := C)).le
  obtain ⟨n, i, hi, -⟩ :=
    HodgeAtoms.proper_curve_h_projective ℂ C (C ↘ Spec (.of ℂ)) hdim
  exact ⟨n, i, hi⟩

/-- On a projective curve the structure sheaf and the pullback of an invertible module are
coherent. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.finite_curve_degree_projection.curve_line_bundles_coherent"]
theorem curve_line_bundles_coherent
    (C D : AlgebraicGeometry.Scheme.{0}) [C.Over (AlgebraicGeometry.Spec (.of ℂ))] [D.Over (AlgebraicGeometry.Spec (.of ℂ))] [C.IsCurveOver ℂ] [D.IsCurveOver ℂ]
    (g : C ⟶ D)
    (M : TauCeti.AlgebraicGeometry.InvertibleSheaf D) :
    SheafOfModules.IsCoherent (SheafOfModules.unit C.ringCatSheaf) ∧
      SheafOfModules.IsCoherent ((Scheme.Modules.pullback g).obj M.obj) := by
  obtain ⟨N, i, hclosed⟩ :=
    integral_projective_curve_closed_embedding_into_complex_projective_space C
  have hunit : TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible C
      (SheafOfModules.unit C.ringCatSheaf) :=
    TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible_unit C
  have hpull : TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible C
      ((Scheme.Modules.pullback g).obj M.obj) :=
    TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible_pullback g M.obj
  exact ⟨@HodgeAtoms.chart_fin_invertible_input_coherent N C i hclosed _ hunit,
    @HodgeAtoms.chart_fin_invertible_input_coherent N C i hclosed _ hpull⟩

/-- The Euler-characteristic degree of an invertible sheaf pulls back under a finite dominant map
of curves (integral, proper, of dimension one) with the function-field extension degree. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.finite_curve_degree_projection"]
theorem finite_curve_degree_projection
    (C D : AlgebraicGeometry.Scheme.{0}) [C.Over (AlgebraicGeometry.Spec (.of ℂ))] [D.Over (AlgebraicGeometry.Spec (.of ℂ))] [C.IsCurveOver ℂ] [D.IsCurveOver ℂ]
    (g : C ⟶ D)
    [IsFinite g] [IsDominant g]
    (hover : g ≫ (D ↘ AlgebraicGeometry.Spec (.of ℂ)) = (C ↘ AlgebraicGeometry.Spec (.of ℂ)))
    (M : TauCeti.AlgebraicGeometry.InvertibleSheaf D) :
    letI : Algebra D.functionField C.functionField :=
      (Scheme.Hom.functionFieldMap g).hom.toAlgebra
    ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback g).obj M).eulerDegree ℂ =
      (Module.finrank D.functionField C.functionField : ℤ) *
        M.eulerDegree ℂ := by
  classical
  letI : Algebra D.functionField C.functionField :=
    (Scheme.Hom.functionFieldMap g).hom.toAlgebra
  haveI : g.IsOver (AlgebraicGeometry.Spec (.of ℂ)) := ⟨hover⟩
  haveI : TauCeti.AlgebraicGeometry.RelativeDimensionLE 1
      (D ↘ AlgebraicGeometry.Spec (.of ℂ)) :=
    (TauCeti.AlgebraicGeometry.relativeDimensionLE_iff_of_field
      (D ↘ AlgebraicGeometry.Spec (.of ℂ))).mpr
      (Scheme.IsCurveOver.topologicalKrullDim_eq_one (k := ℂ)).le
  haveI : FiniteDimensional ℂ
      (TauCeti.AlgebraicGeometry.Scheme.Modules.Cohomology
        (TauCeti.AlgebraicGeometry.InvertibleSheaf.trivial D).obj 0) :=
    AlgebraicGeometry.Scheme.Modules.finite_cohomology_of_isProper ℂ _ 0
  haveI : FiniteDimensional ℂ
      (TauCeti.AlgebraicGeometry.Scheme.Modules.Cohomology
        (TauCeti.AlgebraicGeometry.InvertibleSheaf.trivial D).obj 1) :=
    AlgebraicGeometry.Scheme.Modules.finite_cohomology_of_isProper ℂ _ 1
  haveI : FiniteDimensional ℂ
      (TauCeti.AlgebraicGeometry.Scheme.Modules.Cohomology
        (TauCeti.AlgebraicGeometry.InvertibleSheaf.trivial C).obj 0) :=
    AlgebraicGeometry.Scheme.Modules.finite_cohomology_of_isProper ℂ _ 0
  haveI : FiniteDimensional ℂ
      (TauCeti.AlgebraicGeometry.Scheme.Modules.Cohomology
        (TauCeti.AlgebraicGeometry.InvertibleSheaf.trivial C).obj 1) :=
    AlgebraicGeometry.Scheme.Modules.finite_cohomology_of_isProper ℂ _ 1
  have hTau := TauCeti.AlgebraicGeometry.LineBundleClass.eulerDegree_pullback_of_isDominant
    ℂ g (TauCeti.AlgebraicGeometry.LineBundleClass.mk M)
  rw [TauCeti.AlgebraicGeometry.LineBundleClass.pullback_mk,
    TauCeti.AlgebraicGeometry.LineBundleClass.eulerDegree_mk,
    TauCeti.AlgebraicGeometry.LineBundleClass.eulerDegree_mk] at hTau
  have hfinrank : Module.finrank D.functionField C.functionField =
      Module.finrank (Scheme.Hom.functionFieldMap g).hom.fieldRange C.functionField :=
    Algebra.finrank_eq_of_equiv_equiv (Scheme.Hom.functionFieldMap g).hom.rangeRestrictFieldEquiv
      (RingEquiv.refl C.functionField)
      (by ext x; simp [Subfield.algebraMap_ofSubfield, RingHom.algebraMap_toAlgebra])
  rw [← hfinrank] at hTau
  exact hTau

end HodgeAtoms
