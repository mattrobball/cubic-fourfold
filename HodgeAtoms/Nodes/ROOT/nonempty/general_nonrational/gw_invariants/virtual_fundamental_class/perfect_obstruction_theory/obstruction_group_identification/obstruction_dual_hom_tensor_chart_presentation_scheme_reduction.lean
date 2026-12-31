module
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.obstruction_group_identification.obstruction_dual_hom_tensor_chart_presentation_transfer
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.obstruction_group_identification.obstruction_dual_hom_tensor_chart_presentation_scheme_descent

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.obstruction_group_identification_public.dmModulePullbackObj
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.hasAffineNodalSchemeCharts
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.affine_etale_object
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.slice_module_restriction_exact
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.obstruction_group_identification.obstruction_dual_hom_tensor_chart_presentation_slice_presentation_transport
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.obstruction_group_identification.obstruction_dual_hom_tensor_chart_presentation_helpers
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.proper_direct_image_preserves_qcoh.affine_etale_object_is_scheme_etale_obj
import Mathlib.Algebra.Homology.DerivedCategory.Basic

import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.structure_sheaf_comparison

public noncomputable section

namespace HodgeAtoms.Stack

open CategoryTheory CategoryTheory.Sheaf CategoryTheory.Limits MonoidalCategory AlgebraicGeometry
open TauCeti.AlgebraicGeometry TauCeti.SheafOfModules
open scoped Bicategory Pseudofunctor.StrongTrans
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image

attribute [local instance 2000] HasDerivedCategory.standard
attribute [local instance] _root_.Child1
attribute [local instance] derived_monoidal_structure derived_symmetric_monoidal_tensor

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 512
set_option linter.style.haveILetI false

local notation "Ret[" X "]" => structureSheafCommRing (StackInGroupoids.toSchPseudofunctor X)
local notation "Der[" X "]" => DerivedCategory (DifferentialStackModules X)

universe u

/-- Bounded presentations on a finite étale refinement of each affine scheme chart gives presentations on
the original affine étale objects, including the chosen localization lifts. -/
theorem affineEtale_presentations_of_scheme_charts
    (T : Scheme.{0}) (hT : IsDeligneMumford (schemeStack T))
    (Y : Der[schemeStack T])
    (h : ∀ (S : Scheme.{0}) [IsAffine S] (e : S ⟶ T) [Etale e],
      ∃ (ι : Type) (_ : Finite ι) (W : ι → Scheme.{0}) (r : ∀ i, W i ⟶ S),
        (∀ i, IsAffine (W i)) ∧ (∀ i, Etale (r i)) ∧
        (∀ x : S, ∃ i, ∃ y : W i, r i y = x) ∧
        ∀ i, ∃ h : Etale (r i ≫ e),
      letI := h
      let V := schemeEtaleObj T (r i ≫ e)
      ∃ (a b : ℤ)
        (E0 : CochainComplex (SheafOfModules.{1}
          (ringCatSheaf (structureSheafCommRing (ofAlgSpace V.V).toSchPseudofunctor))) ℤ),
        (∀ n : ℤ, (n < a ∨ b < n) → Limits.IsZero (E0.X n)) ∧
        (∀ n : ℤ, a ≤ n → n ≤ b →
          SheafOfModules.isFiniteLocallyFree
            (ringCatSheaf (structureSheafCommRing (ofAlgSpace V.V).toSchPseudofunctor))
            (E0.X n)) ∧
        Nonempty ((sliceChartDerivedFunctor hT V).obj Y ≅
          (@DerivedCategory.Q (SheafOfModules.{1}
            (ringCatSheaf (structureSheafCommRing (ofAlgSpace V.V).toSchPseudofunctor))) _ _
              (HasDerivedCategory.standard _)).obj E0)) :
    let T' := schemeStack T
    let R := Ret[T']
    ∀ (I : Type u) (U : I → AlgebraicSpaceEtaleObject T'.toSchPseudofunctor),
        (∀ i, IsAffineEtaleObject (U i)) →
        ∃ (hInv : ∀ i, (HomologicalComplex.quasiIso (DifferentialStackModules T')
          (ComplexShape.up ℤ)).IsInvertedBy
          (((SheafOfModules.overFunctor.{1} (ringCatSheaf R) (U i)).mapHomologicalComplex
            (ComplexShape.up ℤ)) ⋙
            @DerivedCategory.Q (SheafOfModules.{1} ((ringCatSheaf R).over (U i))) _ _
              (HasDerivedCategory.standard (C := SheafOfModules.{1} ((ringCatSheaf R).over (U i)))))),
          ∀ i, ∃ (a b : ℤ)
            (E : CochainComplex (SheafOfModules.{1} ((ringCatSheaf R).over (U i))) ℤ),
            (∀ n : ℤ, (n < a ∨ b < n) → IsZero (E.X n)) ∧
            (∀ n : ℤ, a ≤ n → n ≤ b →
              SheafOfModules.isFiniteLocallyFree ((ringCatSheaf R).over (U i)) (E.X n)) ∧
            Nonempty ((Localization.lift
                (((SheafOfModules.overFunctor.{1} (ringCatSheaf R) (U i)).mapHomologicalComplex
                  (ComplexShape.up ℤ)) ⋙
                  @DerivedCategory.Q (SheafOfModules.{1} ((ringCatSheaf R).over (U i))) _ _
                    (HasDerivedCategory.standard (C := SheafOfModules.{1} ((ringCatSheaf R).over (U i)))))
                (hInv i)
                DerivedCategory.Q).obj Y ≅
              (@DerivedCategory.Q (SheafOfModules.{1} ((ringCatSheaf R).over (U i))) _ _
                (HasDerivedCategory.standard (C := SheafOfModules.{1} ((ringCatSheaf R).over (U i))))).obj E) := by
  intro T' R I U haff
  -- Restriction of sheaves of modules to a slice of the small étale site is exact, so it
  -- inverts quasi-isomorphisms: the proof of `sliceRestriction_inverts_quasiIso` with
  -- the commutative-ring structure sheaf in place of the (noncommutative) structure sheaf.
  have hRest : ∀ V : AlgebraicSpaceEtaleObject T'.toSchPseudofunctor, (HomologicalComplex.quasiIso (DifferentialStackModules T')
      (ComplexShape.up ℤ)).IsInvertedBy
      (((SheafOfModules.overFunctor.{1} (ringCatSheaf R) V).mapHomologicalComplex
        (ComplexShape.up ℤ)) ⋙
        @DerivedCategory.Q (SheafOfModules.{1} ((ringCatSheaf R).over V)) _ _
          (HasDerivedCategory.standard (C := SheafOfModules.{1} ((ringCatSheaf R).over V)))) := by
    intro V
    let F := SheafOfModules.overFunctor.{1} (ringCatSheaf R) V
    have hF : F.PreservesHomology := by
      have hExact := sliceModuleRestriction_exact (ringCatSheaf R) V
      let : PreservesFiniteLimits F := hExact.1.1
      let : PreservesFiniteColimits F := hExact.1.2
      exact Functor.preservesHomology_of_preservesEpis_and_kernels F
    intro K L f₀ hf₀
    rw [Functor.comp_map, DerivedCategory.isIso_Q_map_iff_quasiIso]
    let : QuasiIso f₀ := (HomologicalComplex.mem_quasiIso_iff f₀).mp hf₀
    let : F.PreservesHomology := hF
    exact inferInstance
  -- Étale descent data for the small étale site and its slices (local so they do not
  -- leak): sheafification for abelian sheaves and the locally-bijective criterion.
  haveI hSheaf : ∀ X : AlgebraicSpaceEtaleObject T'.toSchPseudofunctor,
      HasSheafify ((etaleTopology T'.toSchPseudofunctor).over X) AddCommGrpCat.{1} :=
    fun X => Stacks.Sites.FibredCategory.hasSheafify_addCommGrpCat.{1, 1, 1} _
  haveI hSheaf' : ∀ (X : AlgebraicSpaceEtaleObject T'.toSchPseudofunctor) (Y : Over X),
      HasSheafify (((etaleTopology T'.toSchPseudofunctor).over X).over Y) AddCommGrpCat.{1} :=
    fun X Y => Stacks.Sites.FibredCategory.hasSheafify_addCommGrpCat.{1, 1, 1} _
  haveI hSheafTop : HasSheafify (etaleTopology T'.toSchPseudofunctor) AddCommGrpCat.{1} :=
    Stacks.Sites.FibredCategory.hasSheafify_addCommGrpCat.{1, 1, 1} _
  haveI hLEB : (etaleTopology T'.toSchPseudofunctor).WEqualsLocallyBijective AddCommGrpCat.{1} :=
    Stacks.CategoryTheory.GrothendieckTopology.wEqualsLocallyBijective_addCommGrpCat_diagonal _
  haveI hLEBX : ∀ X : AlgebraicSpaceEtaleObject T'.toSchPseudofunctor,
      ((etaleTopology T'.toSchPseudofunctor).over X).WEqualsLocallyBijective AddCommGrpCat.{1} :=
    fun X => Stacks.CategoryTheory.GrothendieckTopology.wEqualsLocallyBijective_addCommGrpCat_diagonal _
  haveI hLEBO : ∀ (X : AlgebraicSpaceEtaleObject T'.toSchPseudofunctor) (Y : Over X),
      (((etaleTopology T'.toSchPseudofunctor).over X).over Y).WEqualsLocallyBijective
        AddCommGrpCat.{1} :=
    fun X Y => Stacks.CategoryTheory.GrothendieckTopology.wEqualsLocallyBijective_addCommGrpCat_diagonal _
  let γ := structureSheafComparison T'
  obtain ⟨K, hK, ⟨k⟩⟩ := exists_Q_restrictScalars_KInjective γ Y
  let C := ((SheafOfModules.restrictScalars.{1} γ.hom).mapHomologicalComplex
    (ComplexShape.up ℤ)).obj K
  have compare (V : AlgebraicSpaceEtaleObject T'.toSchPseudofunctor) :
      let D := (SheafOfModules.overFunctor.{1} (ringCatSheaf R) V).mapHomologicalComplex
        (ComplexShape.up ℤ)
      Nonempty ((Localization.lift (D ⋙ DerivedCategory.Q) (hRest V) DerivedCategory.Q).obj Y ≅
        DerivedCategory.Q.obj (D.obj C)) := by
    intro D
    exact ⟨(Localization.lift (D ⋙ DerivedCategory.Q) (hRest V) DerivedCategory.Q).mapIso k ≪≫
      (Localization.fac (D ⋙ DerivedCategory.Q) (hRest V) DerivedCategory.Q).app C⟩
  have hscheme := schemeEtaleChart_bounded_model_descent T hT K hK (by
    intro B hB e he
    obtain ⟨ι, hι, W, r, ha, hr, hc, hm⟩ := h B e
    refine ⟨ι, hι, W, r, ha, hr, hc, fun i => ?_⟩
    obtain ⟨het, a, b, E0, hb0, hf0, ⟨e0⟩⟩ := hm i
    let V := schemeEtaleObj T (r i ≫ e)
    obtain ⟨E, hb, hf, ⟨eLift⟩⟩ :=
      sliceChartDerived_presentation_transport hT V (hRest V) Y
        (a := a) (b := b) E0 hb0 hf0 e0
    obtain ⟨c⟩ := compare V
    exact ⟨het, a, b, E, hb, hf, ⟨c.symm ≪≫ eLift⟩⟩)
  refine ⟨fun i => hRest (U i), fun i => ?_⟩
  classical
  -- The slice at `U i` is transported to the slice at a scheme étale chart
  -- `V := schemeEtaleObj T e` supplied by the affineness of `U i`.
  obtain ⟨S, hS, e, het, ⟨u⟩⟩ :=
    exists_schemeEtaleObj_iso_of_isAffineEtaleObject (T := T) (U i) (haff i)
  haveI := het
  let V : AlgebraicSpaceEtaleObject T'.toSchPseudofunctor := schemeEtaleObj T e
  have := hS
  obtain ⟨a, b, E, hb, hf, ⟨eLift⟩⟩ := hscheme S e
  obtain ⟨c⟩ := compare V
  refine ⟨a, b, ?_⟩
  exact presentation_transport_of_iso_lift (ringCatSheaf R) u Y
    (hRest (U i)) (hRest V) E hb hf (c ≪≫ eLift)

end HodgeAtoms.Stack
