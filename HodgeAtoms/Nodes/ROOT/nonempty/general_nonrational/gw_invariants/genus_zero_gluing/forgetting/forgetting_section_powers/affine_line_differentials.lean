module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.AlgebraicGeometry.Spec
public import HodgeAtoms.Nodes.«def».stack_layer.scheme_stack
public import HodgeAtoms.Nodes.«def».stack_layer.of_alg_space
public import TauCeti.AlgebraicGeometry.Modules.Differentials.Spec
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.projective_space_differential_twist
public import Mathlib.RingTheory.Kaehler.Polynomial
public import HodgeAtoms.Nodes.def.stack_layer.users.relative_duality.equivariant_qcoh_derived_category_public.schemeStack_isDeligneMumford
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map.api
public import HodgeAtoms.Nodes.change.«6113a417b8fdb56890825452».chart_data_public.RelativeDifferentialChart
public import HodgeAtoms.Nodes.def.stack_layer.users.obstruction_theory.chart_etale_object_data
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_descent_module_counit_affine_levelwise.relative_cech_counit_section_bijective_of_split_chart.relative_cech_counit_reflect_bijective_of_split.etale_chart_sections.api
public import HodgeAtoms.Nodes.def.stack_layer.users.relative_duality.affine_pullback_sections.affine_space_charts
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.etale_topology
public import TauCeti.AlgebraicGeometry.AlgebraicSpace.Category
public import Mathlib.CategoryTheory.Sites.CoversTop.Basic

public noncomputable section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans

universe u

namespace HodgeAtoms.Stack

/-- The base scheme of the forgetting map: the spectrum of the complex numbers. -/
abbrev S₀ : Scheme.{0} := Spec (CommRingCat.of ℂ)

/-- The affine line over `S₀`. -/
abbrev affineLine : Scheme.{0} := Spec (CommRingCat.of (Polynomial ℂ))

/-- The structure morphism from the affine line to its base. -/
abbrev πA : affineLine ⟶ S₀ := Spec.map (CommRingCat.ofHom Polynomial.C)

/-- The induced morphism of the associated stacks. -/
abbrev πStack : StackInGroupoids.Hom (schemeStack affineLine) (schemeStack S₀) := schemeStackMap πA

/-- The identity morphism of an algebraic space, evaluated as an equality of its underlying
etale objects' map. -/
theorem idAlgSpace_hom (A : AlgSpace.{0}) : (CategoryStruct.id A).hom = 𝟙 A.obj := rfl

/-- The identity chart of the affine line as a structure literal (definitionally equal to
`identityChart (AlgSpace.ofScheme.obj affineLine)`, see `idSourceChart_eq`). -/
abbrev idSourceChart : AlgebraicSpaceEtaleObject (schemeStack affineLine).toSchPseudofunctor :=
  ⟨AlgSpace.ofScheme.obj affineLine,
    Pseudofunctor.ofPresheafMap (CategoryStruct.id (AlgSpace.ofScheme.obj affineLine)).hom,
    (isEtaleSpaceHom_iff (CategoryStruct.id (AlgSpace.ofScheme.obj affineLine))).mp
      (iso_isEtaleSpaceHom (Iso.refl (AlgSpace.ofScheme.obj affineLine)))⟩

/-- The identity chart of the point as a structure literal (definitionally equal to
`identityChart (AlgSpace.ofScheme.obj S₀)`, see `idTargetChart_eq`). -/
abbrev idTargetChart : AlgebraicSpaceEtaleObject (schemeStack S₀).toSchPseudofunctor :=
  ⟨AlgSpace.ofScheme.obj S₀,
    Pseudofunctor.ofPresheafMap (CategoryStruct.id (AlgSpace.ofScheme.obj S₀)).hom,
    (isEtaleSpaceHom_iff (CategoryStruct.id (AlgSpace.ofScheme.obj S₀))).mp
      (iso_isEtaleSpaceHom (Iso.refl (AlgSpace.ofScheme.obj S₀)))⟩

/-- The literal source chart is the identity chart. -/
theorem idSourceChart_eq : idSourceChart = identityChart (AlgSpace.ofScheme.obj affineLine) :=
  (identityChart_eq _).symm

/-- The literal target chart is the identity chart. -/
theorem idTargetChart_eq : idTargetChart = identityChart (AlgSpace.ofScheme.obj S₀) :=
  (identityChart_eq _).symm

/-- The identity chart of the point covers the top of the small étale site of the point's
stack, via the terminal identity chart of the affine line pulled back along the identity. -/
theorem coversTop_idSource :
    (etaleTopology (schemeStack affineLine).toSchPseudofunctor).CoversTop (fun _ : Fin 1 => idSourceChart) := by
  obtain ⟨hidTerm⟩ := identityChart_isTerminal (AlgSpace.ofScheme.obj affineLine)
  rw [idSourceChart_eq]
  show (etaleTopology (ofAlgSpace (AlgSpace.ofScheme.obj affineLine)).toSchPseudofunctor).CoversTop
    (fun _ : Fin 1 => identityChart (AlgSpace.ofScheme.obj affineLine))
  rw [(etaleTopology _).coversTop_iff_of_isTerminal _ hidTerm
    (fun _ : Fin 1 => identityChart (AlgSpace.ofScheme.obj affineLine))]
  rw [Sieve.pullback_ofObjects_eq_top (fun _ : Fin 1 => identityChart (AlgSpace.ofScheme.obj affineLine))
    (i := 0) (𝟙 (identityChart (AlgSpace.ofScheme.obj affineLine)))]
  exact GrothendieckTopology.top_mem _ _

/-- The identity relative differential chart for `πStack`: source the affine line chart, target
the point chart, the map being `πA` itself. -/
def identityRelativeChart :
    RelativeDifferentialChart (X := schemeStack affineLine) (Y := schemeStack S₀)
      (f := πStack) (hX := schemeStack_isDeligneMumford affineLine)
      (hY := schemeStack_isDeligneMumford S₀) where
  source := ⟨idSourceChart, affineLine, Iso.refl (AlgSpace.ofScheme.obj affineLine)⟩
  target := ⟨idTargetChart, S₀, Iso.refl (AlgSpace.ofScheme.obj S₀)⟩
  square := by
    have hIso :
        Iso (C := (Pseudofunctor.ofPresheaf.{1} (AlgSpace.ofScheme.obj affineLine).obj ⟶
          Pseudofunctor.ofPresheaf.{1} (AlgSpace.ofScheme.obj S₀).obj))
        (Pseudofunctor.StrongTrans.vcomp (ofPresheafHom (AlgSpace.ofScheme.map πA).hom)
          (Pseudofunctor.ofPresheafMap (CategoryStruct.id (AlgSpace.ofScheme.obj S₀)).hom))
        (Pseudofunctor.StrongTrans.vcomp
          (Pseudofunctor.ofPresheafMap (CategoryStruct.id (AlgSpace.ofScheme.obj affineLine)).hom) πStack) := by
      rw [AlgSpace.ofScheme_map_hom, idAlgSpace_hom, idAlgSpace_hom]
      exact Pseudofunctor.ofPresheafMapCompIsoOfEq (by
        show yoneda.map πA ≫ 𝟙 (yoneda.obj S₀) = 𝟙 (yoneda.obj affineLine) ≫ yoneda.map πA
        rw [Category.comp_id, Category.id_comp])
    have hDef :
        ((sectionPairFunctor πStack
            (schemeStack_isDeligneMumford S₀) (schemeStack_isDeligneMumford affineLine)).obj
          idTargetChart).obj.obj
          (op idSourceChart) =
        (Σ φ : AlgSpace.ofScheme.obj affineLine ⟶ AlgSpace.ofScheme.obj S₀,
          Iso (C := (Pseudofunctor.ofPresheaf.{1} (AlgSpace.ofScheme.obj affineLine).obj ⟶
            Pseudofunctor.ofPresheaf.{1} (AlgSpace.ofScheme.obj S₀).obj))
          (Pseudofunctor.StrongTrans.vcomp (ofPresheafHom φ.hom)
            (Pseudofunctor.ofPresheafMap (CategoryStruct.id (AlgSpace.ofScheme.obj S₀)).hom))
          (Pseudofunctor.StrongTrans.vcomp
            (Pseudofunctor.ofPresheafMap (CategoryStruct.id (AlgSpace.ofScheme.obj affineLine)).hom) πStack)) := rfl
    rw [hDef]
    exact ⟨AlgSpace.ofScheme.map πA, hIso⟩

/-- The scheme-level comparison for the affine line: the scheme differential pair of the
structure morphism is isomorphic to the unit sheaf of modules of the affine line, witnessing
plan step 1 of the affine line relative differentials computation. -/
theorem schemeDifferentialPair_piA_iso_unit :
    Nonempty ((HodgeAtoms.schemeDifferentialPair πA).1 ≅ SheafOfModules.unit affineLine.ringCatSheaf) := by
  have hq : πA = affineLine ↘ Spec (CommRingCat.of ℂ) := rfl
  obtain ⟨e₁, -⟩ := schemeDifferentialPair_overSpec_iso_relativeDifferentials affineLine πA hq
  let e₂ := TauCeti.AlgebraicGeometry.relativeDifferentialsSpecIso ℂ (CommRingCat.of (Polynomial ℂ))
  let e₃ := (AlgebraicGeometry.tilde.functor (CommRingCat.of (Polynomial ℂ))).mapIso
    (LinearEquiv.toModuleIso (KaehlerDifferential.polynomialEquiv ℂ))
  exact ⟨e₁ ≪≫ e₂ ≪≫ e₃ ≪≫ AlgebraicGeometry.tildeSelf⟩

end HodgeAtoms.Stack
