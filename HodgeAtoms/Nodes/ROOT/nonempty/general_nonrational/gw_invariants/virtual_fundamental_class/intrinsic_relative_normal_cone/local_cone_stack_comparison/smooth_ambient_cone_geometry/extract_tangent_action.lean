module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.relative_difference_cone_homotopy_public.IsDualLinearFormsMap
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.artin_stack
public import HodgeAtoms.Nodes.«def».stack_layer.smooth_over
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.normal_cone_from_graded_ideal.ambient_gluing
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.tangent_action_on_normal_cone
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.flat_scheme_degree_zero_comparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.cone_scheme_map_id
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.relative_difference_cone_homotopy
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.is_smooth_chart_conormal_differential
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.is_normal_cone_degree_one_embedding
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.conormal_square_map
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.qcqs_algebraic_space_agreement

public noncomputable section

open CategoryTheory Bicategory AlgebraicGeometry Limits Opposite MonoidalCategory
open TauCeti.SheafOfModules (ringCatSheaf)
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans AlgebraicGeometry
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.normal_cone_from_graded_ideal

namespace HodgeAtoms.Stack

local notation "Total" F:arg =>
  Functor.obj (MorphismProperty.Over.forget _ _ _) (Functor.obj (totalSpaceScheme _) F)
local notation "DualTotal" W:arg => Total (FiniteLocallyFreeSheaf.dual W)
local notation "UnitModule" X:arg => 𝟙_ (Scheme.Modules X)
local notation "PB" T:arg => Scheme.Modules.pullback (Over.hom T)
local notation "LinearForms" M:arg O:arg =>
  Pseudofunctor.presheafHom (Scheme.Modules.pseudofunctor.comp Bicategory.Adj.forget₁) M O
local notation "Act" m:arg v:arg c:arg => Limits.prod.lift v c ≫ m
set_option quotPrecheck false in
local notation "RelativeLine" X:arg => Over.mk (𝔸(PUnit.{1}; X) ↘ X)
local notation "GradedChart" j:arg =>
  Scheme.AffineZariskiSite.relativeGluingData (gradedStructureMap_coequifibered (Scheme.Hom.ker j))
local notation "SmallRing" P:arg =>
  structureSheafCommRing (StackInGroupoids.toSchPseudofunctor (schemeStack P))
set_option quotPrecheck false in
local notation "DerivedInstance" R:arg =>
  MorphismProperty.hasLocalizationOfLocallySmall
    (HomologicalComplex.quasiIso (SheafOfModules.{1} R) (ComplexShape.up ℤ))
    (@DerivedCategory.Q _ _ _ (HasDerivedCategory.standard (SheafOfModules.{1} R)))

/-- A smooth scheme morphism induces a smooth representable morphism of scheme stacks. -/
theorem schemeStackMap_isRepresentableWith_smooth
    {P P' : Scheme.{0}} (q : P' ⟶ P) [Smooth q] :
    IsRepresentableWith (HoldsViaSome @Smooth) (schemeStackMap q) := by
  have hgpd : ∀ W : Scheme.{0}, IsGroupoidValued (schemeStack W).toSchPseudofunctor :=
    fun W T => isGroupoid (yoneda.obj W) T
  refine ⟨hgpd P', hgpd P, fun T t => ?_⟩
  let g : T ⟶ P := yoneda.preimage (homOfStrongTrans t)
  have hg : yoneda.map g = homOfStrongTrans t := yoneda.map_preimage _
  have hr_hom : homOfStrongTrans (schemeStackMap q) = yoneda.map q := by
    ext b x
    rfl
  have hpb : IsPullback (yoneda.map (Limits.pullback.fst q g))
      (yoneda.map (Limits.pullback.snd q g))
      (homOfStrongTrans (schemeStackMap q)) (homOfStrongTrans t) := by
    rw [hr_hom, ← hg]
    exact (IsPullback.of_hasPullback q g).map yoneda
  obtain ⟨R, he, htoBase⟩ := exists_spaceRep_toBase_eq
    (X := AlgSpace.ofScheme.obj P') (Y := AlgSpace.ofScheme.obj P)
    (m := schemeStackMap q) (t := t)
    (IsAlgebraicSpace.yoneda_obj (Limits.pullback q g)) hpb
  let e : yoneda.obj (Limits.pullback q g) ≅ R.space := (eqToIso he).symm
  let π : EtalePresentation R.space :=
    ⟨Limits.pullback q g, e.hom, (EtaleAtlas.of_isIso (𝟙 _)).comp_iso e⟩
  refine ⟨R, π, ?_⟩
  have hcomp : π.a ≫ R.toBase = yoneda.map (Limits.pullback.snd q g) := by
    rw [htoBase]
    simp [π, e]
  change Smooth (yoneda.preimage (π.a ≫ R.toBase))
  rw [hcomp, yoneda.preimage_map]
  infer_instance


end HodgeAtoms.Stack
