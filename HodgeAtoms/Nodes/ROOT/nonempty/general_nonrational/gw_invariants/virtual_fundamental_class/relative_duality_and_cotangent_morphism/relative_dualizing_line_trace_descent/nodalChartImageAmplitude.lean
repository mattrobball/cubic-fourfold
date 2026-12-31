module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Invertible.Basic
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.TensorProduct.Monoidal
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.dm_derived_pullback_comparison_public.dmDerivedPullbackIdentityIso
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.etaleModuleIdIso
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.etaleModuleTwoIso
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.lineBaseChangeOnChart
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.nodalCartesianTraceBaseChange

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.lineCompatibility.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.normalizedLine.api

import Mathlib.AlgebraicGeometry.PullbackCarrier
import Mathlib.CategoryTheory.Functor.ReflectsIso.Jointly
import TauCeti.Algebra.Homology.DerivedCategory.ExactFunctor
import StacksFrontier.AlgebraicGeometry.TopDegreeBaseChange.TopDegreePullbackNaturality
import HodgeAtoms.Nodes.«def».stack_layer.points.map
import HodgeAtoms.Nodes.«def».stack_layer.scheme_point.api.schemePoint_map
import HodgeAtoms.Nodes.«def».stack_layer.users.chow_quotient.normalization_from_coarse_affine_source_descent_cover_finite.atlas_local_lift
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.scheme_stack_map_representable_etale
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.is_representable_with_of_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.perfect_amplitude_qc_bounded
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.stable_map_intrinsic_relative_normal_cone_from_pieces.dm_to_artin_relative_cone_embedding_charts.atlas_lifts
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.representable_projection_descent.dm_derived_flat_base_change_iso.etale_base_change.etale_module_pullback_exactness
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_total_left_pullback.derived_pullback_structures
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.hasAffineNodalSchemeCharts.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.smooth_target_relative_differential.smooth_comparison.augmentation_locality_open_cover.open_cover_derived_homology_iso

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_direct_image_amplitude
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodalLiftAmplitude
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodalEtaleAmplitudeDescent

public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
  TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open CategoryTheory.Sheaf HodgeAtoms.SchemeEtaleZariski TauCeti.AlgebraicGeometry.Spaces
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans
open scoped MonoidalCategory
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image

namespace HodgeAtoms

universe u v u₁ v₁

attribute [local instance] HasDerivedCategory.standard _root_.Child1

set_option synthInstance.maxSize 512
set_option backward.isDefEq.respectTransparency false

local notation "Oet[" X "]" => structureSheafCommRing
  (StackInGroupoids.toSchPseudofunctor X)
local notation "Mod[" X "]" => HodgeAtoms.Stack.DifferentialStackModules X
local notation "E[" f "," hS "," hX "]" => inducedEtaleRingedToposMorphism f hS hX
local notation "L(" m ")" => ringedToposTotalLeftPullback _ _ m
local notation "P(" m ")" => modulePullback _ _ m
local notation "H₀[" X "]" => DerivedCategory.homologyFunctor (Mod[X]) 0
local notation "Cell(" Y "," X ";" f "," g ")" => @Iso _
  (Pseudofunctor.StrongTrans.homCategory
    (F := StackInGroupoids.toSchPseudofunctor Y) (G := StackInGroupoids.toSchPseudofunctor X)) f g

-- The generic descent lemmas below range over arbitrary category-valued pseudofunctors, so
-- they use the shared `TwoCartesianSquare` provider directly rather than the stack-only
-- `IsTwoCartesian` predicate. This subtype records its chosen provider witness and only the
-- apex and projection identifications needed to read that witness as the named boundary maps.
local notation "Square[" Y ";" k "," p ";" f "," a "]" =>
  @HodgeAtoms.Stack.TwoCartesianSquareAt _ _ _ _ _ Y f a k p

open TauCeti.SymmetricAlgebra (homogeneousSubmodule projToSpec)


local notation "Single[" X "]" => DerivedCategory.singleFunctor (Mod[X]) 0

local notation "Shift[" X "]" => DerivedCategory.singleFunctor (Mod[X]) (-1)
local notation "J[" T "]" => nativeZariskiDerivedLift T ⋙ L(etaleZariskiRingedToposMorphism T)
local notation "DM[" T "]" => algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj T)

local notation "ωs[" p "]" => schemeNodalDualizingLine (𝟙 _) p p (Category.comp_id p)
local notation "ShiftS[" C "]" => DerivedCategory.singleFunctor (Scheme.Modules C) (-1)
local notation "As[" C "," p "]" => Functor.obj (ShiftS[C]) ωs[p]

/-- If a module on the source has line, shifted line and derived image isomorphisms on every chart, the derived direct image of its shift has quasi-coherent cohomology concentrated in degrees minus one and zero. -/
theorem nodalChartImageAmplitude (tr : SchemeNodalTraceFamily.{u})
    (htr : IsNormalizedSchemeTraceFamily tr) {X S : StackInGroupoids.{u}}
    (f : StackInGroupoids.Hom X S) (hX : IsDeligneMumford X)
    (hS : IsDeligneMumford S) (hf : hasAffineNodalSchemeCharts f)
    (line : Mod[X])
    (chart : ∀ U : NodalSchemeChart f, NodalTraceChartComparison (hX := hX) (hS := hS) line U) :
    (∀ i : ℤ, SheafOfModules.isQuasicoherent (ringCatSheaf (Oet[S]))
        ((DerivedCategory.homologyFunctor (Mod[S]) i).obj (nodalLineImage f hX hS line))) ∧
      (nodalLineImage f hX hS line).IsGE (-1) ∧ (nodalLineImage f hX hS line).IsLE 0 := by
  let T := S
  have hT : IsDeligneMumford T := hS
  -- Refine an étale scheme atlas around each point.
  obtain ⟨A, a, haEt, haSurj⟩ := hT.exists_etale_atlas
  have hchart (x : A) := (hasAffineNodalSchemeCharts_iff f).mp hf A a x
  let U : A → NodalSchemeChart f := fun x => (hchart x).choose
  let r : ∀ x : A, (U x).base ⟶ A := fun x => (hchart x).choose_spec.choose
  have hrEt : ∀ x : A, Etale (r x) := fun x => (hchart x).choose_spec.choose_spec.2.1
  have hry : ∀ x : A, ∃ y : (U x).base, r x y = x :=
    fun x => (hchart x).choose_spec.choose_spec.2.2.1
  have hcell : ∀ x : A,
      Nonempty (Cell(schemeStack (U x).base, T; (schemeStackMap (r x)).vcomp a, (U x).toBase)) :=
    fun x => (hchart x).choose_spec.choose_spec.2.2.2
  let V : A → Scheme.{u} := fun x => (U x).base
  let v : ∀ x : A, StackInGroupoids.Hom (schemeStack (V x)) T := fun x => (U x).toBase
  let hVi : ∀ x : A, IsDeligneMumford (schemeStack (V x)) := fun x => DM[V x]
  have hv : ∀ x : A, IsRepresentableWith (HoldsViaSome @Etale) (v x) := by
    intro x
    have : Etale (r x) := hrEt x
    have hcomp : IsRepresentableWith (HoldsViaSome @Etale) ((schemeStackMap (r x)).vcomp a) := by
      rw [HodgeAtoms.schemeStackMap_def]
      exact HodgeAtoms.Stack.isRepresentableWith_etale_ofPresheafHom_vcomp (r x) a haEt
    obtain ⟨e⟩ := hcell x
    exact HodgeAtoms.Stack.isRepresentableWith_of_iso e hcomp
  have hjoint : ∀ (S : Scheme.{u}) (t : StackInGroupoids.Hom (schemeStack S) T) (s : S),
      ∃ (x : A) (R : SpaceRep (v x) t) (y : Points R.space),
        Points.map R.toBase y = schemePoint S s := by
    intro S t s
    obtain ⟨W, w, u, _, _, ⟨z, hz⟩, ⟨eW⟩⟩ :=
      HodgeAtoms.Stack.exists_affine_etale_lift_through_atlas a haEt haSurj t s
    let x : A := u z
    obtain ⟨y₀, hy₀⟩ := hry x
    obtain ⟨eU⟩ := hcell x
    obtain ⟨R, _⟩ := (hv x).2.2 S t
    obtain ⟨q, -, hq₂⟩ := AlgebraicGeometry.Scheme.Pullback.exists_preimage_pullback y₀ z hy₀
    let Z : Scheme.{u} := pullback (r x) u
    let k : Z ⟶ V x := pullback.fst (r x) u
    let p₂ : Z ⟶ W := pullback.snd (r x) u
    let l : Z ⟶ S := p₂ ≫ w
    let θ₁ : ((v x).app ⟨Opposite.op Z⟩).toFunctor.obj (ULift.up (Discrete.mk k)) ≅
        (a.app ⟨Opposite.op Z⟩).toFunctor.obj (ULift.up (Discrete.mk (k ≫ r x))) :=
      (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp eU.symm ⟨Opposite.op Z⟩)).app
        (ULift.up (Discrete.mk k))
    let θ₂ : (a.app ⟨Opposite.op Z⟩).toFunctor.obj (ULift.up (Discrete.mk (k ≫ r x))) ≅
        (a.app ⟨Opposite.op Z⟩).toFunctor.obj (ULift.up (Discrete.mk (p₂ ≫ u))) :=
      eqToIso (congrArg
        (fun m : Z ⟶ A => (a.app ⟨Opposite.op Z⟩).toFunctor.obj (ULift.up (Discrete.mk m)))
        pullback.condition)
    let θ₃ : (a.app ⟨Opposite.op Z⟩).toFunctor.obj (ULift.up (Discrete.mk (p₂ ≫ u))) ≅
        (t.app ⟨Opposite.op Z⟩).toFunctor.obj (ULift.up (Discrete.mk l)) :=
      (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp eW.symm ⟨Opposite.op Z⟩)).app
        (ULift.up (Discrete.mk p₂))
    obtain ⟨m, -, hmBase⟩ := R.exists_map_of_iso k l (θ₁ ≪≫ θ₂ ≪≫ θ₃)
    refine ⟨x, R, Points.map m (schemePoint Z q), ?_⟩
    rw [← pointsMap_comp, hmBase, schemePoint_map]
    change schemePoint S (w (pullback.snd (r x) u q)) = schemePoint S s
    rw [hq₂, hz]
  refine nodalEtaleAmplitudeDescent hT V v hv hjoint _ ?_
  intro x
  let C := U x
  letI : PrestableFamily C.family := C.prestable
  letI : CompactSpace C.base := C.baseCompact
  letI : QuasiSeparatedSpace C.base := C.baseQuasiSeparated
  letI : CompactSpace C.curve := QuasiCompact.compactSpace_of_compactSpace C.family
  letI : QuasiSeparatedSpace C.curve := quasiSeparatedSpace_of_quasiSeparated C.family
  exact nodalLiftAmplitude C.base _ _ (chart C).image (nodalDirectImageAmplitude C.family)

end HodgeAtoms
