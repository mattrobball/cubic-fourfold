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


local notation "DM[" T "]" => algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj T)
local notation "Single[" X "]" => DerivedCategory.singleFunctor (Mod[X]) 0
local notation "Unit[" X "]" => Functor.obj (Single[X]) (SheafOfModules.unit (ringCatSheaf (Oet[X])))

/-- Let a morphism of Deligne–Mumford stacks with affine nodal scheme charts carry a module on its source whose shifted line image is in degree ≤ 0. A derived morphism to that shifted line image is invertible and two maps from its source to the structure sheaf in degree zero agree if these assertions hold after derived pullback to every chart base. -/
theorem nodalChartTraceMap_ext
    {Y T : StackInGroupoids.{u}} {p : StackInGroupoids.Hom Y T}
    (hY : IsDeligneMumford Y) (hT : IsDeligneMumford T)
    (line : Mod[Y]) (hle : (nodalLineImage p hY hT line).IsLE 0)
    (hp : hasAffineNodalSchemeCharts p)
    {K : DerivedCategory (Mod[T])} (μ : K ⟶ nodalLineImage p hY hT line)
    (α β : K ⟶ Unit[T])
    (h : ∀ V : NodalSchemeChart p, let F := L(E[V.toBase,hT,DM[V.base]])
      IsIso (F.map μ) ∧ F.map α = F.map β) :
    IsIso μ ∧ α = β := by
  -- Step 1: Choose an étale scheme atlas of T and refine around each point by hp.
  obtain ⟨A, a, haEt, haSurj⟩ := hT.exists_etale_atlas
  have hchart (x : A) := (hasAffineNodalSchemeCharts_iff p).mp hp A a x
  let U : A → NodalSchemeChart p := fun x => (hchart x).choose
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
  -- Step 2: Exactness of étale module pullbacks, joint reflection of isomorphisms, and IsIso μ.
  let Pmap (x : A) := modulePullback.{u + 1} (Oet[T]) (Oet[schemeStack (V x)]) E[v x, hT, hVi x]
  let Lmap (x : A) :=
    ringedToposTotalLeftPullback (Oet[T]) (Oet[schemeStack (V x)]) E[v x, hT, hVi x]
  have hexact (x : A) :=
    HodgeAtoms.Stack.etaleModulePullback_exact_and_kInjective (v x) hT (hVi x) (hv x)
  have instLim (x : A) : PreservesFiniteLimits (Pmap x) := (hexact x).1
  have instColim (x : A) : PreservesFiniteColimits (Pmap x) := (hexact x).2.1
  have instAdd (x : A) : (Pmap x).Additive := by
    have : PreservesFiniteLimits (Pmap x) := instLim x
    exact Functor.additive_of_preserves_binary_products (Pmap x)
  have hReflect : JointlyReflectIsomorphisms Pmap :=
    @jointEtaleCharts_jointlyReflectIsomorphisms T A hT V v hv hjoint hVi instLim instColim
  have hμ : IsIso μ := by
    rw [DerivedCategory.isIso_iff]
    intro n
    rw [hReflect.isIso_iff]
    intro x
    have : PreservesFiniteLimits (Pmap x) := instLim x
    have : PreservesFiniteColimits (Pmap x) := instColim x
    have : (Pmap x).Additive := instAdd x
    have : IsIso ((Lmap x).map μ) := (h (U x)).1
    exact (CategoryTheory.Sheaf.ringedToposTotalLeftPullback_isIso_iff_homology
      (Oet[T]) (Oet[schemeStack (V x)]) E[v x, hT, hVi x] μ n).mp inferInstance
  -- Step 3: Transfer D.data.imageLE across μ and deduce α = β via H⁰ and joint faithfulness.
  have : IsIso μ := hμ
  have : (nodalLineImage p hY hT line).IsLE 0 := hle
  have hK : (DerivedCategory.TStructure.t (C := Mod[T])).IsLE K 0 :=
    DerivedCategory.TStructure.t.isLE_of_iso (asIso μ).symm 0
  refine ⟨hμ, Stacks.AlgebraicGeometry.TopDegreeBaseChange.hom_ext_singleFunctor_of_isLE K 0 hK
    (SheafOfModules.unit (ringCatSheaf (Oet[T]))) ?_⟩
  have instPar (x : A) : PreservesLimitsOfShape WalkingParallelPair (Pmap x) :=
    (instLim x).preservesFiniteLimits WalkingParallelPair
  have hFaithful : JointlyFaithful Pmap :=
    @JointlyReflectIsomorphisms.jointlyFaithful _ _ _ _ _ Pmap hReflect instPar _
  apply hFaithful.map_injective
  intro x
  have : PreservesFiniteLimits (Pmap x) := instLim x
  have : PreservesFiniteColimits (Pmap x) := instColim x
  have : (Pmap x).Additive := instAdd x
  have hStr := CategoryTheory.Sheaf.ringedToposTotalLeftPullback_structures
    (Oet[T]) (Oet[schemeStack (V x)]) E[v x, hT, hVi x]
  obtain ⟨hIso, -⟩ := hStr.2.2
  let eLift : (Pmap x).mapDerivedCategory ≅ Lmap x :=
    @asIso _ _ _ _ _ hIso
  let e : Lmap x ⋙ H₀[schemeStack (V x)] ≅ H₀[T] ⋙ Pmap x :=
    Functor.isoWhiskerRight eLift.symm _ ≪≫
      (Functor.mapDerivedCategoryCompHomologyFunctorIso (Pmap x)) 0
  have hnat : ∀ f : K ⟶ Unit[T],
      (Pmap x).map ((H₀[T]).map f) =
        e.inv.app K ≫ (H₀[schemeStack (V x)]).map ((Lmap x).map f) ≫ e.hom.app (Unit[T]) := by
    intro f
    have hf := e.hom.naturality f
    change (H₀[schemeStack (V x)]).map ((Lmap x).map f) ≫ e.hom.app (Unit[T]) =
      e.hom.app K ≫ (Pmap x).map ((H₀[T]).map f) at hf
    rw [hf, Iso.inv_hom_id_app_assoc]
  rw [hnat α, hnat β, (h (U x)).2]

/-- Let a morphism of Deligne–Mumford stacks with affine nodal scheme charts carry a nodal trace descent. A derived morphism to the descended shifted line image is invertible and two maps from its source to the structure sheaf in degree zero agree if these assertions hold after derived pullback to every chart base. -/
theorem nodalSquareTraceExt (tr : SchemeNodalTraceFamily.{u})
    {Y T : StackInGroupoids.{u}} {p : StackInGroupoids.Hom Y T}
    (hY : IsDeligneMumford Y) (hT : IsDeligneMumford T)
    (D : NodalTraceDescent p hY hT tr) (hp : hasAffineNodalSchemeCharts p)
    {K : DerivedCategory (Mod[T])} (μ : K ⟶ nodalLineImage p hY hT D.data.line)
    (α β : K ⟶ Unit[T])
    (h : ∀ V : NodalSchemeChart p, let F := L(E[V.toBase,hT,DM[V.base]])
      IsIso (F.map μ) ∧ F.map α = F.map β) :
    IsIso μ ∧ α = β :=
  nodalChartTraceMap_ext hY hT D.data.line D.data.imageLE hp μ α β h

end HodgeAtoms
