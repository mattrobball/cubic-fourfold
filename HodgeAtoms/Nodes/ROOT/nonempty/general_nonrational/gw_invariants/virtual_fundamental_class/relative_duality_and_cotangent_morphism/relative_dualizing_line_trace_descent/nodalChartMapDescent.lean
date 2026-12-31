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
import HodgeAtoms.Nodes.«def».stack_layer.points.map
import HodgeAtoms.Nodes.«def».stack_layer.scheme_point.api.schemePoint_map
import HodgeAtoms.Nodes.«def».stack_layer.users.chow_quotient.normalization_from_coarse_affine_source_descent_cover_finite.atlas_local_lift
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.scheme_stack_map_representable_etale
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.equivariant_qcoh_derived_category_public.schemeStack_isDeligneMumford
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.is_representable_with_of_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.perfect_amplitude_qc_bounded
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.stable_map_intrinsic_relative_normal_cone_from_pieces.dm_to_artin_relative_cone_embedding_charts.atlas_lifts
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.hasAffineNodalSchemeCharts.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodalChartMapDescent.affineCharts
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodalChartMapDescent.sliceHomCompatible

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


local notation "Unit[" X "]" => Functor.obj (Single[X]) (SheafOfModules.unit (ringCatSheaf (Oet[X])))
local notation "DM[" T "]" => algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj T)

/-- For a morphism admitting affine nodal charts, maps from the chart pullbacks of a nonpositive complex to the structure sheaf compatible under refinements between affine bases come from a global derived map on all affine bases. -/
theorem nodalChartMapDescent {X S : StackInGroupoids.{u}}
    (f : StackInGroupoids.Hom X S) (hX : IsDeligneMumford X)
    (hS : IsDeligneMumford S) (hf : hasAffineNodalSchemeCharts f)
    (K : DerivedCategory (Mod[S])) (hle : K.IsLE 0)
    (α : ∀ U : NodalSchemeChart f, (L(E[U.toBase,hS,DM[U.base]])).obj K ⟶ Unit[schemeStack U.base])
    (hc : ∀ {U V} (r : NodalChartRefinement U V), IsAffine V.base → IsAffine U.base →
      (dmEtaleDerivedTriangleComparison U.toBase (schemeStackMap r.baseMap) V.toBase
        r.baseCell (DM[U.base]) hS (DM[V.base])).inv.app K ≫
        (L(E[schemeStackMap r.baseMap,DM[U.base],DM[V.base]])).map (α U) ≫
          etaleStructureSheafPullback (schemeStackMap r.baseMap) (DM[U.base]) (DM[V.base]) = α V) :
    ∃ τ : K ⟶ Unit[S], ∀ U : NodalSchemeChart f, IsAffine U.base →
      (L(E[U.toBase,hS,DM[U.base]])).map τ ≫ etaleStructureSheafPullback U.toBase hS (DM[U.base]) = α U := by
  classical
  let _ := hX
  have hgen : ∀ (hDM : ∀ T : Scheme.{u}, IsDeligneMumford (schemeStack T))
      (α' : ∀ U : NodalSchemeChart f,
        (L(E[U.toBase, hS, hDM U.base])).obj K ⟶ Unit[schemeStack U.base])
      (_hc' : ∀ {U V} (r : NodalChartRefinement U V), IsAffine V.base → IsAffine U.base →
        (dmEtaleDerivedTriangleComparison U.toBase (schemeStackMap r.baseMap) V.toBase
          r.baseCell (hDM U.base) hS (hDM V.base)).inv.app K ≫
          (L(E[schemeStackMap r.baseMap, hDM U.base, hDM V.base])).map (α' U) ≫
            etaleStructureSheafPullback (schemeStackMap r.baseMap) (hDM U.base) (hDM V.base) = α' V),
      ∃ τ : K ⟶ Unit[S], ∀ U : NodalSchemeChart f, IsAffine U.base →
        (L(E[U.toBase, hS, hDM U.base])).map τ ≫
          etaleStructureSheafPullback U.toBase hS (hDM U.base) = α' U := by
    intro hDM
    have hDM_eq : hDM = (fun T : Scheme.{u} => schemeStack_isDeligneMumford T) := Subsingleton.elim _ _
    subst hDM_eq
    intro α' hc'
    -- Step 0: Choose an étale scheme atlas of `S` and refine around each point by `hf`.
    obtain ⟨A, a, haEt, haSurj⟩ := hS.exists_etale_atlas
    have hchart (x : A) := (hasAffineNodalSchemeCharts_iff f).mp hf A a x
    let U : A → NodalSchemeChart f := fun x => (hchart x).choose
    let r : ∀ x : A, (U x).base ⟶ A := fun x => (hchart x).choose_spec.choose
    have hAff : ∀ x : A, IsAffine (U x).base := fun x => (hchart x).choose_spec.choose_spec.1
    have hrEt : ∀ x : A, Etale (r x) := fun x => (hchart x).choose_spec.choose_spec.2.1
    have hry : ∀ x : A, ∃ y : (U x).base, r x y = x :=
      fun x => (hchart x).choose_spec.choose_spec.2.2.1
    have hcell : ∀ x : A,
        Nonempty (Cell(schemeStack (U x).base, S; (schemeStackMap (r x)).vcomp a, (U x).toBase)) :=
      fun x => (hchart x).choose_spec.choose_spec.2.2.2
    have hv : ∀ x : A, IsRepresentableWith (HoldsViaSome @Etale) (U x).toBase := by
      intro x
      have : Etale (r x) := hrEt x
      have hcomp : IsRepresentableWith (HoldsViaSome @Etale) ((schemeStackMap (r x)).vcomp a) := by
        rw [HodgeAtoms.schemeStackMap_def]
        exact HodgeAtoms.Stack.isRepresentableWith_etale_ofPresheafHom_vcomp (r x) a haEt
      obtain ⟨e⟩ := hcell x
      exact HodgeAtoms.Stack.isRepresentableWith_of_iso e hcomp
    have hjoint : ∀ (T : Scheme.{u}) (t : StackInGroupoids.Hom (schemeStack T) S) (s : T),
        ∃ (x : A) (R : SpaceRep (U x).toBase t) (y : Points R.space),
          Points.map R.toBase y = schemePoint T s := by
      intro T t s
      obtain ⟨W, w, u, _, _, ⟨z, hz⟩, ⟨eW⟩⟩ :=
        HodgeAtoms.Stack.exists_affine_etale_lift_through_atlas a haEt haSurj t s
      let x : A := u z
      obtain ⟨y₀, hy₀⟩ := hry x
      obtain ⟨eU⟩ := hcell x
      obtain ⟨R, _⟩ := (hv x).2.2 T t
      obtain ⟨q, -, hq₂⟩ := AlgebraicGeometry.Scheme.Pullback.exists_preimage_pullback y₀ z hy₀
      let P : Scheme.{u} := pullback (r x) u
      let k : P ⟶ (U x).base := pullback.fst (r x) u
      let p₂ : P ⟶ W := pullback.snd (r x) u
      let l : P ⟶ T := p₂ ≫ w
      let θ₁ : ((U x).toBase.app ⟨Opposite.op P⟩).toFunctor.obj (ULift.up (Discrete.mk k)) ≅
          (a.app ⟨Opposite.op P⟩).toFunctor.obj (ULift.up (Discrete.mk (k ≫ r x))) :=
        (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp eU.symm ⟨Opposite.op P⟩)).app
          (ULift.up (Discrete.mk k))
      let θ₂ : (a.app ⟨Opposite.op P⟩).toFunctor.obj (ULift.up (Discrete.mk (k ≫ r x))) ≅
          (a.app ⟨Opposite.op P⟩).toFunctor.obj (ULift.up (Discrete.mk (p₂ ≫ u))) :=
        eqToIso (congrArg
          (fun m : P ⟶ A => (a.app ⟨Opposite.op P⟩).toFunctor.obj (ULift.up (Discrete.mk m)))
          pullback.condition)
      let θ₃ : (a.app ⟨Opposite.op P⟩).toFunctor.obj (ULift.up (Discrete.mk (p₂ ≫ u))) ≅
          (t.app ⟨Opposite.op P⟩).toFunctor.obj (ULift.up (Discrete.mk l)) :=
        (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp eW.symm ⟨Opposite.op P⟩)).app
          (ULift.up (Discrete.mk p₂))
      obtain ⟨m, -, hmBase⟩ := R.exists_map_of_iso k l (θ₁ ≪≫ θ₂ ≪≫ θ₃)
      refine ⟨x, R, Points.map m (schemePoint P q), ?_⟩
      rw [← pointsMap_comp, hmBase, schemePoint_map]
      change schemePoint T (w (pullback.snd (r x) u q)) = schemePoint T s
      rw [hq₂, hz]
    have hcover : (etaleTopology S.toSchPseudofunctor).CoversTop
        (fun x : A => ⟨AlgSpace.ofScheme.obj (U x).base, (U x).toBase, hv x⟩) :=
      jointEtaleCharts_coversTop hS (fun x => (U x).base) (fun x => (U x).toBase) hv hjoint
    -- Step 1–2: Glue a global derived map `τ` matching `α'` on the atlas charts.
    obtain ⟨τ, hτ_atlas⟩ :=
      nodalChartMapDescent_atlasGluing hS hf K hle α' hc' U hAff hv hcover
    -- Step 3: Extend compatibility to every affine nodal scheme chart.
    refine ⟨τ, ?_⟩
    exact nodalChartMapDescent_affineCharts (X := X) (S := S) (f := f)
      hS hf K hle α' hc' A a haEt haSurj U r hAff hrEt hry hcell τ hτ_atlas
  exact hgen (fun T => DM[T]) α hc

end HodgeAtoms
