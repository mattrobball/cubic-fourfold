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
import Mathlib.AlgebraicGeometry.Morphisms.Etale
import Mathlib.AlgebraicGeometry.Morphisms.QuasiSeparated
import Mathlib.AlgebraicGeometry.PullbackCarrier
import Mathlib.CategoryTheory.Functor.ReflectsIso.Jointly
import TauCeti.Algebra.Homology.DerivedCategory.ExactFunctor
import StacksFrontier.AlgebraicGeometry.TopDegreeBaseChange.TopDegreePullbackNaturality
import HodgeAtoms.Nodes.«def».derived_structure_sheaf_pushforward_unit.api
import HodgeAtoms.Nodes.«def».stack_layer.discrete_hom
import HodgeAtoms.Nodes.«def».stack_layer.discrete_hom_composition_public.mapNatTransHomOfStrongTransIso
import HodgeAtoms.Nodes.«def».stack_layer.points.map
import HodgeAtoms.Nodes.«def».chow.virtual_localization.induced_normal_cone_embedding_public.schemeStackMapCompIso
import HodgeAtoms.Nodes.«def».stack_layer.scheme_point.api.schemePoint_map
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.two_cartesian_square_at.api
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.scheme_stack_map_representable_etale
import HodgeAtoms.Nodes.Concepts.scheme_pullback_is_two_cartesian
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.perfect_amplitude_qc_bounded
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.stable_map_intrinsic_relative_normal_cone_from_pieces.dm_to_artin_relative_cone_embedding_charts.atlas_lifts
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.representable_projection_descent.dm_derived_flat_base_change_iso.etale_base_change.etale_module_pullback_exactness
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_total_left_pullback.derived_pullback_structures
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.trace_duality_base_change.structure_sheaf_pullback_paste
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.square.compose_square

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

/-- Given a nonpositive complex and maps from its chart pullbacks to the structure sheaf compatible under affine open restrictions, a global map inducing them on charts with affine base induces them on every chart. -/
theorem nodalChartMapLocality {X S : StackInGroupoids.{u}}
    (f : StackInGroupoids.Hom X S) (hX : IsDeligneMumford X)
    (hS : IsDeligneMumford S) (hf : hasAffineNodalSchemeCharts f)
    (K : DerivedCategory (Mod[S])) (hle : K.IsLE 0)
    (α : ∀ U : NodalSchemeChart f, (L(E[U.toBase,hS,DM[U.base]])).obj K ⟶ Unit[schemeStack U.base])
    (hc : ∀ {U V} (r : NodalChartRefinement U V), IsAffine V.base → IsOpenImmersion r.baseMap →
      (dmEtaleDerivedTriangleComparison U.toBase (schemeStackMap r.baseMap) V.toBase
        r.baseCell (DM[U.base]) hS (DM[V.base])).inv.app K ≫
        (L(E[schemeStackMap r.baseMap,DM[U.base],DM[V.base]])).map (α U) ≫
          etaleStructureSheafPullback (schemeStackMap r.baseMap) (DM[U.base]) (DM[V.base]) = α V)
    (τ : K ⟶ Unit[S])
    (ha : ∀ U : NodalSchemeChart f, IsAffine U.base →
      (L(E[U.toBase,hS,DM[U.base]])).map τ ≫ etaleStructureSheafPullback U.toBase hS (DM[U.base]) = α U) (U : NodalSchemeChart f) :
    (L(E[U.toBase,hS,DM[U.base]])).map τ ≫ etaleStructureSheafPullback U.toBase hS (DM[U.base]) = α U := by
  let KU : DerivedCategory (Mod[schemeStack U.base]) := (L(E[U.toBase, hS, DM[U.base]])).obj K
  let lhs : KU ⟶ Unit[schemeStack U.base] :=
    (L(E[U.toBase, hS, DM[U.base]])).map τ ≫ etaleStructureSheafPullback U.toBase hS (DM[U.base])
  -- Step 1: Cover U.base by its affine open cover and build the pulled-back affine nodal charts.
  let cov := U.base.affineCover
  let Vbase : cov.I₀ → Scheme.{u} := fun i => cov.X i
  let v : ∀ i : cov.I₀, StackInGroupoids.Hom (schemeStack (Vbase i)) (schemeStack U.base) :=
    fun i => schemeStackMap (cov.f i)
  let hVi : ∀ i : cov.I₀, IsDeligneMumford (schemeStack (Vbase i)) := fun i => DM[Vbase i]
  have haff : ∀ i : cov.I₀, IsAffine (Vbase i) := fun i => inferInstance
  have hopen : ∀ i : cov.I₀, IsOpenImmersion (cov.f i) := fun i => inferInstance
  have hv : ∀ i : cov.I₀, IsRepresentableWith (HoldsViaSome @Etale) (v i) := by
    intro i
    have : IsOpenImmersion (cov.f i) := hopen i
    exact HodgeAtoms.Stack.schemeStackMap_representableEtale (cov.f i)
  -- Step 2: Pull back lhs and α U along each affine open cover map and identify them using hc, ha,
  -- dmEtaleDerivedTriangleComparison naturality, and etaleStructureSheafPullback_paste.
  have hL_eq : ∀ i : cov.I₀,
      (L(E[v i, DM[U.base], hVi i])).map lhs = (L(E[v i, DM[U.base], hVi i])).map (α U) := by
    intro i
    let gi : Vbase i ⟶ U.base := cov.f i
    let Ci : Scheme.{u} := pullback U.family gi
    let ki : Ci ⟶ U.curve := pullback.fst U.family gi
    let pi : Ci ⟶ Vbase i := pullback.snd U.family gi
    have sqScheme : IsPullback ki pi U.family gi := IsPullback.of_hasPullback U.family gi
    have : IsAffine (Vbase i) := haff i
    have : IsOpenImmersion gi := hopen i
    have : TauCeti.AlgebraicGeometry.PrestableFamily U.family := U.prestable
    obtain ⟨Q, hQ1, hQ2, hQ3⟩ := HodgeAtoms.Stack.schemePullbackIsTwoCartesian sqScheme
    let t : Square[(schemeStack Ci).toSchPseudofunctor;
        schemeStackMap ki, schemeStackMap pi; schemeStackMap U.family, schemeStackMap gi] :=
      HodgeAtoms.Stack.TwoCartesianSquareAt.mk Q hQ1 hQ2 hQ3
    have htcell : (cartesianSquareCell t).hom = (schemeNodalSquareCell sqScheme).hom :=
      @Subsingleton.elim _ (HodgeAtoms.Stack.subsingleton_strongTrans_hom_schemeStack _ _) _ _
    obtain ⟨outer, houter⟩ := HodgeAtoms.Stack.exists_cartesianSquareCell_hcomp U.cartesian t
    let W : NodalSchemeChart f :=
      { base := Vbase i
        baseCompact := AlgebraicGeometry.Scheme.compactSpace_of_isAffine (Vbase i)
        baseQuasiSeparated := AlgebraicGeometry.quasiSeparatedSpace_of_isAffine (Vbase i)
        curve := Ci
        toBase := (schemeStackMap gi).vcomp U.toBase
        toCurve := (schemeStackMap ki).vcomp U.toCurve
        family := pi
        prestable := TauCeti.AlgebraicGeometry.PrestableFamily.pullback_snd U.family gi
        cartesian := outer }
    let r : NodalChartRefinement U W :=
      { baseMap := gi
        curveMap := ki
        cartesian := sqScheme
        baseCell := Iso.refl _
        curveCell := Iso.refl _
        coheres := by
          apply Iso.ext
          dsimp only [W]
          simp only [Iso.trans_hom, Iso.refl_hom, Bicategory.whiskerRightIso_hom,
            Bicategory.whiskerLeftIso_hom, Bicategory.id_whiskerRight, Category.id_comp, asIso_hom]
          have hw := Bicategory.whiskerLeft_id (B := SchPseudofunctor.{u})
            (schemeStackMap pi) ((schemeStackMap gi).vcomp U.toBase)
          erw [hw, Category.comp_id]
          exact houter.trans (congrArg (Bicategory.rightAdjointSquare.hcomp (B := SchPseudofunctor.{u})
            (cartesianSquareCell U.cartesian).hom) htcell) }
    let tri := dmEtaleDerivedTriangleComparison U.toBase (v i) W.toBase r.baseCell
      (DM[U.base]) hS (hVi i)
    have hnatτ : tri.inv.app K ≫
        (L(E[v i, DM[U.base], hVi i])).map ((L(E[U.toBase, hS, DM[U.base]])).map τ) =
      (L(E[W.toBase, hS, hVi i])).map τ ≫ tri.inv.app Unit[S] :=
      (tri.inv.naturality τ).symm
    have hpaste := etaleStructureSheafPullback_paste U.toBase (v i) W.toBase r.baseCell
      (DM[U.base]) hS (hVi i)
    have hlhs_pull :
        tri.inv.app K ≫ (L(E[v i, DM[U.base], hVi i])).map lhs ≫
            etaleStructureSheafPullback (v i) (DM[U.base]) (hVi i) = α W := by
      calc tri.inv.app K ≫ (L(E[v i, DM[U.base], hVi i])).map lhs ≫
              etaleStructureSheafPullback (v i) (DM[U.base]) (hVi i)
          = (tri.inv.app K ≫
              (L(E[v i, DM[U.base], hVi i])).map ((L(E[U.toBase, hS, DM[U.base]])).map τ)) ≫
            ((L(E[v i, DM[U.base], hVi i])).map (etaleStructureSheafPullback U.toBase hS (DM[U.base])) ≫
              etaleStructureSheafPullback (v i) (DM[U.base]) (hVi i)) := by
            simp only [lhs, Functor.map_comp, Category.assoc]
        _ = ((L(E[W.toBase, hS, hVi i])).map τ ≫ tri.inv.app Unit[S]) ≫
            (tri.hom.app Unit[S] ≫ etaleStructureSheafPullback W.toBase hS (hVi i)) := by
            rw [hnatτ, ← hpaste]
        _ = (L(E[W.toBase, hS, hVi i])).map τ ≫ etaleStructureSheafPullback W.toBase hS (hVi i) := by
            rw [Category.assoc, Iso.inv_hom_id_app_assoc]
        _ = α W := ha W (haff i)
    have hα_pull :
        tri.inv.app K ≫ (L(E[v i, DM[U.base], hVi i])).map (α U) ≫
            etaleStructureSheafPullback (v i) (DM[U.base]) (hVi i) = α W :=
      hc r (haff i) (hopen i)
    have : IsIso (etaleStructureSheafPullback (v i) (DM[U.base]) (hVi i)) :=
      etaleStructureSheafPullback_isIso (v i) (DM[U.base]) (hVi i)
    have heq1 : (L(E[v i, DM[U.base], hVi i])).map lhs ≫
          etaleStructureSheafPullback (v i) (DM[U.base]) (hVi i) =
        (L(E[v i, DM[U.base], hVi i])).map (α U) ≫
          etaleStructureSheafPullback (v i) (DM[U.base]) (hVi i) :=
      (cancel_epi (tri.inv.app K)).mp (hlhs_pull.trans hα_pull.symm)
    exact (cancel_mono (etaleStructureSheafPullback (v i) (DM[U.base]) (hVi i))).mp heq1
  -- Step 3: Reduce to H⁰ via hom_ext_singleFunctor_of_isLE, then use joint faithfulness on the cover.
  have hKU : (DerivedCategory.TStructure.t (C := Mod[schemeStack U.base])).IsLE KU 0 :=
    (CategoryTheory.Sheaf.ringedToposTotalLeftPullback_structures
      (Oet[S]) (Oet[schemeStack U.base]) E[U.toBase, hS, DM[U.base]]).2.1 0 K hle
  apply Stacks.AlgebraicGeometry.TopDegreeBaseChange.hom_ext_singleFunctor_of_isLE KU 0 hKU
    (SheafOfModules.unit (ringCatSheaf (Oet[schemeStack U.base])))
  have hjoint : ∀ (T : Scheme.{u})
      (t : StackInGroupoids.Hom (schemeStack T) (schemeStack U.base)) (x : T),
      ∃ (i : cov.I₀) (R : SpaceRep (v i) t) (y : Points R.space),
        Points.map R.toBase y = schemePoint T x := by
    intro T t x
    let φ : T ⟶ U.base := yoneda.preimage (homOfStrongTrans t)
    have hφ : yoneda.map φ = homOfStrongTrans t := yoneda.map_preimage _
    obtain ⟨i, y₀, hy₀⟩ := cov.exists_eq (φ x)
    obtain ⟨R, _⟩ := (hv i).2.2 T t
    obtain ⟨q, -, hq₂⟩ := AlgebraicGeometry.Scheme.Pullback.exists_preimage_pullback y₀ x hy₀
    let Z : Scheme.{u} := pullback (cov.f i) φ
    let k : Z ⟶ Vbase i := pullback.fst (cov.f i) φ
    let l : Z ⟶ T := pullback.snd (cov.f i) φ
    let eT : Cell(schemeStack T, schemeStack U.base; schemeStackMap φ, t) := by
      rw [HodgeAtoms.schemeStackMap_def, hφ]
      exact mapNatTransHomOfStrongTransIso t
    have hkl : ((v i).app ⟨Opposite.op Z⟩).toFunctor.obj (ULift.up (Discrete.mk k)) =
        ((schemeStackMap φ).app ⟨Opposite.op Z⟩).toFunctor.obj (ULift.up (Discrete.mk l)) := by
      dsimp only [v]
      rw [HodgeAtoms.schemeStackMap_def, HodgeAtoms.schemeStackMap_def]
      exact congrArg (fun g : Z ⟶ U.base =>
        (ULift.up (Discrete.mk g) : (schemeStack U.base).toSchPseudofunctor.obj ⟨Opposite.op Z⟩))
        (show k ≫ cov.f i = l ≫ φ from pullback.condition)
    let θ₁ : ((v i).app ⟨Opposite.op Z⟩).toFunctor.obj (ULift.up (Discrete.mk k)) ≅
        ((schemeStackMap φ).app ⟨Opposite.op Z⟩).toFunctor.obj (ULift.up (Discrete.mk l)) :=
      eqToIso hkl
    let θ₂ : ((schemeStackMap φ).app ⟨Opposite.op Z⟩).toFunctor.obj (ULift.up (Discrete.mk l)) ≅
        (t.app ⟨Opposite.op Z⟩).toFunctor.obj (ULift.up (Discrete.mk l)) :=
      (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp eT ⟨Opposite.op Z⟩)).app
        (ULift.up (Discrete.mk l))
    obtain ⟨m, -, hmBase⟩ := R.exists_map_of_iso k l (θ₁ ≪≫ θ₂)
    refine ⟨i, R, Points.map m (schemePoint Z q), ?_⟩
    rw [← pointsMap_comp, hmBase, schemePoint_map]
    change schemePoint T (pullback.snd (cov.f i) φ q) = schemePoint T x
    rw [hq₂]
  let Pmap (i : cov.I₀) :=
    modulePullback.{u + 1} (Oet[schemeStack U.base]) (Oet[schemeStack (Vbase i)])
      E[v i, DM[U.base], hVi i]
  let Lmap (i : cov.I₀) :=
    ringedToposTotalLeftPullback (Oet[schemeStack U.base]) (Oet[schemeStack (Vbase i)])
      E[v i, DM[U.base], hVi i]
  have hexact (i : cov.I₀) :=
    HodgeAtoms.Stack.etaleModulePullback_exact_and_kInjective (v i) (DM[U.base]) (hVi i) (hv i)
  have instLim (i : cov.I₀) : PreservesFiniteLimits (Pmap i) := (hexact i).1
  have instColim (i : cov.I₀) : PreservesFiniteColimits (Pmap i) := (hexact i).2.1
  have instAdd (i : cov.I₀) : (Pmap i).Additive := by
    have : PreservesFiniteLimits (Pmap i) := instLim i
    exact Functor.additive_of_preserves_binary_products (Pmap i)
  have hReflect : JointlyReflectIsomorphisms Pmap :=
    @jointEtaleCharts_jointlyReflectIsomorphisms (schemeStack U.base) cov.I₀ (DM[U.base])
      Vbase v hv hjoint hVi instLim instColim
  have instPar (i : cov.I₀) : PreservesLimitsOfShape WalkingParallelPair (Pmap i) :=
    (instLim i).preservesFiniteLimits WalkingParallelPair
  have hFaithful : JointlyFaithful Pmap :=
    @JointlyReflectIsomorphisms.jointlyFaithful _ _ _ _ _ Pmap hReflect instPar _
  apply hFaithful.map_injective
  intro i
  have : PreservesFiniteLimits (Pmap i) := instLim i
  have : PreservesFiniteColimits (Pmap i) := instColim i
  have : (Pmap i).Additive := instAdd i
  have hStr := CategoryTheory.Sheaf.ringedToposTotalLeftPullback_structures
    (Oet[schemeStack U.base]) (Oet[schemeStack (Vbase i)]) E[v i, DM[U.base], hVi i]
  obtain ⟨hIso, -⟩ := hStr.2.2
  let eLift : (Pmap i).mapDerivedCategory ≅ Lmap i := @asIso _ _ _ _ _ hIso
  let e : Lmap i ⋙ H₀[schemeStack (Vbase i)] ≅ H₀[schemeStack U.base] ⋙ Pmap i :=
    Functor.isoWhiskerRight eLift.symm _ ≪≫
      (Functor.mapDerivedCategoryCompHomologyFunctorIso (Pmap i)) 0
  have hnat : ∀ g : KU ⟶ Unit[schemeStack U.base],
      (Pmap i).map ((H₀[schemeStack U.base]).map g) =
        e.inv.app KU ≫ (H₀[schemeStack (Vbase i)]).map ((Lmap i).map g) ≫
          e.hom.app (Unit[schemeStack U.base]) := by
    intro g
    have hg := e.hom.naturality g
    change (H₀[schemeStack (Vbase i)]).map ((Lmap i).map g) ≫
        e.hom.app (Unit[schemeStack U.base]) =
      e.hom.app KU ≫ (Pmap i).map ((H₀[schemeStack U.base]).map g) at hg
    rw [hg, Iso.inv_hom_id_app_assoc]
  rw [hnat lhs, hnat (α U), hL_eq i]

end HodgeAtoms
