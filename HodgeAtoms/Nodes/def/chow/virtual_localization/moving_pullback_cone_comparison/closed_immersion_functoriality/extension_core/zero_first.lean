module
public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.«def».chow.virtual_localization.induced_normal_cone_embedding.api
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.induced_normal_cone_embedding_exists.flat_base_change
public import HodgeAtoms.Nodes.«def».chow.refined_gysin_geometry_public.bundleChartSection
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.conormal_square_map
public import HodgeAtoms.Nodes.Concepts.bf_marked_cone_common_bundle.chart_section
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.gw_nodal_grr.nodal_virtual_class_conormal_degree_one_mono
import HodgeAtoms.Nodes.«def».chow.virtual_localization.conormal_surjection_pullback_public.inducedPullbackCompat_helpers.bundle_pullback_map_iso

public section
open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open Pseudofunctor.CoGrothendieck (map)
open scoped AlgebraicGeometry MonoidalCategory
namespace HodgeAtoms.Stack
universe u
set_option backward.isDefEq.respectTransparency false

/-- The projection of the embedded cone point has the linear form pulled
back from the square, without choosing a cone point in the target. -/
theorem coneSpecialization_zeroFirst {Z X : StackInGroupoids.{u}}
    (b : StackInGroupoids.Hom Z X) (N : StackFiniteLocallyFreeModule X)
    (E : StackFiniteLocallyFreeModule Z) (π : E.carrier ⟶ (stackFiniteLocallyFree_pullback b N).carrier)
    {x y : Z.toSchPseudofunctor.CoGrothendieck} {z : X.toSchPseudofunctor.CoGrothendieck}
    (f : x ⟶ y) (g : (map b).obj y ⟶ z)
    {T T' : Scheme.{u}} {i : z.base ⟶ T} {i' : y.base ⟶ T'} {r : T' ⟶ T}
    [AlgebraicGeometry.IsClosedImmersion i] [AlgebraicGeometry.IsClosedImmersion i']
    (sq : i' ≫ r = g.base ≫ i)
    (q : (N.pullback z).dual.obj ⟶ i.conormal.obj)
    (q' : (E.pullback y).dual.obj ⟶ i'.conormal.obj)
    (hq : (dualPullbackIsoOfIso g.base _ _ (stackFiniteLocallyFree_trans N g)).hom ≫
        (FiniteLocallyFreeSheaf.dualFunctor.map (stackFiniteLocallyFree_pullbackHom π y).op).hom ≫ q' =
      (Scheme.Modules.pullback g.base).map q ≫ conormalSquareMap sq)
    (v' : Over.mk f.base ⟶ Over.mk i'.normalConeToBase) :
    let l := (map b).map f ≫ g
    let ℓ := relativeSpecSymmetricAlgebraPullbackHomEquiv i'.conormal (Over.mk f.base)
      (v' ≫ (MorphismProperty.Over.forget _ _ y.base).map i'.normalConeToNormalSheafOver)
    ∃ u : Over.mk l.base ⟶ (MorphismProperty.Over.forget _ _ z.base).obj
          ((totalSpaceScheme z.base).obj (N.pullback z)),
      π.val.app (op x) (bundleChartSection E f (v' ≫ normalConeToTotalSpace i' (E.pullback y) q')) =
        bundleChartSection N l u ∧
      relativeSpecSymmetricAlgebraPullbackHomEquiv
        ((FiniteLocallyFreeSheaf.toQuasicoherent z.base).obj (N.pullback z).dual) (Over.mk l.base) u =
        (Scheme.Modules.pullbackComp f.base g.base).inv.app (N.pullback z).dual.obj ≫
          (Scheme.Modules.pullback f.base).map ((Scheme.Modules.pullback g.base).map q ≫
            conormalSquareMap sq) ≫ ℓ := by
  intro l ℓ
  let φ := stackFiniteLocallyFree_pullbackHom π y
  let F := N.pullback ((map b).obj y)
  let Q : F.dual.obj ⟶ i'.conormal.obj := (FiniteLocallyFreeSheaf.dualFunctor.map φ.op).hom ≫ q'
  let t := v' ≫ normalConeToTotalSpace i' F Q
  refine ⟨(Over.map g.base).map t ≫ bundleChartTransition N g, ?_, ?_⟩
  · refine (carrierMap_bundleChartSection (E := E) (F := stackFiniteLocallyFree_pullback b N) π f _).trans ?_
    rw [Category.assoc, normalConeToTotalSpace_comp_totalSpaceScheme_map]
    refine (bundleChartSection_pullback_eq b N f t).trans ?_
    exact (bundleChartSection_transition N ((map b).map f) g t).symm
  rw [bundleChartTransition_eq N g]
  let S := Over.mk f.base
  let R := (Over.map g.base).obj S
  let d := dualPullbackIsoOfIso g.base (N.pullback z) F (stackFiniteLocallyFree_trans N g)
  let κ := conormalSquareMap sq
  refine (linearForm_map_comp_totalSpacePullbackFst g.base (N.pullback z) F
    (stackFiniteLocallyFree_trans N g) t).trans ?_
  let P := Scheme.Modules.pullback S.hom
  have hl : P.map d.hom ≫ P.map Q ≫ ℓ =
      P.map ((Scheme.Modules.pullback g.base).map q ≫ κ) ≫ ℓ :=
    (P.map_comp_assoc _ _ _).symm.trans (congrArg (fun k => P.map k ≫ ℓ) hq)
  exact congrArg (_ ≫ ·) ((congrArg (_ ≫ ·)
    (normalConeToTotalSpace_linearForm i' F Q v')).trans hl)
end HodgeAtoms.Stack
