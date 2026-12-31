module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.change.«6113a417b8fdb56890825452».chart_data_public.DifferentialStackModules
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.chart_maps
public import HodgeAtoms.Nodes.Concepts.dm_relative_differential_on_sections
public import TauCeti.AlgebraicGeometry.Modules.Differentials.Pullback
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.dm_conormal_base_change_iso.affine_flat
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.linearization_public.dmBaseDifferentials
import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.exact_right.base_chart
import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.evaluation_transpose
import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.chart_comparison.api
import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.chart_comparison.chart_points
import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.chart_comparison.open_charts
import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.conormal_module.api
import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.differential_chart.affine_differentials
import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.differential_chart.affine_pullback
import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.differential_chart.realization_ext
import HodgeAtoms.Nodes.Concepts.dm_relative_differential_on_sections.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_foundations.inverse_image_sections_locally_pulled_back
import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.TensorAlgebraConstruction

public section

open CategoryTheory AlgebraicGeometry Opposite Limits
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open TauCeti.SheafOfModules (ringCatSheaf)
open HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor.StrongTrans

universe u

namespace HodgeAtoms

variable {F X : StackInGroupoids.{u}} {i : StackInGroupoids.Hom F X}
  {hF : IsDeligneMumford F} {hX : IsDeligneMumford X}

local notation "Chart" => RelativeDifferentialChart (f := i) (hX := hF) (hY := hX)

set_option backward.isDefEq.respectTransparency false in
/-- A function of the target chart, pulled back to an étale scheme `T` over the source chart, is
its pullback along `T ⟶ U_F ⟶ U`. -/
theorem cotangentPulledBackRingSections_chartFunction (c : Chart) (T : c.site)
    (b : Γ(c.target.U, ⊤)) :
    cotangentPulledBackRingSections (inducedEtaleRingedToposMorphism i hX hF).geometric
        (inducedEtaleRingedToposMorphism i hX hF).structureMap
        (dmSectionPairPoint i hX hF (dmChartRestrictedSquare c T)) (dmChartFunction c.target b) =
      dmChartFunction ⟨c.inStack T, T.U, T.chart⟩
        ((dmChartMap c T).appTop (c.schemeMap.appTop b)) := by
  have hs := (ringedInverseImage_sections_locally_pulledBack
    (inducedEtaleRingedToposMorphism i hX hF).geometric
    (structureSheafCommRing X.toSchPseudofunctor)).2
    (inducedEtaleRingedToposMorphism i hX hF).structureMap
    (dmSectionPairPoint i hX hF (dmChartRestrictedSquare c T)) (dmChartFunction c.target b)
  refine hs.trans ((dmStructureMap_chartFunction i hX hF ⟨c.inStack T, T.U, T.chart⟩ c.target
    (dmChartRestrictedSquare c T) b).trans ?_)
  have hr : relativeChartMap i hF hX ⟨c.inStack T, T.U, T.chart⟩ c.target
      (dmChartRestrictedSquare c T) = dmChartMap c T ≫ c.schemeMap := by
    rw [dmChartRestrictedSquare_def]
    refine (relativeChartMap_restrict (i := i) (hX := hX) (hF := hF) (V := c.source)
      (V' := ⟨c.inStack T, T.U, T.chart⟩)
      (sliceChartArrow hF c.source.object T.object) c.target c.square).trans ?_
    exact congrArg (fun m => m ≫ relativeChartMap i hF hX c.source c.target c.square)
      (dmEtaleChartMap_sliceChartArrow hF c.source T)
  rw [hr, Scheme.Hom.comp_appTop]
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- The relative differential `i^* Ω_{X/S} ⟶ Ω_{F/S}` sends the pullback of `d b` at a point of the
inverse image to `d` of the pullback of `b` at that point. -/
theorem dmRelativeDifferential_app_pullback {S : Scheme.{u}}
    (toBaseX : StackInGroupoids.Hom X (schemeStack S))
    (toBaseF : StackInGroupoids.Hom F (schemeStack S))
    (d' : (dmModulePullback i hX hF).obj (dmBaseDifferentials hX toBaseX) ⟶
      dmBaseDifferentials hF toBaseF)
    (hd' : DmRelativeDifferentialOnSections (schemeStack_isDeligneMumford S) hX
      (schemeStack_isDeligneMumford S) hF toBaseX toBaseF i d')
    {W : AlgebraicSpaceEtaleObject X.toSchPseudofunctor}
    {V : AlgebraicSpaceEtaleObject F.toSchPseudofunctor}
    (a : ((inducedEtaleRingedToposMorphism i hX hF).geometric.L.obj
      ((presheafToSheaf (etaleTopology X.toSchPseudofunctor) (Type (u + 1))).obj
        (yoneda.obj W))).obj.obj (op V))
    (b : (structureSheafCommRing X.toSchPseudofunctor).obj.obj (op W)) :
    let ΩX := sheafDifferentialPair
      (inducedEtaleRingedToposMorphism toBaseX (schemeStack_isDeligneMumford S) hX).structureMap
    let ΩF := sheafDifferentialPair
      (inducedEtaleRingedToposMorphism toBaseF (schemeStack_isDeligneMumford S) hF).structureMap
    d'.val.app (op V) (dmEvaluateDirectImage i hX hF _ a
        (((dmModulePullbackAdj i hX hF).unit.app ΩX.1).val.app (op W) (ΩX.2.d b))) =
      ΩF.2.d (X := op V) (cotangentPulledBackRingSections
        (inducedEtaleRingedToposMorphism i hX hF).geometric
        (inducedEtaleRingedToposMorphism i hX hF).structureMap a b) := by
  intro ΩX ΩF
  have h := dmEvaluateDirectImage_transpose i hX hF ΩX.1 ΩF.1 d' a (ΩX.2.d b)
  rw [dmEvaluateDirectImage_eq] at h
  exact h.symm.trans ((dmRelativeDifferentialOnSections_iff (schemeStack_isDeligneMumford S) hX
    (schemeStack_isDeligneMumford S) hF toBaseX toBaseF i d').mp hd' W V a b)

set_option backward.isDefEq.respectTransparency false in
/-- Let `θ : M ⟶ Q` be a map of modules on `F` and `U_F ⟶ U` a chart of `i` by affine schemes over
`Spec R`. If `M` and `Q` have sections `x T b` and `q T b` over étale schemes `T` over the chart,
matching under `θ`, and `M` and `Q` are identified over the chart with the modules of `Ω_{U/R}` and
`Ω_{U_F/R}` so that these sections become `d b`, then `θ` becomes the cotangent map. -/
theorem dmModuleMap_chart_square {M Q : DifferentialStackModules F} (θ : M ⟶ Q)
    (c : Chart) [IsAffine c.source.U] [IsAffine c.target.U] {R : Type u} [CommRing R]
    [c.target.U.Over (Spec (CommRingCat.of R))] [c.source.U.Over (Spec (CommRingCat.of R))]
    [c.schemeMap.IsOver (Spec (CommRingCat.of R))]
    (x : ∀ T : c.site, Γ(c.target.U, ⊤) → M.val.obj (op (c.inStack T)))
    (q : ∀ T : c.site, Γ(T.U, ⊤) → Q.val.obj (op (c.inStack T)))
    (hx : ∀ (T : c.site) (b : Γ(c.target.U, ⊤)), θ.val.app (op (c.inStack T)) (x T b) =
      q T ((dmChartMap c T).appTop (c.schemeMap.appTop b)))
    (eM : (relativeChartRestriction c.source.object).obj M ≅
      etaleModuleRealization c.source.object.V c.source.U c.source.chart.hom
        ((Scheme.Modules.pullback c.schemeMap).obj (c.target.U.relativeDifferentials R))
        (chartDifferentials_isQuasicoherent R c.schemeMap))
    (heM : ∀ (T : c.site) (b : Γ(c.target.U, ⊤)),
      eM.hom.val.app (op T) (x T b) =
        ULift.up ((dmChartMap c T).pullbackSections _ ⊤
          (c.schemeMap.pullbackSections (c.target.U.relativeDifferentials R) ⊤
            ((c.target.U.universalDerivation R).d (X := op ⊤) b))))
    (hN : (c.source.U.relativeDifferentials R).IsQuasicoherent)
    (eN : (relativeChartRestriction c.source.object).obj Q ≅
      etaleModuleRealization c.source.object.V c.source.U c.source.chart.hom
        (c.source.U.relativeDifferentials R) hN)
    (heN : ∀ (T : c.site) (b : Γ(c.source.U, ⊤)),
      eN.hom.val.app (op T) (q T ((dmChartMap c T).appTop b)) =
        ULift.up ((dmChartMap c T).pullbackSections _ ⊤
          ((c.source.U.universalDerivation R).d (X := op ⊤) b))) :
    (relativeChartRestriction c.source.object).map θ ≫ eN.hom =
      eM.hom ≫ etaleModuleRealizationMap c.source.object.V c.source.U c.source.chart.hom
        (chartDifferentials_isQuasicoherent R c.schemeMap) hN (cotangentMap R c.schemeMap) := by
  let ΩU := c.target.U.relativeDifferentials R
  rw [← Iso.inv_comp_eq]
  refine etaleRealization_ext_of_affine_span c.source.chart.hom
    ((Scheme.Modules.pullback c.schemeMap).obj ΩU)
    (chartDifferentials_isQuasicoherent R c.schemeMap) _ _
    (fun b : Γ(c.target.U, ⊤) => c.schemeMap.pullbackSections ΩU ⊤
      ((c.target.U.universalDerivation R).d (X := op ⊤) b))
    (fun A _ g => affine_pullback_span_of_span g _ _
      (affine_pullback_span_of_span c.schemeMap ΩU _
        (affine_span_universalDerivation R c.target.U))) ?_
  intro T b
  have h1 : eM.inv.val.app (op T) (ULift.up ((dmChartMap c T).pullbackSections _ ⊤
      (c.schemeMap.pullbackSections ΩU ⊤
        ((c.target.U.universalDerivation R).d (X := op ⊤) b)))) = x T b :=
    (congrArg (eM.inv.val.app (op T)) (heM T b).symm).trans
      (Stacks.SheafOfModules.iso_inv_hom_app_apply eM (op T) (x T b))
  change eN.hom.val.app (op T) (θ.val.app (op (c.inStack T)) (eM.inv.val.app (op T) _)) = _
  refine (congrArg (fun z => eN.hom.val.app (op T) (θ.val.app (op (c.inStack T)) z)) h1).trans ?_
  refine (congrArg (eN.hom.val.app (op T)) (hx T b)).trans ((heN T _).trans ?_)
  apply ULift.down_injective
  refine Eq.trans ?_ (etaleModuleRealizationMap_app_down _ _ _ _ hN
    (cotangentMap R c.schemeMap) T _).symm
  exact (((dmChartMap c T).pullbackSections_naturality _ ⊤ (cotangentMap R c.schemeMap) _).trans
    (congrArg ((dmChartMap c T).pullbackSections _ ⊤)
      (cotangentMap_app_pullbackSections_d R c.schemeMap ⊤ b))).symm

end HodgeAtoms
