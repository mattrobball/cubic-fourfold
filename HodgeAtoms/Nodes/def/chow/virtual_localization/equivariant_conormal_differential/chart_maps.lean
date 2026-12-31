module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_projection_formula_public.dmModulePullbackAdj
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.conormal_cartesian_map
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.ordinary_conormal_differential
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.dm_etale_pullback_application.etale_slice_ringed_topos_equivalence.etale_slice_canonical_chart_arrow
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.charts_public.dmChartMap
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.charts_public.schemeModulePullbackSquare
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.chart_square
import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.base_change.api
import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.charts_public.schemeModulePullbackSquare.api
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.linearization_public.dmConormalBaseChange
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.linearization_public.dmConormalDifferential
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.equivariant_qcoh_derived_category_public.schemeStack_isDeligneMumford
public import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.CategoryTheory.Groupoid.Grpd.Basic
import Mathlib.LinearAlgebra.TensorPower.Basic
public import Mathlib.RingTheory.PicardGroup
public import Oka.AlgebraicGeometry.Modules.Tilde
public import TauCeti.AlgebraicGeometry.Modules.Pullback.Sections
import TauCeti.RingTheory.Ideal.AssociatedGraded

import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.differential_chart.chart_sections
import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.differential_chart.quasicoherent
import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.differential_chart.comparison
import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.differential_chart.generator
import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.differential_chart.realization_ext
import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.differential_chart.affine_pullback
import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.differential_chart.affine_differentials
import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.dm_conormal_base_change_iso.affine_flat
import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.TensorAlgebraConstruction

import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.differential_chart.affine_generators
import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.differential_chart.affine_sieve
import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.differential_chart.local_span
import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.chart_comparison.chart_points
import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.chart_comparison.pair_ops
import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.chart_comparison.realization_restrict
import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.dm_conormal_base_change_iso.evaluation_naturality
import HodgeAtoms.Nodes.«def».stack_layer.users.obstruction_theory.restriction_base_compatibility.dmEtaleChartMap_comp_schemeChartToBase
import TauCeti.AlgebraicGeometry.Sites.Big.Module

public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite Limits
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open TauCeti.SheafOfModules (ringCatSheaf)
open HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor.StrongTrans

universe u

namespace HodgeAtoms

local notation "Cell(" A ", " B "; " a ", " b ")" =>
  @CategoryTheory.Iso (StackInGroupoids.toSchPseudofunctor A ⟶ StackInGroupoids.toSchPseudofunctor B)
    (Pseudofunctor.StrongTrans.homCategory) a b

section Differential

variable {F X : StackInGroupoids.{u}} {i : StackInGroupoids.Hom F X}
  {hF : IsDeligneMumford F} {hX : IsDeligneMumford X}

local notation "Chart" => RelativeDifferentialChart (f := i) (hX := hF) (hY := hX)

/-- The pullback along `U_F ⟶ U` of the differentials of a chart over an affine base is
quasi-coherent. -/
theorem chartDifferentials_isQuasicoherent (R : Type u) [CommRing R] {U P : Scheme.{u}}
    [P.Over (Spec (CommRingCat.of R))] (j : U ⟶ P) :
    ((Scheme.Modules.pullback j).obj (P.relativeDifferentials R)).IsQuasicoherent :=
  Scheme.Modules.isQuasicoherent_pullback j _

set_option backward.isDefEq.respectTransparency false in
/-- On a Cartesian chart `i_U : U_F ⟶ U` with `U` affine and mapping into an affine open `Spec R`
of `S`, the conormal differential is the map of the ordinary conormal differential of `i_U`,
for the canonical identifications of the restrictions of `C_{F/X}` and `i^* Ω_{X/S}` with the
étale realizations of `I_U/I_U²` and `i_U^* Ω_{U/R}`. -/
@[blueprint "dm_conormal_differential_chart"]
theorem dmConormalDifferential_chart {S : Scheme.{u}}
    (toBaseX : StackInGroupoids.Hom X (schemeStack S)) (hi : Stack.IsClosedImmersion i)
    (c : Chart) (hc : IsDmCartesianChart c) [IsClosedImmersion c.schemeMap]
    [IsAffine c.target.U] {R : Type u} [CommRing R]
    [c.target.U.Over (Spec (CommRingCat.of R))]
    (jS : Spec (CommRingCat.of R) ⟶ S) [IsOpenImmersion jS]
    (hS : (c.target.U ↘ Spec (CommRingCat.of R)) ≫ jS = schemeChartToBase c.target toBaseX)
    (e : (relativeChartRestriction c.source.object).obj (dmConormalModule i hX hF) ≅
      etaleModuleRealization c.source.object.V c.source.U c.source.chart.hom
        c.schemeMap.conormal.obj (conormalSheaf_isQuasicoherent c.schemeMap))
    (he : IsDmConormalChartComparison c e) :
    let ΩX := sheafDifferentialPair
      (inducedEtaleRingedToposMorphism toBaseX (schemeStack_isDeligneMumford S) hX).structureMap
    let ΩU := c.target.U.relativeDifferentials R
    ∃! h : (relativeChartRestriction c.source.object).obj ((dmModulePullback i hX hF).obj ΩX.1) ≅
        etaleModuleRealization c.source.object.V c.source.U c.source.chart.hom
          ((Scheme.Modules.pullback c.schemeMap).obj ΩU)
          (chartDifferentials_isQuasicoherent R c.schemeMap),
      (∀ (T : c.site) (b : Γ(c.target.U, ⊤)),
        h.hom.val.app (op T)
            (dmEvaluateDirectImage i hX hF _
              (dmSectionPairPoint i hX hF (dmChartRestrictedSquare c T))
              (((dmModulePullbackAdj i hX hF).unit.app ΩX.1).val.app (op c.target.object)
                (ΩX.2.d (dmChartFunction c.target b)))) =
          ULift.up (Scheme.Hom.pullbackSections (dmChartMap c T) _ ⊤
            (Scheme.Hom.pullbackSections c.schemeMap ΩU ⊤
              ((c.target.U.universalDerivation R).d (X := op ⊤) b)))) ∧
      ∀ (T : c.site) (y : ((relativeChartRestriction c.source.object).obj
          (dmConormalModule i hX hF)).val.obj (op T)),
        h.hom.val.app (op T)
            (((relativeChartRestriction c.source.object).map
              (dmConormalDifferential hF hX (schemeStack_isDeligneMumford S) i toBaseX)).val.app
                (op T) y) =
          ULift.up (((Scheme.Modules.pullback (dmChartMap c T)).map
            (existsOrdinaryConormalDifferential (R := R) c.schemeMap).exists.choose).app ⊤
              (e.hom.val.app (op T) y).down) := by
  -- The given conormal comparison already supplies the needed chart compatibility.
  clear hi hc
  let ΩX := sheafDifferentialPair
    (inducedEtaleRingedToposMorphism toBaseX (schemeStack_isDeligneMumford S) hX).structureMap
  let ΩU := c.target.U.relativeDifferentials R
  have hA : IsAffine c.source.U :=
    (AlgebraicGeometry.IsClosedImmersion.isAffine_surjective_of_isAffine c.schemeMap).1
  have hex : ∃ h : (relativeChartRestriction c.source.object).obj ((dmModulePullback i hX hF).obj ΩX.1) ≅
        etaleModuleRealization c.source.object.V c.source.U c.source.chart.hom
          ((Scheme.Modules.pullback c.schemeMap).obj ΩU)
          (chartDifferentials_isQuasicoherent R c.schemeMap),
      ∀ (T : c.site) (b : Γ(c.target.U, ⊤)),
        h.hom.val.app (op T)
            (dmEvaluateDirectImage i hX hF _
              (dmSectionPairPoint i hX hF (dmChartRestrictedSquare c T))
              (((dmModulePullbackAdj i hX hF).unit.app ΩX.1).val.app (op c.target.object)
                (ΩX.2.d (dmChartFunction c.target b)))) =
          ULift.up (Scheme.Hom.pullbackSections (dmChartMap c T) _ ⊤
            (Scheme.Hom.pullbackSections c.schemeMap ΩU ⊤
              ((c.target.U.universalDerivation R).d (X := op ⊤) b))) := by
    let M := (relativeChartRestriction c.source.object).obj ((dmModulePullback i hX hF).obj ΩX.1)
    let P := (Scheme.Modules.pullback c.schemeMap).obj ΩU
    let N := etaleModuleRealization c.source.object.V c.source.U c.source.chart.hom P
      (chartDifferentials_isQuasicoherent R c.schemeMap)
    let db := fun b : Γ(c.target.U, ⊤) => (c.target.U.universalDerivation R).d (X := op ⊤) b
    let t : Γ(c.target.U, ⊤) → Γ(P, ⊤) := fun b => c.schemeMap.pullbackSections ΩU ⊤ (db b)
    let x : ∀ T : c.site, Γ(c.target.U, ⊤) → M.val.obj (op T) := fun T b =>
      dmEvaluateDirectImage i hX hF _
        (dmSectionPairPoint i hX hF (dmChartRestrictedSquare c T))
        (((dmModulePullbackAdj i hX hF).unit.app ΩX.1).val.app (op c.target.object)
          (ΩX.2.d (dmChartFunction c.target b)))
    let y : ∀ T : c.site, Γ(c.target.U, ⊤) → N.val.obj (op T) := fun T b =>
      ULift.up ((dmChartMap c T).pullbackSections P ⊤ (t b))
    refine sheafIsoOfAffineGenerators M N x y ?_ ?_ ?_ (fun T => IsAffine T.U)
      (fun T => schemeObject_affine_sieve T) ?_
    · intro T U a b
      let f := (relativeChartSiteFunctor c.source.object).map a
      refine (dmEvaluateDirectImage_point_map i hX hF ((dmModulePullback i hX hF).obj ΩX.1)
        f (dmSectionPairPoint i hX hF (dmChartRestrictedSquare c T))
        (((dmModulePullbackAdj i hX hF).unit.app ΩX.1).val.app (op c.target.object)
          (ΩX.2.d (dmChartFunction c.target b)))).symm.trans ?_
      have hres := dmSectionPairPoint_res i hX hF f (dmChartRestrictedSquare c T)
      rw [show ((sectionPairFunctor i hX hF).obj c.target.object).obj.map
        f.op (dmChartRestrictedSquare c T) = _ from dmChartRestrictedSquare_restrict c a] at hres
      exact congrArg (fun pt => dmEvaluateDirectImage i hX hF ((dmModulePullback i hX hF).obj ΩX.1)
        pt (((dmModulePullbackAdj i hX hF).unit.app ΩX.1).val.app (op c.target.object)
          (ΩX.2.d (dmChartFunction c.target b)))) hres
    · intro T U a b
      apply ULift.down_injective
      refine (etaleModuleRealization_map_down_eq c.source.object.V c.source.U c.source.chart.hom
        P (chartDifferentials_isQuasicoherent R c.schemeMap) a (y T b)).trans ?_
      let r := Over.homMk (U := Over.mk (dmChartMap c U)) (V := Over.mk (dmChartMap c T))
        (dmEtaleChartMap (Z := ofAlgSpace c.source.object.V) (W := T) (W' := U) a.hom)
        (dmEtaleChartMap_comp_schemeChartToBase a (ofPresheafHom c.source.chart.hom.hom))
      have hr := Scheme.Modules.bigSectionsRestrict_pullbackSectionsLE P r ⊤ le_rfl le_rfl (t b)
      erw [Scheme.Hom.pullbackSectionsLE_self, Scheme.Hom.pullbackSectionsLE_self] at hr
      exact hr
    · have ht := affine_pullback_span_of_span c.schemeMap ΩU db
        (affine_span_universalDerivation R c.target.U)
      exact etaleRealization_local_span c.source.chart.hom P
        (chartDifferentials_isQuasicoherent R c.schemeMap) t
        (fun A _ q => affine_pullback_span_of_span q P t ht)
    · intro T hT
      obtain ⟨E, hE, hdE⟩ := dmDifferential_chart_sections toBaseX hX c.target jS hS
      have hD := dmDifferentialPair_isQuasicoherent toBaseX hX (schemeStack_isDeligneMumford S)
      have htest := dm_chart_pullback_equiv c T ΩX.1 hD ΩU
        (chartDifferentials_isQuasicoherent R c.schemeMap) E hE db
        (affine_span_universalDerivation R c.target.U)
      have hd : ∀ b, E.symm (db b) = ΩX.2.d (dmChartFunction c.target b) :=
        fun b => E.symm_apply_eq.mpr (hdE b).symm
      let z : Γ(c.target.U, ⊤) → M.val.obj (op T) := fun b =>
        dmEvaluateDirectImage i hX hF _ (dmSectionPairPoint i hX hF (dmChartRestrictedSquare c T))
          (((dmModulePullbackAdj i hX hF).unit.app ΩX.1).val.app (op c.target.object) (E.symm (db b)))
      have hz : x T = z := by
        funext b
        unfold x z
        rw [hd b]
      rw [hz]
      exact htest
  obtain ⟨h, hh⟩ := hex
  let j := c.schemeMap
  let ΩF := (Scheme.Modules.pullback j).obj ΩU
  let d : j.conormal.obj ⟶ ΩF := (existsOrdinaryConormalDifferential (R := R) c.schemeMap).exists.choose
  let D := (relativeChartRestriction c.source.object).map
    (dmConormalDifferential hF hX (schemeStack_isDeligneMumford S) i toBaseX)
  let E := etaleModuleRealizationMap c.source.object.V c.source.U c.source.chart.hom
    (conormalSheaf_isQuasicoherent c.schemeMap) (chartDifferentials_isQuasicoherent R c.schemeMap) d
  let gen : Γ(j.ker.sheaf, ⊤) → Γ(j.conormal.obj, ⊤) := fun s =>
    Scheme.Modules.Hom.app j.conormalObjIsoPullbackKer.inv ⊤ (j.pullbackSections _ ⊤ s)
  have hgen : Submodule.span Γ(c.source.U, ⊤) (Set.range gen) = ⊤ := by
    let φ : (Scheme.Modules.pullback j).obj j.ker.sheaf ⟶ j.conormal.obj :=
      j.conormalObjIsoPullbackKer.inv
    let L : Γ((Scheme.Modules.pullback j).obj j.ker.sheaf, ⊤) →ₗ[Γ(c.source.U, ⊤)]
        Γ(j.conormal.obj, ⊤) :=
      { toFun := fun x => φ.app ⊤ x
        map_add' := fun x y => map_add _ x y
        map_smul' := fun a x => φ.app_smul a x }
    have hsurj : Function.Surjective L := by
      have hφ : IsIso φ := j.conormalObjIsoPullbackKer.isIso_inv
      have : IsIso (φ.app ⊤) := (Scheme.Modules.Hom.isIso_iff_isIso_app.mp hφ) ⊤
      exact (ConcreteCategory.bijective_of_isIso (φ.app ⊤)).2
    have hs := affine_pullback_span_of_span j j.ker.sheaf id (by
      rw [Set.range_id, Submodule.span_univ])
    let u : Γ(j.ker.sheaf, ⊤) → Γ((Scheme.Modules.pullback j).obj j.ker.sheaf, ⊤) :=
      fun s => j.pullbackSections j.ker.sheaf ⊤ s
    change Submodule.span Γ(c.source.U, ⊤) (Set.range u) = ⊤ at hs
    change Submodule.span Γ(c.source.U, ⊤) (Set.range (L ∘ u)) = ⊤
    rw [Set.range_comp, Submodule.span_image, hs, Submodule.map_top, LinearMap.range_eq_top]
    exact hsurj
  have hd : ∀ s : Γ(j.ker.sheaf, ⊤), Scheme.Modules.Hom.app d ⊤ (gen s) =
      j.pullbackSections ΩU ⊤ ((c.target.U.universalDerivation R).d (X := op ⊤)
        (j.ker.sheafι.app ⊤ s)) := by
    intro s
    have ht := (existsOrdinaryConormalDifferential (R := R) c.schemeMap).exists.choose_spec ⊤ s
    dsimp only at ht
    rw [Scheme.Modules.pullbackPushforwardAdjunction_homEquiv_app_apply,
      Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply] at ht
    exact ht.trans (Scheme.Hom.pullbackSections_apply j ΩU ⊤ _).symm
  have : j.conormal.obj.IsQuasicoherent := conormalSheaf_isQuasicoherent j
  have hcomp : e.inv ≫ D ≫ h.hom = E := by
    refine etaleRealization_ext_of_affine_span c.source.chart.hom j.conormal.obj
      (conormalSheaf_isQuasicoherent j) _ _ gen
      (fun A _ q => affine_pullback_span_of_span q _ gen hgen) ?_
    intro T s
    obtain ⟨y, hy, hy'⟩ := dmConormalChart_global_generator
      (schemeStack_isDeligneMumford S) toBaseX c e he T s
    let z := (dmChartMap c T).pullbackSections j.conormal.obj ⊤ (gen s)
    have hz : e.inv.val.app (op T) (ULift.up z) = y :=
      (congrArg (e.inv.val.app (op T)) hy.symm).trans
        (Stacks.SheafOfModules.iso_inv_hom_app_apply e (op T) y)
    change h.hom.val.app (op T) (D.val.app (op T) (e.inv.val.app (op T) (ULift.up z))) =
      E.val.app (op T) (ULift.up z)
    rw [hz]
    refine (congrArg (h.hom.val.app (op T)) hy').trans
      ((hh T (j.ker.sheafι.app ⊤ s)).trans ?_)
    apply ULift.down_injective
    unfold E
    rw [etaleModuleRealizationMap_app_down]
    exact ((Scheme.Hom.pullbackSections_naturality (dmChartMap c T) _ ⊤ d (gen s)).trans
      (congrArg ((dmChartMap c T).pullbackSections ΩF ⊤) (hd s))).symm
  refine ⟨h, ⟨hh, ?_⟩, ?_⟩
  · intro T y
    have hm : D ≫ h.hom = e.hom ≫ E := by rw [← hcomp, Iso.hom_inv_id_assoc]
    refine (Stacks.SheafOfModules.hom_congr_app_apply hm (op T) y).trans ?_
    apply ULift.down_injective
    exact etaleModuleRealizationMap_app_down c.source.object.V c.source.U c.source.chart.hom
      (conormalSheaf_isQuasicoherent j) (chartDifferentials_isQuasicoherent R j) d T
      (e.hom.val.app (op T) y)
  · intro h' hh'
    let db := fun b : Γ(c.target.U, ⊤) => (c.target.U.universalDerivation R).d (X := op ⊤) b
    let t : Γ(c.target.U, ⊤) → Γ(ΩF, ⊤) := fun b => j.pullbackSections ΩU ⊤ (db b)
    have ht := affine_pullback_span_of_span j ΩU db (affine_span_universalDerivation R c.target.U)
    apply Iso.ext
    apply (cancel_epi h.inv).mp
    refine etaleRealization_ext_of_affine_span c.source.chart.hom ΩF
      (chartDifferentials_isQuasicoherent R j) _ _ t
      (fun A _ q => affine_pullback_span_of_span q _ t ht) ?_
    intro T b
    let x := dmEvaluateDirectImage i hX hF _
      (dmSectionPairPoint i hX hF (dmChartRestrictedSquare c T))
      (((dmModulePullbackAdj i hX hF).unit.app ΩX.1).val.app (op c.target.object)
        (ΩX.2.d (dmChartFunction c.target b)))
    have hx : h.inv.val.app (op T) (ULift.up ((dmChartMap c T).pullbackSections ΩF ⊤ (t b))) = x :=
      (congrArg (h.inv.val.app (op T)) (hh T b).symm).trans
        (Stacks.SheafOfModules.iso_inv_hom_app_apply h (op T) x)
    exact (congrArg (h'.hom.val.app (op T)) hx).trans
      (((hh'.1 T b).trans (hh T b).symm).trans (congrArg (h.hom.val.app (op T)) hx.symm))

end Differential

section BaseChange

variable {F X F' X' : StackInGroupoids.{u}}
  {hF : IsDeligneMumford F} {hX : IsDeligneMumford X}
  {hF' : IsDeligneMumford F'} {hX' : IsDeligneMumford X'}
  {i : StackInGroupoids.Hom F X} {f : StackInGroupoids.Hom X' X}
  {g : StackInGroupoids.Hom F' F} {i' : StackInGroupoids.Hom F' X'}

local notation "Chart" => RelativeDifferentialChart (f := i) (hX := hF) (hY := hX)
local notation "Chart'" => RelativeDifferentialChart (f := i') (hX := hF') (hY := hX')


end BaseChange

end HodgeAtoms
