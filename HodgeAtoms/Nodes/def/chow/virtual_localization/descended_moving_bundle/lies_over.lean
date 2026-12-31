module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.is_labelled_quotient_module_linearization
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackFiniteLocallyFree_toEtaleSection
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackFiniteLocallyFree_dual
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands
import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.charts_public.schemeModulePullbackSquare
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.fixed_stack_equivariant_inclusion_public.ambient
import HodgeAtoms.Nodes.«def».chow.virtual_localization.induced_normal_cone_embedding_public.squareCellComponent
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_bundle_resolution_public.weightTorus
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.stack_conormal_surjection
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_slice_map_public.stackActionQuotientMap
import Oka.AlgebraicGeometry.Modules.Tilde
import Oka.Geometry.RingedSpace.LocallyRingedSpace.Modules
import TauCeti.AlgebraicGeometry.Morphisms.ClosedImmersion.Basic
public import TauCeti.RingTheory.Nagata
import TauCeti.Topology.Sheaves.Cohomology.Instances
import Mathlib.Algebra.Homology.DerivedCategory.FullyFaithful

public noncomputable section

open AlgebraicGeometry CategoryTheory Opposite TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor.StrongTrans MonObj

namespace HodgeAtoms

universe u

attribute [local instance] smallEtaleHasDerivedCategory
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

set_option quotPrecheck false in
local notation "OnBase" X:max => StackOver.ofSlice (X).val (X).property.1 (X).property.2

section Charts

variable {F X : StackInGroupoids.{u}} {i : StackInGroupoids.Hom F X}
  {hF : IsDeligneMumford F} {hX : IsDeligneMumford X}

/-- The tautological point of an étale scheme chart, over its scheme. -/
def schemeChartPoint {Z : StackInGroupoids.{u}} (c : SchemeChartEtaleObjectData Z.toSchPseudofunctor) :
    Pseudofunctor.CoGrothendieck (ofAlgSpace c.object.V).toSchPseudofunctor :=
  schemePointObject (X := ofAlgSpace c.object.V) (T := c.U) (ofPresheafHom c.chart.inv.hom)

/-- The scheme point of the étale object of a chart given by the tautological point. -/
def schemeChartElement {Z : StackInGroupoids.{u}}
    (c : SchemeChartEtaleObjectData Z.toSchPseudofunctor) : c.object.V.obj.Elements :=
  Functor.elementsMk _ (op c.U) (c.chart.inv.hom.app (op c.U) (𝟙 c.U))

/-- The canonical morphism from the tautological point of an étale scheme chart to any
scheme point of the chart, given by the chart isomorphism. -/
def schemeChartInitialHom {Z : StackInGroupoids.{u}}
    (c : SchemeChartEtaleObjectData Z.toSchPseudofunctor)
    (j : c.object.V.obj.Elements) :
    schemeChartElement c ⟶ j :=
  ⟨(c.chart.hom.hom.app j.obj j.val).op, by
    have hinj : Function.Injective (c.chart.hom.hom.app j.obj) := by
      apply Function.LeftInverse.injective (g := c.chart.inv.hom.app j.obj)
      intro x
      have h := congrArg (fun α : c.object.V.obj ⟶ c.object.V.obj =>
          ConcreteCategory.hom (α.app j.obj) x)
        (congrArg InducedCategory.Hom.hom c.chart.hom_inv_id)
      exact h
    apply hinj
    show c.chart.hom.hom.app j.obj (c.object.V.obj.map
        (c.chart.hom.hom.app j.obj j.val).op
        (c.chart.inv.hom.app (op c.U) (𝟙 c.U))) =
      c.chart.hom.hom.app j.obj j.val
    have hnat := congrArg (fun α => α (c.chart.inv.hom.app (op c.U) (𝟙 c.U)))
      (c.chart.hom.hom.naturality (c.chart.hom.hom.app j.obj j.val).op)
    simp only [Functor.comp_map, types_comp_apply] at hnat
    rw [hnat]
    have hid : c.chart.hom.hom.app (op c.U)
        (c.chart.inv.hom.app (op c.U) (𝟙 c.U)) = 𝟙 c.U := by
      have h := congrArg (fun α : (TauCeti.AlgebraicGeometry.Spaces.AlgSpace.ofScheme.obj c.U).obj ⟶
            (TauCeti.AlgebraicGeometry.Spaces.AlgSpace.ofScheme.obj c.U).obj =>
          ConcreteCategory.hom (α.app (op c.U)) (𝟙 c.U))
        (congrArg InducedCategory.Hom.hom c.chart.inv_hom_id)
      exact h
    rw [hid]
    show (c.chart.hom.hom.app j.obj j.val) ≫ 𝟙 c.U =
      c.chart.hom.hom.app j.obj j.val
    exact Category.comp_id _⟩

/-- The canonical morphism from the tautological point of an étale scheme chart to a
scheme point is the unique such morphism. -/
theorem schemeChartInitialHom_unique {Z : StackInGroupoids.{u}}
    (c : SchemeChartEtaleObjectData Z.toSchPseudofunctor)
    {j : c.object.V.obj.Elements} (f : schemeChartElement c ⟶ j) :
    f = schemeChartInitialHom c j := by
  ext
  have h := congrArg (fun α => α (schemeChartElement c).val)
    (c.chart.hom.hom.naturality f.hom)
  simp only [types_comp_apply] at h
  rw [f.map_val] at h
  have hid : c.chart.hom.hom.app (op c.U)
      (c.chart.inv.hom.app (op c.U) (𝟙 c.U)) = 𝟙 c.U := by
    have hh := congrArg (fun α : (TauCeti.AlgebraicGeometry.Spaces.AlgSpace.ofScheme.obj c.U).obj ⟶
          (TauCeti.AlgebraicGeometry.Spaces.AlgSpace.ofScheme.obj c.U).obj =>
        ConcreteCategory.hom (α.app (op c.U)) (𝟙 c.U))
      (congrArg InducedCategory.Hom.hom c.chart.inv_hom_id)
    exact hh
  rw [show c.chart.hom.hom.app (schemeChartElement c).obj (schemeChartElement c).val
      = 𝟙 c.U from hid] at h
  have hunop : f.hom.unop = c.chart.hom.hom.app j.obj j.val := by
    rw [h]
    show f.hom.unop = f.hom.unop ≫ 𝟙 c.U
    exact (Category.comp_id _).symm
  exact hunop

theorem schemeChartInitialHom_self {Z : StackInGroupoids.{u}}
    (c : SchemeChartEtaleObjectData Z.toSchPseudofunctor) :
    schemeChartInitialHom c (schemeChartElement c) = 𝟙 (schemeChartElement c) :=
  (schemeChartInitialHom_unique c (𝟙 (schemeChartElement c))).symm

variable {F' X' : StackInGroupoids.{u}} (tF : StackInGroupoids.Hom F F')
  (tX : StackInGroupoids.Hom X X')

/-- Let `tF : F ⟶ F'` and `tX : X ⟶ X'` be atlases over which `i : F ⟶ X` covers `f : F' ⟶ X'`.
Let `N` be a finite locally free module on `F'`, let `ε` identify the dual of its pullback to `F`
with a module `M`, and let `h : M ⟶ i^*Ω_{X/S}`. A surjection `q` from the dual of `N` to the
conormal sheaf of `f` lies over `h` if, for a cell of the square of the atlases, the composite of
`q` with the conormal differential of `i` is `h`: on every étale scheme chart `T ⟶ X` with base
change `U ⟶ T`, if `q` sends a section of the dual of `N` on `U` to the class of a function `s` on
`T` that vanishes on `U`, then `h` sends it to the restriction of `ds`. -/
@[blueprint "conormal_surjection_over_differentials"]
def ConormalSurjectionLiesOver {f : StackInGroupoids.Hom F' X'}
    {N : StackFiniteLocallyFreeModule F'} (q : StackConormalSurjection f N)
    {S : Scheme.{u}} (toBaseX : StackInGroupoids.Hom X (schemeStack S))
    {M : DifferentialStackModules F}
    (ε : (SheafOfModules.restrictScalars (structureSheafComparison F).hom).obj
      (stackFiniteLocallyFree_toEtale
        (stackFiniteLocallyFree_pullback tF (stackFiniteLocallyFree_dual N))) ≅ M)
    (h : M ⟶ (dmModulePullback i hX hF).obj (dmBaseDifferentials hX toBaseX)) : Prop :=
  ∃ κ : (tF ≫ f : F.toSchPseudofunctor ⟶ X'.toSchPseudofunctor) ≅ i ≫ tX,
    ∀ (c : RelativeDifferentialChart (f := i) (hX := hF) (hY := hX)) (_ : IsDmCartesianChart c)
      (hc : AlgebraicGeometry.IsClosedImmersion c.schemeMap),
      let φ : StackInGroupoids.Hom (ofAlgSpace c.source.object.V) (ofAlgSpace c.target.object.V) :=
        HodgeAtoms.Stack.ofPresheafHom c.square.1.hom
      let y := schemeChartPoint c.source
      let x := (Pseudofunctor.CoGrothendieck.map c.source.object.v).obj y
      ∀ (e : (Pseudofunctor.CoGrothendieck.map φ).obj y ⟶ schemeChartPoint c.target)
        (_ : e.base = c.schemeMap)
        (A : ClosedBaseChangeChart f) (hA : IsRepresentableWith (HoldsViaSome @Smooth) A.t)
        (a : (Pseudofunctor.CoGrothendieck.map tF).obj x ⟶ A.u)
        (b : (Pseudofunctor.CoGrothendieck.map tX).obj
          ((Pseudofunctor.CoGrothendieck.map c.target.object.v).obj (schemeChartPoint c.target)) ⟶
            schemePointObject A.t)
        (_ : (Pseudofunctor.CoGrothendieck.map f).map a ≫ A.arrow =
          squareCellComponent tF f i tX κ x ≫
            (Pseudofunctor.CoGrothendieck.map tX).map
              (squareCellComponent c.source.object.v i φ c.target.object.v c.square.2.symm y ≫
                (Pseudofunctor.CoGrothendieck.map c.target.object.v).map e) ≫ b)
        (sq : IsPullback c.schemeMap (show c.source.U ⟶ A.u.base from a.base)
          (show c.target.U ⟶ A.T from b.base) A.immersion),
        let D := stackFiniteLocallyFree_pullback tF (stackFiniteLocallyFree_dual N)
        let E : FiniteLocallyFreeSheaf c.source.U := (stackFiniteLocallyFree_pullback tF N).pullback x
        let qc : E.dual.obj ⟶ c.schemeMap.conormal.obj :=
          (dualPullbackIsoOfIso (show c.source.U ⟶ A.u.base from a.base) (N.pullback A.u) E
            (stackFiniteLocallyFree_trans N a)).inv ≫
            (Scheme.Modules.pullback (show c.source.U ⟶ A.u.base from a.base)).map (q.map A hA) ≫
            @conormalCartesianMap A.u.base c.source.U A.T c.target.U A.immersion c.schemeMap
              a.base b.base A.closed hc sq
        let I := c.schemeMap.ker.sheaf
        let Ω := sheafDifferentialPair
          (inducedEtaleRingedToposMorphism toBaseX (schemeStack_isDeligneMumford S) hX).structureMap
        ∀ (s : ModuleCat.sectionsSubmodule (etaleSectionsFunctor D.carrier c.source.object))
          (z : Γ(E.dual.obj, ⊤)) (σ : Γ(I, ⊤)),
          ((D.pullbackIso x).hom.app (op (Over.mk (𝟙 x)))).hom
              (show D.carrier.val.obj (op x) from
                (show D.carrier.val.obj (op (etaleElemToCoGroth c.source.object
                  (schemeChartElement c.source))) from s.1 (schemeChartElement c.source))) =
            Scheme.Hom.pullbackSections (𝟙 c.source.U) E.dual.obj ⊤ z →
          qc.app ⊤ z =
            Scheme.Modules.Hom.app c.schemeMap.conormalObjIsoPullbackKer.inv ⊤
              (Scheme.Hom.pullbackSections c.schemeMap I ⊤ σ) →
          h.val.app (op c.source.object) (ε.hom.val.app (op c.source.object)
              (stackFiniteLocallyFree_toEtaleSection D (op c.source.object) s)) =
            dmEvaluateDirectImage i hX hF _ (dmSectionPairPoint i hX hF c.square)
              (((dmModulePullbackAdj i hX hF).unit.app Ω.1).val.app (op c.target.object)
                (Ω.2.d (dmChartFunction c.target (c.schemeMap.ker.sheafι.app ⊤ σ))))

end Charts

end HodgeAtoms
