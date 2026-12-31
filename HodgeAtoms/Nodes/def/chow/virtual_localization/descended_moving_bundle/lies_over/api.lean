module

public import HodgeAtoms.Nodes.«def».chow.virtual_localization.descended_moving_bundle.lies_over
import all HodgeAtoms.Nodes.«def».chow.virtual_localization.descended_moving_bundle.lies_over
public import HodgeAtoms.Nodes.change.«6113a417b8fdb56890825452».chart_data_public.RelativeDifferentialChart
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.charts_public.schemeModulePullbackSquare
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.induced_normal_cone_embedding_public.squareCellComponent
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackFiniteLocallyFree_toEtaleSection
import all HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_etale_global_sections.implementation
import all HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackFiniteLocallyFree_pullback

public section

open AlgebraicGeometry CategoryTheory Opposite TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor.StrongTrans MonObj

namespace HodgeAtoms.Stack

universe u

/-- The tautological element of an étale scheme chart is the identity of the chart scheme, read in
the algebraic space of the chart. -/
theorem schemeChartElement_eq {Z : StackInGroupoids.{u}}
    (c : SchemeChartEtaleObjectData Z.toSchPseudofunctor) :
    schemeChartElement c =
      Functor.elementsMk c.object.V.obj (op c.U) (c.chart.inv.hom.app (op c.U) (𝟙 c.U)) := by rfl

/-- The tautological point of an étale scheme chart is the scheme point of the chart scheme
classified by the inverse of the chart isomorphism. -/
theorem schemeChartPoint_eq {Z : StackInGroupoids.{u}}
    (c : SchemeChartEtaleObjectData Z.toSchPseudofunctor) :
    schemeChartPoint c =
      schemePointObject (X := ofAlgSpace c.object.V) (T := c.U)
        (ofPresheafHom c.chart.inv.hom) := by rfl

set_option maxRecDepth 8192 in
/-- The defining property of lying over the differentials, unfolded. -/
theorem conormalSurjectionLiesOver_iff {F F' X X' : StackInGroupoids.{u}}
    {tF : StackInGroupoids.Hom F F'} {tX : StackInGroupoids.Hom X X'}
    {i : StackInGroupoids.Hom F X} {hF : IsDeligneMumford F} {hX : IsDeligneMumford X}
    {f : StackInGroupoids.Hom F' X'} {N : StackFiniteLocallyFreeModule F'}
    (q : StackConormalSurjection f N)
    {S : Scheme.{u}} (toBaseX : StackInGroupoids.Hom X (schemeStack S))
    {M : DifferentialStackModules F}
    (ε : (SheafOfModules.restrictScalars (structureSheafComparison F).hom).obj
      (stackFiniteLocallyFree_toEtale
        (stackFiniteLocallyFree_pullback tF (stackFiniteLocallyFree_dual N))) ≅ M)
    (h : M ⟶ (dmModulePullback i hX hF).obj (dmBaseDifferentials hX toBaseX)) :
    ConormalSurjectionLiesOver tF tX q toBaseX ε h ↔
      ∃ κ : (tF ≫ f : F.toSchPseudofunctor ⟶ X'.toSchPseudofunctor) ≅ i ≫ tX,
        ∀ (c : RelativeDifferentialChart (f := i) (hX := hF) (hY := hX)) (_ : IsDmCartesianChart c)
          (hc : AlgebraicGeometry.IsClosedImmersion c.schemeMap),
          let φ : StackInGroupoids.Hom (ofAlgSpace c.source.object.V) (ofAlgSpace c.target.object.V) :=
            HodgeAtoms.Stack.ofPresheafHom c.square.1.hom
          let y := schemePointObject (X := ofAlgSpace c.source.object.V) (T := c.source.U) (ofPresheafHom c.source.chart.inv.hom)
          let x := (Pseudofunctor.CoGrothendieck.map c.source.object.v).obj y
          ∀ (e : (Pseudofunctor.CoGrothendieck.map φ).obj y ⟶ schemePointObject (X := ofAlgSpace c.target.object.V) (T := c.target.U) (ofPresheafHom c.target.chart.inv.hom))
            (_ : e.base = c.schemeMap)
            (A : ClosedBaseChangeChart f) (hA : IsRepresentableWith (HoldsViaSome @Smooth) A.t)
            (a : (Pseudofunctor.CoGrothendieck.map tF).obj x ⟶ A.u)
            (b : (Pseudofunctor.CoGrothendieck.map tX).obj
              ((Pseudofunctor.CoGrothendieck.map c.target.object.v).obj (schemePointObject (X := ofAlgSpace c.target.object.V) (T := c.target.U) (ofPresheafHom c.target.chart.inv.hom))) ⟶
                schemePointObject A.t)
            (_ : (Pseudofunctor.CoGrothendieck.map f).map a ≫ A.arrow =
              squareCellComponent tF f i tX κ x ≫
                (Pseudofunctor.CoGrothendieck.map tX).map
                  (squareCellComponent c.source.object.v i φ c.target.object.v c.square.2.symm y ≫
                    (Pseudofunctor.CoGrothendieck.map c.target.object.v).map e) ≫ b)
            (sq : IsPullback c.schemeMap a.base b.base A.immersion),
            let D := stackFiniteLocallyFree_pullback tF (stackFiniteLocallyFree_dual N)
            let E : FiniteLocallyFreeSheaf c.source.U := (stackFiniteLocallyFree_pullback tF N).pullback x
            let qc : E.dual.obj ⟶ c.schemeMap.conormal.obj :=
              (dualPullbackIsoOfIso a.base (N.pullback A.u) E
                (cast (by rfl) (stackFiniteLocallyFree_trans N a))).inv ≫
                (Scheme.Modules.pullback a.base).map (q.map A hA) ≫
                @conormalCartesianMap A.u.base c.source.U A.T c.target.U A.immersion c.schemeMap
                  a.base b.base A.closed hc sq
            let I := c.schemeMap.ker.sheaf
            let Ω := sheafDifferentialPair
              (inducedEtaleRingedToposMorphism toBaseX (schemeStack_isDeligneMumford S) hX).structureMap
            ∀ (s : ModuleCat.sectionsSubmodule (etaleSectionsFunctor D.carrier c.source.object))
              (z : Γ(E.dual.obj, ⊤)) (σ : Γ(I, ⊤)),
              ((D.pullbackIso x).hom.app (op (Over.mk (𝟙 x)))).hom
                  (cast (by rfl) (s.1 (Functor.elementsMk _ (op c.source.U) (c.source.chart.inv.hom.app (op c.source.U) (𝟙 c.source.U))))) =
                cast (by rfl) (Scheme.Hom.pullbackSections (𝟙 c.source.U) E.dual.obj ⊤ z) →
              qc.app ⊤ z =
                Scheme.Modules.Hom.app c.schemeMap.conormalObjIsoPullbackKer.inv ⊤
                  (Scheme.Hom.pullbackSections c.schemeMap I ⊤ σ) →
              h.val.app (op c.source.object) (ε.hom.val.app (op c.source.object)
                  (stackFiniteLocallyFree_toEtaleSection D (op c.source.object) s)) =
                dmEvaluateDirectImage i hX hF _ (dmSectionPairPoint i hX hF c.square)
                  (((dmModulePullbackAdj i hX hF).unit.app Ω.1).val.app (op c.target.object)
                    (Ω.2.d (dmChartFunction c.target (c.schemeMap.ker.sheafι.app ⊤ σ)))) :=
  Iff.rfl

end HodgeAtoms.Stack
