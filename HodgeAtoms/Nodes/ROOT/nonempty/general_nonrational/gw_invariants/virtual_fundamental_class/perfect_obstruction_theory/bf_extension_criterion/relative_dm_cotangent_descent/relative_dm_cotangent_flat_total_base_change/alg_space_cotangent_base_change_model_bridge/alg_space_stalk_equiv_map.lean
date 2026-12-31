module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.stack_etale_stalk_iso_of_chart
public import HodgeAtoms.Nodes.«def».stack_layer.alg_space_pullback
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.section_pair_functor
public import StacksFrontier.AlgebraicGeometry.Spaces.EtaleLocalRingChart
public import StacksFrontier.AlgebraicGeometry.Spaces.Morphisms.FlatEtaleLocalRing
import StacksFrontier.AlgebraicGeometry.Spaces.GeometricPointNeighborhoodLift
import StacksFrontier.AlgebraicGeometry.Spaces.EtaleCharts
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.strongTrans_eq_of_pt
import HodgeAtoms.Nodes.«def».stack_layer.represented_global_sections_evaluation.api.representedGlobalSectionsEvaluation_transport
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.scheme_point_etale_fiber_value_ext
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.instSubsingletonHom_CategoryObjLocallyDiscreteOppositeCatPre
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.scheme_stack_map_representable_etale
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.proper_composition.lft_helpers
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_flat_total_base_change.alg_space_cotangent_base_change_model_bridge.alg_space_germ_refinement

/-!
# The stalk identifications of algebraic spaces along a morphism

For a morphism `f : X₀' ⟶ X₀` of algebraic spaces, a point `p` of the small étale site of `X₀'`
over a geometric point `x`, and a point `q` of the small étale site of `X₀` whose fibre is
described both by section pairs of `f` and by the geometric fibre of `f ∘ x`, the identifications
`ρ'` and `ρ` of the model étale local rings with the stalks of the structure sheaves (given on
germs over refinements of atlas neighbourhoods) carry the model local ring map of `f` to any
stalk ring map `β` that sends germs at section pairs to germs of pulled-back functions.
-/

public section

open CategoryTheory Opposite Limits AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

local notation "SpaceMap" m:arg =>
  HodgeAtoms.Stack.ofPresheafHom
    (InducedCategory.Hom.hom m : AlgSpace.toPresheaf.obj _ ⟶ AlgSpace.toPresheaf.obj _)

set_option backward.isDefEq.respectTransparency false in
/-- Along a morphism `f` of algebraic spaces, stalk identifications of the model étale local rings
(given on germs over refinements of atlas neighbourhoods) carry the model local ring map of `f`
to a stalk ring map `β` that sends germs at section pairs to germs of pulled-back functions. -/
theorem algSpaceStalkEquiv_etaleLocalRingMap
    {X0 X0' : AlgSpace.{u}} (f : X0' ⟶ X0)
    (hX : IsDeligneMumford (ofAlgSpace X0)) (hX' : IsDeligneMumford (ofAlgSpace X0'))
    {S₀ : Scheme.{u}} (hterm : IsTerminal S₀)
    {B : Stacks.AlgebraicGeometry.BigFppfSite.{u}} {hS₀ : B.Contains S₀}
    (hX0m : Stacks.AlgebraicGeometry.IsAlgebraicSpace B S₀ hS₀
      ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S₀ hS₀).op ⋙ X0.obj))
    (hX0'm : Stacks.AlgebraicGeometry.IsAlgebraicSpace B S₀ hS₀
      ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S₀ hS₀).op ⋙ X0'.obj))
    (x : GeometricPoint (ofAlgSpace X0'))
    (hBK : B.Contains (Spec (CommRingCat.of x.K))) :
    let w' : Stacks.AlgebraicGeometry.Space.GeometricPoint B S₀ hS₀
        ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S₀ hS₀).op ⋙ X0'.obj) :=
      ⟨{ carrier := x.K
         field := inferInstance
         contained := hBK
         toBase := hterm.from (Spec (CommRingCat.of x.K))
         value := CategoryTheory.Pseudofunctor.ofPresheaf.objEquiv
           (op (Spec (CommRingCat.of x.K)))
           ((x.point.app ⟨op (Spec (CommRingCat.of x.K))⟩).toFunctor.obj
             (ULift.up (Discrete.mk (𝟙 (Spec (CommRingCat.of x.K)))))) }, inferInstance⟩
    let wX := Stacks.AlgebraicGeometry.Space.geometricPointMap
      ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S₀ hS₀).op.whiskerLeft f.hom) w'
    let fm : StackInGroupoids.Hom (ofAlgSpace X0') (ofAlgSpace X0) := SpaceMap f
    ∀ (p : GrothendieckTopology.Point.{u + 1} (etaleTopology (ofAlgSpace X0').toSchPseudofunctor))
      (q : GrothendieckTopology.Point.{u + 1} (etaleTopology (ofAlgSpace X0).toSchPseudofunctor))
      (e : p.fiber ≅ geometricPointEtaleFiber x.point)
      (ι : q.fiber ≅ sectionPairFunctor fm hX hX' ⋙ p.sheafFiber (A := Type (u + 1)))
      (eq : q.fiber ≅ geometricPointEtaleFiber (x.point.vcomp fm))
      (h1 : ∀ (W : AlgebraicSpaceEtaleObject (ofAlgSpace X0).toSchPseudofunctor)
        (W' : AlgebraicSpaceEtaleObject (ofAlgSpace X0').toSchPseudofunctor) (z : p.fiber.obj W')
        (sp : ((sectionPairFunctor fm hX hX').obj W).obj.obj (op W')),
        (cast (congrArg (fun F => F.obj W) (geometricPointEtaleFiber_eq_functor (x.point.vcomp fm)))
            (eq.hom.app W (ι.inv.app W
              (p.toPresheafFiber W' z ((sectionPairFunctor fm hX hX').obj W).obj sp)))).snd =
          ULift.up (Discrete.mk (sp.1.hom.app (op (Spec (CommRingCat.of x.K)))
            ((cast (congrArg (fun F => F.obj W') (geometricPointEtaleFiber_eq_functor x.point))
              (e.hom.app W' z)).snd.down.as))))
      (β : (q.presheafFiber (A := CommRingCat.{u + 1})).obj
          (structureSheafCommRing (ofAlgSpace X0).toSchPseudofunctor).obj →+*
        (p.presheafFiber (A := CommRingCat.{u + 1})).obj
          (structureSheafCommRing (ofAlgSpace X0').toSchPseudofunctor).obj)
      (hβ : ∀ (W : AlgebraicSpaceEtaleObject (ofAlgSpace X0).toSchPseudofunctor)
        (W' : AlgebraicSpaceEtaleObject (ofAlgSpace X0').toSchPseudofunctor) (z : p.fiber.obj W')
        (sp : ((sectionPairFunctor fm hX hX').obj W).obj.obj (op W'))
        (r : (structurePresheaf (ofAlgSpace X0).toSchPseudofunctor).obj (op W)),
        β ((q.toPresheafFiber W (ι.inv.app W
              (p.toPresheafFiber W' z ((sectionPairFunctor fm hX hX').obj W).obj sp))
            (structureSheafCommRing (ofAlgSpace X0).toSchPseudofunctor).obj).hom
            (((CategoryTheory.toSheafify (etaleTopology (ofAlgSpace X0).toSchPseudofunctor)
              (structurePresheaf (ofAlgSpace X0).toSchPseudofunctor)).app (op W)).hom r)) =
          (p.toPresheafFiber W' z (structureSheafCommRing (ofAlgSpace X0').toSchPseudofunctor).obj).hom
            (((CategoryTheory.toSheafify (etaleTopology (ofAlgSpace X0').toSchPseudofunctor)
              (structurePresheaf (ofAlgSpace X0').toSchPseudofunctor)).app (op W')).hom
              (globalFunctionsMap sp.1.hom r)))
      (N₀ : Stacks.AlgebraicGeometry.Space.SmallEtaleNeighborhood wX)
      (aX : yoneda.obj (Stacks.AlgebraicGeometry.Space.neighborhoodChartScheme N₀) ⟶ X0.obj)
      (haX : EtaleAtlas aX)
      (hN₀ : ∀ (T : Stacks.AlgebraicGeometry.BigFppfOver B S₀ hS₀) (s : T ⟶ N₀.chart.obj.left),
        N₀.chart.obj.hom.app (op T) s =
          aX.app (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S₀ hS₀).obj T))
            ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S₀ hS₀).map s))
      (ηT : ((ofPresheafHom aX : StackInGroupoids.Hom
            (schemeStack (Stacks.AlgebraicGeometry.Space.neighborhoodChartScheme N₀))
            (ofAlgSpace X0)).app ⟨op (Spec (CommRingCat.of x.K))⟩).toFunctor.obj
          (ULift.up (Discrete.mk (Stacks.AlgebraicGeometry.Space.chartGeometricPoint N₀).hom)) ≅
        ((x.point.vcomp fm).app ⟨op (Spec (CommRingCat.of x.K))⟩).toFunctor.obj
          (ULift.up (Discrete.mk (𝟙 (Spec (CommRingCat.of x.K))))))
      (ρ : (Stacks.AlgebraicGeometry.Space.etaleLocalRing B S₀ hS₀
          ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S₀ hS₀).op ⋙ X0.obj) wX) ≃+*
        ↥((q.presheafFiber (A := CommRingCat.{u + 1})).obj
          (structureSheafCommRing (ofAlgSpace X0).toSchPseudofunctor).obj))
      (hρ : ∀ (N : Stacks.AlgebraicGeometry.Space.SmallEtaleNeighborhood wX) (fN : N ⟶ N₀)
        (hf : AlgebraicGeometry.Etale (Stacks.AlgebraicGeometry.Space.neighborhoodChartMap fN))
        (hW : IsRepresentableWith (HoldsViaSome @Etale)
          ((ofPresheafHom (yoneda.map (Stacks.AlgebraicGeometry.Space.neighborhoodChartMap fN))).vcomp
            (ofPresheafHom aX : StackInGroupoids.Hom
              (schemeStack (Stacks.AlgebraicGeometry.Space.neighborhoodChartScheme N₀))
              (ofAlgSpace X0))))
        (a : Γ(Stacks.AlgebraicGeometry.Space.neighborhoodChartScheme N, ⊤)),
        let C : AlgebraicSpaceEtaleObject (ofAlgSpace X0).toSchPseudofunctor :=
          ⟨AlgSpace.ofScheme.obj (Stacks.AlgebraicGeometry.Space.neighborhoodChartScheme N),
            (ofPresheafHom (yoneda.map
              (Stacks.AlgebraicGeometry.Space.neighborhoodChartMap fN))).vcomp
              (ofPresheafHom aX : StackInGroupoids.Hom
                (schemeStack (Stacks.AlgebraicGeometry.Space.neighborhoodChartScheme N₀))
                (ofAlgSpace X0)), hW⟩
        let z : geometricPointEtaleFiberValue (x.point.vcomp fm) C :=
          { fst := Discrete.mk ()
            snd := ULift.up (Discrete.mk (Stacks.AlgebraicGeometry.Space.chartGeometricPoint N).hom)
            iso := ηT.symm ≪≫ ((ofPresheafHom aX : StackInGroupoids.Hom
                (schemeStack (Stacks.AlgebraicGeometry.Space.neighborhoodChartScheme N₀))
                (ofAlgSpace X0)).app ⟨op (Spec (CommRingCat.of x.K))⟩).toFunctor.mapIso
              (eqToIso (congrArg (fun k => ULift.up (Discrete.mk k))
                (congrArg (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S₀ hS₀).map
                  fN.point_comp).symm)) }
        ρ (Stacks.AlgebraicGeometry.Space.etaleLocalRingGerm B S₀ hS₀ _ wX (op N) a) =
          (q.toPresheafFiber C (eq.inv.app C (cast (congrArg (fun F => F.obj C)
              (geometricPointEtaleFiber_eq_functor (x.point.vcomp fm))).symm z))
            (structureSheafCommRing (ofAlgSpace X0).toSchPseudofunctor).obj).hom
            (((CategoryTheory.toSheafify (etaleTopology (ofAlgSpace X0).toSchPseudofunctor)
              (structurePresheaf (ofAlgSpace X0).toSchPseudofunctor)).app (op C)).hom
              ((representedGlobalSectionsEvaluation
                (Stacks.AlgebraicGeometry.Space.neighborhoodChartScheme N)).symm a)))
      (N₀' : Stacks.AlgebraicGeometry.Space.SmallEtaleNeighborhood w')
      (aX' : yoneda.obj (Stacks.AlgebraicGeometry.Space.neighborhoodChartScheme N₀') ⟶ X0'.obj)
      (haX' : EtaleAtlas aX')
      (hN₀' : ∀ (T : Stacks.AlgebraicGeometry.BigFppfOver B S₀ hS₀) (s : T ⟶ N₀'.chart.obj.left),
        N₀'.chart.obj.hom.app (op T) s =
          aX'.app (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S₀ hS₀).obj T))
            ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S₀ hS₀).map s))
      (ηT' : ((ofPresheafHom aX' : StackInGroupoids.Hom
            (schemeStack (Stacks.AlgebraicGeometry.Space.neighborhoodChartScheme N₀'))
            (ofAlgSpace X0')).app ⟨op (Spec (CommRingCat.of x.K))⟩).toFunctor.obj
          (ULift.up (Discrete.mk (Stacks.AlgebraicGeometry.Space.chartGeometricPoint N₀').hom)) ≅
        (x.point.app ⟨op (Spec (CommRingCat.of x.K))⟩).toFunctor.obj
          (ULift.up (Discrete.mk (𝟙 (Spec (CommRingCat.of x.K))))))
      (ρ' : (Stacks.AlgebraicGeometry.Space.etaleLocalRing B S₀ hS₀
          ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S₀ hS₀).op ⋙ X0'.obj) w') ≃+*
        ↥((p.presheafFiber (A := CommRingCat.{u + 1})).obj
          (structureSheafCommRing (ofAlgSpace X0').toSchPseudofunctor).obj))
      (hρ' : ∀ (N : Stacks.AlgebraicGeometry.Space.SmallEtaleNeighborhood w') (fN : N ⟶ N₀')
        (hf : AlgebraicGeometry.Etale (Stacks.AlgebraicGeometry.Space.neighborhoodChartMap fN))
        (hW : IsRepresentableWith (HoldsViaSome @Etale)
          ((ofPresheafHom (yoneda.map (Stacks.AlgebraicGeometry.Space.neighborhoodChartMap fN))).vcomp
            (ofPresheafHom aX' : StackInGroupoids.Hom
              (schemeStack (Stacks.AlgebraicGeometry.Space.neighborhoodChartScheme N₀'))
              (ofAlgSpace X0'))))
        (a : Γ(Stacks.AlgebraicGeometry.Space.neighborhoodChartScheme N, ⊤)),
        let C : AlgebraicSpaceEtaleObject (ofAlgSpace X0').toSchPseudofunctor :=
          ⟨AlgSpace.ofScheme.obj (Stacks.AlgebraicGeometry.Space.neighborhoodChartScheme N),
            (ofPresheafHom (yoneda.map
              (Stacks.AlgebraicGeometry.Space.neighborhoodChartMap fN))).vcomp
              (ofPresheafHom aX' : StackInGroupoids.Hom
                (schemeStack (Stacks.AlgebraicGeometry.Space.neighborhoodChartScheme N₀'))
                (ofAlgSpace X0')), hW⟩
        let z : geometricPointEtaleFiberValue x.point C :=
          { fst := Discrete.mk ()
            snd := ULift.up (Discrete.mk (Stacks.AlgebraicGeometry.Space.chartGeometricPoint N).hom)
            iso := ηT'.symm ≪≫ ((ofPresheafHom aX' : StackInGroupoids.Hom
                (schemeStack (Stacks.AlgebraicGeometry.Space.neighborhoodChartScheme N₀'))
                (ofAlgSpace X0')).app ⟨op (Spec (CommRingCat.of x.K))⟩).toFunctor.mapIso
              (eqToIso (congrArg (fun k => ULift.up (Discrete.mk k))
                (congrArg (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S₀ hS₀).map
                  fN.point_comp).symm)) }
        ρ' (Stacks.AlgebraicGeometry.Space.etaleLocalRingGerm B S₀ hS₀ _ w' (op N) a) =
          (p.toPresheafFiber C (e.inv.app C (cast (congrArg (fun F => F.obj C)
              (geometricPointEtaleFiber_eq_functor x.point)).symm z))
            (structureSheafCommRing (ofAlgSpace X0').toSchPseudofunctor).obj).hom
            (((CategoryTheory.toSheafify (etaleTopology (ofAlgSpace X0').toSchPseudofunctor)
              (structurePresheaf (ofAlgSpace X0').toSchPseudofunctor)).app (op C)).hom
              ((representedGlobalSectionsEvaluation
                (Stacks.AlgebraicGeometry.Space.neighborhoodChartScheme N)).symm a)))
      (b : Stacks.AlgebraicGeometry.Space.etaleLocalRing B S₀ hS₀
          ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S₀ hS₀).op ⋙ X0.obj) wX),
      ρ' (Stacks.AlgebraicGeometry.Space.etaleLocalRingMap hX0'm
          ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S₀ hS₀).op.whiskerLeft f.hom) w' b) =
        β (ρ b) := by
  intro w' wX fm p q e ι eq h1 β hβ N₀ aX haX hN₀ ηT ρ hρ N₀' aX' haX' hN₀' ηT' ρ' hρ' b
  obtain ⟨N, fN, r, hfN, rfl⟩ := exists_etaleLocalRingGerm_eq_of_refinement hX0m wX N₀ b
  obtain ⟨U', hU', g, hcomm, hpt⟩ :=
    Stacks.AlgebraicGeometry.Space.exists_smallEtaleNeighborhood_lift
      ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S₀ hS₀).op.whiskerLeft f.hom) N₀' N
  have hfU' : AlgebraicGeometry.Etale (Stacks.AlgebraicGeometry.Space.neighborhoodChartMap hU') :=
    Stacks.AlgebraicGeometry.Space.etale_of_etale_charts B S₀ hS₀
      U'.chart.obj.hom N₀'.chart.obj.hom U'.chart.property N₀'.chart.property
      hU'.hom.hom.left (CostructuredArrow.w hU'.hom.hom)
  have hbX : IsRepresentableWith (HoldsViaSome @Etale)
      (ofPresheafHom aX : StackInGroupoids.Hom
        (schemeStack (Stacks.AlgebraicGeometry.Space.neighborhoodChartScheme N₀))
        (ofAlgSpace X0)) :=
    (etalePresentation_representable ⟨_, aX, haX⟩).1
  have hbX' : IsRepresentableWith (HoldsViaSome @Etale)
      (ofPresheafHom aX' : StackInGroupoids.Hom
        (schemeStack (Stacks.AlgebraicGeometry.Space.neighborhoodChartScheme N₀'))
        (ofAlgSpace X0')) :=
    (etalePresentation_representable ⟨_, aX', haX'⟩).1
  have hW : IsRepresentableWith (HoldsViaSome @Etale)
      ((ofPresheafHom (yoneda.map (Stacks.AlgebraicGeometry.Space.neighborhoodChartMap fN))).vcomp
        (ofPresheafHom aX : StackInGroupoids.Hom
          (schemeStack (Stacks.AlgebraicGeometry.Space.neighborhoodChartScheme N₀))
          (ofAlgSpace X0))) := by
    have := hfN
    exact isRepresentableWith_etale_ofPresheafHom_vcomp (X := ofAlgSpace X0)
      (Stacks.AlgebraicGeometry.Space.neighborhoodChartMap fN) _ hbX
  have hW' : IsRepresentableWith (HoldsViaSome @Etale)
      ((ofPresheafHom (yoneda.map (Stacks.AlgebraicGeometry.Space.neighborhoodChartMap hU'))).vcomp
        (ofPresheafHom aX' : StackInGroupoids.Hom
          (schemeStack (Stacks.AlgebraicGeometry.Space.neighborhoodChartScheme N₀'))
          (ofAlgSpace X0'))) := by
    have := hfU'
    exact isRepresentableWith_etale_ofPresheafHom_vcomp (X := ofAlgSpace X0')
      (Stacks.AlgebraicGeometry.Space.neighborhoodChartMap hU') _ hbX'
  -- the étale objects and geometric-fibre values attached to `N` and `U'`
  let C : AlgebraicSpaceEtaleObject (ofAlgSpace X0).toSchPseudofunctor :=
    ⟨AlgSpace.ofScheme.obj (Stacks.AlgebraicGeometry.Space.neighborhoodChartScheme N),
      (ofPresheafHom (yoneda.map
        (Stacks.AlgebraicGeometry.Space.neighborhoodChartMap fN))).vcomp
        (ofPresheafHom aX : StackInGroupoids.Hom
          (schemeStack (Stacks.AlgebraicGeometry.Space.neighborhoodChartScheme N₀))
          (ofAlgSpace X0)), hW⟩
  let C' : AlgebraicSpaceEtaleObject (ofAlgSpace X0').toSchPseudofunctor :=
    ⟨AlgSpace.ofScheme.obj (Stacks.AlgebraicGeometry.Space.neighborhoodChartScheme U'),
      (ofPresheafHom (yoneda.map
        (Stacks.AlgebraicGeometry.Space.neighborhoodChartMap hU'))).vcomp
        (ofPresheafHom aX' : StackInGroupoids.Hom
          (schemeStack (Stacks.AlgebraicGeometry.Space.neighborhoodChartScheme N₀'))
          (ofAlgSpace X0')), hW'⟩
  let z : geometricPointEtaleFiberValue (x.point.vcomp fm) C :=
    { fst := Discrete.mk ()
      snd := ULift.up (Discrete.mk (Stacks.AlgebraicGeometry.Space.chartGeometricPoint N).hom)
      iso := ηT.symm ≪≫ ((ofPresheafHom aX : StackInGroupoids.Hom
          (schemeStack (Stacks.AlgebraicGeometry.Space.neighborhoodChartScheme N₀))
          (ofAlgSpace X0)).app ⟨op (Spec (CommRingCat.of x.K))⟩).toFunctor.mapIso
        (eqToIso (congrArg (fun k => ULift.up (Discrete.mk k))
          (congrArg (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S₀ hS₀).map
            fN.point_comp).symm)) }
  let z' : geometricPointEtaleFiberValue x.point C' :=
    { fst := Discrete.mk ()
      snd := ULift.up (Discrete.mk (Stacks.AlgebraicGeometry.Space.chartGeometricPoint U').hom)
      iso := ηT'.symm ≪≫ ((ofPresheafHom aX' : StackInGroupoids.Hom
          (schemeStack (Stacks.AlgebraicGeometry.Space.neighborhoodChartScheme N₀'))
          (ofAlgSpace X0')).app ⟨op (Spec (CommRingCat.of x.K))⟩).toFunctor.mapIso
        (eqToIso (congrArg (fun k => ULift.up (Discrete.mk k))
          (congrArg (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S₀ hS₀).map
            hU'.point_comp).symm)) }
  let z0 : p.fiber.obj C' := e.inv.app C' (cast (congrArg (fun F => F.obj C')
    (geometricPointEtaleFiber_eq_functor x.point)).symm z')
  let g' := (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S₀ hS₀).map g
  -- the chart square, as an equality of presheaf maps on all schemes
  have hbase : aX.app (op (Stacks.AlgebraicGeometry.Space.neighborhoodChartScheme U'))
      (g' ≫ Stacks.AlgebraicGeometry.Space.neighborhoodChartMap fN) =
      f.hom.app (op (Stacks.AlgebraicGeometry.Space.neighborhoodChartScheme U'))
        (aX'.app (op (Stacks.AlgebraicGeometry.Space.neighborhoodChartScheme U'))
          (Stacks.AlgebraicGeometry.Space.neighborhoodChartMap hU')) := by
    have e1 := hN₀ U'.chart.obj.left (g ≫ fN.hom.hom.left)
    have e2 : N.chart.obj.hom.app (op U'.chart.obj.left) g =
        N₀.chart.obj.hom.app (op U'.chart.obj.left) (g ≫ fN.hom.hom.left) :=
      (congrArg (fun φ => φ.app (op U'.chart.obj.left) g) (CostructuredArrow.w fN.hom.hom)).symm
    have e3 : f.hom.app (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S₀ hS₀).obj
          U'.chart.obj.left)) (U'.chart.obj.hom.app (op U'.chart.obj.left) (𝟙 _)) =
        N.chart.obj.hom.app (op U'.chart.obj.left) g := by
      refine (congrArg (fun φ => φ.app (op U'.chart.obj.left) (𝟙 U'.chart.obj.left)) hcomm).trans ?_
      exact congrArg (N.chart.obj.hom.app (op U'.chart.obj.left)) (Category.id_comp g)
    have e4 : U'.chart.obj.hom.app (op U'.chart.obj.left) (𝟙 _) =
        N₀'.chart.obj.hom.app (op U'.chart.obj.left) hU'.hom.hom.left := by
      refine (congrArg (fun φ => φ.app (op U'.chart.obj.left) (𝟙 U'.chart.obj.left))
        (CostructuredArrow.w hU'.hom.hom)).symm.trans ?_
      exact congrArg (N₀'.chart.obj.hom.app (op U'.chart.obj.left)) (Category.id_comp _)
    have e5 := hN₀' U'.chart.obj.left hU'.hom.hom.left
    calc _ = aX.app (op (Stacks.AlgebraicGeometry.Space.neighborhoodChartScheme U'))
          ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S₀ hS₀).map (g ≫ fN.hom.hom.left)) :=
          congrArg (aX.app _)
            ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S₀ hS₀).map_comp g fN.hom.hom.left).symm
      _ = N₀.chart.obj.hom.app (op U'.chart.obj.left) (g ≫ fN.hom.hom.left) := e1.symm
      _ = N.chart.obj.hom.app (op U'.chart.obj.left) g := e2.symm
      _ = f.hom.app _ (U'.chart.obj.hom.app (op U'.chart.obj.left) (𝟙 _)) := e3.symm
      _ = f.hom.app _ (N₀'.chart.obj.hom.app (op U'.chart.obj.left) hU'.hom.hom.left) :=
          congrArg (f.hom.app _) e4
      _ = _ := congrArg (f.hom.app _) e5
  have hpre : yoneda.map g' ≫ yoneda.map (Stacks.AlgebraicGeometry.Space.neighborhoodChartMap fN) ≫
      aX = yoneda.map (Stacks.AlgebraicGeometry.Space.neighborhoodChartMap hU') ≫ aX' ≫ f.hom := by
    apply yonedaEquiv.injective
    rw [yonedaEquiv_comp, yonedaEquiv_comp, yonedaEquiv_yoneda_map, yonedaEquiv_yoneda_map]
    exact hbase
  have hsp : (ofPresheafHom (AlgSpace.ofScheme.map g').hom).vcomp C.v = C'.v.vcomp fm := by
    refine strongTrans_eq_of_pt (fun T y => ?_)
    exact congrArg (fun φ => φ.app (op T) y.down.as) hpre
  let sp : ((sectionPairFunctor fm hX hX').obj C).obj.obj (op C') :=
    Sigma.mk (AlgSpace.ofScheme.map g') (eqToIso hsp)
  -- the point of the fibre of `q` at `C` is the section-pair point of `z0`
  have hy : eq.inv.app C (cast (congrArg (fun F => F.obj C)
      (geometricPointEtaleFiber_eq_functor (x.point.vcomp fm))).symm z) =
      ι.inv.app C (p.toPresheafFiber C' z0 ((sectionPairFunctor fm hX hX').obj C).obj sp) := by
    have hz0 : cast (congrArg (fun F => F.obj C') (geometricPointEtaleFiber_eq_functor x.point))
        (e.hom.app C' z0) = z' := by
      have h0 := ConcreteCategory.congr_hom (e.inv_hom_id_app C')
        (cast (congrArg (fun F => F.obj C') (geometricPointEtaleFiber_eq_functor x.point)).symm z')
      refine (congrArg (cast (congrArg (fun F => F.obj C')
        (geometricPointEtaleFiber_eq_functor x.point))) h0).trans ?_
      exact (cast_cast _ _ _).trans (cast_eq _ _)
    have hgpt : (Stacks.AlgebraicGeometry.Space.chartGeometricPoint U').hom ≫ g' =
        (Stacks.AlgebraicGeometry.Space.chartGeometricPoint N).hom :=
      ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S₀ hS₀).map_comp _ _).symm.trans
        (congrArg (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S₀ hS₀).map hpt)
    have hz : cast (congrArg (fun F => F.obj C)
        (geometricPointEtaleFiber_eq_functor (x.point.vcomp fm)))
        (eq.hom.app C (ι.inv.app C
          (p.toPresheafFiber C' z0 ((sectionPairFunctor fm hX hX').obj C).obj sp))) = z := by
      refine geometricPointEtaleFiberValue_ext ?_ ?_
      · refine (h1 C C' z0 sp).trans ?_
        rw [hz0]
        exact congrArg (fun k => ULift.up (Discrete.mk k)) hgpt
      · exact Subsingleton.elim _ _
    rw [← hz, cast_cast, cast_eq]
    exact ConcreteCategory.congr_hom (eq.hom_inv_id_app C) _
  have htr : globalFunctionsMap sp.1.hom ((representedGlobalSectionsEvaluation
      (Stacks.AlgebraicGeometry.Space.neighborhoodChartScheme N)).symm r) =
      (representedGlobalSectionsEvaluation
        (Stacks.AlgebraicGeometry.Space.neighborhoodChartScheme U')).symm
        ((Scheme.Γ.map g'.op).hom r) :=
    representedGlobalSectionsEvaluation_transport _ _ g' r
  calc ρ' (Stacks.AlgebraicGeometry.Space.etaleLocalRingMap hX0'm
          ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S₀ hS₀).op.whiskerLeft f.hom) w'
          (Stacks.AlgebraicGeometry.Space.etaleLocalRingGerm B S₀ hS₀ _ wX (op N) r))
      = ρ' (Stacks.AlgebraicGeometry.Space.etaleLocalRingGerm B S₀ hS₀ _ w' (op U')
          ((Scheme.Γ.map g'.op).hom r)) := by
        rw [Stacks.AlgebraicGeometry.Space.etaleLocalRingMap_germ hX0'm _ U' N g hcomm hpt r]
    _ = (p.toPresheafFiber C' z0
            (structureSheafCommRing (ofAlgSpace X0').toSchPseudofunctor).obj).hom
          (((CategoryTheory.toSheafify (etaleTopology (ofAlgSpace X0').toSchPseudofunctor)
            (structurePresheaf (ofAlgSpace X0').toSchPseudofunctor)).app (op C')).hom
            ((representedGlobalSectionsEvaluation
              (Stacks.AlgebraicGeometry.Space.neighborhoodChartScheme U')).symm
              ((Scheme.Γ.map g'.op).hom r))) := hρ' U' hU' hfU' hW' _
    _ = (p.toPresheafFiber C' z0
            (structureSheafCommRing (ofAlgSpace X0').toSchPseudofunctor).obj).hom
          (((CategoryTheory.toSheafify (etaleTopology (ofAlgSpace X0').toSchPseudofunctor)
            (structurePresheaf (ofAlgSpace X0').toSchPseudofunctor)).app (op C')).hom
            (globalFunctionsMap sp.1.hom ((representedGlobalSectionsEvaluation
              (Stacks.AlgebraicGeometry.Space.neighborhoodChartScheme N)).symm r))) := by
        rw [htr]
    _ = β ((q.toPresheafFiber C (ι.inv.app C
            (p.toPresheafFiber C' z0 ((sectionPairFunctor fm hX hX').obj C).obj sp))
          (structureSheafCommRing (ofAlgSpace X0).toSchPseudofunctor).obj).hom
          (((CategoryTheory.toSheafify (etaleTopology (ofAlgSpace X0).toSchPseudofunctor)
            (structurePresheaf (ofAlgSpace X0).toSchPseudofunctor)).app (op C)).hom
            ((representedGlobalSectionsEvaluation
              (Stacks.AlgebraicGeometry.Space.neighborhoodChartScheme N)).symm r))) :=
        (hβ C C' z0 sp _).symm
    _ = β ((q.toPresheafFiber C (eq.inv.app C (cast (congrArg (fun F => F.obj C)
            (geometricPointEtaleFiber_eq_functor (x.point.vcomp fm))).symm z))
          (structureSheafCommRing (ofAlgSpace X0).toSchPseudofunctor).obj).hom
          (((CategoryTheory.toSheafify (etaleTopology (ofAlgSpace X0).toSchPseudofunctor)
            (structurePresheaf (ofAlgSpace X0).toSchPseudofunctor)).app (op C)).hom
            ((representedGlobalSectionsEvaluation
              (Stacks.AlgebraicGeometry.Space.neighborhoodChartScheme N)).symm r))) := by
        rw [hy]
    _ = β (ρ (Stacks.AlgebraicGeometry.Space.etaleLocalRingGerm B S₀ hS₀ _ wX (op N) r)) :=
        congrArg β (hρ N fN hfN hW r).symm

end HodgeAtoms.Stack
