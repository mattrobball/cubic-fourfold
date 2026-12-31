module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_flat_total_base_change.alg_space_cotangent_base_change_model_bridge.matched_stalk_equivs
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.artin_stack_public.algebraicSpace_isDeligneMumford
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.induced_etale_point_germ
public import StacksFrontier.AlgebraicGeometry.Spaces.Morphisms.FlatEtaleLocalRing
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_flat_total_base_change.alg_space_cotangent_base_change_model_bridge.alg_space_stalk_equiv_map

/-! # The model of the stalk ring map of a morphism of algebraic spaces, from germ formulas -/

public section

open CategoryTheory Opposite Limits AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

local notation "SpaceMap" m:arg =>
  HodgeAtoms.Stack.ofPresheafHom
    (InducedCategory.Hom.hom m : AlgSpace.toPresheaf.obj _ ⟶ AlgSpace.toPresheaf.obj _)

/-- The model geometric point of the image of a geometric point is the image of the model
geometric point. -/
theorem modelGeomPoint_vcomp {X0 X0' : AlgSpace.{u}} (f : X0' ⟶ X0) {S₀ : Scheme.{u}}
    (hterm : IsTerminal S₀) {B : Stacks.AlgebraicGeometry.BigFppfSite.{u}} {hS₀ : B.Contains S₀}
    (x : GeometricPoint (ofAlgSpace X0')) (hBK : B.Contains (Spec (CommRingCat.of x.K))) :
    modelGeomPoint (hS0 := hS₀) hterm
        (⟨x.K, x.point.vcomp (SpaceMap f)⟩ : GeometricPoint (ofAlgSpace X0)) hBK =
      Stacks.AlgebraicGeometry.Space.geometricPointMap
        ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S₀ hS₀).op.whiskerLeft f.hom)
        (modelGeomPoint hterm x hBK) :=
  rfl

/-- Along a morphism `f` of algebraic spaces, stalk identifications `ρ'` and `ρ` of the model
local rings given by germ formulas carry the model local ring map of `f` to any stalk ring map
`β` which has, on germs, the counit formula of the structure map of `f`. -/
theorem algSpaceStalkEquiv_map_of_germ
    {X0 X0' : AlgSpace.{u}} (f : X0' ⟶ X0) {S₀ : Scheme.{u}} (hterm : IsTerminal S₀)
    {B : Stacks.AlgebraicGeometry.BigFppfSite.{u}} {hS₀ : B.Contains S₀}
    (hX0m : Stacks.AlgebraicGeometry.IsAlgebraicSpace B S₀ hS₀
      ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S₀ hS₀).op ⋙ X0.obj))
    (hX0'm : Stacks.AlgebraicGeometry.IsAlgebraicSpace B S₀ hS₀
      ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S₀ hS₀).op ⋙ X0'.obj))
    (x : GeometricPoint (ofAlgSpace X0')) (hBK : B.Contains (Spec (CommRingCat.of x.K)))
    (E : Stacks.AlgebraicGeometry.BigEtaleSite.{u})
    (hE : ∀ T : Scheme.{u}, B.Contains T → E.Contains T) :
    let fm : StackInGroupoids.Hom (ofAlgSpace X0') (ofAlgSpace X0) := SpaceMap f
    let hX := algebraicSpace_isDeligneMumford X0
    let hX' := algebraicSpace_isDeligneMumford X0'
    let r := inducedEtaleRingedToposMorphism fm hX hX'
    ∀ (p : GrothendieckTopology.Point.{u + 1} (etaleTopology (ofAlgSpace X0').toSchPseudofunctor))
      (e : p.fiber ≅ geometricPointEtaleFiber x.point)
      (q : GrothendieckTopology.Point.{u + 1} (etaleTopology (ofAlgSpace X0).toSchPseudofunctor))
      (e_stalk : q.sheafFiber (A := Type (u + 1)) ≅
        r.geometric.L ⋙ p.sheafFiber (A := Type (u + 1)))
      (ι : q.fiber ≅ sectionPairFunctor fm hX hX' ⋙ p.sheafFiber (A := Type (u + 1)))
      (eq : q.fiber ≅ geometricPointEtaleFiber (x.point.vcomp fm))
      (_ : ∀ (W : AlgebraicSpaceEtaleObject (ofAlgSpace X0).toSchPseudofunctor)
        (W' : AlgebraicSpaceEtaleObject (ofAlgSpace X0').toSchPseudofunctor) (z : p.fiber.obj W')
        (sp : ((sectionPairFunctor fm hX hX').obj W).obj.obj (op W')),
        (cast (congrArg (fun F => F.obj W) (geometricPointEtaleFiber_eq_functor (x.point.vcomp fm)))
            (eq.hom.app W (ι.inv.app W
              (p.toPresheafFiber W' z ((sectionPairFunctor fm hX hX').obj W).obj sp)))).snd =
          ULift.up (Discrete.mk (sp.1.hom.app (op (Spec (CommRingCat.of x.K)))
            ((cast (congrArg (fun F => F.obj W') (geometricPointEtaleFiber_eq_functor x.point))
              (e.hom.app W' z)).snd.down.as))))
      (_ : ∀ (W : AlgebraicSpaceEtaleObject (ofAlgSpace X0).toSchPseudofunctor)
        (W' : AlgebraicSpaceEtaleObject (ofAlgSpace X0').toSchPseudofunctor) (z : p.fiber.obj W')
        (sp : ((sectionPairFunctor fm hX hX').obj W).obj.obj (op W'))
        (s : (structurePresheaf (ofAlgSpace X0).toSchPseudofunctor).obj (op W)),
        (p.presheafFiberCompIso (forget CommRingCat.{u + 1})).hom.app
            (structureSheafCommRing (ofAlgSpace X0').toSchPseudofunctor).obj
          ((p.sheafFiber (A := Type (u + 1))).map
            (r.geometric.adj.counit.app
              ((sheafCompose (etaleTopology (ofAlgSpace X0').toSchPseudofunctor)
                (forget CommRingCat.{u + 1})).obj
                (structureSheafCommRing (ofAlgSpace X0').toSchPseudofunctor)))
            (e_stalk.hom.app (r.geometric.R.obj
                ((sheafCompose (etaleTopology (ofAlgSpace X0').toSchPseudofunctor)
                  (forget CommRingCat.{u + 1})).obj
                  (structureSheafCommRing (ofAlgSpace X0').toSchPseudofunctor)))
              (q.toPresheafFiber W (ι.inv.app W
                  (p.toPresheafFiber W' z ((sectionPairFunctor fm hX hX').obj W).obj sp))
                (r.geometric.R.obj
                  ((sheafCompose (etaleTopology (ofAlgSpace X0').toSchPseudofunctor)
                    (forget CommRingCat.{u + 1})).obj
                    (structureSheafCommRing (ofAlgSpace X0').toSchPseudofunctor))).obj
                (((Sheaf.RingedToposMorphism.ringedInverseDirectAdjunction r.geometric).homEquiv
                    (structureSheafCommRing (ofAlgSpace X0).toSchPseudofunctor)
                    (structureSheafCommRing (ofAlgSpace X0').toSchPseudofunctor)
                    r.structureMap).hom.app (op W)
                  ((CategoryTheory.toSheafify (etaleTopology (ofAlgSpace X0).toSchPseudofunctor)
                    (structurePresheaf (ofAlgSpace X0).toSchPseudofunctor)).app (op W) s))))) =
          (p.toPresheafFiber W' z
              (structureSheafCommRing (ofAlgSpace X0').toSchPseudofunctor).obj).hom
            (((CategoryTheory.toSheafify (etaleTopology (ofAlgSpace X0').toSchPseudofunctor)
              (structurePresheaf (ofAlgSpace X0').toSchPseudofunctor)).app (op W')).hom
              (globalFunctionsMap sp.1.hom s)))
      (β : (q.presheafFiber (A := CommRingCat.{u + 1})).obj
          (structureSheafCommRing (ofAlgSpace X0).toSchPseudofunctor).obj →+*
        (p.presheafFiber (A := CommRingCat.{u + 1})).obj
          (structureSheafCommRing (ofAlgSpace X0').toSchPseudofunctor).obj)
      (_ : ∀ (V : AlgebraicSpaceEtaleObject (ofAlgSpace X0).toSchPseudofunctor)
        (y : q.fiber.obj V)
        (s : (structureSheafCommRing (ofAlgSpace X0).toSchPseudofunctor).obj.obj (op V)),
        β ((q.toPresheafFiber V y
            (structureSheafCommRing (ofAlgSpace X0).toSchPseudofunctor).obj).hom s) =
          (p.presheafFiberCompIso (forget CommRingCat.{u + 1})).hom.app
            (structureSheafCommRing (ofAlgSpace X0').toSchPseudofunctor).obj
            ((p.sheafFiber (A := Type (u + 1))).map
              (r.geometric.adj.counit.app
                ((sheafCompose (etaleTopology (ofAlgSpace X0').toSchPseudofunctor)
                  (forget CommRingCat.{u + 1})).obj
                  (structureSheafCommRing (ofAlgSpace X0').toSchPseudofunctor)))
              (e_stalk.hom.app (r.geometric.R.obj
                  ((sheafCompose (etaleTopology (ofAlgSpace X0').toSchPseudofunctor)
                    (forget CommRingCat.{u + 1})).obj
                    (structureSheafCommRing (ofAlgSpace X0').toSchPseudofunctor)))
                (q.toPresheafFiber V y
                  (r.geometric.R.obj
                    ((sheafCompose (etaleTopology (ofAlgSpace X0').toSchPseudofunctor)
                      (forget CommRingCat.{u + 1})).obj
                      (structureSheafCommRing (ofAlgSpace X0').toSchPseudofunctor))).obj
                  (((Sheaf.RingedToposMorphism.ringedInverseDirectAdjunction r.geometric).homEquiv
                    (structureSheafCommRing (ofAlgSpace X0).toSchPseudofunctor)
                    (structureSheafCommRing (ofAlgSpace X0').toSchPseudofunctor)
                    r.structureMap).hom.app (op V) s)))))
      (N : Stacks.AlgebraicGeometry.Space.SmallEtaleNeighborhood (B := B) (hS := hS₀)
        (modelGeomPoint hterm (⟨x.K, x.point.vcomp fm⟩ : GeometricPoint (ofAlgSpace X0)) hBK))
      (a : yoneda.obj (Stacks.AlgebraicGeometry.Space.neighborhoodChartScheme N) ⟶ X0.obj)
      (_ : EtaleAtlas a)
      (_ : ∀ (T : Stacks.AlgebraicGeometry.BigFppfOver B S₀ hS₀) (s : T ⟶ N.chart.obj.left),
        N.chart.obj.hom.app (op T) s =
          a.app (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S₀ hS₀).obj T))
            ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S₀ hS₀).map s))
      (η) (ρ) (_ : rhoGermFormula hterm q
        (⟨x.K, x.point.vcomp fm⟩ : GeometricPoint (ofAlgSpace X0)) eq hBK E N a η ρ)
      (N' : Stacks.AlgebraicGeometry.Space.SmallEtaleNeighborhood (B := B) (hS := hS₀)
        (modelGeomPoint hterm x hBK))
      (a' : yoneda.obj (Stacks.AlgebraicGeometry.Space.neighborhoodChartScheme N') ⟶ X0'.obj)
      (_ : EtaleAtlas a')
      (_ : ∀ (T : Stacks.AlgebraicGeometry.BigFppfOver B S₀ hS₀) (s : T ⟶ N'.chart.obj.left),
        N'.chart.obj.hom.app (op T) s =
          a'.app (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S₀ hS₀).obj T))
            ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S₀ hS₀).map s))
      (η') (ρ') (_ : rhoGermFormula hterm p x e hBK E N' a' η' ρ')
      (b : Stacks.AlgebraicGeometry.Space.etaleLocalRing B S₀ hS₀
        ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S₀ hS₀).op ⋙ X0.obj)
        (Stacks.AlgebraicGeometry.Space.geometricPointMap
          ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S₀ hS₀).op.whiskerLeft f.hom)
          (modelGeomPoint hterm x hBK))),
      ρ' (Stacks.AlgebraicGeometry.Space.etaleLocalRingMap hX0'm
          ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S₀ hS₀).op.whiskerLeft f.hom)
          (modelGeomPoint hterm x hBK) b) = β (ρ b) := by
  intro fm hX hX' r p e q e_stalk ι eq h1 h2 β hβ N a ha hN η ρ hρ N' a' ha' hN' η' ρ' hρ' b
  have hρ₀ := (rhoGermFormula_iff _ _ _ _ _ _ _ _ _ _).mp hρ
  have hρ₀' := (rhoGermFormula_iff _ _ _ _ _ _ _ _ _ _).mp hρ'
  refine algSpaceStalkEquiv_etaleLocalRingMap f hX hX' hterm hX0m hX0'm x hBK p q e ι eq h1 β
    (fun W W' z sp s => (hβ _ _ _).trans (h2 W W' z sp s)) N a ha hN η ρ ?_ N' a' ha' hN' η' ρ' ?_ b
  · intro M fM hf hW s
    exact hρ₀ M fM hf (hE _ M.chart.obj.left.left.property) hW s
  · intro M fM hf hW s
    exact hρ₀' M fM hf (hE _ M.chart.obj.left.left.property) hW s

end HodgeAtoms.Stack
