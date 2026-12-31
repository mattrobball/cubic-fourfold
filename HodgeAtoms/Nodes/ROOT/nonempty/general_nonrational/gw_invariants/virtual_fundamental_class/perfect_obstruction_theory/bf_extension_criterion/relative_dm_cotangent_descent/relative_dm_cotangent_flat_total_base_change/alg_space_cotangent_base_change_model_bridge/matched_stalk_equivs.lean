module

public meta import HodgeAtoms.Blueprint.Attr
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_flat_total_base_change.alg_space_cotangent_base_change_model_bridge.alg_space_stalk_equiv_atlas
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.induced_etale_point_germ

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_flat_total_base_change.alg_space_cotangent_base_change_model_bridge.alg_space_stalk_equiv
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_flat_total_base_change.alg_space_cotangent_base_change_model_bridge.alg_space_germ_refinement
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.geometric_point_etale_fiber.api
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.scheme_stack_map_representable_etale
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.proper_composition.lft_helpers

/-!
# Matched stalk equivalences at two equal points

Two stalk equivalences at equal geometric points of an algebraic space, computed from one atlas
neighbourhood, so that each germ of the model local ring is read off from one section over one
étale object.
-/

public noncomputable section

namespace HodgeAtoms.Stack

open CategoryTheory CategoryTheory.Sheaf Opposite Limits AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces (AlgSpace)
open scoped Bicategory Pseudofunctor.StrongTrans

universe u

set_option quotPrecheck false in
local notation "Site(" X ")" => AlgebraicSpaceEtaleObject (X).toSchPseudofunctor
set_option quotPrecheck false in
local notation "J(" X ")" => etaleTopology (X).toSchPseudofunctor
set_option quotPrecheck false in
local notation "classify(" X ", " U ", " P ", " s ")" =>
  ((sheafificationAdjunction J(X) (Type _)).homEquiv (yoneda.obj U) P).symm
    (yonedaEquiv.symm s)
set_option quotPrecheck false in
local notation "Ind(" g ", " h ", " h' ")" => (inducedEtaleRingedToposMorphism g h h').geometric

local notation "SpaceMap" m:arg =>
  HodgeAtoms.Stack.ofPresheafHom
    (InducedCategory.Hom.hom m : AlgSpace.toPresheaf.obj _ ⟶ AlgSpace.toPresheaf.obj _)


/-- The model geometric point attached to a geometric point of an algebraic space over a
terminal base. Transparent (abbrev): it is exactly the point `w` written inline in
`exists_algSpaceStalkEquiv_of_atlas`, and atlas data at that point must typecheck at it. -/
abbrev modelGeomPoint {X0 : AlgSpace.{u}} {S0 : Scheme.{u}} (hterm : IsTerminal S0)
    {B : Stacks.AlgebraicGeometry.BigFppfSite.{u}} {hS0 : B.Contains S0}
    (x : GeometricPoint (ofAlgSpace X0)) (hBK : B.Contains (Spec (CommRingCat.of x.K))) :
    Stacks.AlgebraicGeometry.Space.GeometricPoint B S0 hS0
      ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S0 hS0).op ⋙ X0.obj) :=
  ⟨{ carrier := x.K
     field := inferInstance
     contained := hBK
     toBase := hterm.from (Spec (CommRingCat.of x.K))
     value := CategoryTheory.Pseudofunctor.ofPresheaf.objEquiv
       (op (Spec (CommRingCat.of x.K)))
       ((x.point.app ⟨op (Spec (CommRingCat.of x.K))⟩).toFunctor.obj
         (ULift.up (Discrete.mk (𝟙 (Spec (CommRingCat.of x.K)))))) }, inferInstance⟩

/-- The germ formula for a stalk equivalence from an atlas neighbourhood, at the model
geometric point attached to the geometric point: the ∀-statement of
`exists_algSpaceStalkEquiv_of_atlas` at that point, at the given neighbourhood data. -/
def rhoGermFormula {X0 : AlgSpace.{u}} {S0 : Scheme.{u}} (hterm : IsTerminal S0)
    {B : Stacks.AlgebraicGeometry.BigFppfSite.{u}} {hS0 : B.Contains S0}
    (p : GrothendieckTopology.Point.{u + 1} (etaleTopology (ofAlgSpace X0).toSchPseudofunctor))
    (x : GeometricPoint (ofAlgSpace X0)) (e : p.fiber ≅ geometricPointEtaleFiber x.point)
    (hBK : B.Contains (Spec (CommRingCat.of x.K)))
    (E : Stacks.AlgebraicGeometry.BigEtaleSite.{u})
    (N₀ : Stacks.AlgebraicGeometry.Space.SmallEtaleNeighborhood (modelGeomPoint hterm x hBK))
    (aX' : yoneda.obj (@Stacks.AlgebraicGeometry.Space.neighborhoodChartScheme B S0 hS0
        ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S0 hS0).op ⋙ X0.obj)
        (modelGeomPoint hterm x hBK) N₀) ⟶ X0.obj)
    (ηT : ((ofPresheafHom aX' : StackInGroupoids.Hom
          (schemeStack (@Stacks.AlgebraicGeometry.Space.neighborhoodChartScheme B S0 hS0
            ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S0 hS0).op ⋙ X0.obj)
            (modelGeomPoint hterm x hBK) N₀))
          (ofAlgSpace X0)).app ⟨op (Spec (CommRingCat.of x.K))⟩).toFunctor.obj
        (ULift.up (Discrete.mk (@Stacks.AlgebraicGeometry.Space.chartGeometricPoint B S0 hS0
            ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S0 hS0).op ⋙ X0.obj)
            (modelGeomPoint hterm x hBK) N₀).hom)) ≅
      (x.point.app ⟨op (Spec (CommRingCat.of x.K))⟩).toFunctor.obj
        (ULift.up (Discrete.mk (𝟙 (Spec (CommRingCat.of x.K))))))
    (ρ : (Stacks.AlgebraicGeometry.Space.etaleLocalRing B S0 hS0
        ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S0 hS0).op ⋙ X0.obj)
        (modelGeomPoint hterm x hBK)) ≃+*
      ↥((p.presheafFiber (A := CommRingCat.{u + 1})).obj
        (structureSheafCommRing (ofAlgSpace X0).toSchPseudofunctor).obj)) : Prop :=
  let w := modelGeomPoint hterm x hBK
  ∀ (N : Stacks.AlgebraicGeometry.Space.SmallEtaleNeighborhood w)
    (f : N ⟶ N₀)
    (hf : AlgebraicGeometry.Etale (Stacks.AlgebraicGeometry.Space.neighborhoodChartMap f))
    (hEN : E.Contains (Stacks.AlgebraicGeometry.Space.neighborhoodChartScheme N))
    (hW : IsRepresentableWith (HoldsViaSome @Etale)
      ((ofPresheafHom (yoneda.map (Stacks.AlgebraicGeometry.Space.neighborhoodChartMap f))).vcomp
        (ofPresheafHom aX' : StackInGroupoids.Hom
          (schemeStack (Stacks.AlgebraicGeometry.Space.neighborhoodChartScheme N₀))
          (ofAlgSpace X0))))
    (a : Γ(Stacks.AlgebraicGeometry.Space.neighborhoodChartScheme N, ⊤)),
    let C : AlgebraicSpaceEtaleObject (ofAlgSpace X0).toSchPseudofunctor :=
      ⟨AlgSpace.ofScheme.obj (Stacks.AlgebraicGeometry.Space.neighborhoodChartScheme N),
        (ofPresheafHom (yoneda.map
          (Stacks.AlgebraicGeometry.Space.neighborhoodChartMap f))).vcomp
          (ofPresheafHom aX' : StackInGroupoids.Hom
            (schemeStack (Stacks.AlgebraicGeometry.Space.neighborhoodChartScheme N₀))
            (ofAlgSpace X0)), hW⟩
    let z : geometricPointEtaleFiberValue x.point C :=
      { fst := Discrete.mk ()
        snd := ULift.up (Discrete.mk (Stacks.AlgebraicGeometry.Space.chartGeometricPoint N).hom)
        iso := ηT.symm ≪≫ ((ofPresheafHom aX' : StackInGroupoids.Hom
            (schemeStack (Stacks.AlgebraicGeometry.Space.neighborhoodChartScheme N₀))
            (ofAlgSpace X0)).app ⟨op (Spec (CommRingCat.of x.K))⟩).toFunctor.mapIso
          (eqToIso (congrArg (fun k => ULift.up (Discrete.mk k))
            (congrArg (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S0 hS0).map
              f.point_comp).symm)) }
    ρ (Stacks.AlgebraicGeometry.Space.etaleLocalRingGerm B S0 hS0 _ w (op N) a) =
      (p.toPresheafFiber C (e.inv.app C (cast (congrArg (fun F => F.obj C)
          (geometricPointEtaleFiber_eq_functor x.point)).symm z))
        (structureSheafCommRing (ofAlgSpace X0).toSchPseudofunctor).obj).hom
        (((CategoryTheory.toSheafify (etaleTopology (ofAlgSpace X0).toSchPseudofunctor)
          (structurePresheaf (ofAlgSpace X0).toSchPseudofunctor)).app (op C)).hom
          ((representedGlobalSectionsEvaluation
            (Stacks.AlgebraicGeometry.Space.neighborhoodChartScheme N)).symm a))
/-- The germ formula `rhoGermFormula` written out. -/
theorem rhoGermFormula_iff {X0 : AlgSpace.{u}} {S0 : Scheme.{u}} (hterm : IsTerminal S0)
    {B : Stacks.AlgebraicGeometry.BigFppfSite.{u}} {hS0 : B.Contains S0}
    (p : GrothendieckTopology.Point.{u + 1} (etaleTopology (ofAlgSpace X0).toSchPseudofunctor))
    (x : GeometricPoint (ofAlgSpace X0)) (e : p.fiber ≅ geometricPointEtaleFiber x.point)
    (hBK : B.Contains (Spec (CommRingCat.of x.K)))
    (E : Stacks.AlgebraicGeometry.BigEtaleSite.{u})
    (N₀ : Stacks.AlgebraicGeometry.Space.SmallEtaleNeighborhood (modelGeomPoint hterm x hBK))
    (aX' : yoneda.obj (@Stacks.AlgebraicGeometry.Space.neighborhoodChartScheme B S0 hS0
        ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S0 hS0).op ⋙ X0.obj)
        (modelGeomPoint hterm x hBK) N₀) ⟶ X0.obj)
    (ηT : ((ofPresheafHom aX' : StackInGroupoids.Hom
          (schemeStack (@Stacks.AlgebraicGeometry.Space.neighborhoodChartScheme B S0 hS0
            ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S0 hS0).op ⋙ X0.obj)
            (modelGeomPoint hterm x hBK) N₀))
          (ofAlgSpace X0)).app ⟨op (Spec (CommRingCat.of x.K))⟩).toFunctor.obj
        (ULift.up (Discrete.mk (@Stacks.AlgebraicGeometry.Space.chartGeometricPoint B S0 hS0
            ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S0 hS0).op ⋙ X0.obj)
            (modelGeomPoint hterm x hBK) N₀).hom)) ≅
      (x.point.app ⟨op (Spec (CommRingCat.of x.K))⟩).toFunctor.obj
        (ULift.up (Discrete.mk (𝟙 (Spec (CommRingCat.of x.K))))))
    (ρ : (Stacks.AlgebraicGeometry.Space.etaleLocalRing B S0 hS0
        ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S0 hS0).op ⋙ X0.obj)
        (modelGeomPoint hterm x hBK)) ≃+*
      ↥((p.presheafFiber (A := CommRingCat.{u + 1})).obj
        (structureSheafCommRing (ofAlgSpace X0).toSchPseudofunctor).obj)) :
    rhoGermFormula hterm p x e hBK E N₀ aX' ηT ρ ↔
  (let w := modelGeomPoint hterm x hBK
  ∀ (N : Stacks.AlgebraicGeometry.Space.SmallEtaleNeighborhood w)
    (f : N ⟶ N₀)
    (hf : AlgebraicGeometry.Etale (Stacks.AlgebraicGeometry.Space.neighborhoodChartMap f))
    (hEN : E.Contains (Stacks.AlgebraicGeometry.Space.neighborhoodChartScheme N))
    (hW : IsRepresentableWith (HoldsViaSome @Etale)
      ((ofPresheafHom (yoneda.map (Stacks.AlgebraicGeometry.Space.neighborhoodChartMap f))).vcomp
        (ofPresheafHom aX' : StackInGroupoids.Hom
          (schemeStack (Stacks.AlgebraicGeometry.Space.neighborhoodChartScheme N₀))
          (ofAlgSpace X0))))
    (a : Γ(Stacks.AlgebraicGeometry.Space.neighborhoodChartScheme N, ⊤)),
    let C : AlgebraicSpaceEtaleObject (ofAlgSpace X0).toSchPseudofunctor :=
      ⟨AlgSpace.ofScheme.obj (Stacks.AlgebraicGeometry.Space.neighborhoodChartScheme N),
        (ofPresheafHom (yoneda.map
          (Stacks.AlgebraicGeometry.Space.neighborhoodChartMap f))).vcomp
          (ofPresheafHom aX' : StackInGroupoids.Hom
            (schemeStack (Stacks.AlgebraicGeometry.Space.neighborhoodChartScheme N₀))
            (ofAlgSpace X0)), hW⟩
    let z : geometricPointEtaleFiberValue x.point C :=
      { fst := Discrete.mk ()
        snd := ULift.up (Discrete.mk (Stacks.AlgebraicGeometry.Space.chartGeometricPoint N).hom)
        iso := ηT.symm ≪≫ ((ofPresheafHom aX' : StackInGroupoids.Hom
            (schemeStack (Stacks.AlgebraicGeometry.Space.neighborhoodChartScheme N₀))
            (ofAlgSpace X0)).app ⟨op (Spec (CommRingCat.of x.K))⟩).toFunctor.mapIso
          (eqToIso (congrArg (fun k => ULift.up (Discrete.mk k))
            (congrArg (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S0 hS0).map
              f.point_comp).symm)) }
    ρ (Stacks.AlgebraicGeometry.Space.etaleLocalRingGerm B S0 hS0 _ w (op N) a) =
      (p.toPresheafFiber C (e.inv.app C (cast (congrArg (fun F => F.obj C)
          (geometricPointEtaleFiber_eq_functor x.point)).symm z))
        (structureSheafCommRing (ofAlgSpace X0).toSchPseudofunctor).obj).hom
        (((CategoryTheory.toSheafify (etaleTopology (ofAlgSpace X0).toSchPseudofunctor)
          (structurePresheaf (ofAlgSpace X0).toSchPseudofunctor)).app (op C)).hom
          ((representedGlobalSectionsEvaluation
            (Stacks.AlgebraicGeometry.Space.neighborhoodChartScheme N)).symm a))
  ) := by
  exact Iff.rfl

/-- At two equal geometric points of an algebraic space there are stalk equivalences, each with
its germ formula, such that every germ of the model local ring is carried by both to germs of one
section over one étale object, at fibre points with the same underlying point. -/
theorem exists_matched_algSpaceStalkEquivs
    {X0 : AlgSpace.{u}} {S0 : Scheme.{u}} (hterm : IsTerminal S0)
    {B : Stacks.AlgebraicGeometry.BigFppfSite.{u}} {hS0 : B.Contains S0}
    (hX0m : Stacks.AlgebraicGeometry.IsAlgebraicSpace B S0 hS0 ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S0 hS0).op ⋙ X0.obj))
    (K : Type u) [Field K] [IsAlgClosed K]
    (y1 y2 : StackInGroupoids.Hom (schemeStack (Spec (CommRingCat.of K))) (ofAlgSpace X0)) (hy : y1 = y2)
    (p1 p2 : GrothendieckTopology.Point.{u + 1} (etaleTopology (ofAlgSpace X0).toSchPseudofunctor))
    (e1 : p1.fiber ≅ geometricPointEtaleFiber y1) (e2 : p2.fiber ≅ geometricPointEtaleFiber y2)
    (hBK : B.Contains (Spec (CommRingCat.of K)))
    {AU : Scheme.{u}} (aX : yoneda.obj AU ⟶ X0.obj)
    (haX : TauCeti.AlgebraicGeometry.Spaces.EtaleAtlas aX) (hAU : B.Contains AU)
    (E : Stacks.AlgebraicGeometry.BigEtaleSite.{u})
    (hE : ∀ T : Scheme.{u}, B.Contains T → E.Contains T) :
    ∃ (N1 : Stacks.AlgebraicGeometry.Space.SmallEtaleNeighborhood (B := B) (hS := hS0) (modelGeomPoint hterm (⟨K, y1⟩ : GeometricPoint (ofAlgSpace X0)) hBK))
      (a1 : yoneda.obj (Stacks.AlgebraicGeometry.Space.neighborhoodChartScheme N1) ⟶ X0.obj)
      (_ : TauCeti.AlgebraicGeometry.Spaces.EtaleAtlas a1)
      (_ : ∀ (T : Stacks.AlgebraicGeometry.BigFppfOver B S0 hS0) (s : T ⟶ N1.chart.obj.left),
        N1.chart.obj.hom.app (op T) s =
          a1.app (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S0 hS0).obj T))
            ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S0 hS0).map s))
      (η1 : ((ofPresheafHom a1 : StackInGroupoids.Hom
          (schemeStack (Stacks.AlgebraicGeometry.Space.neighborhoodChartScheme N1))
          (ofAlgSpace X0)).app ⟨op (Spec (CommRingCat.of K))⟩).toFunctor.obj
        (ULift.up (Discrete.mk (Stacks.AlgebraicGeometry.Space.chartGeometricPoint N1).hom)) ≅
        (y1.app ⟨op (Spec (CommRingCat.of K))⟩).toFunctor.obj
          (ULift.up (Discrete.mk (𝟙 (Spec (CommRingCat.of K))))))
      (ρ1 : (Stacks.AlgebraicGeometry.Space.etaleLocalRing B S0 hS0 ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S0 hS0).op ⋙ X0.obj)
          (modelGeomPoint hterm (⟨K, y1⟩ : GeometricPoint (ofAlgSpace X0)) hBK)) ≃+*
        ↥((p1.presheafFiber (A := CommRingCat.{u + 1})).obj
          (structureSheafCommRing (ofAlgSpace X0).toSchPseudofunctor).obj))
      (_ : rhoGermFormula hterm p1 (⟨K, y1⟩ : GeometricPoint (ofAlgSpace X0)) e1 hBK E N1 a1 η1 ρ1)
      (N2 : Stacks.AlgebraicGeometry.Space.SmallEtaleNeighborhood (B := B) (hS := hS0) (modelGeomPoint hterm (⟨K, y2⟩ : GeometricPoint (ofAlgSpace X0)) hBK))
      (a2 : yoneda.obj (Stacks.AlgebraicGeometry.Space.neighborhoodChartScheme N2) ⟶ X0.obj)
      (_ : TauCeti.AlgebraicGeometry.Spaces.EtaleAtlas a2)
      (_ : ∀ (T : Stacks.AlgebraicGeometry.BigFppfOver B S0 hS0) (s : T ⟶ N2.chart.obj.left),
        N2.chart.obj.hom.app (op T) s =
          a2.app (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S0 hS0).obj T))
            ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S0 hS0).map s))
      (η2 : ((ofPresheafHom a2 : StackInGroupoids.Hom
          (schemeStack (Stacks.AlgebraicGeometry.Space.neighborhoodChartScheme N2))
          (ofAlgSpace X0)).app ⟨op (Spec (CommRingCat.of K))⟩).toFunctor.obj
        (ULift.up (Discrete.mk (Stacks.AlgebraicGeometry.Space.chartGeometricPoint N2).hom)) ≅
        (y2.app ⟨op (Spec (CommRingCat.of K))⟩).toFunctor.obj
          (ULift.up (Discrete.mk (𝟙 (Spec (CommRingCat.of K))))))
      (ρ2 : (Stacks.AlgebraicGeometry.Space.etaleLocalRing B S0 hS0 ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S0 hS0).op ⋙ X0.obj)
          (modelGeomPoint hterm (⟨K, y2⟩ : GeometricPoint (ofAlgSpace X0)) hBK)) ≃+*
        ↥((p2.presheafFiber (A := CommRingCat.{u + 1})).obj
          (structureSheafCommRing (ofAlgSpace X0).toSchPseudofunctor).obj))
      (_ : rhoGermFormula hterm p2 (⟨K, y2⟩ : GeometricPoint (ofAlgSpace X0)) e2 hBK E N2 a2 η2 ρ2),
      ∀ (h : modelGeomPoint (B := B) (hS0 := hS0) hterm (⟨K, y2⟩ : GeometricPoint (ofAlgSpace X0)) hBK = modelGeomPoint hterm (⟨K, y1⟩ : GeometricPoint (ofAlgSpace X0)) hBK)
        (r : Stacks.AlgebraicGeometry.Space.etaleLocalRing B S0 hS0 ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S0 hS0).op ⋙ X0.obj)
          (modelGeomPoint hterm (⟨K, y2⟩ : GeometricPoint (ofAlgSpace X0)) hBK)),
        ∃ (C : Site(ofAlgSpace X0)) (z1 : geometricPointEtaleFiberValue y1 C)
          (z2 : geometricPointEtaleFiberValue y2 C) (_ : z1.snd = z2.snd)
          (s : (structureSheafCommRing (ofAlgSpace X0).toSchPseudofunctor).obj.obj (op C)),
          ρ1 ((eqToHom (congrArg (Stacks.AlgebraicGeometry.Space.etaleLocalRing B S0 hS0 ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S0 hS0).op ⋙ X0.obj)) h)).hom r) =
            (p1.toPresheafFiber C (e1.inv.app C (cast (congrArg (fun F => F.obj C)
              (geometricPointEtaleFiber_eq_functor y1)).symm z1))
            (structureSheafCommRing (ofAlgSpace X0).toSchPseudofunctor).obj).hom s ∧
          ρ2 r = (p2.toPresheafFiber C (e2.inv.app C (cast (congrArg (fun F => F.obj C)
              (geometricPointEtaleFiber_eq_functor y2)).symm z2))
            (structureSheafCommRing (ofAlgSpace X0).toSchPseudofunctor).obj).hom s := by
  subst hy
  obtain ⟨N₀, aX', haX', hN₀, hEN₀, ηT, ρ1, h1⟩ :=
    exists_algSpaceStalkEquiv_of_atlas hterm hX0m p1 ⟨K, y1⟩ e1 hBK aX haX hAU E hE
  obtain ⟨ρ2, h2⟩ := exists_algSpaceStalkEquiv_of_atlasNeighborhood hterm hX0m p2 ⟨K, y1⟩ e2 hBK
    N₀ aX' haX' E hEN₀ ηT
  refine ⟨N₀, aX', haX', hN₀, ηT, ρ1, h1, N₀, aX', haX', hN₀, ηT, ρ2, h2, fun h r => ?_⟩
  obtain ⟨N, f, a, hf, hr⟩ := exists_etaleLocalRingGerm_eq_of_refinement hX0m _ N₀ r
  haveI := hf
  have hW := isRepresentableWith_etale_ofPresheafHom_vcomp (X := ofAlgSpace X0)
    (Stacks.AlgebraicGeometry.Space.neighborhoodChartMap f) (ofPresheafHom aX')
    (etalePresentation_representable ⟨_, aX', haX'⟩).1
  have hEN := hE _ N.chart.obj.left.left.property
  have g1 := h1 N f hf hEN hW a
  have g2 := h2 N f hf hEN hW a
  rw [hr] at g1 g2
  refine ⟨_, _, _, rfl, _, ?_, g2⟩
  refine Eq.trans (congrArg ρ1 ?_) g1
  rw [eqToHom_refl]
  rfl

end HodgeAtoms.Stack
