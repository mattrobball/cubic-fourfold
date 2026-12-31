module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.stack_etale_stalk_iso_of_chart
public import HodgeAtoms.Nodes.«def».stack_layer.alg_space_pullback
public import StacksFrontier.AlgebraicGeometry.Spaces.EtaleLocalRingChart
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.proper_composition.lft_helpers

/-!
# The étale local ring of an algebraic space is the stalk of the stack structure sheaf

For an algebraic space `X₀` over the terminal base, a geometric point `x` of the associated
stack, a point `p` of the small étale site whose fibre is the geometric fibre of `x`, and an
atlas neighbourhood `N₀` of the model geometric point `w` attached to `x`, the `StacksFrontier`
étale local ring of `X₀` at `w` is the stalk at `p` of the structure sheaf, and the germ of a
function on a neighbourhood `N` refining `N₀` goes to the germ, over the étale object given by
`N`, of the sheafified function.
-/

public section

open CategoryTheory Opposite Limits AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

set_option backward.isDefEq.respectTransparency false in
/-- The model étale local ring of an algebraic space at the geometric point attached to `x`
is the stalk of the stack structure sheaf at a point `p` over `x`; germs on neighbourhoods
refining an atlas neighbourhood go to stalk germs. -/
theorem exists_algSpaceStalkEquiv_of_atlasNeighborhood
    {X0 : AlgSpace.{u}} {S₀ : Scheme.{u}} (hterm : IsTerminal S₀)
    {B : Stacks.AlgebraicGeometry.BigFppfSite.{u}} {hS₀ : B.Contains S₀}
    (hX0m : Stacks.AlgebraicGeometry.IsAlgebraicSpace B S₀ hS₀
      ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S₀ hS₀).op ⋙ X0.obj))
    (p : GrothendieckTopology.Point.{u + 1} (etaleTopology (ofAlgSpace X0).toSchPseudofunctor))
    (x : GeometricPoint (ofAlgSpace X0)) (e : p.fiber ≅ geometricPointEtaleFiber x.point)
    (hBK : B.Contains (Spec (CommRingCat.of x.K))) :
    let w : Stacks.AlgebraicGeometry.Space.GeometricPoint B S₀ hS₀
        ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S₀ hS₀).op ⋙ X0.obj) :=
      ⟨{ carrier := x.K
         field := inferInstance
         contained := hBK
         toBase := hterm.from (Spec (CommRingCat.of x.K))
         value := CategoryTheory.Pseudofunctor.ofPresheaf.objEquiv
           (op (Spec (CommRingCat.of x.K)))
           ((x.point.app ⟨op (Spec (CommRingCat.of x.K))⟩).toFunctor.obj
             (ULift.up (Discrete.mk (𝟙 (Spec (CommRingCat.of x.K)))))) }, inferInstance⟩
    ∀ (N₀ : Stacks.AlgebraicGeometry.Space.SmallEtaleNeighborhood w)
      (aX : yoneda.obj (Stacks.AlgebraicGeometry.Space.neighborhoodChartScheme N₀) ⟶ X0.obj)
      (haX : EtaleAtlas aX)
      (E : Stacks.AlgebraicGeometry.BigEtaleSite.{u})
      (hEN₀ : E.Contains (Stacks.AlgebraicGeometry.Space.neighborhoodChartScheme N₀))
      (ηT : ((ofPresheafHom aX : StackInGroupoids.Hom
            (schemeStack (Stacks.AlgebraicGeometry.Space.neighborhoodChartScheme N₀))
            (ofAlgSpace X0)).app ⟨op (Spec (CommRingCat.of x.K))⟩).toFunctor.obj
          (ULift.up (Discrete.mk (Stacks.AlgebraicGeometry.Space.chartGeometricPoint N₀).hom)) ≅
        (x.point.app ⟨op (Spec (CommRingCat.of x.K))⟩).toFunctor.obj
          (ULift.up (Discrete.mk (𝟙 (Spec (CommRingCat.of x.K)))))),
    ∃ ρ : (Stacks.AlgebraicGeometry.Space.etaleLocalRing B S₀ hS₀
          ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S₀ hS₀).op ⋙ X0.obj) w) ≃+*
        ↥((p.presheafFiber (A := CommRingCat.{u + 1})).obj
          (structureSheafCommRing (ofAlgSpace X0).toSchPseudofunctor).obj),
      ∀ (N : Stacks.AlgebraicGeometry.Space.SmallEtaleNeighborhood w) (f : N ⟶ N₀)
        (hf : AlgebraicGeometry.Etale (Stacks.AlgebraicGeometry.Space.neighborhoodChartMap f))
        (hEN : E.Contains (Stacks.AlgebraicGeometry.Space.neighborhoodChartScheme N))
        (hW : IsRepresentableWith (HoldsViaSome @Etale)
          ((ofPresheafHom (yoneda.map (Stacks.AlgebraicGeometry.Space.neighborhoodChartMap f))).vcomp
            (ofPresheafHom aX : StackInGroupoids.Hom
              (schemeStack (Stacks.AlgebraicGeometry.Space.neighborhoodChartScheme N₀))
              (ofAlgSpace X0))))
        (a : Γ(Stacks.AlgebraicGeometry.Space.neighborhoodChartScheme N, ⊤)),
        let C : AlgebraicSpaceEtaleObject (ofAlgSpace X0).toSchPseudofunctor :=
          ⟨AlgSpace.ofScheme.obj (Stacks.AlgebraicGeometry.Space.neighborhoodChartScheme N),
            (ofPresheafHom (yoneda.map
              (Stacks.AlgebraicGeometry.Space.neighborhoodChartMap f))).vcomp
              (ofPresheafHom aX : StackInGroupoids.Hom
                (schemeStack (Stacks.AlgebraicGeometry.Space.neighborhoodChartScheme N₀))
                (ofAlgSpace X0)), hW⟩
        let z : geometricPointEtaleFiberValue x.point C :=
          { fst := Discrete.mk ()
            snd := ULift.up (Discrete.mk (Stacks.AlgebraicGeometry.Space.chartGeometricPoint N).hom)
            iso := ηT.symm ≪≫ ((ofPresheafHom aX : StackInGroupoids.Hom
                (schemeStack (Stacks.AlgebraicGeometry.Space.neighborhoodChartScheme N₀))
                (ofAlgSpace X0)).app ⟨op (Spec (CommRingCat.of x.K))⟩).toFunctor.mapIso
              (eqToIso (congrArg (fun k => ULift.up (Discrete.mk k))
                (congrArg (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S₀ hS₀).map
                  f.point_comp).symm)) }
        ρ (Stacks.AlgebraicGeometry.Space.etaleLocalRingGerm B S₀ hS₀ _ w (op N) a) =
          (p.toPresheafFiber C (e.inv.app C (cast (congrArg (fun F => F.obj C)
              (geometricPointEtaleFiber_eq_functor x.point)).symm z))
            (structureSheafCommRing (ofAlgSpace X0).toSchPseudofunctor).obj).hom
            (((CategoryTheory.toSheafify (etaleTopology (ofAlgSpace X0).toSchPseudofunctor)
              (structurePresheaf (ofAlgSpace X0).toSchPseudofunctor)).app (op C)).hom
              ((representedGlobalSectionsEvaluation
                (Stacks.AlgebraicGeometry.Space.neighborhoodChartScheme N)).symm a)) := by
  intro w N₀ aX haX E hEN₀ ηT
  have hbX : IsRepresentableWith (HoldsViaSome @Etale)
      (ofPresheafHom aX : StackInGroupoids.Hom
        (schemeStack (Stacks.AlgebraicGeometry.Space.neighborhoodChartScheme N₀))
        (ofAlgSpace X0)) :=
    (etalePresentation_representable ⟨_, aX, haX⟩).1
  obtain ⟨eS, heS⟩ := stackEtaleStalkEquiv_etaleLocalRing_of_chart p x e
    (ofPresheafHom aX) hbX (Stacks.AlgebraicGeometry.Space.chartGeometricPoint N₀).hom ηT E hEN₀
  let eC := Stacks.AlgebraicGeometry.Space.etaleLocalRingEquivChart hX0m N₀ E hEN₀
  refine ⟨eC.1.trans eS, ?_⟩
  intro N f hf hEN hW a C z
  let U : (Stacks.AlgebraicGeometry.geometricPointFiber E
      (Stacks.AlgebraicGeometry.Space.neighborhoodChartScheme N₀) hEN₀
      (Stacks.AlgebraicGeometry.Space.chartGeometricPoint N₀)).Elements :=
    Functor.elementsMk _ ⟨Over.mk (ObjectProperty.homMk
        (Stacks.AlgebraicGeometry.Space.neighborhoodChartMap f) :
        E.obj (Stacks.AlgebraicGeometry.Space.neighborhoodChartScheme N) hEN ⟶
          E.obj (Stacks.AlgebraicGeometry.Space.neighborhoodChartScheme N₀) hEN₀), hf⟩
      ⟨(Stacks.AlgebraicGeometry.Space.chartGeometricPoint N).hom,
        congrArg (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S₀ hS₀).map f.point_comp⟩
  have h1 := eC.2.2 N f (op U) a rfl HEq.rfl HEq.rfl
  have h2 := heS (op U) a hW
  exact (congrArg eS h1).trans h2

end HodgeAtoms.Stack
