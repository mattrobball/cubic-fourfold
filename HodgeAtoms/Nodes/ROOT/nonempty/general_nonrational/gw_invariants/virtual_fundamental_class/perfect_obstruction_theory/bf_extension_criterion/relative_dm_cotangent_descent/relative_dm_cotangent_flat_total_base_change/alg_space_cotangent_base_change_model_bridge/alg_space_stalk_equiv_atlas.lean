module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_flat_total_base_change.alg_space_cotangent_base_change_model_bridge.alg_space_stalk_equiv
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_flat_total_base_change.alg_space_cotangent_base_change_model_bridge.terminal_atlas_neighborhood
import HodgeAtoms.Nodes.«def».stack_layer.users.prestable_curves.atlas_common_refinement

/-!
# The stalk equivalence of an algebraic space from an atlas chart

For an algebraic space over a terminal base, a point of its small étale site over a geometric
point, and an étale atlas chart through which the geometric point lifts, an atlas neighbourhood
of the model geometric point at the chart scheme gives the identification of the model étale
local ring with the stalk of the structure sheaf, together with its chart-compatibility and
germ formula over refinements of the neighbourhood.
-/

public section

open CategoryTheory Opposite Limits AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

set_option backward.isDefEq.respectTransparency false in
/-- The model étale local ring of an algebraic space at the geometric point attached to `x`
is the stalk of the stack structure sheaf at a point `p` over `x`, from an atlas chart: the
neighbourhood is that of the atlas neighbourhood lemma at the chart scheme, and germs on
neighbourhoods refining it go to stalk germs. -/
theorem exists_algSpaceStalkEquiv_of_atlas
    {X0 : AlgSpace.{u}} {S₀ : Scheme.{u}} (hterm : IsTerminal S₀)
    {B : Stacks.AlgebraicGeometry.BigFppfSite.{u}} {hS₀ : B.Contains S₀}
    (hX0m : Stacks.AlgebraicGeometry.IsAlgebraicSpace B S₀ hS₀
      ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S₀ hS₀).op ⋙ X0.obj))
    (p : GrothendieckTopology.Point.{u + 1} (etaleTopology (ofAlgSpace X0).toSchPseudofunctor))
    (x : GeometricPoint (ofAlgSpace X0)) (e : p.fiber ≅ geometricPointEtaleFiber x.point)
    (hBK : B.Contains (Spec (CommRingCat.of x.K)))
    {AU : Scheme.{u}} (aX : yoneda.obj AU ⟶ X0.obj)
    (haX : TauCeti.AlgebraicGeometry.Spaces.EtaleAtlas aX) (hAU : B.Contains AU)
    (E : Stacks.AlgebraicGeometry.BigEtaleSite.{u})
    (hE : ∀ T : Scheme.{u}, B.Contains T → E.Contains T) :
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
    ∃ (N₀ : Stacks.AlgebraicGeometry.Space.SmallEtaleNeighborhood w)
      (aX' : yoneda.obj (Stacks.AlgebraicGeometry.Space.neighborhoodChartScheme N₀) ⟶ X0.obj)
      (haX' : TauCeti.AlgebraicGeometry.Spaces.EtaleAtlas aX')
      (hN₀ : ∀ (T : Stacks.AlgebraicGeometry.BigFppfOver B S₀ hS₀) (s : T ⟶ N₀.chart.obj.left),
        N₀.chart.obj.hom.app (op T) s =
          aX'.app (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S₀ hS₀).obj T))
            ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S₀ hS₀).map s))
      (hEN₀ : E.Contains (Stacks.AlgebraicGeometry.Space.neighborhoodChartScheme N₀))
      (ηT : ((ofPresheafHom aX' : StackInGroupoids.Hom
            (schemeStack (Stacks.AlgebraicGeometry.Space.neighborhoodChartScheme N₀))
            (ofAlgSpace X0)).app ⟨op (Spec (CommRingCat.of x.K))⟩).toFunctor.obj
          (ULift.up (Discrete.mk (Stacks.AlgebraicGeometry.Space.chartGeometricPoint N₀).hom)) ≅
        (x.point.app ⟨op (Spec (CommRingCat.of x.K))⟩).toFunctor.obj
          (ULift.up (Discrete.mk (𝟙 (Spec (CommRingCat.of x.K))))))
      (ρ : (Stacks.AlgebraicGeometry.Space.etaleLocalRing B S₀ hS₀
          ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S₀ hS₀).op ⋙ X0.obj) w) ≃+*
        ↥((p.presheafFiber (A := CommRingCat.{u + 1})).obj
          (structureSheafCommRing (ofAlgSpace X0).toSchPseudofunctor).obj)),
      ∀ (N : Stacks.AlgebraicGeometry.Space.SmallEtaleNeighborhood w) (f : N ⟶ N₀)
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
  intro w
  let xval : X0.obj.obj (op (Spec (CommRingCat.of x.K))) :=
    CategoryTheory.Pseudofunctor.ofPresheaf.objEquiv (op (Spec (CommRingCat.of x.K)))
      ((x.point.app ⟨op (Spec (CommRingCat.of x.K))⟩).toFunctor.obj
        (ULift.up (Discrete.mk (𝟙 (Spec (CommRingCat.of x.K))))))
  obtain ⟨tX, htX⟩ := algebraicallyClosedEtalePresentationPoint x.K ⟨AU, aX, haX⟩ xval
  obtain ⟨N₀, hNsch, hNpt, hNchart⟩ :=
    exists_smallEtaleNeighborhood_of_presheafEtale hterm aX haX.etale hAU w tX htX
  subst hNsch
  simp only [eqToHom_refl, Category.comp_id] at hNpt
  have hN₀ : ∀ (T : Stacks.AlgebraicGeometry.BigFppfOver B S₀ hS₀) (s : T ⟶ N₀.chart.obj.left),
      N₀.chart.obj.hom.app (op T) s =
        aX.app (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S₀ hS₀).obj T))
          ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S₀ hS₀).map s) := by
    intro T s
    obtain ⟨Y, hY, p, ⟨hT, -⟩⟩ : ∃ (Y : Scheme.{u}) (hY : B.Contains Y) (p : Y ⟶ S₀),
        Nonempty (Σ' (_ : T = Stacks.AlgebraicGeometry.BigFppfOver.mk B S₀ hS₀ hY p),
          (Stacks.AlgebraicGeometry.BigFppfOver.mk B S₀ hS₀ hY p ⟶ N₀.chart.obj.left)) :=
      ⟨(Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S₀ hS₀).obj T, T.left.property,
        B.inclusion.map T.hom, by
          have hhom : (ObjectProperty.homMk (B.inclusion.map T.hom) :
              B.obj T.left.property ⟶ B.obj hS₀) = T.hom := by
            apply ObjectProperty.hom_ext
            rfl
          show T = Over.mk _
          rw [hhom]
          rfl, s⟩
    subst hT
    have hs_eq : s = Over.homMk (ObjectProperty.homMk
        ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S₀ hS₀).map s)) (by
        apply ObjectProperty.hom_ext
        exact hterm.hom_ext _ _) := by
      apply Over.OverMorphism.ext
      apply ObjectProperty.hom_ext
      rfl
    have hobj : (Over.mk (ObjectProperty.homMk (hterm.from Y) :
        B.obj hY ⟶ B.obj hS₀) : Stacks.AlgebraicGeometry.BigFppfOver B S₀ hS₀) =
        Stacks.AlgebraicGeometry.BigFppfOver.mk B S₀ hS₀ hY p := by
      show Over.mk _ = Over.mk _
      congr 1
      apply ObjectProperty.hom_ext
      exact hterm.hom_ext _ _
    have h := hNchart Y hY
      ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S₀ hS₀).map s)
    simp only [eqToHom_refl, Category.comp_id] at h
    cases hobj
    conv_lhs => rw [hs_eq]
    exact h
  have ηT : ((ofPresheafHom aX : StackInGroupoids.Hom
        (schemeStack (Stacks.AlgebraicGeometry.Space.neighborhoodChartScheme N₀))
        (ofAlgSpace X0)).app ⟨op (Spec (CommRingCat.of x.K))⟩).toFunctor.obj
      (ULift.up (Discrete.mk (Stacks.AlgebraicGeometry.Space.chartGeometricPoint N₀).hom)) ≅
      (x.point.app ⟨op (Spec (CommRingCat.of x.K))⟩).toFunctor.obj
        (ULift.up (Discrete.mk (𝟙 (Spec (CommRingCat.of x.K))))) :=
    eqToIso (by
      apply (CategoryTheory.Pseudofunctor.ofPresheaf.objEquiv
        (op (Spec (CommRingCat.of x.K)))).injective
      change aX.app (op (Spec (CommRingCat.of x.K)))
        (Stacks.AlgebraicGeometry.Space.chartGeometricPoint N₀).hom = xval
      rw [hNpt]
      exact htX)
  obtain ⟨ρ, hρ⟩ := exists_algSpaceStalkEquiv_of_atlasNeighborhood hterm hX0m p x e hBK
    N₀ aX haX E (hE _ hAU) ηT
  exact ⟨N₀, aX, haX, hN₀, hE _ hAU, ηT, ρ, hρ⟩

end HodgeAtoms.Stack
