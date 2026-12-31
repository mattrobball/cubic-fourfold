module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.auxiliary_descent.divisor_directions.child4_kappa_z
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.auxiliary_descent.divisor_directions.child4_kappa_z
import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.degree_two_center_specialization.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_public.borelCohomology.api

public section

open AlgebraicGeometry AlgebraicTopology CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory TauCeti.AlgebraicGeometry
open scoped AlgebraicGeometry MonObj DirectSum TensorProduct BigOperators Classical

namespace HodgeAtoms

set_option quotPrecheck false

local notation "Base" => Spec (CommRingCat.of ℂ)
local notation "Ttor" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)
local notation "Z[" X "," I "]" => Over.mk ((I).subschemeι ≫ (X).hom)
local notation "W[" X "," I "]" => masterBlowup X I

set_option cleanup.letToHave false in
/-- `divisorChild4KappaZ` kills every degree-two class whose Borel restriction
along the center fixed component is zero: it is the center Kirwan map
`kappaZ` along `i_Z = eZ.hom ≫ centerComponent`, which factors through that
restriction. -/
theorem divisorChild4KappaZ_hom_eq_zero_of_centerRestriction_eq_zero
    (X Z : SmoothProjectiveComplexVariety) (I : X.scheme.IdealSheafData)
    [IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)]
    (eZ : Z.over ≅ Over.mk (I.subschemeι ≫ X.over.hom))
    (r : ℕ) (hr : 2 ≤ r)
    (gKir : degenerationGeometry X.over I
      ⟨Ttor, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩)
    (N : FiniteLocallyFreeSheaf.FixedRank Z.scheme r) :
    letI : ModObj (Grp.X Ttor) W[X.over,I] := gKir.action
    letI : MulAction (𝟙_ (Over Base) ⟶ Grp.X Ttor) (ComplexPoint W[X.over,I]) :=
      CategoryTheory.Hom.mulAction (𝟙_ (Over Base))
    letI : MulAction ℂˣ (ComplexPoint W[X.over,I]) :=
      MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
    letI : ContinuousSMul ℂˣ (ComplexPoint W[X.over,I]) :=
      complexPoint_continuousSMul W[X.over,I]
    letI : MulAction ℂˣ (ComplexPoint Z[X.over,I]) :=
      Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint Z[X.over,I]))
    letI : ContinuousSMul ℂˣ (ComplexPoint Z[X.over,I]) :=
      trivialTorusAction_continuousSMul (ComplexPoint Z[X.over,I])
    ∀ (hcen : ∀ (t : ℂˣ) (z : ComplexPoint Z[X.over,I]),
        Point.continuousMap gKir.centerComponent (t • z) =
          t • Point.continuousMap gKir.centerComponent z)
      (ξ : borelCohomology (ModuleCat.of ℂ ℂ) (ComplexPoint W[X.over,I]) 2),
      (borelRestriction (ModuleCat.of ℂ ℂ) (Point.continuousMap gKir.centerComponent)
        hcen 2).hom ξ = 0 →
      ConcreteCategory.hom (divisorChild4KappaZ X Z I eZ r hr gKir N) ξ = 0 := by
  letI : ModObj (Grp.X Ttor) W[X.over,I] := gKir.action
  letI : MulAction (𝟙_ (Over Base) ⟶ Grp.X Ttor) (ComplexPoint W[X.over,I]) :=
    CategoryTheory.Hom.mulAction (𝟙_ (Over Base))
  letI : MulAction ℂˣ (ComplexPoint W[X.over,I]) :=
    MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
  letI : ContinuousSMul ℂˣ (ComplexPoint W[X.over,I]) :=
    complexPoint_continuousSMul W[X.over,I]
  letI : MulAction ℂˣ (ComplexPoint Z.over) :=
    Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint Z.over))
  letI : ContinuousSMul ℂˣ (ComplexPoint Z.over) :=
    trivialTorusAction_continuousSMul (ComplexPoint Z.over)
  letI : MulAction ℂˣ (ComplexPoint Z[X.over,I]) :=
    Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint Z[X.over,I]))
  letI : ContinuousSMul ℂˣ (ComplexPoint Z[X.over,I]) :=
    trivialTorusAction_continuousSMul (ComplexPoint Z[X.over,I])
  intro hcen ξ hξ
  let iZ : Z.over ⟶ W[X.over,I] := eZ.hom ≫ gKir.centerComponent
  have hfix (t : ℂˣ) (z0 : ComplexPoint Z.over) :
      t • Point.map iZ z0 = Point.map iZ z0 :=
    (masterFixedInclusion_equivariant gKir (eZ.hom ≫ coprod.inr) (iF := iZ)
      (by simp only [iZ, Category.assoc, coprod.inr_desc]) t z0).symm
  letI : SmoothOfRelativeDimension (TopologicalSpace.dim Z.over.left) Z.over.hom :=
    inferInstanceAs (SmoothOfRelativeDimension (TopologicalSpace.dim Z.over.left) Z.over.hom)
  letI : SecondCountableTopology (ComplexPoint Z.over) :=
    AlgebraicGeometry.ComplexPoint.secondCountableTopology (X := Z.over)
  let ρ₀ := complexIntegralClass (TopCat.of (ComplexPoint Z.over)) 2
    (algebraicVectorBundleFirstChernClass Z.over (TopologicalSpace.dim Z.over.left) r N)
  have hmap : Point.continuousMap iZ =
      (Point.continuousMap gKir.centerComponent).comp
        (Point.continuousMap eZ.hom) :=
    ContinuousMap.ext fun y => AlgebraicGeometry.Point.map_comp_apply _ _ _
  have hg : ∀ (t : ℂˣ) (z : ComplexPoint Z.over),
      Point.continuousMap eZ.hom (t • z) =
        t • Point.continuousMap eZ.hom z := fun t z => rfl
  have h0 : (borelRestriction (ModuleCat.of ℂ ℂ) (Point.continuousMap iZ)
      (fun t z => (hfix t z).symm) 2).hom ξ = 0 := by
    have hc : ∀ (f : C(ComplexPoint Z.over, ComplexPoint W[X.over,I]))
        (hf : ∀ (t : ℂˣ) z, f (t • z) = t • f z),
        f = (Point.continuousMap gKir.centerComponent).comp (Point.continuousMap eZ.hom) →
        (borelRestriction (ModuleCat.of ℂ ℂ) f hf 2).hom ξ = 0 := by
      intro f hf h
      subst h
      rw [borelRestriction_comp (ModuleCat.of ℂ ℂ) (Point.continuousMap gKir.centerComponent)
        hcen (Point.continuousMap eZ.hom) hg]
      rw [ConcreteCategory.comp_apply]
      exact (congrArg _ hξ).trans (map_zero _)
    exact hc _ _ hmap
  change ConcreteCategory.hom
    (borelRestriction (ModuleCat.of ℂ ℂ) (Point.continuousMap iZ)
        (fun t z => (hfix t z).symm) 2 ≫
      specializeLambdaZ (ComplexPoint Z.over) ρ₀ r hr (fun _ _ => rfl)) ξ = 0
  rw [ConcreteCategory.comp_apply]
  exact (congrArg _ h0).trans (map_zero _)

end HodgeAtoms
