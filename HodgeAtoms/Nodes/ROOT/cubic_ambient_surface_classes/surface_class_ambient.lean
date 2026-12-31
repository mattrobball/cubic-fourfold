module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.def.ROOT.nonempty.noether_lefschetz_general.cup_power
public import HodgeAtoms.Nodes.def.ROOT.nonempty.noether_lefschetz_general.hyperplane_class
public import HodgeAtoms.Nodes.def.parameter_space_of_cubics
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class_public.projectiveCycleClass
public import HodgeAtoms.Nodes.«def».chow.first_chern_cap_section_indep_public.single_mem_cyclesOfDimension
public import HodgeAtoms.Nodes.«def».cubic_fourfold.analytic_transport.biholomorphism_public.universalAmbientProjection
public import Mathlib.CategoryTheory.Sites.Adjunction
public import TauCeti.CategoryTheory.Sites.Limits
public import TauCeti.CategoryTheory.Sites.Whiskering

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TauCeti.AlgebraicGeometry.Chow
open scoped TensorProduct

namespace HodgeAtoms

open scoped Classical in
/-- The class of one integral surface `D` of a smooth cubic fiber lies in the line spanned by
the Betti hyperplane square. -/
@[blueprint "cubic_surface_class_ambient"]
def cubicSurfaceClassAmbient
    (b : ComplexPoint (Over.mk
      («def.parameter_space_of_cubics».2.1.ι ≫ «def.parameter_space_of_cubics».1.hom)))
    (D : pointsOfDimension (pullback «def.parameter_space_of_cubics».2.2.2 b.left) 2) : Prop :=
  let K := Spec (CommRingCat.of ℂ)
  let M := «def.parameter_space_of_cubics»
  let B := M.2.1
  let Y := «def.parameter_space_of_cubics.universal_hypersurface»
  let X := Over.mk (pullback.snd M.2.2.2 b.left)
  letI : X.left.Over K := ⟨X.hom⟩
  ∀ [AlgebraicGeometry.IsIntegral X.left] [IsLocallyNoetherian X.left] [IsProjective X.hom]
    [LocallyOfFiniteType (X.left ↘ K)] [Smooth X.hom] [SmoothOfRelativeDimension 4 X.hom]
    (ι : X ⟶ (standardProjectiveO1 5).1) [IsClosedImmersion ι.left],
    ι.left = pullback.fst M.2.2.2 b.left ≫ pullback.fst Y.hom B.ι ≫
      universalAmbientProjection →
      let T := TopCat.of (ComplexPoint X)
      let h := hyperplaneClass X ι
      Submodule.span ℚ {(projectiveCohomologicalClass X 4 2
          ((1 : ℚ) ⊗ₜ[ℤ] cycleClass
            (⟨Function.locallyFinsuppWithin.single D.1 1,
              Chow.single_mem_cyclesOfDimension D.2⟩ : cyclesOfDimension X.left 2)))} ≤
        Submodule.span ℚ {((singularCohomologyCupPower T h).1 2)}

end HodgeAtoms
