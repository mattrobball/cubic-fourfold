module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.local_presentation_identification_theta.theta_gamma.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.local_presentation_identification_theta.theta_charts.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.local_presentation_identification_theta.theta_gamma_natural.counit_component_natural

public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry MonoidalCategory MonoidalClosed
open TauCeti.AlgebraicGeometry
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms.Stack

variable {S : Scheme.{0}} {F : Pseudofunctor (LocallyDiscrete (Over S)ᵒᵖ) Cat.{0, 1}}
  {hF : ∀ U : (Over S)ᵒᵖ, IsGroupoid (F.obj ⟨U⟩)}
  {hStk : F.IsStack (Scheme.fppfTopology.over S)}
  {site : @StackBigFlatSite S F (fun T => hF (op T))}
  {hX : IsDeligneMumford (StackOver.ofSlice F hF hStk).X}

/-- Naturality of the chart counit arrow in a morphism of presentation arrows. -/
theorem thetaGammaCounitNatural (hStk : F.IsStack (Scheme.fppfTopology.over S))
    (hX : IsDeligneMumford (StackOver.ofSlice F hF hStk).X) (Z : thetaCharts (F := F))
    {P P' : Arrow (FiniteLocallyFreeSheaf (thetaV Z))} (f : P ⟶ P') :
    (Sheaf.modulePullback (thetaREt Z) (thetaRFl (site := site) Z)
        (thetaVZ (site := site) hStk hX Z)).mapArrow.map
        ((thetaPEt (site := site) hStk hX Z).mapArrow.map f) ≫
      (thetaGammaCounitArrow (site := site) hStk hX Z P').hom =
    (thetaGammaCounitArrow (site := site) hStk hX Z P).hom ≫
      (thetaPFl (site := site) Z).mapArrow.map f := by
  apply Arrow.hom_ext
  · have hL : ((Sheaf.modulePullback (thetaREt Z) (thetaRFl (site := site) Z)
          (thetaVZ (site := site) hStk hX Z)).mapArrow.map
          ((thetaPEt (site := site) hStk hX Z).mapArrow.map f)).left =
        (Sheaf.modulePullback (thetaREt Z) (thetaRFl (site := site) Z)
          (thetaVZ (site := site) hStk hX Z)).map
          ((thetaPEt (site := site) hStk hX Z).map f.left) := rfl
    have hP : ((thetaPFl (site := site) Z).mapArrow.map f).left =
        (thetaPFl (site := site) Z).map f.left := rfl
    rw [Arrow.comp_left, Arrow.comp_left, hL, hP,
      (thetaGammaCounitArrow_hom (site := site) hStk hX Z P').1,
      (thetaGammaCounitArrow_hom (site := site) hStk hX Z P).1]
    exact counitComponentNatural (thetaPEt_eq (site := site) hStk hX Z)
      (Sheaf.modulePullbackDirectImageCounit (thetaREt Z) (thetaRFl (site := site) Z)
        (thetaVZ (site := site) hStk hX Z)) f.left
  · have hL : ((Sheaf.modulePullback (thetaREt Z) (thetaRFl (site := site) Z)
          (thetaVZ (site := site) hStk hX Z)).mapArrow.map
          ((thetaPEt (site := site) hStk hX Z).mapArrow.map f)).right =
        (Sheaf.modulePullback (thetaREt Z) (thetaRFl (site := site) Z)
          (thetaVZ (site := site) hStk hX Z)).map
          ((thetaPEt (site := site) hStk hX Z).map f.right) := rfl
    have hP : ((thetaPFl (site := site) Z).mapArrow.map f).right =
        (thetaPFl (site := site) Z).map f.right := rfl
    rw [Arrow.comp_right, Arrow.comp_right, hL, hP,
      (thetaGammaCounitArrow_hom (site := site) hStk hX Z P').2,
      (thetaGammaCounitArrow_hom (site := site) hStk hX Z P).2]
    exact counitComponentNatural (thetaPEt_eq (site := site) hStk hX Z)
      (Sheaf.modulePullbackDirectImageCounit (thetaREt Z) (thetaRFl (site := site) Z)
        (thetaVZ (site := site) hStk hX Z)) f.right

end HodgeAtoms.Stack
