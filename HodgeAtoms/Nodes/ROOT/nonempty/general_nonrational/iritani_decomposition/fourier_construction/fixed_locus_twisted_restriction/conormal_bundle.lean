module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.smoothing_etale
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.conormal_mono
import HodgeAtoms.Nodes.«def».chow.virtual_localization.fixed_stack_conormal_moving_differentials.action_product_chart_lifts
import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.exact_right
import HodgeAtoms.Nodes.«def».chow.eg_triple_chow_pullbacks.bundle_open_complement_equiv_scheme
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.schemeStackMap_comp_eq

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.smoothing_bundle.api
public section
namespace HodgeAtoms
open HodgeAtoms.Stack CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open CategoryTheory.Limits
open scoped Bicategory Pseudofunctor.StrongTrans
attribute [local instance] smallEtaleHasDerivedCategory
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false
local notation "dm" X:arg => schemeStack_isDeligneMumford X
local notation "S" => Spec (CommRingCat.of ℂ)
open TauCeti.SheafOfModules

/-- The étale conormal of a closed immersion of smooth complex schemes
is finite locally free, by the kernel criterion on the small étale site. -/
theorem bigJFixed_conormal_bundle {X Y : Scheme.{0}} (i : X ⟶ Y) (p : Y ⟶ S)
    [AlgebraicGeometry.IsClosedImmersion i] [Smooth p] [Smooth (i ≫ p)] :
    SheafOfModules.isFiniteLocallyFree (ringCatSheaf (structureSheafCommRing
      (schemeStack X).toSchPseudofunctor)) (dmConormalModule (schemeStackMap i) (dm Y) (dm X)) := by
  let g := schemeStackMap i
  let h := schemeStackMap p
  let W : StackOver S := ⟨schemeStack Y,h⟩
  let Z : StackOver S := ⟨schemeStack X,g.vcomp h⟩
  have hi : Stack.IsClosedImmersion g := schemeStackMap_isClosedImmersion i
  have hm : Mono (dmConormalDifferential (dm X) (dm Y) (dm S) g h) := by
    apply bigJFixed_conormal_mono h (dm Y) (dm X) g hi
    intro c _ _
    refine ⟨bigJFixed_chart_smooth p c.target, ?_⟩
    rw [chartSchemeMap_comp_toBase (toBaseX := h) (schemeStackMap_comp_eq i p).symm c]
    exact bigJFixed_chart_smooth (i ≫ p) c.source
  let P := RelativeDmCotangentPresentation.ofSmoothAtlas (f := g) (dm X)
    (dm Y).isAlgebraicStack (schemeStackSmoothAtlas Y)
  refine (bigJFixed_smoothing_shift i p P).elim fun d hd => ?_
  have ex := dmConormal_differential_exact_right W Z (dm Y) (dm X) g hi
    (Bicategory.rightUnitor (B := SchPseudofunctor.{0}) (g.vcomp h)).symm (dm S) d hd.1
  have : Epi d := hd.2.1
  have hk := bigJFixed_differential_kernel i p (kernel.ι d) d (kernel.condition d)
    { exact := ShortComplex.exact_kernel d }
  refine ex.2.elim fun w hw => ?_
  let j : kernel d ≅ dmConormalModule g (dm Y) (dm X) :=
    (kernelIsKernel d).conePointUniqueUpToIso hw.fIsKernel
  exact (SheafOfModules.isFiniteLocallyFree (ringCatSheaf
    (structureSheafCommRing (schemeStack X).toSchPseudofunctor))).prop_of_iso j hk

end HodgeAtoms
