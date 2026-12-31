module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.structure_square
public import HodgeAtoms.Nodes.def.chow.stack_closed_immersion
import HodgeAtoms.Nodes.def.qrr_flow.grr.boundary_regular_dm
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.divisor_transfer.regular_flat
import StacksFrontier.CategoryTheory.Sites.Cohomology.HigherDirectImage.VanishingFromSectionsFormula
public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Sheaf AlgebraicGeometry Opposite
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces MonoidalCategory
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms
open Stack
attribute [local instance] CategoryTheory.uliftCategory
set_option backward.isDefEq.respectTransparency false

/-- Functions on a closed substack of a Deligne-Mumford stack extend locally in the étale topology. -/
theorem Stack.closedImmersionRestrictionEpi {U L : StackInGroupoids.{0}}
    (hU : IsDeligneMumford U) (hL : IsDeligneMumford L) (l : StackInGroupoids.Hom L U)
    (hl : Stack.IsClosedImmersion l) :
    Epi (Sheaf.moduleDirectImageLaxMonoidalEpsilon (inducedEtaleRingedToposMorphism l hU hL)) := by
  obtain ⟨V,v,hv,hs⟩ := hU.exists_etale_atlas
  let c : SmoothAtlas U.toSchPseudofunctor :=
    { U := V
      map := v
      isSmooth := isRepresentableWith_smooth_of_etale hv
      isSurjective := hs }
  obtain ⟨Q,i,hi,b,cart,-⟩ := exists_isClosedImmersion_chart hl c hv hs
  refine Stacks.SheafOfModules.epi_of_surjective_on_covering_objects
    (M := 𝟙_ (SheafOfModules.{1} (ringCatSheaf (structureSheafCommRing U.toSchPseudofunctor))))
    (J := etaleTopology U.toSchPseudofunctor) (IsAffineAtlasChart v)
    (fun W S hS => affineAtlasChart_cover hU v hv hs W S (fun _ f h => hS f h)) _ ?_
  rintro W ⟨T,eT,t,⟨θ⟩,_,hT⟩ y
  obtain ⟨E,hE⟩ := glued_sections_res (hU := hU) (hX := hL) hv cart W eT t θ
  obtain ⟨x,hx⟩ := gluedGamma_surjective (i := i) t (E y)
  refine ⟨(gluedBaseEquiv W eT).symm x,E.injective ?_⟩
  erw [hE, RingEquiv.apply_symm_apply, hx]

end HodgeAtoms
