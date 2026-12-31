module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_common_refinement_public.relativeDmCotangentCommonRefinement
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.base_change.api
import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.is_representable_with_fst
import HodgeAtoms.Nodes.«def».chow.virtual_localization.fixed_stack_conormal_moving_differentials.dm_of_closed_immersion
import HodgeAtoms.Nodes.Concepts.equivariant_marked_cotangent_line.linearization_laws.triple_map
import HodgeAtoms.Nodes.«def».chow.is_two_cartesian_swap
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.is_two_cartesian_paste
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.middle_chart.api

public section
namespace HodgeAtoms
open CategoryTheory HodgeAtoms.Stack TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
universe u
local notation "St" X:arg => StackInGroupoids.toSchPseudofunctor X

/-- A Cartesian base change of a morphism from a DM stack admits a
compatible presentation. The new source may be algebraic. -/
theorem bigJFixed_middle_dm {X A C D : StackInGroupoids.{u}}
    (hX : IsDeligneMumford X) (hA : IsAlgebraicStack A) (hD : IsAlgebraicStack D)
    {p : St X ⟶ St A} {v : St D ⟶ St A} {c : St C ⟶ St X} {h : St C ⟶ St D}
    {e : c ≫ p ≅ h ≫ v}
    (hc : IsTwoCartesianWithCell p v c h e) (P : RelativeDmCotangentPresentation p) :
    ∃ R : RelativeDmCotangentPresentation h, Nonempty (RelativeDmCotangentPresentationMap
      (X := X) (X' := C) (S := A) (S' := D) P R c v e) := by
  obtain ⟨a⟩ := hD.nonempty_smoothAtlas
  obtain ⟨sq,ha,hf,hs,-⟩ := hc.exists_square
  have hcart : IsTwoCartesian c h p v := ⟨sq,ha,hf,hs⟩
  let l : St (twoFibreProductStack h a.map) ⟶ St C := TauCeti.Stack.twoFiberProduct.fst.{u+1,u} h a.map
  let r : St (twoFibreProductStack h a.map) ⟶ St (schemeStack a.U) := TauCeti.Stack.twoFiberProduct.snd.{u+1,u} h a.map
  have small : IsTwoCartesian (A := twoFibreProductStack h a.map) (B := C)
      (C := schemeStack a.U) (D := D) l r h a.map :=
    isTwoCartesian_swap (isTwoCartesian_snd_fst h a.map)
  have outer : IsTwoCartesian (A := twoFibreProductStack h a.map) (B := X)
      (C := schemeStack a.U) (D := A) (l.vcomp c) r p (a.map.vcomp v) :=
    isTwoCartesian_paste_left (A' := twoFibreProductStack h a.map) (C' := schemeStack a.U)
      (top' := l.vcomp c) (bottom' := a.map.vcomp v) hcart small rfl rfl
  have dm : IsDeligneMumford (twoFibreProductStack h a.map) :=
    isDeligneMumford_of_representable (l ≫ c)
      (isRepresentableWith_fst_of_isTwoCartesian outer (hA.diagonal a.U (a.map ≫ v))) hX
  obtain ⟨R,-⟩ := bigJFixed_middle_chart h a dm
  obtain ⟨Q,H,-⟩ := relativeDmCotangentCommonRefinement P R c v e
  exact ⟨Q,H⟩

end HodgeAtoms
