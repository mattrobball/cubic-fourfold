module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution.vertical_comparison_step.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution.vertical_differential_model.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution.vertical_section_transfer
import all HodgeAtoms.Nodes.Concepts.dm_stack_action_pullbacks_public.dmModulePullback

public section
open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Nodes.Concepts
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack
set_option backward.isDefEq.respectTransparency false
local notation "D[" A "]" => schemeStack_isDeligneMumford A
local notation "S[" f "]" => schemeStackMap f
local notation "P[" f ", " A ", " B "]" => dmModulePullback (S[f]) (D[B]) (D[A])
local notation "E[" A "]" => normalChartEtaleModule A
local notation "C[" f "]" => normalChartEtaleModulePullbackComparison f
set_option quotPrecheck false in
local notation "Ω[" A ", " B ", " p "]" =>
  (sheafDifferentialPair (inducedEtaleRingedToposMorphism (S[p]) (D[A]) (D[B])).structureMap).1

unseal dmModulePullback in
/-- The canonical comparison induced by the model on total schemes
commutes with the small étale transition on marked sections. -/
theorem schemeSectionModelComparison_natural
    (M : schemeEtaleDifferentialModel) {A B U V : Scheme.{0}}
    (p : U ⟶ B) (s : B ⟶ U) (q : V ⟶ A) (t : A ⟶ V)
    (f : A ⟶ B) (g : V ⟶ U) (hp : g ≫ p = q ≫ f) (hs : t ≫ g = f ≫ s) :
    schemeSectionTransition p s q t f g hp hs ≫ (schemeSectionModelComparison M q t).hom =
      (P[f, A, B]).map (schemeSectionModelComparison M p s).hom ≫
      (C[f]).inv.app (gwMarkedSectionCotangentLine p s) ≫
      (E[A]).map (schemeSectionCotangentPullback p s q t f g f hp hs) := by
  have mark : (S[f]).vcomp (S[s]) = (S[t]).vcomp (S[g]) := by
    rw [← schemeStackMap_comp_eq, ← schemeStackMap_comp_eq, hs]
  have h := schemeSectionComparison_step M p s q t f g hp hs mark
  have h' := schemeSection_transfer (Scheme.Modules.pullback f) (E[A]) (E[B]) (P[f, A, B])
    (C[f]).inv
    (stackSectionCotangentModule_eq (D[B]) (D[U]) (S[p]) (S[s]))
    (stackSectionCotangentModule_eq (D[A]) (D[V]) (S[q]) (S[t]))
    (gwMarkedSectionCotangentLine_eq_pullback p s)
    (gwMarkedSectionCotangentLine_eq_pullback q t) _ _ _ _ _ _ h
  rw [schemeSectionTransition_hom p s q t f g hp hs mark _ (M.derivation p q f g hp),
    schemeSectionModelComparison_hom, schemeSectionModelComparison_hom,
    schemeSectionCotangentPullback_eq_relativeDifferentials]
  simpa only [Iso.trans_hom, Iso.symm_hom, NatTrans.comp_app, Category.assoc,
    gwDifferentialArrow] using h'

unseal dmModulePullback in
/-- The comparison before restriction to sections yields a comparison of
section cotangents on all scheme diagrams. -/
theorem schemeSectionChartModel_of_differential (M : schemeEtaleDifferentialModel) :
    Nonempty schemeSectionChartModel :=
  ⟨⟨fun p s => schemeSectionModelComparison M p s,
    fun p s q t f g hp hs => schemeSectionModelComparison_natural M p s q t f g hp hs⟩⟩

end HodgeAtoms.Stack
