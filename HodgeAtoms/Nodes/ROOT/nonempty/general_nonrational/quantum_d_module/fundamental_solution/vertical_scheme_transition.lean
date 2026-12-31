module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution.vertical_etale_tests
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.schemeStackMap_comp_eq
public import HodgeAtoms.Nodes.Concepts.dm_relative_differential_on_square
public import HodgeAtoms.Nodes.change.stack_section_cotangent_module.api
public import HodgeAtoms.Nodes.Concepts.dm_stack_action_pullbacks_public.dmModulePullback.api

public noncomputable section
open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Nodes.Concepts
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack

set_option backward.isDefEq.respectTransparency false
local notation "D[" A "]" => schemeStack_isDeligneMumford A
local notation "S[" f "]" => schemeStackMap f
local notation "Q[" A ", " B ", " p ", " s "]" =>
  stackSectionCotangentModule (D[A]) (D[B]) (S[p]) (S[s])
local notation "P[" f ", " A ", " B "]" => Sheaf.modulePullback _ _
  (inducedEtaleRingedToposMorphism (S[f]) (D[B]) (D[A]))
set_option quotPrecheck false in
local notation "Ω[" A ", " B ", " p "]" =>
  (sheafDifferentialPair (inducedEtaleRingedToposMorphism (S[p]) (D[A]) (D[B])).structureMap).1

variable {A B U V : Scheme.{0}} (p : U ⟶ B) (s : B ⟶ U) (q : V ⟶ A) (t : A ⟶ V)
    (f : A ⟶ B) (g : V ⟶ U) (hp : g ≫ p = q ≫ f) (hs : t ≫ g = f ≫ s)

/-- The transition of section differentials on the small étale sites of schemes,
formed using the unique differential morphism for the given square. -/
def schemeSectionTransition :
    (P[f, A, B]).obj (Q[B, U, p, s]) ⟶ Q[A, V, q, t] :=
  let cell : (S[g]).vcomp (S[p]) = (S[q]).vcomp (S[f]) := by
    rw [← schemeStackMap_comp_eq, ← schemeStackMap_comp_eq, hp]
  let mark : (S[f]).vcomp (S[s]) = (S[t]).vcomp (S[g]) := by
    rw [← schemeStackMap_comp_eq, ← schemeStackMap_comp_eq, hs]
  let d := (dmRelativeDifferentialOnSquare (D[B]) (D[U]) (D[A]) (D[V])
    (S[p]) (S[q]) (S[g]) (S[f]) (eqToIso cell)).exists.choose
  eqToHom (by simp only [dmModulePullback_def (S[f]), stackSectionCotangentModule_eq, Functor.comp_obj]) ≫
    (dmModulePullbackComp (S[f]) (S[s]) (D[A]) (D[B]) (D[U])).hom.app (Ω[B, U, p]) ≫
    (dmModulePullbackCongr (D[U]) (D[A]) mark).hom.app (Ω[B, U, p]) ≫
    (dmModulePullbackComp (S[t]) (S[g]) (D[A]) (D[V]) (D[U])).inv.app (Ω[B, U, p]) ≫
    (dmModulePullback (S[t]) (D[V]) (D[A])).map d ≫
    eqToHom (stackSectionCotangentModule_eq (D[A]) (D[V]) (S[q]) (S[t])).symm

/-- Compute the transition using any differential satisfying the equation on sections. -/
theorem schemeSectionTransition_hom
    (mark : (S[f]).vcomp (S[s]) = (S[t]).vcomp (S[g]))
    (d : (dmModulePullback (S[g]) (D[U]) (D[V])).obj (Ω[B, U, p]) ⟶ Ω[A, V, q])
    (hd : DmRelativeDifferentialOnSections (D[B]) (D[U]) (D[A]) (D[V]) (S[p]) (S[q]) (S[g]) d) :
    schemeSectionTransition p s q t f g hp hs =
      eqToHom (by simp only [dmModulePullback_def (S[f]), stackSectionCotangentModule_eq, Functor.comp_obj]) ≫
      (dmModulePullbackComp (S[f]) (S[s]) (D[A]) (D[B]) (D[U])).hom.app (Ω[B, U, p]) ≫
      (dmModulePullbackCongr (D[U]) (D[A]) mark).hom.app (Ω[B, U, p]) ≫
      (dmModulePullbackComp (S[t]) (S[g]) (D[A]) (D[V]) (D[U])).inv.app (Ω[B, U, p]) ≫
      (dmModulePullback (S[t]) (D[V]) (D[A])).map d ≫
      eqToHom (stackSectionCotangentModule_eq (D[A]) (D[V]) (S[q]) (S[t])).symm := by
  have cell : (S[g]).vcomp (S[p]) = (S[q]).vcomp (S[f]) := by
    rw [← schemeStackMap_comp_eq, ← schemeStackMap_comp_eq, hp]
  have h := dmRelativeDifferentialOnSquare (D[B]) (D[U]) (D[A]) (D[V])
    (S[p]) (S[q]) (S[g]) (S[f]) (eqToIso cell)
  rw [h.unique hd h.exists.choose_spec]
  unfold schemeSectionTransition
  rfl

/-- Comparison of the small étale section differential and the realization
of the scheme cotangent module, including its action on changes of diagrams. -/
structure schemeSectionChartModel where
  comparison : ∀ {B U : Scheme.{0}} (p : U ⟶ B) (s : B ⟶ U),
    Q[B, U, p, s] ≅ (normalChartEtaleModule B).obj (gwMarkedSectionCotangentLine p s)
  natural : ∀ {A B U V : Scheme.{0}} (p : U ⟶ B) (s : B ⟶ U) (q : V ⟶ A) (t : A ⟶ V)
    (f : A ⟶ B) (g : V ⟶ U) (hp : g ≫ p = q ≫ f) (hs : t ≫ g = f ≫ s),
    schemeSectionTransition p s q t f g hp hs ≫ (comparison q t).hom =
      (P[f, A, B]).map (comparison p s).hom ≫
      (normalChartEtaleModulePullbackComparison f).inv.app (gwMarkedSectionCotangentLine p s) ≫
      (normalChartEtaleModule A).map (schemeSectionCotangentPullback p s q t f g f hp hs)

end HodgeAtoms.Stack
