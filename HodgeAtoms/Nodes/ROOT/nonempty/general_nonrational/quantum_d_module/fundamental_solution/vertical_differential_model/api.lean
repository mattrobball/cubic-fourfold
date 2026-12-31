module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution.vertical_scheme_transition
public import HodgeAtoms.Nodes.Concepts.prestable_marked_cotangent_bundle.cotangent_base
import all HodgeAtoms.Nodes.Concepts.dm_stack_action_pullbacks_public.dmModulePullback

public noncomputable section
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

/-- The differential of a scheme square in the sheafified presentation used for markings. -/
abbrev gwDifferentialArrow {A B U V : Scheme.{0}} (p : U ⟶ B) (q : V ⟶ A)
    (f : A ⟶ B) (g : V ⟶ U) (hp : g ≫ p = q ≫ f) :
    (Scheme.Modules.pullback g).obj (gwCotangentΩ p) ⟶ gwCotangentΩ q :=
  (Scheme.Modules.pullback g).map (gwToRelativeDifferentials p) ≫
    _root_.Stacks.AlgebraicGeometry.Scheme.Hom.relativeDifferentialsMap g p q f hp ≫
      ofRelativeDifferentials q

unseal dmModulePullback in
/-- A comparison of differential modules on schemes carrying the canonical
map of each square to a map satisfying the equation on étale derivations. -/
structure schemeEtaleDifferentialModel where
  comparison : ∀ {B U : Scheme.{0}} (p : U ⟶ B),
    Ω[B, U, p] ≅ (E[U]).obj (gwCotangentΩ p)
  derivation : ∀ {A B U V : Scheme.{0}} (p : U ⟶ B) (q : V ⟶ A)
    (f : A ⟶ B) (g : V ⟶ U) (hp : g ≫ p = q ≫ f),
    DmRelativeDifferentialOnSections (D[B]) (D[U]) (D[A]) (D[V]) (S[p]) (S[q]) (S[g])
      ((P[g, V, U]).map (comparison p).hom ≫ (C[g]).inv.app (gwCotangentΩ p) ≫
        (E[V]).map (gwDifferentialArrow p q f g hp) ≫ (comparison q).inv)

variable (M : schemeEtaleDifferentialModel) {B U : Scheme.{0}} (p : U ⟶ B) (s : B ⟶ U)

unseal dmModulePullback in
/-- Restriction of the specified comparison of relative differentials along a section. -/
def schemeSectionModelComparison :
    stackSectionCotangentModule (D[B]) (D[U]) (S[p]) (S[s]) ≅
      (E[B]).obj (gwMarkedSectionCotangentLine p s) :=
  eqToIso (stackSectionCotangentModule_eq (D[B]) (D[U]) (S[p]) (S[s])) ≪≫
    (P[s, B, U]).mapIso (M.comparison p) ≪≫
    ((C[s]).app (gwCotangentΩ p)).symm ≪≫
    (E[B]).mapIso (eqToIso (gwMarkedSectionCotangentLine_eq_pullback p s).symm)

unseal dmModulePullback in
/-- The restriction map is given by pullback of the comparison followed by
the inverse of the étale realization comparison along the section. -/
theorem schemeSectionModelComparison_hom :
    (schemeSectionModelComparison M p s).hom =
      eqToHom (stackSectionCotangentModule_eq (D[B]) (D[U]) (S[p]) (S[s])) ≫
      (P[s, B, U]).map (M.comparison p).hom ≫ (C[s]).inv.app (gwCotangentΩ p) ≫
      (E[B]).map (eqToHom (gwMarkedSectionCotangentLine_eq_pullback p s).symm) := by
  unfold schemeSectionModelComparison
  rfl

end HodgeAtoms.Stack
