module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution.vertical_scheme_path.api
import all HodgeAtoms.Nodes.Concepts.dm_stack_action_pullbacks_public.dmModulePullback

public section
open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack
universe u
set_option backward.isDefEq.respectTransparency false
local notation "D[" A "]" => schemeStack_isDeligneMumford A
local notation "S[" f "]" => schemeStackMap f
unseal dmModulePullback in
/-- The path change between two iterated pullbacks on scheme stacks agrees
with the one for the induced morphisms of the étale ringed topoi. -/
theorem schemeStackPullbackSquare {A B C E : Scheme.{u}}
    (f : A ⟶ B) (g : B ⟶ E) (t : A ⟶ C) (k : C ⟶ E)
    (h : f ≫ g = t ≫ k)
    (m : (S[f]).vcomp (S[g]) = (S[t]).vcomp (S[k])) :
    dmModulePullbackComp (S[f]) (S[g]) (D[A]) (D[B]) (D[E]) ≪≫
      dmModulePullbackCongr (D[E]) (D[A]) m ≪≫
      (dmModulePullbackComp (S[t]) (S[k]) (D[A]) (D[C]) (D[E])).symm =
    (projectiveBundleInducedEtaleCompIso f g).symm ≪≫
      eqToIso (congrArg (fun l : A ⟶ E => Sheaf.modulePullback.{u+1} _ _
        (inducedEtaleRingedToposMorphism (S[l]) (D[E]) (D[A]))) h) ≪≫
      projectiveBundleInducedEtaleCompIso t k := by
  rw [schemeStackPullbackPath f g, schemeStackPullbackPath t k]
  simp only [dmModulePullbackCongr_def]
  have telescope : ∀ {𝒟 : Type (u + 2)} [Category.{u + 2, u + 2} 𝒟] {A B B' C' C Dd : 𝒟}
      (d1 : A ≅ B) (d2 : Dd ≅ C) (p : B' = B) (q : B' = C') (r : C' = C) (s : B = C),
      d1 ≪≫ eqToIso s ≪≫ d2.symm =
        (eqToIso p ≪≫ d1.symm).symm ≪≫ eqToIso q ≪≫ (eqToIso r ≪≫ d2.symm) := by
    intro 𝒟 inst A B B' C' C Dd d1 d2 p q r s
    cases p
    cases q
    cases r
    cases s
    simp
  exact telescope
    (dmModulePullbackComp (S[f]) (S[g]) (D[A]) (D[B]) (D[E]))
    (dmModulePullbackComp (S[t]) (S[k]) (D[A]) (D[C]) (D[E])) _ _ _ _

end HodgeAtoms.Stack
