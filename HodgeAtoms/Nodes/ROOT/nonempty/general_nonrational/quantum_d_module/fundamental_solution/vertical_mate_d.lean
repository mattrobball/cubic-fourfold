module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution.vertical_open_mate.api
import HodgeAtoms.Nodes.Concepts.dm_relative_differential_on_sections.api

public noncomputable section
open CategoryTheory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open HodgeAtoms.SchemeEtaleZariski
namespace HodgeAtoms.Stack
local notation "D[" A "]" => schemeStack_isDeligneMumford A
local notation "S[" f "]" => schemeStackMap f
local notation "P[" f ", " A ", " B "]" => dmModulePullback (S[f]) (D[B]) (D[A])
set_option quotPrecheck false in
local notation "K[" f ", " A ", " B "]" =>
  sheafDifferentialPair (inducedEtaleRingedToposMorphism (S[f]) (D[B]) (D[A])).structureMap
set_option quotPrecheck false in
local notation "R[" A ", " W ", " x "]" =>
  (toSheafify (etaleTopology (schemeStack A).toSchPseudofunctor)
    (structurePresheaf (schemeStack A).toSchPseudofunctor)).app (op ((opensEtaleObjects A).obj W))
      ((representedGlobalSectionsEvaluation (Scheme.Opens.toScheme W)).symm
        ((A).restrictFunctorΓ.inv.app (op W) x))

variable {A B U V : Scheme.{0}} (p : U ⟶ B) (q : V ⟶ A) (g : V ⟶ U)
  (d : (P[g, V, U]).obj (K[p, U, B]).1 ⟶ (K[q, V, A]).1)
  (hd : DmRelativeDifferentialOnSections (D[B]) (D[U]) (D[A]) (D[V]) (S[p]) (S[q]) (S[g]) d)

include hd in
/-- Evaluate the differential equation at the canonical point over an inverse image. -/
theorem schemeOpenDifferential_eval (W : U.Opens) (x : Γ(U, W)) :
    let G := inducedEtaleRingedToposMorphism (S[g]) (D[U]) (D[V])
    let m := (dmModulePullbackAdj (S[g]) (D[U]) (D[V])).homEquiv _ _ d
    let F := (SheafOfModules.toSheaf _ ⋙
      sheafCompose (etaleTopology (schemeStack V).toSchPseudofunctor)
        (forget AddCommGrpCat.{1})).obj (K[q, V, A]).1
    evaluateDirectImageSection (F := F) G.geometric (exists_chartPullbackPoint g W).choose
      (m.val.app (op ((opensEtaleObjects U).obj W))
        ((K[p, U, B]).2.d (X := op ((opensEtaleObjects U).obj W)) (R[U, W, x]))) =
    (K[q, V, A]).2.d (X := op ((opensEtaleObjects V).obj (g ⁻¹ᵁ W)))
      (R[V, (g ⁻¹ᵁ W), (g.app W x)]) := by
  intro G m F
  have h := (dmRelativeDifferentialOnSections_iff (D[B]) (D[U]) (D[A]) (D[V])
    (S[p]) (S[q]) (S[g]) d).mp hd
    ((opensEtaleObjects U).obj W) ((opensEtaleObjects V).obj (g ⁻¹ᵁ W))
    (exists_chartPullbackPoint g W).choose (R[U, W, x])
  exact h.trans (congrArg ((K[q, V, A]).2.d (X := op ((opensEtaleObjects V).obj (g ⁻¹ᵁ W))))
    (schemeOpenDifferential_point g W x))

end HodgeAtoms.Stack
