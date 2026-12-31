module
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution.vertical_mate_d
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution.vertical_realized_d.api
public noncomputable section
open CategoryTheory AlgebraicGeometry Opposite
open HodgeAtoms.SchemeEtaleZariski
open TauCeti.SheafOfModules (ringCatSheaf)
namespace HodgeAtoms.Stack

set_option quotPrecheck false in
local notation "ModE[" T "]" => SheafOfModules.{1} (ringCatSheaf
  (structureSheafCommRing (schemeStack T).toSchPseudofunctor))
set_option quotPrecheck false in
local notation "G[" g ", " U ", " V "]" =>
  inducedEtaleRingedToposMorphism (schemeStackMap g)
    (schemeStack_isDeligneMumford U)
    (schemeStack_isDeligneMumford V)

open scoped Bicategory Pseudofunctor.StrongTrans
local notation "D[" A "]" => schemeStack_isDeligneMumford A
attribute [local irreducible] inducedEtaleRingedToposMorphism

set_option backward.isDefEq.respectTransparency true
set_option quotPrecheck false in
local notation "K[" f ", " A ", " B "]" =>
  sheafDifferentialPair (inducedEtaleRingedToposMorphism (schemeStackMap f) (D[B]) (D[A])).structureMap
set_option quotPrecheck false in
local notation "T[" p "]" => (schemeOpenRealization_differential p).choose

set_option quotPrecheck false in
local notation "R[" A ", " W ", " x "]" =>
  (toSheafify (etaleTopology (schemeStack A).toSchPseudofunctor)
    (structurePresheaf (schemeStack A).toSchPseudofunctor)).app (op ((opensEtaleObjects A).obj W))
      ((representedGlobalSectionsEvaluation (Scheme.Opens.toScheme W)).symm
        ((A).restrictFunctorΓ.inv.app (op W) x))

/-- Evaluate the adjoint of a pullback arrow at the canonical point over an open. -/
def schemeOpenEvaluation {U V : Scheme.{0}} (g : V ⟶ U)
    {A : ModE[U]} {B : ModE[V]}
    (m : (dmModulePullback (schemeStackMap g) (D[U]) (D[V])).obj A ⟶ B)
    (W : U.Opens) (y : A.val.obj (op ((opensEtaleObjects U).obj W))) :
    B.val.obj (op ((opensEtaleObjects V).obj (g ⁻¹ᵁ W))) :=
  let F := (SheafOfModules.toSheaf _ ⋙
    sheafCompose (etaleTopology (schemeStack V).toSchPseudofunctor)
      (forget AddCommGrpCat.{1})).obj B
  evaluateDirectImageSection (F := F) (G[g, U, V]).geometric (exists_chartPullbackPoint g W).choose
      (((dmModulePullbackAdj (schemeStackMap g) (D[U]) (D[V])).homEquiv A B m).val.app
        (op ((opensEtaleObjects U).obj W)) y)

/-- On étale differentials evaluation differentiates the pulled back function. -/
theorem schemeOpenEvaluation_d {A B U V : Scheme.{0}} (p : U ⟶ B) (q : V ⟶ A)
    (g : V ⟶ U) (m : (dmModulePullback (schemeStackMap g) (D[U]) (D[V])).obj (K[p, U, B]).1 ⟶ (K[q, V, A]).1)
    (hd : DmRelativeDifferentialOnSections (D[B]) (D[U]) (D[A]) (D[V])
      (schemeStackMap p) (schemeStackMap q) (schemeStackMap g) m)
    (W : U.Opens) (x : Γ(U, W)) :
    schemeOpenEvaluation g m W
      ((K[p, U, B]).2.d (X := op ((opensEtaleObjects U).obj W)) (R[U, W, x])) =
    (K[q, V, A]).2.d (X := op ((opensEtaleObjects V).obj (g ⁻¹ᵁ W)))
      (R[V, (g ⁻¹ᵁ W), (g.app W x)]) :=
  schemeOpenDifferential_eval p q g m hd W x

/-- Evaluation respects the ordinary generators transported to the étale modules. -/
theorem schemeOpenDifferential_eval_realized {A B U V : Scheme.{0}} (p : U ⟶ B) (q : V ⟶ A)
    (g : V ⟶ U) (m : (dmModulePullback (schemeStackMap g) (D[U]) (D[V])).obj (K[p, U, B]).1 ⟶ (K[q, V, A]).1)
    (hd : DmRelativeDifferentialOnSections (D[B]) (D[U]) (D[A]) (D[V])
      (schemeStackMap p) (schemeStackMap q) (schemeStackMap g) m)
    (W : U.Opens) (x : Γ(U, W)) :
    schemeOpenEvaluation g m W ((T[p]).sections W ((gwUniversalDerivation p).d x)) =
    (T[q]).sections (g ⁻¹ᵁ W) ((gwUniversalDerivation q).d (g.app W x)) := by
  rw [(schemeOpenRealization_differential p).choose_spec W x,
    (schemeOpenRealization_differential q).choose_spec (g ⁻¹ᵁ W) (g.app W x)]
  exact schemeOpenEvaluation_d p q g m hd W x

end HodgeAtoms.Stack
