module

public import HodgeAtoms.Nodes.Concepts.coherent_stack_quotient_diagram_public.coherentStackQuotientDiagram.evaluationIdDefs
public import HodgeAtoms.Nodes.«def».chow.equivariant_chow_induced_test.trivial_action_descent.base
import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_slice_map_public.stackActionQuotientSliceMap.api
import HodgeAtoms.Nodes.Concepts.coherent_stack_quotient_diagram_public.coherentStackQuotientDiagram.evaluationIdDefs.api
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_induced_test.trivial_action_descent.evaluation_square

public noncomputable section

open CategoryTheory Opposite AlgebraicGeometry
open scoped Bicategory MonObj Pseudofunctor.StrongTrans

set_option backward.isDefEq.respectTransparency false

namespace HodgeAtoms.Stack

universe u

variable {S : Scheme.{u}} (G : Grp (Over S))
variable [IsAffineHom G.X.hom] [Flat G.X.hom] [LocallyOfFinitePresentation G.X.hom]

/-- The projection for a trivial action evaluates the identity cocone. -/
theorem trivialActionDescentSlice_evaluation (Z : FppfSliceStack S) :
      IsTorsorQuotientCoconeEvaluationId G Z Z
        (trivialCoherentAction (yonedaGrp.obj G) Z.val) (𝟙 _) (trivialActionDescentSlice G Z) := by
    let A := trivialCoherentAction (yonedaGrp.obj G) Z.val
    let d := torsorQuotientCoconeDescentMap (𝟙 G) Z Z A (𝟙 _)
    have h : HEq d (trivialActionDescentSlice G Z) := by
      have step {B B' : CoherentGroupPresheafAction (yonedaGrp.obj G) Z.val}
          (e : B = B') (m : (stackActionQuotientSlicePresentation G Z B).1 ⟶ Z.val)
          (m' : (stackActionQuotientSlicePresentation G Z B').1 ⟶ Z.val)
          (h : m' = (congrArg (fun C => (stackActionQuotientSlicePresentation G Z C).1 ⟶ Z.val) e).mp m) :
          HEq m m' := by
        subst B'
        exact heq_of_eq h.symm
      exact step (trivialCoherentAction_restrictGroup (yonedaGrp.map (𝟙 G)) Z.val)
        d (trivialActionDescentSlice G Z) (trivialActionDescentSlice_eq G Z)
    exact (IsTorsorQuotientCoconeEvaluationId.iff_evaluation G (A := A)
      (X := Z) (Z := Z) (c := 𝟙 _) h).mpr
        (torsorQuotientCoconeDescentMap_isEvaluation (𝟙 G) Z Z A (𝟙 _))

/-- Slice-level construction of the evaluation comparison used to prove naturality of
`trivialActionDescentTotal`. -/
theorem trivialActionDescent_naturality_slice (M Q : FppfSliceStack S) (m_slice : M.val ⟶ Q.val) :
    let A_M := trivialCoherentAction (yonedaGrp.obj G) M.val
    let A_Q := trivialCoherentAction (yonedaGrp.obj G) Q.val
    let P_M := stackActionQuotientSlicePresentation G M A_M
    let P_Q := stackActionQuotientSlicePresentation G Q A_Q
    let m_act : A_M.action ⟶ A_Q.action :=
      (Grothendieck.forget (deloopedPresheaf (yonedaGrp.obj G))).toPseudofunctor.whiskerLeft m_slice
    let s_map := stackActionQuotientSliceMap G M Q A_M A_Q m_act
    let d1 : P_M.1 ⟶ Q.val := s_map ≫ trivialActionDescentSlice G Q
    let d2 : P_M.1 ⟶ Q.val := trivialActionDescentSlice G M ≫ m_slice
    ∃ (e_s : Pseudofunctor.CoGrothendieck.map s_map ⋙ P_Q.2.val.functor ≅
          P_M.2.val.functor ⋙ stackActionQuotientTotalMap G m_act),
      (∀ x, ∃ h, (stackActionQuotientProjection G A_Q).map (e_s.hom.app x) = eqToHom h) ∧
      ∃ (e_slice : Pseudofunctor.CoGrothendieck.map d1 ≅ Pseudofunctor.CoGrothendieck.map d2),
        ∀ t, (Pseudofunctor.CoGrothendieck.forget Q.val).map (e_slice.hom.app t) = 𝟙 t.base := by
  let A_M := trivialCoherentAction (yonedaGrp.obj G) M.val
  let A_Q := trivialCoherentAction (yonedaGrp.obj G) Q.val
  let m_act : A_M.action ⟶ A_Q.action :=
    (Grothendieck.forget (deloopedPresheaf (yonedaGrp.obj G))).toPseudofunctor.whiskerLeft m_slice
  obtain ⟨e, he⟩ := stackActionQuotientSliceMap_comparison G M Q A_M A_Q m_act
  refine ⟨e, he, ?_⟩
  exact descentEvaluation_square G (X := M) (Y := Q) (Z := M) (W := Q)
    (A := A_M) (B := A_Q) (c := 𝟙 A_M.action) (c' := 𝟙 A_Q.action)
    m_act m_slice ((λ_ m_act) ≪≫ (ρ_ m_act).symm)
    (trivialActionDescentSlice_evaluation G M) (trivialActionDescentSlice_evaluation G Q)

end HodgeAtoms.Stack
