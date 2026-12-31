module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.change.finite_borel_descendant_stage_reindex
import all HodgeAtoms.Nodes.change.finite_borel_descendant_stage_reindex

public noncomputable section

open CategoryTheory AlgebraicGeometry HodgeAtoms.Stack

namespace HodgeAtoms

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "Rep" P:max => (StackOver.mk (schemeStack (Over.left P))
  (HodgeAtoms.Stack.ofPresheafHom (yoneda.map (Over.hom P))) : StackOver S)

/-- Singleton stages with common oriented base and analytic projections assemble
into a family, including when the family itself is empty. -/
theorem FiniteBorelDescendantStage.exists_of_singletons {C : Type*} {n a b : ℕ}
    {Y B : TopCat.{0}} (D : FiniteBorelDescendantStage Empty n a b Y B)
    (A : C → FiniteBorelDescendantStage PUnit.{1} n a b Y B)
    (h : ∀ c, (A c).charts = D.charts ∧ HEq (A c).orientation D.orientation ∧
      (A c).P = D.P ∧ HEq (A c).p D.p ∧ HEq (A c).pr D.pr) :
    ∃ F : FiniteBorelDescendantStage C n a b Y B,
      ∀ c, F.reindex (fun _ : PUnit.{1} => c) = A c := by
  have transport (Z : FiniteBorelDescendantStage PUnit.{1} n a b Y B)
      (D' : FiniteBorelDescendantStage Empty n a b Y B)
      (he : Z.charts = D'.charts ∧ HEq Z.orientation D'.orientation ∧
      Z.P = D'.P ∧ HEq Z.p D'.p ∧ HEq Z.pr D'.pr) :
      ∃ (ev : ∀ i, StackOver.Hom (Z.M i) (Rep D'.P))
        (proper : ∀ i, IsProperMorphismDMStacks (Z.hM i) D'.hP (ev i)),
        ({ hausdorff := D'.hausdorff, charts := D'.charts, compact := D'.compact
           orientation := D'.orientation, P := D'.P, integral := D'.integral
           noetherian := D'.noetherian, projective := D'.projective, finiteType := D'.finiteType
           p := D'.p, pr := D'.pr, M := Z.M, hM := Z.hM, E := Z.E, hE := Z.hE
           bundle := Z.bundle, flat := Z.flat, rank := Z.rank, pureDim := Z.pureDim
           v := Z.v, homotopy := Z.homotopy, cone := Z.cone, psi := Z.psi
           hP := D'.hP, ev := ev, proper := proper } :
          FiniteBorelDescendantStage PUnit.{1} n a b Y B) = Z := by
    cases D'
    case mk ht ch hc o P hi hn hp hf p pr _M _hM _E _hE _bundle _flat _rank _dim _v _hom _cone _psi _hP _ev _proper =>
      obtain ⟨hch, ho, hP, hprj, hpr⟩ := he
      change Z.charts = ch at hch
      change Z.P = P at hP
      subst ch P
      have eo : Z.orientation = o := eq_of_heq ho
      have ep : Z.p = p := eq_of_heq hprj
      have epr : Z.pr = pr := eq_of_heq hpr
      subst o p pr
      exact ⟨Z.ev, Z.proper, rfl⟩
  choose ev proper he using fun c => transport (A c) D (h c)
  let F : FiniteBorelDescendantStage C n a b Y B :=
    { hausdorff := D.hausdorff, charts := D.charts, compact := D.compact
      orientation := D.orientation, P := D.P, integral := D.integral
      noetherian := D.noetherian, projective := D.projective, finiteType := D.finiteType
      p := D.p, pr := D.pr
      M := fun c => (A c).M PUnit.unit, hM := fun c => (A c).hM PUnit.unit
      E := fun c => (A c).E PUnit.unit, hE := fun c => (A c).hE PUnit.unit
      bundle := fun c => (A c).bundle PUnit.unit, flat := fun c => (A c).flat PUnit.unit
      rank := fun c => (A c).rank PUnit.unit, pureDim := fun c => (A c).pureDim PUnit.unit
      v := fun c => (A c).v PUnit.unit, homotopy := fun c => (A c).homotopy PUnit.unit
      cone := fun c => (A c).cone PUnit.unit, psi := fun c => (A c).psi PUnit.unit
      hP := D.hP, ev := fun c => ev c PUnit.unit, proper := fun c => proper c PUnit.unit }
  exact ⟨F, fun c => he c⟩

end HodgeAtoms
