module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.master_rationality_pole_support.contact_stage_line_pullbacks
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.master_rationality_pole_support.contact_word_excision
public import HodgeAtoms.Nodes.change.geometric_borel_descendant_value.borel_stage_restriction

public noncomputable section

open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry
open HodgeAtoms.Stack

namespace HodgeAtoms

local notation "Hβ(" X ")" =>
  (fun j => (TopCat.singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) X j : Type))

/-- A line on the evaluation product representing a degree-two insertion at the last mark,
with its pullback to the mixed moduli stack and action on total Chow groups. -/
structure ContactStageLine {n a b : ℕ} {Y B : TopCat.{0}}
    (F : FiniteBorelDescendantStage PUnit.{1} (n + 1) a b Y B)
    (d : ℕ) (smooth : SmoothOfRelativeDimension d F.P.hom)
    (sep : T2Space (ComplexPoint F.P)) (countable : SecondCountableTopology (ComplexPoint F.P))
    (v : DirectSum ℕ (Hβ(Y))) where
  c : Hβ(Y) 2
  degree : DirectSum.of (Hβ(Y)) 2 c = v
  bundle : StackFiniteLocallyFreeModule (schemeStack F.P.left)
  rank : ∀ (x : (schemeStack F.P.left).toSchPseudofunctor.CoGrothendieck) (t : x.base),
    (bundle.pullback x).rank t = 1
  ambient : InvertibleSheaf F.P.left
  identify : (bundle.pullback ⟨F.P.left, ⟨⟨𝟙 F.P.left⟩⟩⟩).obj ≅ ambient.obj
  chern : letI := smooth
    letI := sep
    letI := countable
    complexIntegralClass (TopCat.of (ComplexPoint F.P)) 2
      (algebraicLineBundleFirstChernClass F.P d ambient) =
    (TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ)
      (M := ModuleCat.of ℂ ℂ) (F.pr (Fin.last n)) 2).hom c
  line : SheafOfModules.{1} (structureSheaf (F.M PUnit.unit).X.toSchPseudofunctor)
  inv : TauCeti.SheafOfModules.IsInvertible
    (R := structureSheaf (F.M PUnit.unit).X.toSchPseudofunctor) line
  pull : line ≅ rationalSectionPullbackTarget (F.ev PUnit.unit).left
    (F.hM PUnit.unit).1 F.hP.1 (stackFiniteLocallyFree_toEtale bundle)
  op : Module.End ℚ (DirectSum ℤ (rationalChowGroup (F.M PUnit.unit).X))
  apply : letI := inv
    ∀ d x, op (DirectSum.lof ℚ ℤ (rationalChowGroup (F.M PUnit.unit).X) d x) =
      DirectSum.lof ℚ ℤ (rationalChowGroup (F.M PUnit.unit).X) (d - 1)
        (firstChernChowOperation (F.M PUnit.unit) (F.hM PUnit.unit) line d x)

/-- Divisor and character insertions and the last marked cotangent action on one stage. -/
structure ContactStageOperators {n a b : ℕ} {Y B : TopCat.{0}}
    (F : FiniteBorelDescendantStage PUnit.{1} (n + 1) a b Y B)
    (v w : DirectSum ℕ (Hβ(Y))) where
  d : ℕ
  [smooth : SmoothOfRelativeDimension d F.P.hom]
  [sep : T2Space (ComplexPoint F.P)]
  [countable : SecondCountableTopology (ComplexPoint F.P)]
  divisor : ContactStageLine F d smooth sep countable v
  weight : ContactStageLine F d smooth sep countable w
  cot : SheafOfModules.{1} (structureSheaf (F.M PUnit.unit).X.toSchPseudofunctor)
  inv : TauCeti.SheafOfModules.IsInvertible
    (R := structureSheaf (F.M PUnit.unit).X.toSchPseudofunctor) cot
  mark : letI := inv
    F.psi PUnit.unit (Fin.last n) =
      firstChernChowOperation (F.M PUnit.unit) (F.hM PUnit.unit) cot
  psi : Module.End ℚ (DirectSum ℤ (rationalChowGroup (F.M PUnit.unit).X))
  apply : ∀ d x, psi (DirectSum.lof ℚ ℤ (rationalChowGroup (F.M PUnit.unit).X) d x) =
    DirectSum.lof ℚ ℤ (rationalChowGroup (F.M PUnit.unit).X) (d - 1)
      (F.psi PUnit.unit (Fin.last n) d x)

end HodgeAtoms
