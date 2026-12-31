module

public meta import HodgeAtoms.Blueprint.Attr
public import StacksFrontier.AlgebraicGeometry.Chow.FirstChernClass
public import StacksFrontier.AlgebraicGeometry.Chow.FieldSituation.Base
public import TauCeti.AlgebraicGeometry.LineBundle.Pullback
import TauCeti.AlgebraicGeometry.LineBundle.RationalTrivialization
import HodgeAtoms.Nodes.«def».chow.rational_section_divisor_dimension
import HodgeAtoms.Nodes.«def».chow.stacks_chow_homotopy_bridge

public noncomputable section

open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Chow

namespace HodgeAtoms.Chow

universe u

variable (k : Type u) [Field k] {X : Scheme.{u}} [X.Over (Spec (.of k))]
  [LocallyOfFiniteType (X ↘ Spec (.of k))] (L : X.Modules) [SheafOfModules.isInvertible X L]

/-- The Stacks first Chern rule evaluated with TauCeti's chosen dense-open trivializations. -/
@[blueprint "scheme_chern_rule_by_trivialization"]
def sectionDivisorRule (n : ℤ) :
    Stacks.Chow.FirstChernComponentCycleRule (Stacks.Chow.fieldChowSituation k)
      (X ↘ Spec (.of k)) n := by
  intro W hW hdim
  letI : IsIntegral W.subscheme := hW
  letI : W.subscheme.Over (Spec (.of k)) := ⟨W.subschemeι ≫ X ↘ Spec (.of k)⟩
  letI : LocallyOfFiniteType (W.subscheme ↘ Spec (.of k)) :=
    inferInstanceAs (LocallyOfFiniteType (W.subschemeι ≫ X ↘ Spec (.of k)))
  letI : IsLocallyNoetherian W.subscheme :=
    LocallyOfFiniteType.isLocallyNoetherian (W.subscheme ↘ Spec (.of k))
  let M := (Scheme.Modules.pullback W.subschemeι).obj L
  let t := (TauCeti.SheafOfModules.exists_dense_open_trivialization M).choose_spec
  refine ⟨rationalSectionDivisor M t.2.2.some t.2.1, ?_⟩
  rw [← StacksHomotopyBridge.tauCeti_cycles_eq]
  exact rationalSectionDivisor_mem_cyclesOfDimension k M t.2.2.some t.2.1
    ((StacksHomotopyBridge.tauCeti_generic_dimension (W.subschemeι ≫ X ↘ Spec (.of k))
      (n + 1)).mpr hdim)

end HodgeAtoms.Chow
