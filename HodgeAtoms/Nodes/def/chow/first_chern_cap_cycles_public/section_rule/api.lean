module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.first_chern_cap_cycles_public.section_rule
import all HodgeAtoms.Nodes.«def».chow.first_chern_cap_cycles_public.section_rule
public import HodgeAtoms.Nodes.«def».chow.rational_section_divisor_public.rationalSectionDivisor
public import TauCeti.AlgebraicGeometry.LineBundle.RationalTrivialization

public section

open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Chow

universe u

/-- The cycle underlying the component rule is the chosen section divisor. -/
@[blueprint "scheme_chern_rule_by_trivialization_component"]
theorem sectionDivisorRule_apply (k : Type u) [Field k] {X : Scheme.{u}}
    [X.Over (Spec (.of k))] [LocallyOfFiniteType (X ↘ Spec (.of k))]
    (L : X.Modules) [SheafOfModules.isInvertible X L] (n : ℤ)
    (W : X.IdealSheafData) (hW : IsIntegral W.subscheme)
    (hdim : Stacks.Chow.schemeDeltaDimension (Stacks.Chow.fieldChowSituation k)
      (W.subschemeι ≫ X ↘ Spec (.of k)) = ((n + 1 : ℤ) : EInt)) :
    letI : IsLocallyNoetherian W.subscheme :=
      LocallyOfFiniteType.isLocallyNoetherian (W.subschemeι ≫ X ↘ Spec (.of k))
    let M := (Scheme.Modules.pullback W.subschemeι).obj L
    let t := (TauCeti.SheafOfModules.exists_dense_open_trivialization M).choose_spec
    (sectionDivisorRule k L n W hW hdim).val =
      rationalSectionDivisor M t.2.2.some t.2.1 := by
  rfl

end HodgeAtoms.Chow
