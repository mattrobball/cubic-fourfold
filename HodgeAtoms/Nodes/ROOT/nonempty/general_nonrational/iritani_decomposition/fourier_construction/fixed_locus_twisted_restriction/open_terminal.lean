module
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.chart_conormal_point.api
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.proper_direct_image_preserves_qcoh.scheme_etale_case_finite_interval_single.open_induction
import Mathlib.CategoryTheory.Limits.Types.Products
public section
open AlgebraicGeometry CategoryTheory CategoryTheory.Sheaf Limits Opposite TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces (AlgSpace)
open TauCeti.SheafOfModules (ringCatSheaf)
open HodgeAtoms.SchemeEtaleZariski MonoidalCategory

namespace HodgeAtoms
open Stack
set_option quotPrecheck false in
local notation "OpenAt" P:arg W:arg =>
  let Y := (schemeStack P).toSchPseudofunctor
  let chart := ((schemeEtaleComparisonFunctor P).obj (Scheme.Etale.mk (𝟙 P))).object
  (zariskiRestrictionSiteFunctor Y P chart.v chart.isEtale).obj W
set_option backward.isDefEq.respectTransparency false

/-- The full open of the identity chart is terminal on the small étale site. -/
theorem bigJFixed_open_terminal (P : Scheme.{0}) : Nonempty (IsTerminal (OpenAt P ⊤)) := by
  exact ⟨openEtaleTopIsTerminal P⟩

/-- Pulling back the sheaf represented by the full open gives at most one section on each test. -/
theorem bigJFixed_open_unique {U P : Scheme.{0}} (i : U ⟶ P) :
    let hP := algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj P)
    let hU := algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj U)
    let g := inducedEtaleRingedToposMorphism (schemeStackMap i) hP hU
    ∀ V : AlgebraicSpaceEtaleObject (schemeStack U).toSchPseudofunctor,
    Subsingleton ((g.geometric.L.obj ((presheafToSheaf
      (etaleTopology (schemeStack P).toSchPseudofunctor) (Type 1)).obj
      (yoneda.obj (OpenAt P ⊤)))).obj.obj (op V)) := by
  intro hP hU g V
  obtain ⟨ht⟩ := bigJFixed_open_terminal P
  let J := etaleTopology (schemeStack P).toSchPseudofunctor
  let K := etaleTopology (schemeStack U).toSchPseudofunctor
  let h₁ := ht.isTerminalObj yoneda
  let h₂ := h₁.isTerminalObj (presheafToSheaf J (Type 1))
  let := g.geometric.preservesFiniteLimits
  let h₃ := h₂.isTerminalObj g.geometric.L
  let h₄ := h₃.isTerminalObj (sheafToPresheaf K (Type 1))
  let h₅ := h₄.isTerminalObj ((evaluation _ (Type 1)).obj (op V))
  let uniq := Types.isTerminalEquivUnique _ h₅
  exact ⟨fun x y => (uniq.uniq x).trans (uniq.uniq y).symm⟩
end HodgeAtoms
