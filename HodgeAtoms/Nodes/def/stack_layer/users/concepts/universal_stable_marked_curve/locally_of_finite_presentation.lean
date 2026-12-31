module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.concepts.universal_stable_marked_curve
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.prestable_curve_stack.stable_marked_curve_schemes

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- A scheme carrying a universal stable genus-zero marked curve with at least three markings is
locally of finite presentation over the base. -/
@[blueprint "universal_stable_marked_curve_lfp"]
theorem universalStableMarkedCurve_locallyOfFinitePresentation {S : Scheme.{u}} {M : Over S}
    {n : ℕ} (hn : 3 ≤ n) (U : universalStableMarkedCurve M n) :
    LocallyOfFinitePresentation M.hom := by
  obtain ⟨MZ, hMZ, UZ, h⟩ := stableMarkedCurveSchemes.{u} n hn
  obtain ⟨M', hM', U', -⟩ := h S
  obtain ⟨a, ⟨ha⟩, -⟩ := U.existsUnique_classifyingMap M' U'.family
  obtain ⟨b, ⟨hb⟩, -⟩ := U'.existsUnique_classifyingMap M U.family
  let P := stableMapSlicePseudofunctor (𝟙 S) n
  have hab : a ≫ b = 𝟙 M' := by
    refine (U'.existsUnique_classifyingMap M' U'.family).unique ?_ ?_
    · exact ⟨ha ≪≫ (P.map a.op.toLoc).toFunctor.mapIso hb ≪≫
        ((Cat.Hom.toNatIso (P.mapComp b.op.toLoc a.op.toLoc)).app U'.family).symm⟩
    · exact ⟨((Cat.Hom.toNatIso (P.mapId ⟨op M'⟩)).app U'.family).symm⟩
  have hba : b ≫ a = 𝟙 M := by
    refine (U.existsUnique_classifyingMap M U.family).unique ?_ ?_
    · exact ⟨hb ≪≫ (P.map b.op.toLoc).toFunctor.mapIso ha ≪≫
        ((Cat.Hom.toNatIso (P.mapComp a.op.toLoc b.op.toLoc)).app U.family).symm⟩
    · exact ⟨((Cat.Hom.toNatIso (P.mapId ⟨op M⟩)).app U.family).symm⟩
  have : IsIso b.left := ⟨a.left, congrArg CommaMorphism.left hba,
    congrArg CommaMorphism.left hab⟩
  have := hM'
  rw [← Over.w b]
  infer_instance

end HodgeAtoms.Stack
