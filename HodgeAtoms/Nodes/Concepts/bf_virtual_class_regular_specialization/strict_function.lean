module

public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.strict_kernel
public import HodgeAtoms.Nodes.«def».chow.first_chern_cap_commute.tame_symbol_vanishing

public section

open AlgebraicGeometry CategoryTheory Opposite
open HodgeAtoms.Chow.FirstChernCapCommute

namespace HodgeAtoms.Stack

local notation "Zp[" A ", " f ", " g "]" =>
  Stacks.Chow.pullbackZeroScheme f (Stacks.AlgebraicGeometry.Scheme.unitModule A) g

/-- On a strict component the local defining equation for the other
axis represents its nonzero residue in the component function field. -/
theorem regularSpecialization_strictFunction {Y A : Scheme.{0}}
    [AlgebraicGeometry.IsIntegral Y] [IsLocallyNoetherian Y]
    (i : A ⟶ Y) (y : Y) (e : cycleComponent Y y ⟶ A)
    (he : e ≫ i = cycleComponentι Y y)
    (g : Y.presheaf.obj (op ⊤)) (hg : IsUnit (Y.presheaf.germ ⊤ y trivial g))
    (d : Zp[A, e, i.appTop g].subscheme) :
    let j := Zp[A, e, i.appTop g].subschemeι
    ∃ (t : (cycleComponent Y y).functionFieldˣ)
      (w : (cycleComponent Y y).presheaf.stalk (j d)),
      t.val = cycleComponentFunctionFieldEquiv y (Y.residue y (Y.presheaf.germ ⊤ y trivial g)) ∧
      algebraMap _ (cycleComponent Y y).functionField w = t.val ∧
      RingHom.ker (j.stalkMap d).hom = Ideal.span {w} := by
  intro j
  have := LocallyOfFiniteType.isLocallyNoetherian (cycleComponentι Y y)
  have h := (hg.map (Y.residue y).hom).map (cycleComponentFunctionFieldEquiv y)
  refine ⟨h.unit, _, rfl, ?_, regularSpecialization_strictKernel e (i.appTop g) d⟩
  change _ = cycleComponentFunctionFieldEquiv y (Y.residue y (Y.presheaf.germ ⊤ y trivial g))
  refine ((cycleComponent Y y).algebraMap_germ_eq_germToFunctionField
    (show j d ∈ (⊤ : (cycleComponent Y y).Opens) from trivial) (e.appTop (i.appTop g))).trans ?_
  refine Eq.trans ?_ (cycleComponentFunctionFieldEquiv_residue_germ (show y ∈ (⊤ : Y.Opens) from trivial) g).symm
  have eq : e.appTop (i.appTop g) = (cycleComponentι Y y).appTop g := by
    rw [← he, Scheme.Hom.comp_appTop]
    rfl
  rw [eq]
  rfl

end HodgeAtoms.Stack
