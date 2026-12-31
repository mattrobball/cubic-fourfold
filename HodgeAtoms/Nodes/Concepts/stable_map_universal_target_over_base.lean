module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.stable_map_relative_pot_on_slice
import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.is_virtual_fundamental_class
import Mathlib.CategoryTheory.Category.ReflQuiv

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Opposite HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms

universe u

variable {Y S : Scheme.{u}} (y : Y ⟶ S) [Smooth y] (d : ℤ) (M : StackOver S)
variable {B C U : StackInGroupoids.{u}} (g : StackInGroupoids.Hom M.X B)
variable (q : StackInGroupoids.Hom C B) (π : StackInGroupoids.Hom U M.X)
variable (ρ : StackInGroupoids.Hom U C)
variable (e : @Iso _ (Pseudofunctor.StrongTrans.homCategory (F := U.toSchPseudofunctor)
  (G := B.toSchPseudofunctor)) (π.vcomp g) (ρ.vcomp q))
variable {lift : StackInGroupoids.Hom C (schemeStack S) →
  StackInGroupoids.Hom U (schemeStack Y) → Prop}
variable (D : StableMapRelativePOTData y d M g q π ρ e lift)

/-- Both routes to the ground scheme use the very same universal map and
prestable comparison as the relative obstruction theory. -/
@[blueprint "stable_map_universal_target_over_base"]
theorem stableMapUniversalTargetOverBase :
    D.F.vcomp (schemeStackMap y) = π.vcomp M.toBase := by
  obtain ⟨hc⟩ := D.valid.2.1
  obtain ⟨hm⟩ := D.valid.2.2.1
  apply strongTrans_eq_of_pt (P := yoneda.obj S)
  intro V x
  let v : LocallyDiscrete Scheme.{u}ᵒᵖ := ⟨op V⟩
  exact (Discrete.eq_of_hom ((D.eF.hom.as.app v).toNatTrans.app x)).trans
    ((Discrete.eq_of_hom ((hc.inv.as.app v).toNatTrans.app ((ρ.app v).toFunctor.obj x))).trans
      ((Discrete.eq_of_hom ((D.b.app v).toFunctor.map ((e.inv.as.app v).toNatTrans.app x))).trans
        (Discrete.eq_of_hom ((hm.hom.as.app v).toNatTrans.app ((π.app v).toFunctor.obj x)))))

end HodgeAtoms
