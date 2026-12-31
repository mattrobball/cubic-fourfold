module

public import Mathlib.Algebra.Category.ModuleCat.Sheaf
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Defs
import StacksFrontier.AlgebraicGeometry.Spaces.AffineDerivedEquivalence

public section
open CategoryTheory CategoryTheory.Limits Opposite
open TauCeti.SheafOfModules (ringCatSheaf)
namespace HodgeAtoms

set_option backward.isDefEq.respectTransparency false in
/-- On a ringed site a generator at the terminal object normalizes a
trivialization of a free line. -/
theorem bigJFixed_terminal_frame {C : Type 1} [SmallCategory C] {J : GrothendieckTopology C}
    [J.HasSheafCompose (forget₂ CommRingCat RingCat.{1})]
    (R : Sheaf J CommRingCat.{1}) {V : C} (hV : IsTerminal V)
    (M : SheafOfModules.{1} (ringCatSheaf R)) (b : SheafOfModules.unit (ringCatSheaf R) ≅ M)
    (x : M.val.obj (op V))
    (hx : ∀ y : M.val.obj (op V), ∃ a : (ringCatSheaf R).obj.obj (op V), a • x = y) :
    ∃ e : SheafOfModules.unit (ringCatSheaf R) ≅ M, e.hom.val.app (op V) (1 : R.obj.obj (op V)) = x := by
  let A := R.obj.obj (op V)
  let U := SheafOfModules.unit (ringCatSheaf R)
  let z : A := b.inv.val.app (op V) x
  obtain ⟨a, ha⟩ := hx (b.hom.val.app (op V) (1 : A))
  have haz : (show A from a) * z = 1 := by
    have h := congrArg (b.inv.val.app (op V)) ha
    rw [map_smul] at h
    refine h.trans ?_
    change (b.hom ≫ b.inv).val.app (op V) (1 : A) = _
    rw [b.hom_inv_id]
    rfl
  let e := Stacks.SheafOfModules.unitHomEquivOfIsTerminal hV U
  let m := fun t : A => e.symm t
  have hm (t : A) : (m t).val.app (op V) (1 : A) = t := e.apply_symm_apply t
  have inv (s t : A) (h : s * t = 1) : m s ≫ m t = 𝟙 U := by
    apply e.injective
    change (m t).val.app (op V) ((m s).val.app (op V) (1 : A)) = (1 : A)
    rw [hm]
    let r : (ringCatSheaf R).obj.obj (op V) := s
    have he : (show U.val.obj (op V) from s) = r • (show U.val.obj (op V) from (1 : A)) :=
      (mul_one s).symm
    refine (congrArg ((m t).val.app (op V)) he).trans ?_
    rw [map_smul, hm]
    exact h
  let u : U ≅ U := ⟨m z, m a, inv z a ((mul_comm _ _).trans haz), inv a z haz⟩
  refine ⟨u ≪≫ b, ?_⟩
  change b.hom.val.app (op V) ((m z).val.app (op V) (1 : A)) = x
  rw [hm]
  change (b.inv ≫ b.hom).val.app (op V) x = _
  rw [b.inv_hom_id]
  rfl

end HodgeAtoms
