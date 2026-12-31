module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.NatIso

public section

open CategoryTheory

namespace HodgeAtoms.Cones

/-- Outer unit triangle, second projection, over abstract functors. -/
@[blueprint "pointed_contracting_a1_action_pullback_unit_outer_snd_abstract"]
theorem pullbackUnitOuterSndAbstract
    {C₁ C₃ : Type*} [CategoryTheory.Category C₁] [CategoryTheory.Category C₃]
    {Q : C₁ ⥤ C₃} {m₁ ms m₁s : C₁ ⥤ C₁}
    (U : 𝟭 C₁ ≅ m₁)
    (Os : ∀ w : C₁, Q.obj ((ms).obj w) ⟶ Q.obj w)
    (O₁ : ∀ w : C₁, Q.obj ((m₁).obj w) ⟶ Q.obj w)
    (O₁s : ∀ w : C₁, Q.obj ((m₁s).obj w) ⟶ Q.obj w)
    {z : C₁} (c : (m₁s).obj z ⟶ ((ms ⋙ m₁).obj z))
    (hCO : Q.map c ≫ O₁ ((ms).obj z) ≫ Os z = O₁s z)
    (hQunitInv : Q.map (U.inv.app ((ms).obj z)) = O₁ ((ms).obj z))
    {e : (m₁s).obj z ⟶ (ms).obj z}
    (hEq : Q.map e ≫ Os z = O₁s z) [IsIso (Os z)] :
    Q.map (c ≫ U.inv.app ((ms).obj z)) = Q.map e := by
  apply (cancel_mono (Os z)).mp
  calc Q.map (c ≫ U.inv.app ((ms).obj z)) ≫ Os z
      = Q.map c ≫ O₁ ((ms).obj z) ≫ Os z := by
        simp only [Functor.map_comp, Category.assoc, hQunitInv]
    _ = O₁s z := hCO
    _ = Q.map e ≫ Os z := hEq.symm

end HodgeAtoms.Cones
