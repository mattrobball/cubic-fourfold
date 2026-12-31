module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.NatIso

public section

open CategoryTheory

namespace HodgeAtoms.Cones

/-- Inner unit triangle, second projection, over abstract functors. -/
@[blueprint "pointed_contracting_a1_action_pullback_unit_inner_snd_abstract"]
theorem pullbackUnitInnerSndAbstract
    {C₁ C₃ : Type*} [CategoryTheory.Category C₁] [CategoryTheory.Category C₃]
    {Q : C₁ ⥤ C₃} {m₁ ms ms₁ : C₁ ⥤ C₁}
    (U : 𝟭 C₁ ≅ m₁)
    (Os : ∀ w : C₁, Q.obj ((ms).obj w) ⟶ Q.obj w)
    (O₁ : ∀ w : C₁, Q.obj ((m₁).obj w) ⟶ Q.obj w)
    (Os₁ : ∀ w : C₁, Q.obj ((ms₁).obj w) ⟶ Q.obj w)
    {z : C₁} (c : (ms₁).obj z ⟶ ((m₁ ⋙ ms).obj z))
    (hCO : Q.map c ≫ Os ((m₁).obj z) ≫ O₁ z = Os₁ z)
    (hOverC : Q.map ((ms).map (U.inv.app z)) ≫ Os z =
      Os ((m₁).obj z) ≫ Q.map (U.inv.app z))
    (hQunitInv : Q.map (U.inv.app z) = O₁ z)
    {e : (ms₁).obj z ⟶ (ms).obj z}
    (hEq : Q.map e ≫ Os z = Os₁ z) [IsIso (Os z)] :
    Q.map (c ≫ (ms).map (U.inv.app z)) = Q.map e := by
  apply (cancel_mono (Os z)).mp
  calc Q.map (c ≫ (ms).map (U.inv.app z)) ≫ Os z
      = Q.map c ≫ Q.map ((ms).map (U.inv.app z)) ≫ Os z := by
        simp only [Functor.map_comp, Category.assoc]
    _ = Q.map c ≫ Os ((m₁).obj z) ≫ Q.map (U.inv.app z) := by
        rw [hOverC]
    _ = Q.map c ≫ Os ((m₁).obj z) ≫ O₁ z := by rw [hQunitInv]
    _ = Os₁ z := hCO
    _ = Q.map e ≫ Os z := hEq.symm

end HodgeAtoms.Cones
