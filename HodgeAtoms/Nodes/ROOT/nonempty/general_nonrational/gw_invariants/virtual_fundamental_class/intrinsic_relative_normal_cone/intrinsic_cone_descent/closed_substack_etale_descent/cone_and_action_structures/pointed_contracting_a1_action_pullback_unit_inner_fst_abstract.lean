module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.NatIso

public section

open CategoryTheory

namespace HodgeAtoms.Cones

/-- Inner unit triangle, first projection, over abstract functors. -/
@[blueprint "pointed_contracting_a1_action_pullback_unit_inner_fst_abstract"]
theorem pullbackUnitInnerFstAbstract
    {C₁ C₂ : Type*} [CategoryTheory.Category C₁] [CategoryTheory.Category C₂]
    {Fst : C₁ ⥤ C₂} {m₁ ms ms₁ : C₁ ⥤ C₁} {Am₁ Ams Ams₁ : C₂ ⥤ C₂}
    (P₁ : m₁ ⋙ Fst ≅ Fst ⋙ Am₁) (Ps : ms ⋙ Fst ≅ Fst ⋙ Ams)
    (Ps₁ : ms₁ ⋙ Fst ≅ Fst ⋙ Ams₁)
    (U : 𝟭 C₁ ≅ m₁) (AU : 𝟭 C₂ ≅ Am₁) (Aa : Ams₁ ≅ Am₁ ⋙ Ams)
    {z : C₁} {e : (ms₁).obj z ⟶ (ms).obj z}
    {eA : (Ams₁).obj (Fst.obj z) ⟶ (Ams).obj (Fst.obj z)}
    (c : (ms₁).obj z ⟶ ((m₁ ⋙ ms).obj z))
    (hCF : Fst.map c ≫ Ps.hom.app ((m₁).obj z) ≫ Ams.map (P₁.hom.app z) =
      Ps₁.hom.app z ≫ Aa.hom.app (Fst.obj z))
    (hNatPs : Fst.map ((ms).map (U.inv.app z)) ≫ Ps.hom.app z =
      Ps.hom.app ((m₁).obj z) ≫ Ams.map (Fst.map (U.inv.app z)))
    (hFunitInv : Fst.map (U.inv.app z) =
      P₁.hom.app z ≫ AU.inv.app (Fst.obj z))
    (hAinn : Aa.hom.app (Fst.obj z) ≫ Ams.map (AU.inv.app (Fst.obj z)) = eA)
    (hEq : Fst.map e ≫ Ps.hom.app z = Ps₁.hom.app z ≫ eA) :
    Fst.map (c ≫ (ms).map (U.inv.app z)) = Fst.map e := by
  apply (cancel_mono (Ps.hom.app z)).mp
  calc Fst.map (c ≫ (ms).map (U.inv.app z)) ≫ Ps.hom.app z
      = Fst.map c ≫ Fst.map ((ms).map (U.inv.app z)) ≫ Ps.hom.app z := by
        simp only [Functor.map_comp, Category.assoc]
    _ = Fst.map c ≫ Ps.hom.app ((m₁).obj z) ≫
          Ams.map (Fst.map (U.inv.app z)) := by
        rw [hNatPs]
    _ = Fst.map c ≫ Ps.hom.app ((m₁).obj z) ≫
          Ams.map (P₁.hom.app z ≫ AU.inv.app (Fst.obj z)) := by
        rw [hFunitInv]
    _ = Ps₁.hom.app z ≫ Aa.hom.app (Fst.obj z) ≫
          Ams.map (AU.inv.app (Fst.obj z)) := by
        have hCF' := congrArg (· ≫ Ams.map (AU.inv.app (Fst.obj z))) hCF
        simpa only [Functor.map_comp, Category.assoc] using hCF'
    _ = Ps₁.hom.app z ≫ eA := by rw [hAinn]
    _ = Fst.map e ≫ Ps.hom.app z := hEq.symm

end HodgeAtoms.Cones
