module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.NatIso

public section

open CategoryTheory

namespace HodgeAtoms.Cones

/-- Outer unit triangle, first projection, over abstract functors. -/
@[blueprint "pointed_contracting_a1_action_pullback_unit_outer_fst_abstract"]
theorem pullbackUnitOuterFstAbstract
    {C₁ C₂ : Type*} [CategoryTheory.Category C₁] [CategoryTheory.Category C₂]
    {Fst : C₁ ⥤ C₂} {m₁ ms m₁s : C₁ ⥤ C₁} {Am₁ Ams Am₁s : C₂ ⥤ C₂}
    (P₁ : m₁ ⋙ Fst ≅ Fst ⋙ Am₁) (Ps : ms ⋙ Fst ≅ Fst ⋙ Ams)
    (P₁s : m₁s ⋙ Fst ≅ Fst ⋙ Am₁s)
    (U : 𝟭 C₁ ≅ m₁) (AU : 𝟭 C₂ ≅ Am₁) (Aa : Am₁s ≅ Ams ⋙ Am₁)
    {z : C₁}
    {eA : (Am₁s).obj (Fst.obj z) ⟶ (Ams).obj (Fst.obj z)}
    {e : (m₁s).obj z ⟶ (ms).obj z}
    (c : (m₁s).obj z ⟶ ((ms ⋙ m₁).obj z))
    (hCF : Fst.map c ≫ P₁.hom.app ((ms).obj z) ≫ Am₁.map (Ps.hom.app z) =
      P₁s.hom.app z ≫ Aa.hom.app (Fst.obj z))
    (hFunitInv : Fst.map (U.inv.app ((ms).obj z)) =
      P₁.hom.app ((ms).obj z) ≫ AU.inv.app (Fst.obj ((ms).obj z)))
    (hNatInv : AU.inv.app (Fst.obj ((ms).obj z)) ≫ Ps.hom.app z =
      Am₁.map (Ps.hom.app z) ≫ AU.inv.app ((Ams).obj (Fst.obj z)))
    (hAout : Aa.hom.app (Fst.obj z) ≫ AU.inv.app ((Ams).obj (Fst.obj z)) = eA)
    (hEq : Fst.map e ≫ Ps.hom.app z = P₁s.hom.app z ≫ eA) :
    Fst.map (c ≫ U.inv.app ((ms).obj z)) = Fst.map e := by
  apply (cancel_mono (Ps.hom.app z)).mp
  calc Fst.map (c ≫ U.inv.app ((ms).obj z)) ≫ Ps.hom.app z
      = Fst.map c ≫ P₁.hom.app ((ms).obj z) ≫
          AU.inv.app (Fst.obj ((ms).obj z)) ≫ Ps.hom.app z := by
        simp only [Functor.map_comp, Category.assoc, hFunitInv]
    _ = Fst.map c ≫ P₁.hom.app ((ms).obj z) ≫
          Am₁.map (Ps.hom.app z) ≫ AU.inv.app ((Ams).obj (Fst.obj z)) := by
        rw [hNatInv]
    _ = P₁s.hom.app z ≫ Aa.hom.app (Fst.obj z) ≫
          AU.inv.app ((Ams).obj (Fst.obj z)) := by
        have hCF' := congrArg (· ≫ AU.inv.app ((Ams).obj (Fst.obj z))) hCF
        simpa only [Category.assoc] using hCF'
    _ = P₁s.hom.app z ≫ eA := by rw [hAout]
    _ = Fst.map e ≫ Ps.hom.app z := hEq.symm

end HodgeAtoms.Cones
