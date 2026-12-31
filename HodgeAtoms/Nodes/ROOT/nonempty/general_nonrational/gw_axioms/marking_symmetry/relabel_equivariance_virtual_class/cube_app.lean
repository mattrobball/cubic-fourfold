module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.CategoryTheory.Bicategory.Functor.TwoFiberProduct

public section

open CategoryTheory Bicategory
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

/-- Evaluate the relabeling cube at a point, removing the associators of functors. -/
theorem relabelCube_app {D : Type*} [Category* D]
    {U M C B : LocallyDiscrete Dᵒᵖ ⥤ᵖ Cat.{0, 1}}
    {π : U ⟶ M} {ρ : U ⟶ C} {p : M ⟶ B} {q : C ⟶ B}
    {u : U ⟶ U} {r : M ⟶ M} {c : C ⟶ C} {b : B ⟶ B}
    (w : π ≫ p ≅ ρ ≫ q) (s : u ≫ π ≅ π ≫ r) (t : u ≫ ρ ≅ ρ ≫ c)
    (e : r ≫ p ≅ p ≫ b) (d : c ≫ q ≅ q ≫ b)
    (h : (α_ u π p) ≪≫ whiskerLeftIso u w ≪≫ (α_ u ρ q).symm ≪≫ whiskerRightIso t q ≪≫
        (α_ ρ c q) ≪≫ whiskerLeftIso ρ d ≪≫ (α_ ρ q b).symm =
      whiskerRightIso s p ≪≫ (α_ π r p) ≪≫ whiskerLeftIso π e ≪≫ (α_ π p b).symm ≪≫
        whiskerRightIso w b)
    (T : LocallyDiscrete Dᵒᵖ) (x : U.obj T) :
    (p.app T).toFunctor.map ((s.hom.as.app T).toNatTrans.app x) ≫
        (e.hom.as.app T).toNatTrans.app ((π.app T).toFunctor.obj x) ≫
        (b.app T).toFunctor.map ((w.hom.as.app T).toNatTrans.app x) =
      (w.hom.as.app T).toNatTrans.app ((u.app T).toFunctor.obj x) ≫
        (q.app T).toFunctor.map ((t.hom.as.app T).toNatTrans.app x) ≫
        (d.hom.as.app T).toNatTrans.app ((ρ.app T).toFunctor.obj x) := by
  have he := congrArg (fun a => (a.hom.as.app T).toNatTrans.app x) h.symm
  change (p.app T).toFunctor.map ((s.hom.as.app T).toNatTrans.app x) ≫ 𝟙 _ ≫
      (e.hom.as.app T).toNatTrans.app ((π.app T).toFunctor.obj x) ≫ 𝟙 _ ≫
      (b.app T).toFunctor.map ((w.hom.as.app T).toNatTrans.app x) =
    𝟙 _ ≫ (w.hom.as.app T).toNatTrans.app ((u.app T).toFunctor.obj x) ≫ 𝟙 _ ≫
      (q.app T).toFunctor.map ((t.hom.as.app T).toNatTrans.app x) ≫ 𝟙 _ ≫
      (d.hom.as.app T).toNatTrans.app ((ρ.app T).toFunctor.obj x) ≫ 𝟙 _ at he
  simp only [Category.id_comp] at he
  erw [Category.id_comp, Category.comp_id] at he
  exact he

end HodgeAtoms.Stack
