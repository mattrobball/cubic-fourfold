module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.CategoryTheory.Bicategory.Functor.TwoFiberProduct

public section

open CategoryTheory Bicategory
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

/-- A comparison of both projections gives a commutative cube if the
discrepancy between the two paths descends along the first projection. -/
theorem projection_discrepancy_app {D : Type*} [Category* D]
    {U V M C B : LocallyDiscrete Dᵒᵖ ⥤ᵖ Cat.{0, 1}}
    {π : U ⟶ M} {ρ : U ⟶ C} {p : M ⟶ B} {q : C ⟶ B}
    {π' : V ⟶ M} {ρ' : V ⟶ C} {p' : M ⟶ B} {q' : C ⟶ B}
    {u : V ⟶ U} {r : M ⟶ M} {c : C ⟶ C} {b : B ⟶ B}
    (w : π ≫ p ≅ ρ ≫ q) (w' : π' ≫ p' ≅ ρ' ≫ q')
    (s : u ≫ π ≅ π' ≫ r) (t : u ≫ ρ ≅ ρ' ≫ c)
    (d : c ≫ q ≅ q' ≫ b)
    (desc : ∀ δ : π' ≫ (r ≫ p) ≅ π' ≫ (p' ≫ b),
      ∃ e : r ≫ p ≅ p' ≫ b, whiskerLeftIso π' e = δ) :
    ∃ e : r ≫ p ≅ p' ≫ b, ∀ (T : LocallyDiscrete Dᵒᵖ) (x : V.obj T),
      (p.app T).toFunctor.map ((s.hom.as.app T).toNatTrans.app x) ≫
          (e.hom.as.app T).toNatTrans.app ((π'.app T).toFunctor.obj x) ≫
          (b.app T).toFunctor.map ((w'.hom.as.app T).toNatTrans.app x) =
        (w.hom.as.app T).toNatTrans.app ((u.app T).toFunctor.obj x) ≫
          (q.app T).toFunctor.map ((t.hom.as.app T).toNatTrans.app x) ≫
          (d.hom.as.app T).toNatTrans.app ((ρ'.app T).toFunctor.obj x) := by
  let l := whiskerRightIso s p ≪≫ (α_ π' r p)
  let j := (α_ π' p' b).symm ≪≫ whiskerRightIso w' b
  let a := (α_ u π p) ≪≫ whiskerLeftIso u w ≪≫ (α_ u ρ q).symm ≪≫ whiskerRightIso t q ≪≫
    (α_ ρ' c q) ≪≫ whiskerLeftIso ρ' d ≪≫ (α_ ρ' q' b).symm
  obtain ⟨e, he⟩ := desc (l.symm ≪≫ a ≪≫ j.symm)
  have h : l ≪≫ whiskerLeftIso π' e ≪≫ j = a := by
    rw [he]
    ext
    simp
  refine ⟨e, fun T x => ?_⟩
  have hh := congrArg (fun f => (f.hom.as.app T).toNatTrans.app x) h
  change ((p.app T).toFunctor.map ((s.hom.as.app T).toNatTrans.app x) ≫ 𝟙 _) ≫
      (e.hom.as.app T).toNatTrans.app ((π'.app T).toFunctor.obj x) ≫ 𝟙 _ ≫
      (b.app T).toFunctor.map ((w'.hom.as.app T).toNatTrans.app x) =
    𝟙 _ ≫ (w.hom.as.app T).toNatTrans.app ((u.app T).toFunctor.obj x) ≫ 𝟙 _ ≫
      (q.app T).toFunctor.map ((t.hom.as.app T).toNatTrans.app x) ≫ 𝟙 _ ≫
      (d.hom.as.app T).toNatTrans.app ((ρ'.app T).toFunctor.obj x) ≫ 𝟙 _ at hh
  simp only [Category.id_comp, Category.comp_id] at hh
  erw [Category.id_comp, Category.comp_id] at hh
  exact hh

end HodgeAtoms.Stack
