module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Sites.Abelian
public import TauCeti.Algebra.Homology.DerivedCategory.ExactFunctor
public import Mathlib.Algebra.Homology.ShortComplex.Ab
import Mathlib.CategoryTheory.Sites.Limits

public section

open CategoryTheory Limits Opposite

namespace HodgeAtoms

universe w

set_option backward.isDefEq.respectTransparency false in
/-- Transport an obstruction through the exact forgetful functor and the two
chosen complex representatives. Monicity makes the lift on cohomology global. -/
theorem derivedRepresentative_obstruction_sections
    {A C : Type*} [Category* A] [Abelian A] [Category* C] {J : GrothendieckTopology C}
    [HasSheafify J AddCommGrpCat.{w}]
    [HasDerivedCategory A] [HasDerivedCategory (Sheaf J AddCommGrpCat.{w})]
    (F : A ⥤ Sheaf J AddCommGrpCat.{w}) [F.Additive]
    [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    {X Y : DerivedCategory A} (f : X ⟶ Y) (n : ℤ) {Z : A}
    (g : (DerivedCategory.homologyFunctor A n).obj Y ⟶ Z)
    (w₀ : (DerivedCategory.homologyFunctor A n).map f ≫ g = 0)
    (hex : (ShortComplex.mk ((DerivedCategory.homologyFunctor A n).map f) g w₀).Exact)
    (hm : Mono ((DerivedCategory.homologyFunctor _ n).map (F.mapDerivedCategory.map f))) :
    let Q := DerivedCategory.Q (C := Sheaf J AddCommGrpCat.{w})
    let H := DerivedCategory.homologyFunctor (Sheaf J AddCommGrpCat.{w}) n
    let x := Q.objObjPreimageIso (F.mapDerivedCategory.obj X)
    let y := Q.objObjPreimageIso (F.mapDerivedCategory.obj Y)
    let d := H.map (x.hom ≫ F.mapDerivedCategory.map f ≫ y.inv)
    let o := H.map y.hom ≫ (F.mapDerivedCategoryCompHomologyFunctorIso n).hom.app Y ≫ F.map g
    ∀ (U : C) (z : (H.obj (Q.obj (Q.objPreimage (F.mapDerivedCategory.obj Y)))).obj.obj (op U)),
      o.hom.app (op U) z = 0 ↔ ∃ a, d.hom.app (op U) a = z := by
  intro Q H x y d o
  let e := F.mapDerivedCategoryCompHomologyFunctorIso n
  let a := H.mapIso x ≪≫ e.app X
  let b := H.mapIso y ≪≫ e.app Y
  have hd : d ≫ b.hom = a.hom ≫ F.map ((DerivedCategory.homologyFunctor A n).map f) := by
    have hn : H.map (F.mapDerivedCategory.map f) ≫ e.hom.app Y =
        e.hom.app X ≫ F.map ((DerivedCategory.homologyFunctor A n).map f) := e.hom.naturality f
    simp only [d, a, b, Iso.trans_hom, Functor.mapIso_hom, Iso.app_hom, Functor.map_comp,
      Category.assoc, Iso.inv_hom_id_map_assoc, hn]
  have ho : o = b.hom ≫ F.map g := (Category.assoc _ _ _).symm
  have hw : d ≫ o = 0 := by
    rw [ho, ← Category.assoc, hd, Category.assoc, ← Functor.map_comp, w₀, F.map_zero, comp_zero]
  let S := ShortComplex.mk d o hw
  have he : S.Exact := by
    refine (ShortComplex.exact_iff_of_iso (S₁ := S)
      (S₂ := (ShortComplex.mk ((DerivedCategory.homologyFunctor A n).map f) g w₀).map F) ?_).2 (hex.map F)
    exact ShortComplex.isoMk a b (Iso.refl _)
      hd.symm (by change b.hom ≫ F.map g = o ≫ 𝟙 _; rw [Category.comp_id, ho])
  have hmono : Mono S.f := by
    change Mono d
    dsimp only [d]
    rw [Functor.map_comp, Functor.map_comp]
    infer_instance
  intro U z
  let Γ := (sheafSections J AddCommGrpCat.{w}).obj (op U)
  have hadd : Γ.Additive := ⟨rfl⟩
  have hlim : PreservesLimitsOfShape WalkingParallelPair Γ := by
    change PreservesLimitsOfShape WalkingParallelPair
      (sheafToPresheaf J AddCommGrpCat.{w} ⋙ (CategoryTheory.evaluation _ _).obj (op U))
    infer_instance
  have ht := he.map_of_mono_of_preservesKernel Γ hmono inferInstance
  constructor
  · exact fun hz => (S.map Γ).ab_exact_iff.mp ht z hz
  · rintro ⟨u, rfl⟩
    exact congrArg (fun l : (S.map Γ).X₁ ⟶ (S.map Γ).X₃ => l u) (S.map Γ).zero

end HodgeAtoms
