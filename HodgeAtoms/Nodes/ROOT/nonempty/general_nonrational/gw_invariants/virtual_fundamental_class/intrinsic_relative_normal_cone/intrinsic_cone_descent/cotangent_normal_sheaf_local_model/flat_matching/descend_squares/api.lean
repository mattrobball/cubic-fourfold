module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.picard_roof_public.isConormalTransitivityComparison
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.picard_roof_public.isConormalTransitivityComparison
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.picard_roof_public.isTwoTermConormalTriangleWith

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.picard_roof_public.isTwoTermConormalTriangleWith.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.flat_matching.transport_double
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.flat_matching.descend_ambient
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.flat_matching.descend_immersion
public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated

namespace HodgeAtoms.Stack

universe w

open HomologicalComplex
open DerivedCategory (Q)

/-- Descent of both normalized squares identifies the specified map with
a comparison of the cotangent and conormal triangles. -/
theorem isConormalTransitivityComparison_of_descent
    {E B : Type*} [Category* E] [Category* B] [Abelian E] [Abelian B]
    [HasDerivedCategory.{w} E] [HasDerivedCategory.{w} B]
    (F : E ⥤ B) [F.Additive] (L : DerivedCategory E ⥤ DerivedCategory B)
    (R : DerivedCategory B ⥤ DerivedCategory E) (adj : L ⊣ R)
    (α : Q ⋙ L ⟶ F.mapHomologicalComplex (ComplexShape.up ℤ) ⋙ Q)
    {M G : E} (d : M ⟶ G)
    {P U I : DerivedCategory E} {Y : DerivedCategory B}
    (r : U ⟶ R.obj Y) (a : P ⟶ U) (b : U ⟶ I)
    (smooth : P ≅ (DerivedCategory.singleFunctor E 0).obj G)
    (closed : (DerivedCategory.TStructure.t.truncGE (-1)).obj I ≅
      ((DerivedCategory.singleFunctor E 0).obj M)⟦(1 : ℤ)⟧) :
    let h : (ComplexShape.up ℤ).Rel (-1) 0 := rfl
    let K := (cochainDoubleFunctor E (-1)).obj (Arrow.mk d)
    let K' := (cochainDoubleFunctor B (-1)).obj (Arrow.mk (F.map d))
    let t := α.app K ≫ Q.map ((cochainDoubleFunctor_mapComplex F (-1)).choose.inv.app (Arrow.mk d))
    let s := derivedSingleCochainComparison F L α (-1) M
    let n := (DerivedCategory.TStructure.t.truncGEπ (-1)).app I ≫ closed.hom
    let shift := ((DerivedCategory.singleFunctors E).shiftIso 1 (-1) 0 (by simp)).app M
    ∀ (c : R.obj Y ⟶ Q.obj K) (c' : Y ⟶ Q.obj K')
      (a' : L.obj P ⟶ Y) (b₀ : R.obj Y ⟶ (DerivedCategory.singleFunctor E (-1)).obj M)
      (b' : Y ⟶ (DerivedCategory.singleFunctor B (-1)).obj (F.obj M)),
      IsIso (adj.unit.app (Q.obj K)) → IsIso t →
      IsIso (adj.unit.app ((DerivedCategory.singleFunctor E (-1)).obj M)) → IsIso s →
      adj.counit.app Y ≫ c' = L.map c ≫ t →
      a ≫ r = adj.homEquiv P Y a' →
      b ≫ n ≫ shift.hom = r ≫ b₀ →
      L.map b₀ ≫ s = adj.counit.app Y ≫ b' →
      (∀ (i' : (CochainComplex.singleFunctor B 0).obj (F.obj G) ⟶ K')
         (p' : K' ⟶ (CochainComplex.singleFunctor B (-1)).obj (F.obj M)),
        i'.f 0 = (singleObjXSelf (ComplexShape.up ℤ) 0 (F.obj G)).hom ≫
          (doubleXIso₁ (F.map d) h (by decide)).inv →
        p'.f (-1) = (doubleXIso₀ (F.map d) h).hom ≫
          (singleObjXSelf (ComplexShape.up ℤ) (-1) (F.obj M)).inv →
        a' ≫ c' = L.map smooth.hom ≫ derivedSingleCochainComparison F L α 0 G ≫ Q.map i' ∧
        c' ≫ Q.map p' = b') →
      Triangle.mk a b (n ≫ ((DerivedCategory.singleFunctor E 0).map d)⟦(1 : ℤ)⟧' ≫
        smooth.inv⟦(1 : ℤ)⟧') ∈ distTriang (DerivedCategory E) →
      isConormalTransitivityComparison d (Iso.refl _) a b smooth closed (r ≫ c) := by
  intro h K K' t s n shift c c' a' b₀ b' hu ht hm hs hc ha hb hb₀ hsq hd
  obtain ⟨i₀, p₀, htri⟩ := exists_isTwoTermConormalTriangleWith d
  obtain ⟨_, _, _, ⟨i', hi', _⟩, ⟨p', hp', _⟩, _⟩ := exists_isTwoTermConormalTriangleWith (F.map d)
  obtain ⟨i, hi, hi₀⟩ := htri.2.1
  obtain ⟨p, hp, hp₀⟩ := htri.2.2.1
  obtain ⟨hit, hpt⟩ := conormalDouble_derivedTransport F L α d i i' p p' hi hi' hp hp'
  obtain ⟨hs₁, hs₂⟩ := hsq i' p' hi' hp'
  have h₁ := conormalAmbient_descend adj r c c' t (derivedSingleCochainComparison F L α 0 G)
    a a' smooth.hom (Q.map i) (Q.map i') hu ht hc ha hit hs₁
  have h₂ := conormalImmersion_descend adj r c c' t s (b ≫ n ≫ shift.hom) b₀ b'
    (Q.map p) (Q.map p') hm hs hc hb hb₀ (hpt.trans (Category.assoc _ _ _).symm) hs₂
  refine ⟨Triangle.mk i₀ p₀ (((DerivedCategory.singleFunctor E 0).map d)⟦(1 : ℤ)⟧'),
    ?_, rfl, rfl, rfl, htri, ?_, ?_⟩
  · simpa only [n, Category.assoc] using hd
  · have ei : i₀ = Q.map i := by
      change i₀ = 𝟙 _ ≫ 𝟙 _ ≫ Q.map i ≫ 𝟙 _ at hi₀
      simpa only [Category.id_comp, Category.comp_id] using hi₀
    simpa only [Triangle.mk_mor₁, Iso.refl_inv, Category.id_comp, eqToHom_refl,
      Category.comp_id, ei] using h₁
  · have ep : p₀ = Q.map p ≫ shift.inv := by
      change p₀ = 𝟙 _ ≫ Q.map p ≫ (𝟙 _ ≫ shift.inv) ≫ 𝟙 _ at hp₀
      simpa only [Category.id_comp, Category.comp_id] using hp₀
    have h₃ : b ≫ n = r ≫ c ≫ Q.map p ≫ shift.inv := by
      rw [← Category.assoc c, ← Category.assoc r, Iso.eq_comp_inv]
      simpa only [Category.assoc] using h₂
    simpa only [Triangle.mk_mor₂, Iso.refl_inv, eqToHom_refl, Category.comp_id,
      Category.id_comp, ep, n, Category.assoc] using h₃

end HodgeAtoms.Stack
