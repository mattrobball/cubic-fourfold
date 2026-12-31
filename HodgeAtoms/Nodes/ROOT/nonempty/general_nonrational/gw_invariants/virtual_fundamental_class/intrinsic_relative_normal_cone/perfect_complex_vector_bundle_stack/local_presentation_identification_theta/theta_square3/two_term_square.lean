module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.cochain_double_functor_map_complex
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.dual_evaluation.complex_square
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.dual_evaluation.complex_square.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.local_presentation_identification_theta.theta_gamma_natural.cochain_double_map_f

public section

open CategoryTheory CategoryTheory.Limits
open HomologicalComplex

namespace HodgeAtoms

/-- The inverse of an isomorphism written as a composite of two isomorphisms. -/
theorem eq_map_hom_comp_inv {𝒞 𝒟 : Type*} [Category* 𝒞] [Category* 𝒟] (F : 𝒞 ⥤ 𝒟) {A B : 𝒞}
    (i : A ≅ B) {X : 𝒟} (j : X ≅ F.obj B) {p : X ⟶ F.obj A} {q : F.obj A ⟶ X}
    (hp : p = j.hom ≫ F.map i.inv) (hq : p ≫ q = 𝟙 X) : q = F.map i.hom ≫ j.inv := by
  subst hp
  have h : F.map i.hom ≫ j.inv ≫ (j.hom ≫ F.map i.inv) ≫ q = F.map i.hom ≫ j.inv := by
    rw [hq, Category.comp_id]
  rw [← h, Category.assoc, Iso.inv_hom_id_assoc, ← F.map_comp_assoc, Iso.hom_inv_id, F.map_id,
    Category.id_comp]

/-- The components of the inverse comparison between the image of a two-term complex and the
two-term complex of the image. -/
theorem cochainDoubleFunctorMapComplexIso_inv_f
    {C D : Type*} [Category* C] [Category* D] [HasZeroMorphisms C] [HasZeroMorphisms D]
    [HasZeroObject C] [HasZeroObject D] (F : C ⥤ D) [F.PreservesZeroMorphisms] (n : ℤ)
    (a : Arrow C) :
    let h : (ComplexShape.up ℤ).Rel n (n + 1) := rfl
    let hn : n ≠ n + 1 := by omega
    ((cochainDoubleFunctorMapComplexIso F n).inv.app a).f n =
        F.map (doubleXIso₀ a.hom h).hom ≫ (doubleXIso₀ (F.map a.hom) h).inv ∧
      ((cochainDoubleFunctorMapComplexIso F n).inv.app a).f (n + 1) =
        F.map (doubleXIso₁ a.hom h hn).hom ≫ (doubleXIso₁ (F.map a.hom) h hn).inv := by
  intro h hn
  have e := Iso.hom_inv_id_app (cochainDoubleFunctorMapComplexIso F n) a
  exact ⟨eq_map_hom_comp_inv F _ _ (cochainDoubleFunctorMapComplexIso_spec F n a).1
      (HomologicalComplex.congr_hom e n),
    eq_map_hom_comp_inv F _ _ (cochainDoubleFunctorMapComplexIso_spec F n a).2
      (HomologicalComplex.congr_hom e (n + 1))⟩

/-- One degree of the comparison of two-term complexes around a square. -/
theorem cochainDouble_square_degree {A A' B B' : Type*} [Category* A] [Category* A']
    [Category* B] [Category* B'] {s : A ⥤ A'} {v' : A' ⥤ B'} {v : A ⥤ B} {G : B ⥤ B'}
    (τ : s ⋙ v' ⟶ v ⋙ G) {a₀ Xa : A} (i : Xa ≅ a₀) {a₁ Xa' : A'} (i' : Xa' ≅ a₁) {Xs : A'}
    (is : Xs ≅ s.obj a₀) {Xv : B} (iv : Xv ≅ v.obj a₀) {b₀ Xb : B} (ib : Xb ≅ b₀)
    {b₁ Xb' : B'} (ib' : Xb' ≅ b₁) {XG : B'} (iG : XG ≅ G.obj b₀) {Xv' : B'}
    (j : Xv' ≅ v'.obj a₁) {β₀ : a₁ ⟶ s.obj a₀} {c₀ : v.obj a₀ ⟶ b₀} {c₁ : v'.obj a₁ ⟶ b₁}
    {βF : b₁ ⟶ G.obj b₀} (h : v'.map β₀ ≫ τ.app a₀ ≫ G.map c₀ = c₁ ≫ βF) :
    (j.hom ≫ v'.map i'.inv) ≫ v'.map ((i'.hom ≫ β₀ ≫ is.inv) ≫ is.hom ≫ s.map i.inv) ≫
        τ.app Xa ≫ G.map ((v.map i.hom ≫ iv.inv) ≫ iv.hom ≫ c₀ ≫ ib.inv) =
      (j.hom ≫ c₁ ≫ ib'.inv) ≫ (ib'.hom ≫ βF ≫ iG.inv) ≫ iG.hom ≫ G.map ib.inv := by
  have nat : v'.map (s.map i.inv) ≫ τ.app Xa = τ.app a₀ ≫ G.map (v.map i.inv) :=
    τ.naturality i.inv
  have e1 : v'.map i'.inv ≫ v'.map (i'.hom ≫ β₀ ≫ s.map i.inv) =
      v'.map β₀ ≫ v'.map (s.map i.inv) := by
    rw [← v'.map_comp, ← v'.map_comp, Iso.inv_hom_id_assoc]
  have e2 : G.map (v.map i.inv) ≫ G.map (v.map i.hom ≫ c₀ ≫ ib.inv) =
      G.map c₀ ≫ G.map ib.inv := by
    rw [← G.map_comp, ← G.map_comp, ← v.map_comp_assoc, Iso.inv_hom_id, v.map_id, Category.id_comp]
  simp only [Category.assoc, Iso.inv_hom_id_assoc]
  rw [reassoc_of% e1, reassoc_of% nat, e2, reassoc_of% h]

/-- The comparison of two-term complexes around a square of functors is the image of the
comparison of arrows. -/
theorem cochainDouble_square {A A' B B' : Type*} [Category* A] [Category* A']
    [Category* B] [Category* B'] [Preadditive A] [Preadditive A'] [Preadditive B] [Preadditive B']
    [HasZeroObject A] [HasZeroObject A'] [HasZeroObject B] [HasZeroObject B']
    {s : A ⥤ A'} {v' : A' ⥤ B'} {v : A ⥤ B} {G : B ⥤ B'} [s.Additive] [v'.Additive]
    [v.Additive] [G.Additive] (τ : s ⋙ v' ⟶ v ⋙ G) (n : ℤ) {a : Arrow A} {a' : Arrow A'}
    {b : Arrow B} {b' : Arrow B'} (β : a' ⟶ s.mapArrow.obj a) (c : v.mapArrow.obj a ⟶ b)
    (c' : v'.mapArrow.obj a' ⟶ b') (βF : b' ⟶ G.mapArrow.obj b)
    (hl : v'.map β.left ≫ τ.app a.left ≫ G.map c.left = c'.left ≫ βF.left)
    (hr : v'.map β.right ≫ τ.app a.right ≫ G.map c.right = c'.right ≫ βF.right) :
    (v'.mapHomologicalComplex (ComplexShape.up ℤ)).map ((cochainDoubleFunctor A' n).map β ≫
          (cochainDoubleFunctorMapComplexIso s n).hom.app a) ≫
        (mapCochainSquare τ).app ((cochainDoubleFunctor A n).obj a) ≫
        (G.mapHomologicalComplex (ComplexShape.up ℤ)).map
          ((cochainDoubleFunctorMapComplexIso v n).inv.app a ≫ (cochainDoubleFunctor B n).map c) =
      ((cochainDoubleFunctorMapComplexIso v' n).inv.app a' ≫ (cochainDoubleFunctor B' n).map c') ≫
        (cochainDoubleFunctor B' n).map βF ≫
          (cochainDoubleFunctorMapComplexIso G n).hom.app b := by
  let h : (ComplexShape.up ℤ).Rel n (n + 1) := rfl
  let hn : n ≠ n + 1 := by omega
  rw [← cancel_epi ((cochainDoubleFunctorMapComplexIso v' n).hom.app a'), Category.assoc,
    Iso.hom_inv_id_app_assoc]
  apply HomologicalComplex.from_double_hom_ext (hi₀₁ := h)
  · simp only [HomologicalComplex.comp_f, Functor.mapHomologicalComplex_map_f,
      mapCochainSquare_app_f, (cochainDoubleFunctorMapComplexIso_spec v' n a').1,
      (cochainDoubleFunctorMapComplexIso_spec s n a).1,
      (cochainDoubleFunctorMapComplexIso_spec G n b).1,
      (cochainDoubleFunctorMapComplexIso_inv_f v n a).1, cochainDoubleFunctor_map_f0]
    exact cochainDouble_square_degree τ (doubleXIso₀ a.hom h) (doubleXIso₀ a'.hom h)
      (doubleXIso₀ (s.map a.hom) h) (doubleXIso₀ (v.map a.hom) h) (doubleXIso₀ b.hom h)
      (doubleXIso₀ b'.hom h) (doubleXIso₀ (G.map b.hom) h) (doubleXIso₀ (v'.map a'.hom) h) hl
  · simp only [HomologicalComplex.comp_f, Functor.mapHomologicalComplex_map_f,
      mapCochainSquare_app_f, (cochainDoubleFunctorMapComplexIso_spec v' n a').2,
      (cochainDoubleFunctorMapComplexIso_spec s n a).2,
      (cochainDoubleFunctorMapComplexIso_spec G n b).2,
      (cochainDoubleFunctorMapComplexIso_inv_f v n a).2, cochainDoubleFunctor_map_f1]
    exact cochainDouble_square_degree τ (doubleXIso₁ a.hom h hn) (doubleXIso₁ a'.hom h hn)
      (doubleXIso₁ (s.map a.hom) h hn) (doubleXIso₁ (v.map a.hom) h hn) (doubleXIso₁ b.hom h hn)
      (doubleXIso₁ b'.hom h hn) (doubleXIso₁ (G.map b.hom) h hn) (doubleXIso₁ (v'.map a'.hom) h hn)
      hr

end HodgeAtoms
