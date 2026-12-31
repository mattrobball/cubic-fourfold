module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.local_presentation_identification_theta.theta_square3.two_term_square
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.local_presentation_identification_theta.theta_gamma_natural.cochain_double_map_f
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.siteCone
public noncomputable section
namespace HodgeAtoms.Stack.CotangentLocal
open CategoryTheory CategoryTheory.Limits CochainComplex CochainComplex.mappingCone HomologicalComplex
set_option backward.isDefEq.respectTransparency false in
/-- A square of pulled-back resolutions induces the comparison between
the two-term conormal maps when the lifted generators agree. -/
theorem conormalCone_siteDouble {A B : Type*} [Category* A] [Category* B] [Abelian A] [Abelian B]
    {F : A ⥤ B} {R : B ⥤ A} [F.Additive] [R.Additive] (adj : F ⊣ R)
    {D E : Type*} [Category* D] [Category* E]
    (Q : CochainComplex A ℤ ⥤ D) (Q' : CochainComplex B ℤ ⥤ E) (L : D ⥤ E)
    (τ : Q ⋙ L ⟶ F.mapHomologicalComplex (ComplexShape.up ℤ) ⋙ Q')
    {M G : A} {M' G' : B} (d : M ⟶ G) (d' : M' ⟶ G')
    (k : F.mapArrow.obj (Arrow.mk d) ⟶ Arrow.mk d')
    {X Y : CochainComplex A ℤ} {X' Y' : CochainComplex B ℤ} :
    let P := F.mapHomologicalComplex (ComplexShape.up ℤ)
    let S := CochainComplex.singleFunctor A 0
    let S' := CochainComplex.singleFunctor B 0
    let T := cochainDoubleFunctor A (-1)
    let T' := cochainDoubleFunctor B (-1)
    let h : (ComplexShape.up ℤ).Rel (-1) 0 := rfl
    ∀ (p : X ⟶ S.obj G) (u : X ⟶ Y) (p' : X' ⟶ S'.obj G') (u' : X' ⟶ Y')
      (x : P.obj X ⟶ X') (y : P.obj Y ⟶ Y') (g : P.obj (S.obj G) ⟶ S'.obj G'),
    P.map p ≫ g = x ≫ p' → P.map u ≫ y = x ≫ u' →
    F.map (singleObjXSelf (ComplexShape.up ℤ) 0 G).inv ≫ g.f 0 =
      k.right ≫ (singleObjXSelf (ComplexShape.up ℤ) 0 G').inv →
    let f := biprod.lift p u
    let f' := biprod.lift p' u'
    let π := (mappingCone f).πTruncGE (-1)
    let π' := (mappingCone f').πTruncGE (-1)
    ∀ (j : T.obj (Arrow.mk d) ⟶ (mappingCone f).truncGE (-1))
      (j' : T'.obj (Arrow.mk d') ⟶ (mappingCone f').truncGE (-1))
      (c : Q.obj Y ⟶ Q.obj (T.obj (Arrow.mk d))) (c' : Q'.obj Y' ⟶ Q'.obj (T'.obj (Arrow.mk d'))),
    IsIso (Q'.map j') →
    c ≫ Q.map j = Q.map (biprod.inr ≫ inr f) ≫ Q.map π →
    c' ≫ Q'.map j' = Q'.map (biprod.inr ≫ inr f') ≫ Q'.map π' →
    (doubleXIso₁ d h (by decide)).inv ≫ j.f 0 =
      (singleObjXSelf (ComplexShape.up ℤ) 0 G).inv ≫
        (biprod.inl : S.obj G ⟶ S.obj G ⊞ Y).f 0 ≫ (inr f).f 0 ≫ π.f 0 →
    (doubleXIso₁ d' h (by decide)).inv ≫ j'.f 0 =
      (singleObjXSelf (ComplexShape.up ℤ) 0 G').inv ≫
        (biprod.inl : S'.obj G' ⟶ S'.obj G' ⊞ Y').f 0 ≫ (inr f').f 0 ≫ π'.f 0 →
    (∀ t : F.obj (((mappingCone f).truncGE (-1)).X (-1)) ⟶ ((mappingCone f').truncGE (-1)).X (-1),
      F.map ((inl f).v 0 (-1) rfl ≫ π.f (-1)) ≫ t = x.f 0 ≫ (inl f').v 0 (-1) rfl ≫ π'.f (-1) →
      F.map ((doubleXIso₀ d h).inv ≫ j.f (-1)) ≫ t =
        k.left ≫ (doubleXIso₀ d' h).inv ≫ j'.f (-1)) →
    L.map c ≫ τ.app _ ≫ Q'.map ((cochainDoubleFunctorMapComplexIso F (-1)).inv.app
        (Arrow.mk d) ≫ T'.map k) = τ.app Y ≫ Q'.map y ≫ c' := by
  intro P S S' T T' h p u p' u' x y g hp hu hg f f' π π' j j' c c' hi he he' hj hj' hgen
  refine conormalCone_siteChange adj Q Q' L τ p u p' u' x g y hp hu _ j j' c c' hi ?_ ?_ ?_
  · rw [he, ← Q.map_comp, Category.assoc]
  · rw [he', ← Q'.map_comp, Category.assoc]
  intro r hr hx
  have h0 := HodgeAtoms.cochainDoubleFunctorMapComplexIso_inv_f F (-1) (Arrow.mk d)
  have h1 := cochainDoubleFunctor_map_f0 (-1) k
  have h2 := cochainDoubleFunctor_map_f1 (-1) k
  apply (adj.mapHomologicalComplex (ComplexShape.up ℤ) |>.homEquiv _ _).injective
  apply from_double_hom_ext (hi₀₁ := h)
  · rw [Adjunction.mapHomologicalComplex_homEquiv_f, Adjunction.mapHomologicalComplex_homEquiv_f]
    apply congrArg (adj.homEquiv _ _)
    apply (cancel_epi (F.map (doubleXIso₀ d h).inv)).mp
    have e := hgen _ hx
    rw [comp_f, comp_f, comp_f, h0.1, h1]
    dsimp only [Functor.mapArrow, Arrow.mk, Functor.mapHomologicalComplex_map_f] at *
    simp only [Category.assoc, Iso.inv_hom_id_assoc, ← F.map_comp_assoc, Iso.inv_hom_id,
      F.map_id, Category.id_comp]
    simpa only [F.map_comp, Category.assoc] using e
  · rw [Adjunction.mapHomologicalComplex_homEquiv_f, Adjunction.mapHomologicalComplex_homEquiv_f]
    apply congrArg (adj.homEquiv _ _)
    apply (cancel_epi (F.map (doubleXIso₁ d h (by decide)).inv)).mp
    have e := HomologicalComplex.congr_hom hr 0
    erw [comp_f, comp_f, comp_f, h0.2, h2]
    dsimp only [Functor.mapArrow, Arrow.mk, Functor.mapHomologicalComplex_map_f] at *
    simp only [Category.assoc, Iso.inv_hom_id_assoc, ← F.map_comp_assoc, Iso.inv_hom_id,
      F.map_id, Category.id_comp]
    simp only [comp_f, Functor.mapHomologicalComplex_map_f] at e
    erw [hj, hj', F.map_comp, Category.assoc, ← Category.assoc k.right, ← hg,
      Category.assoc, e]

end HodgeAtoms.Stack.CotangentLocal
