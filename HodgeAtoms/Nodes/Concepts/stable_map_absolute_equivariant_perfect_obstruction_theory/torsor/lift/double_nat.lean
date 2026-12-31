module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.cochain_double_functor_map_complex
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.local_presentation_identification_theta.theta_gamma_natural.cochain_double_map_f
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.local_presentation_identification_theta.theta_gamma_natural.lv_natural
public import TauCeti.Algebra.Homology.HomologicalComplex.Double
public import HodgeAtoms.Nodes.Concepts.double_to_map_complex_is_iso

public section
open CategoryTheory CategoryTheory.Limits
namespace HodgeAtoms

set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

/-- The canonical comparison from the double of a pulled-back differential to the
degreewise pullback of the double complex is the cochain-double functor comparison. -/
theorem doubleToMapHomologicalComplex_eq_cochainDoubleFunctorMapComplexIso_hom
    {C : Type*} [Category* C] [HasZeroMorphisms C] [HasZeroObject C]
    {D : Type*} [Category* D] [HasZeroMorphisms D] [HasZeroObject D]
    (F : C ⥤ D) [F.PreservesZeroMorphisms] (n : ℤ) (a : Arrow C) :
    HomologicalComplex.doubleToMapHomologicalComplex F a.hom
        (show (ComplexShape.up ℤ).Rel n (n + 1) from rfl) (by omega) =
      (cochainDoubleFunctorMapComplexIso F n).hom.app a := by
  apply HomologicalComplex.from_double_hom_ext
    (hi₀₁ := (show (ComplexShape.up ℤ).Rel n (n + 1) from rfl))
  · have hspec := (cochainDoubleFunctorMapComplexIso_spec F n a).1
    rw [HomologicalComplex.doubleToMapHomologicalComplex_f₀, hspec]
  · have hspec := (cochainDoubleFunctorMapComplexIso_spec F n a).2
    rw [HomologicalComplex.doubleToMapHomologicalComplex_f₁, hspec]

/-- The inverse cochain-double comparison is the inverse of the canonical
double-to-degreewise comparison. -/
theorem cochainDoubleFunctorMapComplexIso_inv_app_eq
    {C : Type*} [Category* C] [HasZeroMorphisms C] [HasZeroObject C]
    {D : Type*} [Category* D] [HasZeroMorphisms D] [HasZeroObject D]
    (F : C ⥤ D) [F.PreservesZeroMorphisms] (n : ℤ) (a : Arrow C)
    [IsIso (HomologicalComplex.doubleToMapHomologicalComplex F a.hom
      (show (ComplexShape.up ℤ).Rel n (n + 1) from rfl) (by omega))] :
    (cochainDoubleFunctorMapComplexIso F n).inv.app a =
      CategoryTheory.inv (HomologicalComplex.doubleToMapHomologicalComplex F a.hom
        (show (ComplexShape.up ℤ).Rel n (n + 1) from rfl) (by omega)) := by
  have h1 := doubleToMapHomologicalComplex_eq_cochainDoubleFunctorMapComplexIso_hom F n a
  simp only [h1]
  simp

/-- Naturality of the canonical double-to-degreewise comparison in an arrow morphism. -/
theorem doubleToMapHomologicalComplex_nat
    {C : Type*} [Category* C] [HasZeroMorphisms C] [HasZeroObject C]
    {D : Type*} [Category* D] [HasZeroMorphisms D] [HasZeroObject D]
    (F : C ⥤ D) [F.PreservesZeroMorphisms] (n : ℤ) {a b : Arrow C} (s : a ⟶ b) :
    (cochainDoubleFunctor D n).map (F.mapArrow.map s) ≫
        HomologicalComplex.doubleToMapHomologicalComplex F b.hom
          (show (ComplexShape.up ℤ).Rel n (n + 1) from rfl) (by omega) =
      HomologicalComplex.doubleToMapHomologicalComplex F a.hom
          (show (ComplexShape.up ℤ).Rel n (n + 1) from rfl) (by omega) ≫
        (F.mapHomologicalComplex (ComplexShape.up ℤ)).map
          ((cochainDoubleFunctor C n).map s) := by
  apply HomologicalComplex.from_double_hom_ext
    (hi₀₁ := (show (ComplexShape.up ℤ).Rel n (n + 1) from rfl))
  · simp only [HomologicalComplex.comp_f, HomologicalComplex.doubleToMapHomologicalComplex_f₀,
      cochainDoubleFunctor_map_f0, Functor.mapHomologicalComplex_map_f]
    simp [← Functor.map_comp, Category.assoc]
  · simp only [HomologicalComplex.comp_f, HomologicalComplex.doubleToMapHomologicalComplex_f₁,
      cochainDoubleFunctor_map_f1, Functor.mapHomologicalComplex_map_f]
    simp [← Functor.map_comp, Category.assoc]

/-- The canonical double-to-degreewise comparison for a composite functor is the
composite of the comparisons for its factors. -/
theorem doubleToMapHomologicalComplex_comp
    {C : Type*} [Category* C] [HasZeroMorphisms C] [HasZeroObject C]
    {D : Type*} [Category* D] [HasZeroMorphisms D] [HasZeroObject D]
    {E : Type*} [Category* E] [HasZeroMorphisms E] [HasZeroObject E]
    (F : D ⥤ E) (G : C ⥤ D) [F.PreservesZeroMorphisms] [G.PreservesZeroMorphisms]
    (n : ℤ) (a : Arrow C) :
    HomologicalComplex.doubleToMapHomologicalComplex F (G.map a.hom)
        (show (ComplexShape.up ℤ).Rel n (n + 1) from rfl) (by omega) ≫
        (F.mapHomologicalComplex (ComplexShape.up ℤ)).map
          (HomologicalComplex.doubleToMapHomologicalComplex G a.hom
            (show (ComplexShape.up ℤ).Rel n (n + 1) from rfl) (by omega)) =
      HomologicalComplex.doubleToMapHomologicalComplex (G ⋙ F) a.hom
        (show (ComplexShape.up ℤ).Rel n (n + 1) from rfl) (by omega) := by
  apply HomologicalComplex.from_double_hom_ext
    (hi₀₁ := (show (ComplexShape.up ℤ).Rel n (n + 1) from rfl))
  · simp only [HomologicalComplex.comp_f, HomologicalComplex.doubleToMapHomologicalComplex_f₀,
      Functor.mapHomologicalComplex_map_f]
    simp [← Functor.map_comp, Category.assoc]
  · simp only [HomologicalComplex.comp_f, HomologicalComplex.doubleToMapHomologicalComplex_f₁,
      Functor.mapHomologicalComplex_map_f]
    simp [← Functor.map_comp, Category.assoc]

/-- Naturality of the canonical double-to-degreewise comparison in a functor isomorphism. -/
theorem doubleToMapHomologicalComplex_square_nat
    {C : Type*} [Category* C] [HasZeroMorphisms C] [HasZeroObject C]
    {D : Type*} [Category* D] [HasZeroMorphisms D] [HasZeroObject D]
    (F G : C ⥤ D) [F.PreservesZeroMorphisms] [G.PreservesZeroMorphisms]
    (Φ : F ≅ G) (n : ℤ) (a : Arrow C) :
    HomologicalComplex.doubleToMapHomologicalComplex F a.hom
        (show (ComplexShape.up ℤ).Rel n (n + 1) from rfl) (by omega) ≫
        (NatIso.mapHomologicalComplex Φ (ComplexShape.up ℤ)).hom.app
          ((cochainDoubleFunctor C n).obj a) =
      (cochainDoubleFunctor D n).map
          (⟨Φ.hom.app a.left, Φ.hom.app a.right, (Φ.hom.naturality a.hom).symm⟩ :
            F.mapArrow.obj a ⟶ G.mapArrow.obj a) ≫
        HomologicalComplex.doubleToMapHomologicalComplex G a.hom
          (show (ComplexShape.up ℤ).Rel n (n + 1) from rfl) (by omega) := by
  apply HomologicalComplex.from_double_hom_ext
    (hi₀₁ := (show (ComplexShape.up ℤ).Rel n (n + 1) from rfl))
  · have hn := Φ.hom.naturality (HomologicalComplex.doubleXIso₀ a.hom
      (show (ComplexShape.up ℤ).Rel n (n + 1) from rfl)).inv
    simp only [HomologicalComplex.comp_f, HomologicalComplex.doubleToMapHomologicalComplex_f₀,
      NatIso.mapHomologicalComplex_hom_app_f, cochainDoubleFunctor_map_f0, Category.assoc]
    rw [show (F.mapArrow.obj a).hom = F.map a.hom from rfl,
      show (G.mapArrow.obj a).hom = G.map a.hom from rfl]
    simp only [Iso.inv_hom_id_assoc]
    exact congrArg (fun t => (HomologicalComplex.doubleXIso₀ (F.map a.hom)
      (show (ComplexShape.up ℤ).Rel n (n + 1) from rfl)).hom ≫ t) hn
  · have hn := Φ.hom.naturality (HomologicalComplex.doubleXIso₁ a.hom
      (show (ComplexShape.up ℤ).Rel n (n + 1) from rfl) (by omega)).inv
    simp only [HomologicalComplex.comp_f, HomologicalComplex.doubleToMapHomologicalComplex_f₁,
      NatIso.mapHomologicalComplex_hom_app_f, cochainDoubleFunctor_map_f1, Category.assoc]
    rw [show (F.mapArrow.obj a).hom = F.map a.hom from rfl,
      show (G.mapArrow.obj a).hom = G.map a.hom from rfl]
    simp only [Iso.inv_hom_id_assoc]
    exact congrArg (fun t => (HomologicalComplex.doubleXIso₁ (F.map a.hom)
      (show (ComplexShape.up ℤ).Rel n (n + 1) from rfl) (by omega)).hom ≫ t) hn

/-- The cochain-double comparison for a composite functor, in the forward direction. -/
theorem cochainDoubleFunctorMapComplexIso_comp_hom_app
    {C : Type*} [Category* C] [HasZeroMorphisms C] [HasZeroObject C]
    {D : Type*} [Category* D] [HasZeroMorphisms D] [HasZeroObject D]
    {E : Type*} [Category* E] [HasZeroMorphisms E] [HasZeroObject E]
    (F : D ⥤ E) (G : C ⥤ D) [F.PreservesZeroMorphisms] [G.PreservesZeroMorphisms]
    (n : ℤ) (a : Arrow C) :
    (cochainDoubleFunctorMapComplexIso (G ⋙ F) n).hom.app a =
      (cochainDoubleFunctorMapComplexIso F n).hom.app (G.mapArrow.obj a) ≫
        (F.mapHomologicalComplex (ComplexShape.up ℤ)).map
          ((cochainDoubleFunctorMapComplexIso G n).hom.app a) := by
  rw [← doubleToMapHomologicalComplex_eq_cochainDoubleFunctorMapComplexIso_hom (G ⋙ F) n a,
    ← doubleToMapHomologicalComplex_eq_cochainDoubleFunctorMapComplexIso_hom F n
      (G.mapArrow.obj a),
    ← doubleToMapHomologicalComplex_eq_cochainDoubleFunctorMapComplexIso_hom G n a]
  exact (doubleToMapHomologicalComplex_comp F G n a).symm

/-- The cochain-double comparison for a composite functor, in the inverse direction. -/
theorem cochainDoubleFunctorMapComplexIso_comp_inv_app
    {C : Type*} [Category* C] [HasZeroMorphisms C] [HasZeroObject C]
    {D : Type*} [Category* D] [HasZeroMorphisms D] [HasZeroObject D]
    {E : Type*} [Category* E] [HasZeroMorphisms E] [HasZeroObject E]
    (F : D ⥤ E) (G : C ⥤ D) [F.PreservesZeroMorphisms] [G.PreservesZeroMorphisms]
    (n : ℤ) (a : Arrow C) :
    (cochainDoubleFunctorMapComplexIso (G ⋙ F) n).inv.app a =
      (F.mapHomologicalComplex (ComplexShape.up ℤ)).map
          ((cochainDoubleFunctorMapComplexIso G n).inv.app a) ≫
        (cochainDoubleFunctorMapComplexIso F n).inv.app (G.mapArrow.obj a) := by
  have hiso : (cochainDoubleFunctorMapComplexIso (G ⋙ F) n).app a =
      (cochainDoubleFunctorMapComplexIso F n).app (G.mapArrow.obj a) ≪≫
        (F.mapHomologicalComplex (ComplexShape.up ℤ)).mapIso
          ((cochainDoubleFunctorMapComplexIso G n).app a) := by
    apply Iso.ext
    simp only [Iso.trans_hom, Functor.mapIso_hom]
    exact cochainDoubleFunctorMapComplexIso_comp_hom_app F G n a
  calc (cochainDoubleFunctorMapComplexIso (G ⋙ F) n).inv.app a
      = ((cochainDoubleFunctorMapComplexIso (G ⋙ F) n).app a).inv := by simp
    _ = ((cochainDoubleFunctorMapComplexIso F n).app (G.mapArrow.obj a) ≪≫
          (F.mapHomologicalComplex (ComplexShape.up ℤ)).mapIso
            ((cochainDoubleFunctorMapComplexIso G n).app a)).inv := by rw [hiso]
    _ = (F.mapHomologicalComplex (ComplexShape.up ℤ)).map
          ((cochainDoubleFunctorMapComplexIso G n).inv.app a) ≫
          (cochainDoubleFunctorMapComplexIso F n).inv.app (G.mapArrow.obj a) := by simp

/-- Applying a further functor to a two-term chain isomorphism conjugates its
double-to-degreewise comparisons to those of the composite functors. -/
theorem mapHomologicalComplex_cochainDouble_mapIso_expand
    {C : Type*} [Category* C] [HasZeroMorphisms C] [HasZeroObject C]
    {D : Type*} [Category* D] [HasZeroMorphisms D] [HasZeroObject D]
    {E : Type*} [Category* E] [HasZeroMorphisms E] [HasZeroObject E]
    (F : D ⥤ E) (G : C ⥤ D) (H : C ⥤ D)
    [F.PreservesZeroMorphisms] [G.PreservesZeroMorphisms] [H.PreservesZeroMorphisms]
    (n : ℤ) {d d' : Arrow C} (e : G.mapArrow.obj d ≅ H.mapArrow.obj d') :
    (F.mapHomologicalComplex (ComplexShape.up ℤ)).map
        ((cochainDoubleFunctorMapComplexIso G n).inv.app d ≫
          (cochainDoubleFunctor D n).map e.hom ≫
          (cochainDoubleFunctorMapComplexIso H n).hom.app d') =
      (cochainDoubleFunctorMapComplexIso (G ⋙ F) n).inv.app d ≫
        (cochainDoubleFunctor E n).map (F.mapArrow.map e.hom) ≫
        (cochainDoubleFunctorMapComplexIso (H ⋙ F) n).hom.app d' := by
  have hnat := (HodgeAtoms.Stack.cochainDoubleFunctorMapComplexIso_inv_natural
    F n e.hom).symm
  have h2 := congrArg (fun t : (F.mapHomologicalComplex (ComplexShape.up ℤ)).obj
        ((cochainDoubleFunctor D n).obj (G.mapArrow.obj d)) ⟶
        (cochainDoubleFunctor E n).obj (F.mapArrow.obj (H.mapArrow.obj d')) =>
      (F.mapHomologicalComplex (ComplexShape.up ℤ)).map
        ((cochainDoubleFunctorMapComplexIso G n).inv.app d) ≫ t ≫
        (cochainDoubleFunctorMapComplexIso F n).hom.app (H.mapArrow.obj d') ≫
        (F.mapHomologicalComplex (ComplexShape.up ℤ)).map
          ((cochainDoubleFunctorMapComplexIso H n).hom.app d')) hnat
  rw [cochainDoubleFunctorMapComplexIso_comp_inv_app F G n d,
    cochainDoubleFunctorMapComplexIso_comp_hom_app F H n d']
  simpa [Functor.map_comp, Category.assoc] using h2.symm

/-- A functor isomorphism on two-term complexes, conjugated by the
cochain-double comparisons, is the double of its arrow morphism. -/
theorem natIso_mapHomologicalComplex_cochainDouble_expand
    {C : Type*} [Category* C] [HasZeroMorphisms C] [HasZeroObject C]
    {D : Type*} [Category* D] [HasZeroMorphisms D] [HasZeroObject D]
    (F G : C ⥤ D) [F.PreservesZeroMorphisms] [G.PreservesZeroMorphisms]
    (Φ : F ≅ G) (n : ℤ) (a : Arrow C) :
    (NatIso.mapHomologicalComplex Φ (ComplexShape.up ℤ)).hom.app
        ((cochainDoubleFunctor C n).obj a) =
      (cochainDoubleFunctorMapComplexIso F n).inv.app a ≫
        (cochainDoubleFunctor D n).map
          (⟨Φ.hom.app a.left, Φ.hom.app a.right, (Φ.hom.naturality a.hom).symm⟩ :
            F.mapArrow.obj a ⟶ G.mapArrow.obj a) ≫
        (cochainDoubleFunctorMapComplexIso G n).hom.app a := by
  have h5 := doubleToMapHomologicalComplex_square_nat F G Φ n a
  rw [doubleToMapHomologicalComplex_eq_cochainDoubleFunctorMapComplexIso_hom F n a,
    doubleToMapHomologicalComplex_eq_cochainDoubleFunctorMapComplexIso_hom G n a] at h5
  calc (NatIso.mapHomologicalComplex Φ (ComplexShape.up ℤ)).hom.app
          ((cochainDoubleFunctor C n).obj a)
      = (cochainDoubleFunctorMapComplexIso F n).inv.app a ≫
          ((cochainDoubleFunctorMapComplexIso F n).hom.app a ≫
            (NatIso.mapHomologicalComplex Φ (ComplexShape.up ℤ)).hom.app
              ((cochainDoubleFunctor C n).obj a)) := by
        simp only [← Category.assoc, ← NatTrans.comp_app, Iso.inv_hom_id, NatTrans.id_app,
          Category.id_comp]
    _ = (cochainDoubleFunctorMapComplexIso F n).inv.app a ≫
          (cochainDoubleFunctor D n).map
            (⟨Φ.hom.app a.left, Φ.hom.app a.right, (Φ.hom.naturality a.hom).symm⟩ :
              F.mapArrow.obj a ⟶ G.mapArrow.obj a) ≫
          (cochainDoubleFunctorMapComplexIso G n).hom.app a := by
        rw [h5]

/-- Applying a further functor to a two-term chain isomorphism between two
different source arrows conjugates the cochain-double comparisons to those of
the composite functors. -/
theorem mapHomologicalComplex_cochainDouble_mapIso_expand'
    {C₁ : Type*} [Category* C₁] [HasZeroMorphisms C₁] [HasZeroObject C₁]
    {C₂ : Type*} [Category* C₂] [HasZeroMorphisms C₂] [HasZeroObject C₂]
    {D : Type*} [Category* D] [HasZeroMorphisms D] [HasZeroObject D]
    {E : Type*} [Category* E] [HasZeroMorphisms E] [HasZeroObject E]
    (F : D ⥤ E) (G : C₁ ⥤ D) (H : C₂ ⥤ D)
    [F.PreservesZeroMorphisms] [G.PreservesZeroMorphisms] [H.PreservesZeroMorphisms]
    (n : ℤ) {d : Arrow C₁} {d' : Arrow C₂} (e : G.mapArrow.obj d ≅ H.mapArrow.obj d') :
    (F.mapHomologicalComplex (ComplexShape.up ℤ)).map
        ((cochainDoubleFunctorMapComplexIso G n).inv.app d ≫
          (cochainDoubleFunctor D n).map e.hom ≫
          (cochainDoubleFunctorMapComplexIso H n).hom.app d') =
      (cochainDoubleFunctorMapComplexIso (G ⋙ F) n).inv.app d ≫
        (cochainDoubleFunctor E n).map (F.mapArrow.map e.hom) ≫
        (cochainDoubleFunctorMapComplexIso (H ⋙ F) n).hom.app d' := by
  have hnat := (HodgeAtoms.Stack.cochainDoubleFunctorMapComplexIso_inv_natural
    F n e.hom).symm
  have h2 := congrArg (fun t : (F.mapHomologicalComplex (ComplexShape.up ℤ)).obj
        ((cochainDoubleFunctor D n).obj (G.mapArrow.obj d)) ⟶
        (cochainDoubleFunctor E n).obj (F.mapArrow.obj (H.mapArrow.obj d')) =>
      (F.mapHomologicalComplex (ComplexShape.up ℤ)).map
        ((cochainDoubleFunctorMapComplexIso G n).inv.app d) ≫ t ≫
        (cochainDoubleFunctorMapComplexIso F n).hom.app (H.mapArrow.obj d') ≫
        (F.mapHomologicalComplex (ComplexShape.up ℤ)).map
          ((cochainDoubleFunctorMapComplexIso H n).hom.app d')) hnat
  rw [cochainDoubleFunctorMapComplexIso_comp_inv_app F G n d,
    cochainDoubleFunctorMapComplexIso_comp_hom_app F H n d']
  simpa [Functor.map_comp, Category.assoc] using h2.symm

end HodgeAtoms
