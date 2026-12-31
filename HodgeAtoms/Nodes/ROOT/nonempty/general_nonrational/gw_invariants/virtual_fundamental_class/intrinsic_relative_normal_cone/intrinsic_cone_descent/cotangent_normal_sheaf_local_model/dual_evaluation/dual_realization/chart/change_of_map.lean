module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.dual_evaluation.dual_realization.chart
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.picard_roof_public.isSignedTwoTermDualMap
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.dual_evaluation.dual_realization.chart.degree_one
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.dual_evaluation.dual_realization.chart.signed_map.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.dual_evaluation.dual_realization.two_term
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.dual_evaluation.natural
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.cochain_double_functor_map_complex
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.local_presentation_identification_theta.theta_gamma_natural.cochain_double_map_f
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.local_presentation_identification_theta.theta_gamma_natural.lv_natural
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.sheaf_cochain_dual.api

/-!
# The signed dual map of a chart and maps between two-term complexes
-/

public section

set_option autoImplicit false
set_option synthInstance.maxSize 512

open CategoryTheory CategoryTheory.Limits MonoidalCategory MonoidalClosed Opposite
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms.Stack

universe w

/-- If an isomorphism followed by a map is inverse to a third map, then the map followed by the third is the
inverse of the isomorphism. -/
private theorem comp_eq_inv {A : Type*} [Category* A] {X Y Z : A} (i : X ≅ Y) {b : Y ⟶ Z} {c : Z ⟶ X}
    (h : (i.hom ≫ b) ≫ c = 𝟙 X) : b ≫ c = i.inv := by
  rw [← cancel_epi i.hom, Iso.hom_inv_id, ← Category.assoc, h]

/-- Let `F` be a functor, `d : a ⟶ b` and `e : m ⟶ g` maps, and `x : F a ⟶ m`, `y : F b ⟶ g` maps which commute
with `F d` and `e`. Then there is a map of complexes from the image of the two-term complex of `d` to the
two-term complex of `e` with components `x` and `y`. -/
private theorem exists_double_map {A B : Type*} [Category* A] [Category* B] [HasZeroMorphisms A]
    [HasZeroMorphisms B] [HasZeroObject A] [HasZeroObject B] (F : A ⥤ B) [F.PreservesZeroMorphisms]
    {a b : A} (d : a ⟶ b) {m g : B} (e : m ⟶ g) (x : F.obj a ⟶ m) (y : F.obj b ⟶ g)
    (h : x ≫ e = F.map d ≫ y) :
    ∃ χ : (F.mapHomologicalComplex (ComplexShape.up ℤ)).obj ((cochainDoubleFunctor A (-1)).obj (Arrow.mk d)) ⟶
        (cochainDoubleFunctor B (-1)).obj (Arrow.mk e),
      F.map (HomologicalComplex.doubleXIso₀ d (show (ComplexShape.up ℤ).Rel (-1) 0 from rfl)).inv ≫ χ.f (-1) ≫
        (HomologicalComplex.doubleXIso₀ e (show (ComplexShape.up ℤ).Rel (-1) 0 from rfl)).hom = x ∧
      F.map (HomologicalComplex.doubleXIso₁ d (show (ComplexShape.up ℤ).Rel (-1) 0 from rfl) (by decide)).inv ≫
        χ.f 0 ≫ (HomologicalComplex.doubleXIso₁ e (show (ComplexShape.up ℤ).Rel (-1) 0 from rfl)
          (by decide)).hom = y := by
  have hs := cochainDoubleFunctorMapComplexIso_spec F (-1) (Arrow.mk d)
  have hi : (cochainDoubleFunctorMapComplexIso F (-1)).hom.app (Arrow.mk d) ≫
      (cochainDoubleFunctorMapComplexIso F (-1)).inv.app (Arrow.mk d) = 𝟙 _ := Iso.hom_inv_id_app _ _
  have h₀ := comp_eq_inv _ ((congrArg (· ≫ _) hs.1.symm).trans
    ((HomologicalComplex.comp_f _ _ _).symm.trans ((HomologicalComplex.congr_hom hi (-1)).trans
      (HomologicalComplex.id_f _ _))))
  have h₁ := comp_eq_inv _ ((congrArg (· ≫ _) hs.2.symm).trans
    ((HomologicalComplex.comp_f _ _ _).symm.trans ((HomologicalComplex.congr_hom hi (-1 + 1)).trans
      (HomologicalComplex.id_f _ _))))
  have k₀ := cochainDoubleFunctor_map_f0_mk (-1) (Arrow.homMk x y h : Arrow.mk (F.map d) ⟶ Arrow.mk e)
  have k₁ := cochainDoubleFunctor_map_f1 (-1) (Arrow.homMk x y h : Arrow.mk (F.map d) ⟶ Arrow.mk e)
  have glue : ∀ {P Q R S X : B} (u : P ⟶ Q) (v : Q ⟶ R) (p : R ⟶ S) (i : R ≅ P) (z : P ⟶ X) (j : S ≅ X),
      u ≫ v = i.inv → p = i.hom ≫ z ≫ j.inv → u ≫ (v ≫ p) ≫ j.hom = z := by
    intro P Q R S X u v p i z j huv hp
    rw [hp, Category.assoc, reassoc_of% huv, Category.assoc, Category.assoc, Iso.inv_hom_id_assoc,
      Iso.inv_hom_id, Category.comp_id]
  refine ⟨(cochainDoubleFunctorMapComplexIso F (-1)).inv.app (Arrow.mk d) ≫
    (cochainDoubleFunctor B (-1)).map (Arrow.homMk x y h : Arrow.mk (F.map d) ⟶ Arrow.mk e), ?_, ?_⟩
  · rw [HomologicalComplex.comp_f]
    exact glue _ _ _ _ _ _ h₀ k₀
  · rw [HomologicalComplex.comp_f]
    exact glue _ _ _ _ _ _ h₁ k₁

/-- Rearrangement for `double_map_square`. -/
private theorem component_square {A : Type*} [Category* A] {X X' Y Y' a a' m m' : A} (u : X ≅ a) (u' : X' ≅ a')
    (e : Y ≅ m) (e' : Y' ≅ m') {c : X ⟶ Y} {c' : X' ⟶ Y'} {x : a ⟶ m} {x' : a' ⟶ m'} {t : m ⟶ m'} {σ : a ⟶ a'}
    (hx : u.inv ≫ c ≫ e.hom = x) (hx' : u'.inv ≫ c' ≫ e'.hom = x') (h : x ≫ t = σ ≫ x') :
    c ≫ e.hom ≫ t ≫ e'.inv = (u.hom ≫ σ ≫ u'.inv) ≫ c' := by
  subst hx hx'
  rw [← cancel_epi u.inv, ← cancel_mono e'.hom]
  simpa only [Category.assoc, Iso.inv_hom_id, Category.comp_id, Iso.inv_hom_id_assoc] using h

/-- Maps from the image of a two-term complex to a two-term complex, given by their components, commute with
maps of arrows when the components do. -/
private theorem double_map_square {A B : Type*} [Category* A] [Category* B] [HasZeroMorphisms A]
    [HasZeroMorphisms B] [HasZeroObject A] [HasZeroObject B] (F : A ⥤ B) [F.PreservesZeroMorphisms]
    {a b a' b' : A} {d : a ⟶ b} {d' : a' ⟶ b'} {m g m' g' : B} {e : m ⟶ g} {e' : m' ⟶ g'}
    (s : Arrow.mk d ⟶ Arrow.mk d') (t : Arrow.mk e ⟶ Arrow.mk e')
    (χ : (F.mapHomologicalComplex (ComplexShape.up ℤ)).obj ((cochainDoubleFunctor A (-1)).obj (Arrow.mk d)) ⟶
        (cochainDoubleFunctor B (-1)).obj (Arrow.mk e))
    (χ' : (F.mapHomologicalComplex (ComplexShape.up ℤ)).obj ((cochainDoubleFunctor A (-1)).obj (Arrow.mk d')) ⟶
        (cochainDoubleFunctor B (-1)).obj (Arrow.mk e'))
    {x : F.obj a ⟶ m} {y : F.obj b ⟶ g} {x' : F.obj a' ⟶ m'} {y' : F.obj b' ⟶ g'}
    (hx : F.map (HomologicalComplex.doubleXIso₀ d (show (ComplexShape.up ℤ).Rel (-1) 0 from rfl)).inv ≫ χ.f (-1) ≫
        (HomologicalComplex.doubleXIso₀ e (show (ComplexShape.up ℤ).Rel (-1) 0 from rfl)).hom = x)
    (hy : F.map (HomologicalComplex.doubleXIso₁ d (show (ComplexShape.up ℤ).Rel (-1) 0 from rfl) (by decide)).inv ≫
        χ.f 0 ≫ (HomologicalComplex.doubleXIso₁ e (show (ComplexShape.up ℤ).Rel (-1) 0 from rfl)
          (by decide)).hom = y)
    (hx' : F.map (HomologicalComplex.doubleXIso₀ d' (show (ComplexShape.up ℤ).Rel (-1) 0 from rfl)).inv ≫ χ'.f (-1) ≫
        (HomologicalComplex.doubleXIso₀ e' (show (ComplexShape.up ℤ).Rel (-1) 0 from rfl)).hom = x')
    (hy' : F.map (HomologicalComplex.doubleXIso₁ d' (show (ComplexShape.up ℤ).Rel (-1) 0 from rfl) (by decide)).inv ≫
        χ'.f 0 ≫ (HomologicalComplex.doubleXIso₁ e' (show (ComplexShape.up ℤ).Rel (-1) 0 from rfl)
          (by decide)).hom = y')
    (h₀ : x ≫ t.left = F.map s.left ≫ x') (h₁ : y ≫ t.right = F.map s.right ≫ y') :
    χ ≫ (cochainDoubleFunctor B (-1)).map t =
      (F.mapHomologicalComplex (ComplexShape.up ℤ)).map ((cochainDoubleFunctor A (-1)).map s) ≫ χ' := by
  have k₀ := cochainDoubleFunctor_map_f0_mk (-1) t
  have k₁ := cochainDoubleFunctor_map_f1 (-1) t
  have l₀ := (congrArg F.map (cochainDoubleFunctor_map_f0_mk (-1) s)).trans
    ((F.map_comp _ _).trans (congrArg (_ ≫ ·) (F.map_comp _ _)))
  have l₁ := (congrArg F.map (cochainDoubleFunctor_map_f1 (-1) s)).trans
    ((F.map_comp _ _).trans (congrArg (_ ≫ ·) (F.map_comp _ _)))
  refine HomologicalComplex.to_double_hom_ext (hi₀₁ := (show (ComplexShape.up ℤ).Rel (-1) 0 from rfl)) ?_ ?_
  · refine (HomologicalComplex.comp_f _ _ _).trans ((congrArg (_ ≫ ·) k₀).trans (Eq.trans ?_
      ((HomologicalComplex.comp_f _ _ _).trans (congrArg (· ≫ _) l₀)).symm))
    exact component_square (F.mapIso (HomologicalComplex.doubleXIso₀ d _))
      (F.mapIso (HomologicalComplex.doubleXIso₀ d' _)) _ _ hx hx' h₀
  · refine (HomologicalComplex.comp_f _ _ _).trans ((congrArg (_ ≫ ·) k₁).trans (Eq.trans ?_
      ((HomologicalComplex.comp_f _ _ _).trans (congrArg (· ≫ _) l₁)).symm))
    exact component_square (F.mapIso (HomologicalComplex.doubleXIso₁ d _ _))
      (F.mapIso (HomologicalComplex.doubleXIso₁ d' _ _)) _ _ hy hy' h₁

variable {C D : Type w} [SmallCategory C] [SmallCategory D]
  {J : GrothendieckTopology C} {K : GrothendieckTopology D}

/-- The signed dual of a map `g` of complexes is, in degree zero, the dual of `g` in degree zero. -/
private theorem sheafCochainDual_map_zero
    [K.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [HasWeakSheafify K AddCommGrpCat.{w}] [K.WEqualsLocallyBijective AddCommGrpCat.{w}]
    (S : Sheaf K CommRingCat.{w}) {X Y : CochainComplex (SheafOfModules.{w} (ringCatSheaf S)) ℤ}
    (g : X ⟶ Y) :
    let dual := MonoidalClosed.internalHom.flip.obj (𝟙_ (SheafOfModules.{w} (ringCatSheaf S)))
    let s (P : CochainComplex (SheafOfModules.{w} (ringCatSheaf S)) ℤ) :
        ((sheafCochainDual S).obj (op P)).X 0 ≅ dual.obj (op (P.X 0)) :=
      CochainComplex.scaleDifferentialXIso _ (fun j ↦ (j + 1).negOnePow) 0
    ((sheafCochainDual S).map g.op).f 0 ≫ (s X).hom = (s Y).hom ≫ dual.map (g.f 0).op := by
  intro dual s
  have hs (P : CochainComplex (SheafOfModules.{w} (ringCatSheaf S)) ℤ) :
      (s P ≪≫ (dual.mapIso (Iso.refl (P.X 0)).op).symm).hom = (s P).hom := by
    rw [Iso.trans_hom, Iso.symm_hom, Functor.mapIso_inv, Iso.op_inv, Iso.refl_inv, op_id,
      CategoryTheory.Functor.map_id, Category.comp_id]
  have h := sheafCochainDual_map_degree S g 0
  exact (congrArg (((sheafCochainDual S).map g.op).f 0 ≫ ·) (hs X).symm).trans
    (h.trans (congrArg (· ≫ dual.map (g.f 0).op) (hs Y)))

/-- Rearrangement for `dualIso_square`. -/
private theorem dual_glue {A : Type*} [Category* A] {X' X Y' Y Z' Z W' W : A} {c' : X' ≅ Y'} {c : X ≅ Y}
    {δ : X' ⟶ X} {q : Y' ⟶ Y} (h : δ ≫ c.hom = c'.hom ≫ q) {u' : Y' ⟶ Z'} {u : Y ⟶ Z} {r : Z' ⟶ Z}
    (hq : q ≫ u = u' ≫ r) (w' : W' ≅ Z') (w : W ≅ Z) :
    (c'.hom ≫ u' ≫ w'.inv) ≫ w'.hom ≫ r ≫ w.inv = δ ≫ c.hom ≫ u ≫ w.inv := by
  rw [reassoc_of% h, reassoc_of% hq, Category.assoc, Category.assoc, Iso.inv_hom_id_assoc]

/-- The dual of a component of a map of two-term complexes. -/
private theorem dual_component {A B : Type*} [Category* A] [Category* B] (H : Aᵒᵖ ⥤ B) {P P' a a' : A}
    (i : P ≅ a) (i' : P' ≅ a') {p : P ⟶ P'} {s : a ⟶ a'} (h : p = i.hom ≫ s ≫ i'.inv) :
    H.map p.op ≫ H.map i.inv.op = H.map i'.inv.op ≫ H.map s.op := by
  rw [← H.map_comp, ← H.map_comp, ← op_comp, ← op_comp, h, Iso.inv_hom_id_assoc]

/-- A contravariant functor takes a map of arrows to a commutative square. -/
private theorem contravariant_square {A B : Type*} [Category* A] [Category* B] (H : Aᵒᵖ ⥤ B) {M G M' G' : A}
    {d : M ⟶ G} {d' : M' ⟶ G'} (s : Arrow.mk d ⟶ Arrow.mk d') :
    H.map (Quiver.Hom.op s.right) ≫ H.map d.op = H.map d'.op ≫ H.map (Quiver.Hom.op s.left) := by
  have h : s.left ≫ d' = d ≫ s.right := Arrow.w s
  have h' := congrArg (fun q : M ⟶ G' => H.map q.op) h
  exact (H.map_comp (Quiver.Hom.op s.right) d.op).symm.trans
    (h'.symm.trans (H.map_comp d'.op (Quiver.Hom.op s.left)))

variable [K.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
  [HasWeakSheafify K AddCommGrpCat.{w}] [K.WEqualsLocallyBijective AddCommGrpCat.{w}]
  (S : Sheaf K CommRingCat.{w})

/-- The map between the arrows of the dual maps given by a map of arrows. -/
noncomputable def dualArrowMap {M G M' G' : SheafOfModules.{w} (ringCatSheaf S)} {d : M ⟶ G} {d' : M' ⟶ G'}
    (s : Arrow.mk d ⟶ Arrow.mk d') :
    Arrow.mk ((MonoidalClosed.internalHom.flip.obj (𝟙_ (SheafOfModules.{w} (ringCatSheaf S)))).map d'.op) ⟶
      Arrow.mk ((MonoidalClosed.internalHom.flip.obj (𝟙_ (SheafOfModules.{w} (ringCatSheaf S)))).map d.op) :=
  Arrow.homMk ((MonoidalClosed.internalHom.flip.obj (𝟙_ (SheafOfModules.{w} (ringCatSheaf S)))).map s.right.op)
    ((MonoidalClosed.internalHom.flip.obj (𝟙_ (SheafOfModules.{w} (ringCatSheaf S)))).map s.left.op)
    (contravariant_square (MonoidalClosed.internalHom.flip.obj (𝟙_ (SheafOfModules.{w} (ringCatSheaf S)))) s)

/-- The map between the targets of the arrows of the dual maps is the dual of the map between the sources. -/
theorem dualArrowMap_right {M G M' G' : SheafOfModules.{w} (ringCatSheaf S)} {d : M ⟶ G} {d' : M' ⟶ G'}
    (s : Arrow.mk d ⟶ Arrow.mk d') :
    (dualArrowMap S s).right =
      (MonoidalClosed.internalHom.flip.obj (𝟙_ (SheafOfModules.{w} (ringCatSheaf S)))).map s.left.op :=
  by rfl

variable [J.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
  [HasWeakSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
  (R : Sheaf J CommRingCat.{w}) (g : Sheaf.RingedToposMorphism R S) [(Sheaf.modulePullback R S g).Additive]

/-- The identifications of the dual complexes in two-term dual data are natural in the arrow. -/
private theorem dualIso_square {M G M' G' : SheafOfModules.{w} (ringCatSheaf S)} {d : M ⟶ G} {d' : M' ⟶ G'}
    (s : Arrow.mk d ⟶ Arrow.mk d') (Ξ : TwoTermDualData R S g d) (Ξ' : TwoTermDualData R S g d') :
    (cochainDoubleFunctor (SheafOfModules.{w} (ringCatSheaf S)) 0).map (dualArrowMap S s) ≫ Ξ.dualIso.inv =
      Ξ'.dualIso.inv ≫ (sheafCochainDual S).map
        ((cochainDoubleFunctor (SheafOfModules.{w} (ringCatSheaf S)) (-1)).map s).op := by
  let H := MonoidalClosed.internalHom.flip.obj (𝟙_ (SheafOfModules.{w} (ringCatSheaf S)))
  rw [Iso.comp_inv_eq, Category.assoc, Iso.eq_inv_comp]
  have k₀ := cochainDoubleFunctor_map_f0_mk 0 (dualArrowMap S s)
  have k₁ := cochainDoubleFunctor_map_f1_zero_mk (dualArrowMap S s)
  have p₀ := cochainDoubleFunctor_map_f0_mk (-1) s
  have p₁ := cochainDoubleFunctor_map_f1 (-1) s
  have l₀ := sheafCochainDual_map_zero S ((cochainDoubleFunctor (SheafOfModules.{w} (ringCatSheaf S)) (-1)).map s)
  have l₁ := sheafCochainDual_map_one S ((cochainDoubleFunctor (SheafOfModules.{w} (ringCatSheaf S)) (-1)).map s)
  refine HomologicalComplex.to_double_hom_ext (hi₀₁ := (show (ComplexShape.up ℤ).Rel 0 1 from rfl)) ?_ ?_
  · refine (HomologicalComplex.comp_f _ _ _).trans ((congrArg₂ (· ≫ ·) Ξ'.dualIso_zero k₀).trans (Eq.trans ?_
      ((HomologicalComplex.comp_f _ _ _).trans (congrArg (_ ≫ ·) Ξ.dualIso_zero)).symm))
    exact dual_glue l₀ (dual_component H (HomologicalComplex.doubleXIso₁ d _ _)
      (HomologicalComplex.doubleXIso₁ d' _ _) p₁) _ _
  · refine (HomologicalComplex.comp_f _ _ _).trans ((congrArg₂ (· ≫ ·) Ξ'.dualIso_one k₁).trans (Eq.trans ?_
      ((HomologicalComplex.comp_f _ _ _).trans (congrArg (_ ≫ ·) Ξ.dualIso_one)).symm))
    refine (Preadditive.neg_comp _ _).trans (Eq.trans (congrArg Neg.neg ?_) (Preadditive.comp_neg _ _).symm)
    exact dual_glue l₁ (dual_component H (HomologicalComplex.doubleXIso₀ d _)
      (HomologicalComplex.doubleXIso₀ d' _) p₀) _ _

/-- Every map has two-term dual data. -/
theorem nonempty_twoTermDualData {M G : SheafOfModules.{w} (ringCatSheaf S)} (d : M ⟶ G) :
    Nonempty (TwoTermDualData R S g d) := by
  obtain ⟨e, h₀, h₁⟩ := exists_twoTermDualIso S d
  obtain ⟨χ, h₂, h₃⟩ := exists_double_map (Sheaf.modulePullback R S g) ((Sheaf.moduleDirectImage g).map d) d
    ((Sheaf.modulePullbackDirectImageCounit R S g).app M) ((Sheaf.modulePullbackDirectImageCounit R S g).app G)
    ((Sheaf.modulePullbackDirectImageCounit R S g).naturality d).symm
  exact ⟨⟨e, χ, h₀, h₁, h₂, h₃⟩⟩

/-- Rearrangement for `isSignedTwoTermDualMap_change`. -/
private theorem signed_glue {A B : Type*} [Category* A] [Category* B] (H : Aᵒᵖ ⥤ B) {N N' X X' : B}
    {t : N' ⟶ N} {i : N ⟶ X} {i' : N' ⟶ X'} {δ : X' ⟶ X} (h₁ : t ≫ i = i' ≫ δ) {P P' : A}
    {ev : X ⟶ H.obj (op P)} {ev' : X' ⟶ H.obj (op P')} {p : P ⟶ P'} (h₂ : δ ≫ ev = ev' ≫ H.map p.op) {Y Y' : A}
    {c : Y ⟶ P} {c' : Y' ⟶ P'} {l : Y ⟶ Y'} (h₃ : c ≫ p = l ≫ c') :
    t ≫ i ≫ ev ≫ H.map c.op = (i' ≫ ev' ≫ H.map c'.op) ≫ H.map l.op := by
  rw [reassoc_of% h₁, reassoc_of% h₂, ← H.map_comp, ← op_comp, h₃, op_comp, H.map_comp, Category.assoc,
    Category.assoc]

/-- Rearrangement for `isSignedTwoTermDualMap_change`. -/
private theorem counit_glue {A B : Type*} [Category* A] [Category* B] (Q : A ⥤ B) {a a' b b' : A} {Y Y' : B}
    {c : Y ⟶ Q.obj a} {c' : Y' ⟶ Q.obj a'} {l : Y ⟶ Y'} {m : a ⟶ a'} (h : l ≫ c' = c ≫ Q.map m)
    {χ : a ⟶ b} {χ' : a' ⟶ b'} {p : b ⟶ b'} (hχ : χ ≫ p = m ≫ χ') :
    (c ≫ Q.map χ) ≫ Q.map p = l ≫ c' ≫ Q.map χ' := by
  rw [Category.assoc, ← Q.map_comp, hχ, Q.map_comp, reassoc_of% h]

omit [K.HasSheafCompose (forget₂ CommRingCat RingCat.{w})] [HasWeakSheafify K AddCommGrpCat.{w}]
  [K.WEqualsLocallyBijective AddCommGrpCat.{w}] [J.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
  [HasWeakSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}] in
/-- A map `s` of arrows from `d` to `d'` and the signed dual map `θ` of `d` give a signed dual map `θ'` of `d'` such
that the map between the complexes of the dual maps given by `s`, followed by `θ`, is `θ'` followed by the derived
dual of the map of two-term complexes given by the direct image `sEt` of `s`. -/
theorem isSignedTwoTermDualMap_change (U : C) (V : D)
    [(J.over U).HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [(K.over V).HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [HasWeakSheafify (J.over U) AddCommGrpCat.{w}] [(J.over U).WEqualsLocallyBijective AddCommGrpCat.{w}]
    [HasWeakSheafify (K.over V) AddCommGrpCat.{w}] [(K.over V).WEqualsLocallyBijective AddCommGrpCat.{w}]
    (R : Sheaf J CommRingCat.{w}) (T : Sheaf K CommRingCat.{w})
    (vU : Sheaf.RingedToposMorphism (R.over U) (T.over V))
    [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf (R.over U)))]
    [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf (T.over V)))]
    [(Sheaf.modulePullback (R.over U) (T.over V) vU).Additive]
    {M G M' G' : SheafOfModules.{w} (ringCatSheaf (T.over V))} {d : M ⟶ G} {d' : M' ⟶ G'}
    (s : Arrow.mk d ⟶ Arrow.mk d')
    (sEt : Arrow.mk ((Sheaf.moduleDirectImage vU).map d) ⟶ Arrow.mk ((Sheaf.moduleDirectImage vU).map d'))
    (hl : sEt.left = (Sheaf.moduleDirectImage vU).map s.left)
    (hr : sEt.right = (Sheaf.moduleDirectImage vU).map s.right) :
    letI := derived_monoidal_structure (T.over V)
    letI := (derivedSheafMonoidalClosed (T.over V)).some
    let RHom : (DerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf (T.over V))))ᵒᵖ ⥤
        DerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf (T.over V))) :=
      (MonoidalClosed.internalHom.flip).obj (𝟙_ _)
    let Dslice : (DerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf (R.over U))))ᵒᵖ ⥤
        DerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf (T.over V))) :=
      (Sheaf.ringedToposTotalLeftPullback (R.over U) (T.over V) vU).op ⋙ RHom
    ∀ (θ : DerivedCategory.Q.obj ((cochainDoubleFunctor (SheafOfModules.{w} (ringCatSheaf (T.over V))) 0).obj
          (Arrow.mk ((MonoidalClosed.internalHom.flip.obj
            (𝟙_ (SheafOfModules.{w} (ringCatSheaf (T.over V))))).map d.op))) ⟶
        Dslice.obj (op (DerivedCategory.Q.obj
          ((cochainDoubleFunctor (SheafOfModules.{w} (ringCatSheaf (R.over U))) (-1)).obj
            (Arrow.mk ((Sheaf.moduleDirectImage vU).map d)))))),
      isSignedTwoTermDualMap U V R T vU d θ →
      ∃ θ' : DerivedCategory.Q.obj ((cochainDoubleFunctor (SheafOfModules.{w} (ringCatSheaf (T.over V))) 0).obj
          (Arrow.mk ((MonoidalClosed.internalHom.flip.obj
            (𝟙_ (SheafOfModules.{w} (ringCatSheaf (T.over V))))).map d'.op))) ⟶
        Dslice.obj (op (DerivedCategory.Q.obj
          ((cochainDoubleFunctor (SheafOfModules.{w} (ringCatSheaf (R.over U))) (-1)).obj
            (Arrow.mk ((Sheaf.moduleDirectImage vU).map d'))))),
        isSignedTwoTermDualMap U V R T vU d' θ' ∧
        DerivedCategory.Q.map ((cochainDoubleFunctor (SheafOfModules.{w} (ringCatSheaf (T.over V))) 0).map
            (dualArrowMap (T.over V) s)) ≫ θ =
          θ' ≫ Dslice.map (DerivedCategory.Q.map
            ((cochainDoubleFunctor (SheafOfModules.{w} (ringCatSheaf (R.over U))) (-1)).map sEt)).op := by
  intro RHom Dslice θ hθ
  obtain ⟨Ξ, hΞ⟩ := isSignedTwoTermDualMap_exists_data U V R T vU d θ hθ
  obtain ⟨Ξ'⟩ := nonempty_twoTermDualData (T.over V) (R.over U) vU d'
  refine ⟨_, isSignedTwoTermDualMap_of_data U V R T vU d' Ξ' _ rfl, ?_⟩
  have h₁ := (DerivedCategory.Q.map_comp _ _).symm.trans ((congrArg DerivedCategory.Q.map
    (dualIso_square (T.over V) (R.over U) vU s Ξ Ξ')).trans (DerivedCategory.Q.map_comp _ _))
  have h₂ := isDerivedCochainDualEvaluation_naturality (T.over V)
    ((cochainDoubleFunctor (SheafOfModules.{w} (ringCatSheaf (T.over V))) (-1)).map s) _
    (isDerivedCochainDualEvaluation_derivedDualEvaluation (T.over V) _) _
    (isDerivedCochainDualEvaluation_derivedDualEvaluation (T.over V) _)
  have h₃ := double_map_square (Sheaf.modulePullback (R.over U) (T.over V) vU) sEt s Ξ.counitChain Ξ'.counitChain
    Ξ.counitChain_neg_one Ξ.counitChain_zero Ξ'.counitChain_neg_one Ξ'.counitChain_zero
    (((Sheaf.modulePullbackDirectImageCounit (R.over U) (T.over V) vU).naturality s.left).symm.trans
      (congrArg (fun q => (Sheaf.modulePullback (R.over U) (T.over V) vU).map q ≫ _) hl.symm))
    (((Sheaf.modulePullbackDirectImageCounit (R.over U) (T.over V) vU).naturality s.right).symm.trans
      (congrArg (fun q => (Sheaf.modulePullback (R.over U) (T.over V) vU).map q ≫ _) hr.symm))
  have h₄ := ringedToposPullbackCochainComparison_natural (R.over U) (T.over V) vU
    ((cochainDoubleFunctor (SheafOfModules.{w} (ringCatSheaf (R.over U))) (-1)).map sEt)
  rw [hΞ]
  exact signed_glue RHom h₁ h₂ (counit_glue DerivedCategory.Q h₄ h₃)

end HodgeAtoms.Stack
