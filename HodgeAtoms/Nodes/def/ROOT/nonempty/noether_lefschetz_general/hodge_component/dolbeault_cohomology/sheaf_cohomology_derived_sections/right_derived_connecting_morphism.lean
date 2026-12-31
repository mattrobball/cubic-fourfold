module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Sites.GlobalSections
public import Mathlib.CategoryTheory.Sites.SheafCohomology.ExactSequences
public import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.HasExt
public import Mathlib.Topology.Sheaves.Abelian
public import Mathlib.Algebra.Category.Grp.FilteredColimits
public import Mathlib.CategoryTheory.Abelian.RightDerived
import Mathlib.Algebra.Homology.HomologySequenceLemmas
public import Mathlib.Algebra.Category.Grp.AB
import StacksFrontier.LinearAlgebra.ExteriorPower.DerivedSquare

/-!
The connecting morphism of the right-derived global-sections functors.  The construction
uses compatible injective resolutions, the termwise global-sections complex, and Mathlib's
snake boundary.  Existence and independence of compatible resolutions are proved separately.
-/

@[expose] public section

universe u

open CategoryTheory CategoryTheory.Limits

namespace HodgeAtoms

/-- The cochain complex in the category of short complexes obtained from a triple of
injective resolutions with maps lifting a short complex. -/
private def resolutionTripleComplex {C : Type*} [Category C] [Abelian C]
    {S : ShortComplex C}
    (I₁ : InjectiveResolution S.X₁) (I₂ : InjectiveResolution S.X₂)
    (I₃ : InjectiveResolution S.X₃)
    (f : I₁.Hom I₂ S.f) (g : I₂.Hom I₃ S.g) (w : f.hom ≫ g.hom = 0) :
    CochainComplex (ShortComplex C) ℕ where
  X n := ShortComplex.mk (f.hom.f n) (g.hom.f n) (by
    have h := congrArg (fun φ : I₁.cocomplex ⟶ I₃.cocomplex => φ.f n) w
    simpa using h)
  d i j := ShortComplex.Hom.mk (I₁.cocomplex.d i j) (I₂.cocomplex.d i j)
    (I₃.cocomplex.d i j) (f.hom.comm i j).symm (g.hom.comm i j).symm
  shape i j hij := by
    ext
    · exact I₁.cocomplex.shape i j hij
    · exact I₂.cocomplex.shape i j hij
    · exact I₃.cocomplex.shape i j hij
  d_comp_d' i j k _ _ := by
    ext <;> simp only [ShortComplex.comp_τ₁, ShortComplex.comp_τ₂, ShortComplex.comp_τ₃,
      ShortComplex.zero_τ₁, ShortComplex.zero_τ₂, ShortComplex.zero_τ₃] <;>
      exact HomologicalComplex.d_comp_d _ _ _ _

/-- A split short complex in an abelian category whose three terms are injective is an
injective object of the category of short complexes. -/
private lemma injectiveShortComplexOfComponents {C : Type*} [Category C] [Abelian C]
    (T : ShortComplex C) (sp : T.Splitting)
    [Injective T.X₁] [Injective T.X₂] [Injective T.X₃] :
    Injective T where
  factors := by
    intro A B ψ φ hφ
    haveI : Mono φ.τ₁ := by
      rw [← ShortComplex.π₁_map]
      infer_instance
    haveI : Mono φ.τ₂ := by
      rw [← ShortComplex.π₂_map]
      infer_instance
    haveI : Mono φ.τ₃ := by
      rw [← ShortComplex.π₃_map]
      infer_instance
    obtain ⟨h₃, hh₃⟩ := Injective.factors ψ.τ₃ φ.τ₃
    obtain ⟨u, hu⟩ := Injective.factors (ψ.τ₂ ≫ sp.r) φ.τ₂
    let v : B.X₂ ⟶ T.X₃ := B.g ≫ h₃
    have hv : φ.τ₂ ≫ v = ψ.τ₂ ≫ T.g := by
      simp only [v]
      rw [← Category.assoc, φ.comm₂₃, Category.assoc, hh₃, ← ψ.comm₂₃]
    let h₂ : B.X₂ ⟶ T.X₂ := u ≫ T.f + v ≫ sp.s
    have hh₂ : φ.τ₂ ≫ h₂ = ψ.τ₂ := by
      simp only [h₂]
      rw [Preadditive.comp_add, ← Category.assoc, ← Category.assoc, hu, hv,
        Category.assoc, Category.assoc, ← Preadditive.comp_add, sp.id, Category.comp_id]
    refine ⟨ShortComplex.Hom.mk (B.f ≫ u) h₂ h₃ ?_ ?_, ?_⟩
    · have hz : B.f ≫ v = 0 := by
        rw [show v = B.g ≫ h₃ from rfl, ← Category.assoc, B.zero, zero_comp]
      simp only [h₂]
      rw [Preadditive.comp_add, ← Category.assoc, ← Category.assoc, hz, zero_comp, add_zero]
    · have hg : h₂ ≫ T.g = v := by
        simp only [h₂]
        rw [Preadditive.add_comp, Category.assoc, Category.assoc, T.zero, comp_zero,
          sp.s_g, Category.comp_id, zero_add]
      exact hg
    · ext
      · simp only [ShortComplex.comp_τ₁]
        rw [← Category.assoc, φ.comm₁₂, Category.assoc, hu, ← Category.assoc, ← ψ.comm₁₂,
          Category.assoc, sp.f_r, Category.comp_id]
      · exact hh₂
      · exact hh₃


/-- The augmentation of the complex of short complexes from a triple of injective
resolutions, assembled from the three augmentations. -/
private noncomputable def resolutionTripleι {C : Type*} [Category C] [Abelian C]
    {S : ShortComplex C}
    (I₁ : InjectiveResolution S.X₁) (I₂ : InjectiveResolution S.X₂)
    (I₃ : InjectiveResolution S.X₃)
    (f : I₁.Hom I₂ S.f) (g : I₂.Hom I₃ S.g) (w : f.hom ≫ g.hom = 0) :
    (CochainComplex.single₀ (ShortComplex C)).obj S ⟶
      resolutionTripleComplex I₁ I₂ I₃ f g w :=
  HomologicalComplex.Hom.mk (fun n => match n with
    | 0 => ShortComplex.Hom.mk (I₁.ι.f 0) (I₂.ι.f 0) (I₃.ι.f 0)
        (by
          have h := congrArg (fun φ => φ.f 0) (InjectiveResolution.Hom.ι_comp_hom f)
          simp only [HomologicalComplex.comp_f, CochainComplex.single₀_map_f_zero] at h
          exact h)
        (by
          have h := congrArg (fun φ => φ.f 0) (InjectiveResolution.Hom.ι_comp_hom g)
          simp only [HomologicalComplex.comp_f, CochainComplex.single₀_map_f_zero] at h
          exact h)
    | _ + 1 => 0) (by
    intro i j hij
    rw [ComplexShape.up_Rel] at hij
    obtain rfl : i + 1 = j := hij
    cases i with
    | zero =>
      ext
      · show I₁.ι.f 0 ≫ I₁.cocomplex.d 0 1 = 0 ≫ 0
        rw [InjectiveResolution.ι_f_zero_comp_complex_d, zero_comp]
      · show I₂.ι.f 0 ≫ I₂.cocomplex.d 0 1 = 0 ≫ 0
        rw [InjectiveResolution.ι_f_zero_comp_complex_d, zero_comp]
      · show I₃.ι.f 0 ≫ I₃.cocomplex.d 0 1 = 0 ≫ 0
        rw [InjectiveResolution.ι_f_zero_comp_complex_d, zero_comp]
    | succ n =>
      ext <;> simp)

/-- The injective resolution of a short complex in the category of short complexes
assembled from a triple of injective resolutions with degreewise split short complexes. -/
private noncomputable def resolutionTriple {C : Type*} [Category C] [Abelian C]
    {S : ShortComplex C}
    (I₁ : InjectiveResolution S.X₁) (I₂ : InjectiveResolution S.X₂)
    (I₃ : InjectiveResolution S.X₃)
    (f : I₁.Hom I₂ S.f) (g : I₂.Hom I₃ S.g) (w : f.hom ≫ g.hom = 0)
    (split : ∀ n, ((resolutionTripleComplex I₁ I₂ I₃ f g w).X n).Splitting) :
    InjectiveResolution S where
  cocomplex := resolutionTripleComplex I₁ I₂ I₃ f g w
  injective n := by
    haveI : Injective ((resolutionTripleComplex I₁ I₂ I₃ f g w).X n).X₁ := I₁.injective n
    haveI : Injective ((resolutionTripleComplex I₁ I₂ I₃ f g w).X n).X₂ := I₂.injective n
    haveI : Injective ((resolutionTripleComplex I₁ I₂ I₃ f g w).X n).X₃ := I₃.injective n
    exact injectiveShortComplexOfComponents _ (split n)
  ι := resolutionTripleι I₁ I₂ I₃ f g w
  quasiIso := by
    refine ⟨fun i => ?_⟩
    have key : ∀ (F : ShortComplex C ⥤ C) [F.Additive] [F.PreservesHomology]
        (hF : QuasiIsoAt ((F.mapHomologicalComplex (ComplexShape.up ℕ)).map
          (resolutionTripleι I₁ I₂ I₃ f g w)) i),
        IsIso (F.map (HomologicalComplex.homologyMap
          (resolutionTripleι I₁ I₂ I₃ f g w) i)) := by
      intro F _ _ hF
      haveI : IsIso (HomologicalComplex.homologyMap
          ((F.mapHomologicalComplex (ComplexShape.up ℕ)).map
            (resolutionTripleι I₁ I₂ I₃ f g w)) i) :=
        (quasiIsoAt_iff_isIso_homologyMap _ i).mp hF
      have eq := Stacks.HomologicalComplex.homologyMap_map_comp_mapHomologyIso_hom
        (resolutionTripleι I₁ I₂ I₃ f g w) F i
      have hmap : F.map (HomologicalComplex.homologyMap
          (resolutionTripleι I₁ I₂ I₃ f g w) i) =
          ((Stacks.HomologicalComplex.mapHomologyIso ((CochainComplex.single₀ (ShortComplex C)).obj S)) F i).inv ≫
            HomologicalComplex.homologyMap ((F.mapHomologicalComplex (ComplexShape.up ℕ)).map (resolutionTripleι I₁ I₂ I₃ f g w)) i ≫
            ((Stacks.HomologicalComplex.mapHomologyIso (resolutionTripleComplex I₁ I₂ I₃ f g w)) F i).hom := by
        calc F.map (HomologicalComplex.homologyMap
                (resolutionTripleι I₁ I₂ I₃ f g w) i)
            = ((Stacks.HomologicalComplex.mapHomologyIso ((CochainComplex.single₀ (ShortComplex C)).obj S)) F i).inv ≫
                (((Stacks.HomologicalComplex.mapHomologyIso ((CochainComplex.single₀ (ShortComplex C)).obj S)) F i).hom ≫
                  F.map (HomologicalComplex.homologyMap
                    (resolutionTripleι I₁ I₂ I₃ f g w) i)) := by
              simp [Category.assoc]
          _ = _ := by rw [← eq]
      rw [hmap]
      infer_instance
    haveI : (ShortComplex.π₁ (C := C)).Additive := by
      constructor
      intro X Y a b
      simp [ShortComplex.π₁]
    haveI : (ShortComplex.π₂ (C := C)).Additive := by
      constructor
      intro X Y a b
      simp [ShortComplex.π₂]
    haveI : (ShortComplex.π₃ (C := C)).Additive := by
      constructor
      intro X Y a b
      simp [ShortComplex.π₃]
    have hF₁ : QuasiIsoAt (((ShortComplex.π₁ (C := C)).mapHomologicalComplex (ComplexShape.up ℕ)).map (resolutionTripleι I₁ I₂ I₃ f g w)) i := by
      cases i with
      | zero =>
        rw [CochainComplex.quasiIsoAt₀_iff]
        haveI : QuasiIso I₁.ι := I₁.quasiIso
        have hf1 : I₁.ι.f 1 = 0 :=
          (HomologicalComplex.isZero_single_obj_X (ComplexShape.up ℕ) 0 S.X₁ 1
            (by norm_num)).eq_zero_of_src _
        refine (ShortComplex.quasiIso_iff_of_arrow_mk_iso _ ((HomologicalComplex.shortComplexFunctor' C (ComplexShape.up ℕ) 0 0 1).map I₁.ι) ?_).mpr ?_
        · have hz3 : IsZero (((CochainComplex.single₀ (ShortComplex C)).obj S).X 1).X₁ := by
            have hzA : IsZero (((CochainComplex.single₀ (ShortComplex C)).obj S).X 1) :=
              HomologicalComplex.isZero_single_obj_X (ComplexShape.up ℕ) 0 S 1 (by norm_num)
            have hz2 : IsZero ((ShortComplex.π₁ (C := C)).obj (((CochainComplex.single₀ (ShortComplex C)).obj S).X 1)) := by
              apply (IsZero.iff_id_eq_zero _).mpr
              have hid : (ShortComplex.π₁ (C := C)).map (𝟙 (((CochainComplex.single₀ (ShortComplex C)).obj S).X 1)) = 0 := by
                rw [(IsZero.iff_id_eq_zero _).mp hzA]
                simp
              rwa [(ShortComplex.π₁ (C := C)).map_id] at hid
            exact hz2
          have hz3' : IsZero (((CochainComplex.single₀ C).obj S.X₁).X 1) :=
            HomologicalComplex.isZero_single_obj_X (ComplexShape.up ℕ) 0 S.X₁ 1 (by norm_num)
          exact Arrow.isoMk
            { hom := ShortComplex.Hom.mk (𝟙 _) (𝟙 _) 0 (by simp) (by simp)
              inv := ShortComplex.Hom.mk (𝟙 _) (𝟙 _) 0 (by simp) (by simp)
              hom_inv_id := by ext <;> simp [(IsZero.iff_id_eq_zero _).mp hz3]
              inv_hom_id := by ext <;> simp [(IsZero.iff_id_eq_zero _).mp hz3'] }
            { hom := ShortComplex.Hom.mk (𝟙 _) (𝟙 _) (𝟙 _) (by simp [resolutionTripleComplex]) (by simp [resolutionTripleComplex])
              inv := ShortComplex.Hom.mk (𝟙 _) (𝟙 _) (𝟙 _) (by simp [resolutionTripleComplex]) (by simp [resolutionTripleComplex])
              hom_inv_id := by ext <;> show (𝟙 _ : _ ⟶ _) ≫ 𝟙 _ = 𝟙 _ <;> simp
              inv_hom_id := by ext <;> show (𝟙 _ : _ ⟶ _) ≫ 𝟙 _ = 𝟙 _ <;> simp }
            (by ext <;> simp [resolutionTripleι, hf1] <;> exact (Category.comp_id _).symm)
        · exact (CochainComplex.quasiIsoAt₀_iff I₁.ι).mp (QuasiIso.quasiIsoAt 0)
      | succ n =>
        have hsingle : (((ShortComplex.π₁ (C := C)).mapHomologicalComplex (ComplexShape.up ℕ)).obj ((CochainComplex.single₀ (ShortComplex C)).obj S)).ExactAt (n + 1) := by
          have hiso := (Stacks.HomologicalComplex.mapHomologyIso ((CochainComplex.single₀ (ShortComplex C)).obj S))
            (ShortComplex.π₁ (C := C)) (n + 1)
          have hz : IsZero (((CochainComplex.single₀ (ShortComplex C)).obj S).homology (n + 1)) :=
            (CochainComplex.exactAt_succ_single_obj S n).isZero_homology
          have hz2 : IsZero ((ShortComplex.π₁ (C := C)).obj (((CochainComplex.single₀ (ShortComplex C)).obj S).homology (n + 1))) := by
            apply (IsZero.iff_id_eq_zero _).mpr
            have hid : (ShortComplex.π₁ (C := C)).map (𝟙 (((CochainComplex.single₀ (ShortComplex C)).obj S).homology (n + 1))) = 0 := by
              rw [(IsZero.iff_id_eq_zero _).mp hz]
              simp
            rwa [(ShortComplex.π₁ (C := C)).map_id] at hid
          exact (HomologicalComplex.exactAt_iff_isZero_homology _ _).mpr (hiso.isZero_iff.mpr hz2)
        have hexact : (((ShortComplex.π₁ (C := C)).mapHomologicalComplex (ComplexShape.up ℕ)).obj (resolutionTripleComplex I₁ I₂ I₃ f g w)).ExactAt (n + 1) := by
          haveI : QuasiIso I₁.ι := I₁.quasiIso
          haveI : QuasiIsoAt I₁.ι (n + 1) := QuasiIso.quasiIsoAt _
          exact (quasiIsoAt_iff_exactAt I₁.ι (n + 1) (CochainComplex.exactAt_succ_single_obj S.X₁ n)).mp inferInstance
        exact (quasiIsoAt_iff_exactAt _ (n + 1) hsingle).mpr hexact
    have hF₂ : QuasiIsoAt (((ShortComplex.π₂ (C := C)).mapHomologicalComplex (ComplexShape.up ℕ)).map (resolutionTripleι I₁ I₂ I₃ f g w)) i := by
      cases i with
      | zero =>
        rw [CochainComplex.quasiIsoAt₀_iff]
        haveI : QuasiIso I₂.ι := I₂.quasiIso
        have hf1 : I₂.ι.f 1 = 0 :=
          (HomologicalComplex.isZero_single_obj_X (ComplexShape.up ℕ) 0 S.X₂ 1
            (by norm_num)).eq_zero_of_src _
        refine (ShortComplex.quasiIso_iff_of_arrow_mk_iso _ ((HomologicalComplex.shortComplexFunctor' C (ComplexShape.up ℕ) 0 0 1).map I₂.ι) ?_).mpr ?_
        · have hz3 : IsZero (((CochainComplex.single₀ (ShortComplex C)).obj S).X 1).X₂ := by
            have hzA : IsZero (((CochainComplex.single₀ (ShortComplex C)).obj S).X 1) :=
              HomologicalComplex.isZero_single_obj_X (ComplexShape.up ℕ) 0 S 1 (by norm_num)
            have hz2 : IsZero ((ShortComplex.π₂ (C := C)).obj (((CochainComplex.single₀ (ShortComplex C)).obj S).X 1)) := by
              apply (IsZero.iff_id_eq_zero _).mpr
              have hid : (ShortComplex.π₂ (C := C)).map (𝟙 (((CochainComplex.single₀ (ShortComplex C)).obj S).X 1)) = 0 := by
                rw [(IsZero.iff_id_eq_zero _).mp hzA]
                simp
              rwa [(ShortComplex.π₂ (C := C)).map_id] at hid
            exact hz2
          have hz3' : IsZero (((CochainComplex.single₀ C).obj S.X₂).X 1) :=
            HomologicalComplex.isZero_single_obj_X (ComplexShape.up ℕ) 0 S.X₂ 1 (by norm_num)
          exact Arrow.isoMk
            { hom := ShortComplex.Hom.mk (𝟙 _) (𝟙 _) 0 (by simp) (by simp)
              inv := ShortComplex.Hom.mk (𝟙 _) (𝟙 _) 0 (by simp) (by simp)
              hom_inv_id := by ext <;> simp [(IsZero.iff_id_eq_zero _).mp hz3]
              inv_hom_id := by ext <;> simp [(IsZero.iff_id_eq_zero _).mp hz3'] }
            { hom := ShortComplex.Hom.mk (𝟙 _) (𝟙 _) (𝟙 _) (by simp [resolutionTripleComplex]) (by simp [resolutionTripleComplex])
              inv := ShortComplex.Hom.mk (𝟙 _) (𝟙 _) (𝟙 _) (by simp [resolutionTripleComplex]) (by simp [resolutionTripleComplex])
              hom_inv_id := by ext <;> show (𝟙 _ : _ ⟶ _) ≫ 𝟙 _ = 𝟙 _ <;> simp
              inv_hom_id := by ext <;> show (𝟙 _ : _ ⟶ _) ≫ 𝟙 _ = 𝟙 _ <;> simp }
            (by ext <;> simp [resolutionTripleι, hf1] <;> exact (Category.comp_id _).symm)
        · exact (CochainComplex.quasiIsoAt₀_iff I₂.ι).mp (QuasiIso.quasiIsoAt 0)
      | succ n =>
        have hsingle : (((ShortComplex.π₂ (C := C)).mapHomologicalComplex (ComplexShape.up ℕ)).obj ((CochainComplex.single₀ (ShortComplex C)).obj S)).ExactAt (n + 1) := by
          have hiso := (Stacks.HomologicalComplex.mapHomologyIso ((CochainComplex.single₀ (ShortComplex C)).obj S))
            (ShortComplex.π₂ (C := C)) (n + 1)
          have hz : IsZero (((CochainComplex.single₀ (ShortComplex C)).obj S).homology (n + 1)) :=
            (CochainComplex.exactAt_succ_single_obj S n).isZero_homology
          have hz2 : IsZero ((ShortComplex.π₂ (C := C)).obj (((CochainComplex.single₀ (ShortComplex C)).obj S).homology (n + 1))) := by
            apply (IsZero.iff_id_eq_zero _).mpr
            have hid : (ShortComplex.π₂ (C := C)).map (𝟙 (((CochainComplex.single₀ (ShortComplex C)).obj S).homology (n + 1))) = 0 := by
              rw [(IsZero.iff_id_eq_zero _).mp hz]
              simp
            rwa [(ShortComplex.π₂ (C := C)).map_id] at hid
          exact (HomologicalComplex.exactAt_iff_isZero_homology _ _).mpr (hiso.isZero_iff.mpr hz2)
        have hexact : (((ShortComplex.π₂ (C := C)).mapHomologicalComplex (ComplexShape.up ℕ)).obj (resolutionTripleComplex I₁ I₂ I₃ f g w)).ExactAt (n + 1) := by
          haveI : QuasiIso I₂.ι := I₂.quasiIso
          haveI : QuasiIsoAt I₂.ι (n + 1) := QuasiIso.quasiIsoAt _
          exact (quasiIsoAt_iff_exactAt I₂.ι (n + 1) (CochainComplex.exactAt_succ_single_obj S.X₂ n)).mp inferInstance
        exact (quasiIsoAt_iff_exactAt _ (n + 1) hsingle).mpr hexact
    have hF₃ : QuasiIsoAt (((ShortComplex.π₃ (C := C)).mapHomologicalComplex (ComplexShape.up ℕ)).map (resolutionTripleι I₁ I₂ I₃ f g w)) i := by
      cases i with
      | zero =>
        rw [CochainComplex.quasiIsoAt₀_iff]
        haveI : QuasiIso I₃.ι := I₃.quasiIso
        have hf1 : I₃.ι.f 1 = 0 :=
          (HomologicalComplex.isZero_single_obj_X (ComplexShape.up ℕ) 0 S.X₃ 1
            (by norm_num)).eq_zero_of_src _
        refine (ShortComplex.quasiIso_iff_of_arrow_mk_iso _ ((HomologicalComplex.shortComplexFunctor' C (ComplexShape.up ℕ) 0 0 1).map I₃.ι) ?_).mpr ?_
        · have hz3 : IsZero (((CochainComplex.single₀ (ShortComplex C)).obj S).X 1).X₃ := by
            have hzA : IsZero (((CochainComplex.single₀ (ShortComplex C)).obj S).X 1) :=
              HomologicalComplex.isZero_single_obj_X (ComplexShape.up ℕ) 0 S 1 (by norm_num)
            have hz2 : IsZero ((ShortComplex.π₃ (C := C)).obj (((CochainComplex.single₀ (ShortComplex C)).obj S).X 1)) := by
              apply (IsZero.iff_id_eq_zero _).mpr
              have hid : (ShortComplex.π₃ (C := C)).map (𝟙 (((CochainComplex.single₀ (ShortComplex C)).obj S).X 1)) = 0 := by
                rw [(IsZero.iff_id_eq_zero _).mp hzA]
                simp
              rwa [(ShortComplex.π₃ (C := C)).map_id] at hid
            exact hz2
          have hz3' : IsZero (((CochainComplex.single₀ C).obj S.X₃).X 1) :=
            HomologicalComplex.isZero_single_obj_X (ComplexShape.up ℕ) 0 S.X₃ 1 (by norm_num)
          exact Arrow.isoMk
            { hom := ShortComplex.Hom.mk (𝟙 _) (𝟙 _) 0 (by simp) (by simp)
              inv := ShortComplex.Hom.mk (𝟙 _) (𝟙 _) 0 (by simp) (by simp)
              hom_inv_id := by ext <;> simp [(IsZero.iff_id_eq_zero _).mp hz3]
              inv_hom_id := by ext <;> simp [(IsZero.iff_id_eq_zero _).mp hz3'] }
            { hom := ShortComplex.Hom.mk (𝟙 _) (𝟙 _) (𝟙 _) (by simp [resolutionTripleComplex]) (by simp [resolutionTripleComplex])
              inv := ShortComplex.Hom.mk (𝟙 _) (𝟙 _) (𝟙 _) (by simp [resolutionTripleComplex]) (by simp [resolutionTripleComplex])
              hom_inv_id := by ext <;> show (𝟙 _ : _ ⟶ _) ≫ 𝟙 _ = 𝟙 _ <;> simp
              inv_hom_id := by ext <;> show (𝟙 _ : _ ⟶ _) ≫ 𝟙 _ = 𝟙 _ <;> simp }
            (by ext <;> simp [resolutionTripleι, hf1] <;> exact (Category.comp_id _).symm)
        · exact (CochainComplex.quasiIsoAt₀_iff I₃.ι).mp (QuasiIso.quasiIsoAt 0)
      | succ n =>
        have hsingle : (((ShortComplex.π₃ (C := C)).mapHomologicalComplex (ComplexShape.up ℕ)).obj ((CochainComplex.single₀ (ShortComplex C)).obj S)).ExactAt (n + 1) := by
          have hiso := (Stacks.HomologicalComplex.mapHomologyIso ((CochainComplex.single₀ (ShortComplex C)).obj S))
            (ShortComplex.π₃ (C := C)) (n + 1)
          have hz : IsZero (((CochainComplex.single₀ (ShortComplex C)).obj S).homology (n + 1)) :=
            (CochainComplex.exactAt_succ_single_obj S n).isZero_homology
          have hz2 : IsZero ((ShortComplex.π₃ (C := C)).obj (((CochainComplex.single₀ (ShortComplex C)).obj S).homology (n + 1))) := by
            apply (IsZero.iff_id_eq_zero _).mpr
            have hid : (ShortComplex.π₃ (C := C)).map (𝟙 (((CochainComplex.single₀ (ShortComplex C)).obj S).homology (n + 1))) = 0 := by
              rw [(IsZero.iff_id_eq_zero _).mp hz]
              simp
            rwa [(ShortComplex.π₃ (C := C)).map_id] at hid
          exact (HomologicalComplex.exactAt_iff_isZero_homology _ _).mpr (hiso.isZero_iff.mpr hz2)
        have hexact : (((ShortComplex.π₃ (C := C)).mapHomologicalComplex (ComplexShape.up ℕ)).obj (resolutionTripleComplex I₁ I₂ I₃ f g w)).ExactAt (n + 1) := by
          haveI : QuasiIso I₃.ι := I₃.quasiIso
          haveI : QuasiIsoAt I₃.ι (n + 1) := QuasiIso.quasiIsoAt _
          exact (quasiIsoAt_iff_exactAt I₃.ι (n + 1) (CochainComplex.exactAt_succ_single_obj S.X₃ n)).mp inferInstance
        exact (quasiIsoAt_iff_exactAt _ (n + 1) hsingle).mpr hexact
    haveI : IsIso (HomologicalComplex.homologyMap
        (resolutionTripleι I₁ I₂ I₃ f g w) i).τ₁ := by
      rw [← ShortComplex.π₁_map]
      exact key _ hF₁
    haveI : IsIso (HomologicalComplex.homologyMap
        (resolutionTripleι I₁ I₂ I₃ f g w) i).τ₂ := by
      rw [← ShortComplex.π₂_map]
      exact key _ hF₂
    haveI : IsIso (HomologicalComplex.homologyMap
        (resolutionTripleι I₁ I₂ I₃ f g w) i).τ₃ := by
      rw [← ShortComplex.π₃_map]
      exact key _ hF₃
    exact (quasiIsoAt_iff_isIso_homologyMap _ i).mpr (ShortComplex.isIso_of_isIso _)

/-- Coherent comparison maps between two degreewise split injective resolution triples
lifting a short complex in an abelian category, with strict commutativity of both squares. -/
private theorem exists_coherent_resolution_comparison
    {C : Type*} [Category C] [Abelian C]
    (S : ShortComplex C)
    (I₁ : InjectiveResolution S.X₁) (I₂ : InjectiveResolution S.X₂)
    (I₃ : InjectiveResolution S.X₃)
    (fI : I₁.Hom I₂ S.f) (gI : I₂.Hom I₃ S.g)
    (wI : fI.hom ≫ gI.hom = 0)
    (splitI : ∀ n : ℕ, (((ShortComplex.mk fI.hom gI.hom wI).map
      (HomologicalComplex.eval C (ComplexShape.up ℕ) n)).Splitting))
    (J₁ : InjectiveResolution S.X₁) (J₂ : InjectiveResolution S.X₂)
    (J₃ : InjectiveResolution S.X₃)
    (fJ : J₁.Hom J₂ S.f) (gJ : J₂.Hom J₃ S.g)
    (wJ : fJ.hom ≫ gJ.hom = 0)
    (splitJ : ∀ n : ℕ, (((ShortComplex.mk fJ.hom gJ.hom wJ).map
      (HomologicalComplex.eval C (ComplexShape.up ℕ) n)).Splitting)) :
    ∃ (a₁ : I₁.Hom J₁ (𝟙 S.X₁)) (a₂ : I₂.Hom J₂ (𝟙 S.X₂))
      (a₃ : I₃.Hom J₃ (𝟙 S.X₃)),
      fI.hom ≫ a₂.hom = a₁.hom ≫ fJ.hom ∧ gI.hom ≫ a₃.hom = a₂.hom ≫ gJ.hom := by
  classical
  have splitI' : ∀ n : ℕ, ((resolutionTripleComplex I₁ I₂ I₃ fI gI wI).X n).Splitting :=
    fun n => splitI n
  have splitJ' : ∀ n : ℕ, ((resolutionTripleComplex J₁ J₂ J₃ fJ gJ wJ).X n).Splitting :=
    fun n => splitJ n
  let Ires : InjectiveResolution S := resolutionTriple I₁ I₂ I₃ fI gI wI splitI'
  let Jres : InjectiveResolution S := resolutionTriple J₁ J₂ J₃ fJ gJ wJ splitJ'
  let φ := InjectiveResolution.desc (𝟙 S) Jres Ires
  have hφ0 := InjectiveResolution.desc_commutes_zero (𝟙 S) Jres Ires
  let a₁hom : I₁.cocomplex ⟶ J₁.cocomplex :=
    HomologicalComplex.Hom.mk (fun n => (φ.f n).τ₁) (by
      intro i j _
      show (φ.f i).τ₁ ≫ J₁.cocomplex.d i j = I₁.cocomplex.d i j ≫ (φ.f j).τ₁
      exact congrArg ShortComplex.Hom.τ₁ (φ.comm i j))
  let a₂hom : I₂.cocomplex ⟶ J₂.cocomplex :=
    HomologicalComplex.Hom.mk (fun n => (φ.f n).τ₂) (by
      intro i j _
      show (φ.f i).τ₂ ≫ J₂.cocomplex.d i j = I₂.cocomplex.d i j ≫ (φ.f j).τ₂
      exact congrArg ShortComplex.Hom.τ₂ (φ.comm i j))
  let a₃hom : I₃.cocomplex ⟶ J₃.cocomplex :=
    HomologicalComplex.Hom.mk (fun n => (φ.f n).τ₃) (by
      intro i j _
      show (φ.f i).τ₃ ≫ J₃.cocomplex.d i j = I₃.cocomplex.d i j ≫ (φ.f j).τ₃
      exact congrArg ShortComplex.Hom.τ₃ (φ.comm i j))
  have hι₁ : I₁.ι.f 0 ≫ a₁hom.f 0 =
      ((CochainComplex.single₀ C).map (𝟙 S.X₁)).f 0 ≫ J₁.ι.f 0 := by
    show I₁.ι.f 0 ≫ (φ.f 0).τ₁ = ((CochainComplex.single₀ C).map (𝟙 S.X₁)).f 0 ≫ J₁.ι.f 0
    rw [CochainComplex.single₀_map_f_zero]
    exact congrArg ShortComplex.Hom.τ₁ hφ0
  have hι₂ : I₂.ι.f 0 ≫ a₂hom.f 0 =
      ((CochainComplex.single₀ C).map (𝟙 S.X₂)).f 0 ≫ J₂.ι.f 0 := by
    show I₂.ι.f 0 ≫ (φ.f 0).τ₂ = ((CochainComplex.single₀ C).map (𝟙 S.X₂)).f 0 ≫ J₂.ι.f 0
    rw [CochainComplex.single₀_map_f_zero]
    exact congrArg ShortComplex.Hom.τ₂ hφ0
  have hι₃ : I₃.ι.f 0 ≫ a₃hom.f 0 =
      ((CochainComplex.single₀ C).map (𝟙 S.X₃)).f 0 ≫ J₃.ι.f 0 := by
    show I₃.ι.f 0 ≫ (φ.f 0).τ₃ = ((CochainComplex.single₀ C).map (𝟙 S.X₃)).f 0 ≫ J₃.ι.f 0
    rw [CochainComplex.single₀_map_f_zero]
    exact congrArg ShortComplex.Hom.τ₃ hφ0
  let a₁ : I₁.Hom J₁ (𝟙 S.X₁) := InjectiveResolution.Hom.mk a₁hom hι₁
  let a₂ : I₂.Hom J₂ (𝟙 S.X₂) := InjectiveResolution.Hom.mk a₂hom hι₂
  let a₃ : I₃.Hom J₃ (𝟙 S.X₃) := InjectiveResolution.Hom.mk a₃hom hι₃
  have hsq₁ : fI.hom ≫ a₂.hom = a₁.hom ≫ fJ.hom := by
    ext n
    show fI.hom.f n ≫ (φ.f n).τ₂ = (φ.f n).τ₁ ≫ fJ.hom.f n
    exact (φ.f n).comm₁₂.symm
  have hsq₂ : gI.hom ≫ a₃.hom = a₂.hom ≫ gJ.hom := by
    ext n
    show gI.hom.f n ≫ (φ.f n).τ₃ = (φ.f n).τ₂ ≫ gJ.hom.f n
    exact (φ.f n).comm₂₃.symm
  exact ⟨a₁, a₂, a₃, hsq₁, hsq₂⟩

@[blueprint "def.ROOT.nonempty.noether_lefschetz_general.hodge_component.dolbeault_cohomology.sheaf_cohomology_derived_sections.right_derived_connecting_morphism.resolution_independence"]
theorem rightDerived_boundary_resolution_independence (X : TopCat.{u})
    (S : ShortComplex (Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}))
    [hΓ : (Sheaf.Γ (Opens.grothendieckTopology X) AddCommGrpCat.{u}).Additive]
    (I₁ : InjectiveResolution S.X₁) (I₂ : InjectiveResolution S.X₂)
    (I₃ : InjectiveResolution S.X₃)
    (fI : I₁.Hom I₂ S.f) (gI : I₂.Hom I₃ S.g)
    (wI : fI.hom ≫ gI.hom = 0)
    (splitI : ∀ n : ℕ, (((ShortComplex.mk fI.hom gI.hom wI).map
      (HomologicalComplex.eval (Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u})
        (ComplexShape.up ℕ) n)).Splitting))
    (J₁ : InjectiveResolution S.X₁) (J₂ : InjectiveResolution S.X₂)
    (J₃ : InjectiveResolution S.X₃)
    (fJ : J₁.Hom J₂ S.f) (gJ : J₂.Hom J₃ S.g)
    (wJ : fJ.hom ≫ gJ.hom = 0)
    (splitJ : ∀ n : ℕ, (((ShortComplex.mk fJ.hom gJ.hom wJ).map
      (HomologicalComplex.eval (Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u})
        (ComplexShape.up ℕ) n)).Splitting))
    (q : ℕ) :
    (@InjectiveResolution.isoRightDerivedObj _ _ _ _ _ _ _ _ I₃
        (Sheaf.Γ (Opens.grothendieckTopology X) AddCommGrpCat.{u}) ((constantSheafΓAdj (Opens.grothendieckTopology X) AddCommGrpCat.{u}).right_adjoint_additive) q).hom ≫
        (HomologicalComplex.shortExact_of_degreewise_shortExact
          ((ShortComplex.mk fI.hom gI.hom wI).map
            ((Sheaf.Γ (Opens.grothendieckTopology X) AddCommGrpCat.{u}).mapHomologicalComplex
              (ComplexShape.up ℕ)))
          (fun n => ((splitI n).map
            (Sheaf.Γ (Opens.grothendieckTopology X) AddCommGrpCat.{u})).shortExact)).δ q (q + 1) rfl ≫
        (@InjectiveResolution.isoRightDerivedObj _ _ _ _ _ _ _ _ I₁
        (Sheaf.Γ (Opens.grothendieckTopology X) AddCommGrpCat.{u}) ((constantSheafΓAdj (Opens.grothendieckTopology X) AddCommGrpCat.{u}).right_adjoint_additive) (q + 1)).inv =
      (@InjectiveResolution.isoRightDerivedObj _ _ _ _ _ _ _ _ J₃
        (Sheaf.Γ (Opens.grothendieckTopology X) AddCommGrpCat.{u}) ((constantSheafΓAdj (Opens.grothendieckTopology X) AddCommGrpCat.{u}).right_adjoint_additive) q).hom ≫
        (HomologicalComplex.shortExact_of_degreewise_shortExact
          ((ShortComplex.mk fJ.hom gJ.hom wJ).map
            ((Sheaf.Γ (Opens.grothendieckTopology X) AddCommGrpCat.{u}).mapHomologicalComplex
              (ComplexShape.up ℕ)))
          (fun n => ((splitJ n).map
            (Sheaf.Γ (Opens.grothendieckTopology X) AddCommGrpCat.{u})).shortExact)).δ q (q + 1) rfl ≫
        (@InjectiveResolution.isoRightDerivedObj _ _ _ _ _ _ _ _ J₁
        (Sheaf.Γ (Opens.grothendieckTopology X) AddCommGrpCat.{u}) ((constantSheafΓAdj (Opens.grothendieckTopology X) AddCommGrpCat.{u}).right_adjoint_additive) (q + 1)).inv := by
  have hI := HomologicalComplex.shortExact_of_degreewise_shortExact
    ((ShortComplex.mk fI.hom gI.hom wI).map
      ((Sheaf.Γ (Opens.grothendieckTopology X) AddCommGrpCat.{u}).mapHomologicalComplex
        (ComplexShape.up ℕ)))
    (fun n => ((splitI n).map
      (Sheaf.Γ (Opens.grothendieckTopology X) AddCommGrpCat.{u})).shortExact)
  have hJ := HomologicalComplex.shortExact_of_degreewise_shortExact
    ((ShortComplex.mk fJ.hom gJ.hom wJ).map
      ((Sheaf.Γ (Opens.grothendieckTopology X) AddCommGrpCat.{u}).mapHomologicalComplex
        (ComplexShape.up ℕ)))
    (fun n => ((splitJ n).map
      (Sheaf.Γ (Opens.grothendieckTopology X) AddCommGrpCat.{u})).shortExact)
  let Γ := Sheaf.Γ (Opens.grothendieckTopology X) AddCommGrpCat.{u}
  let F := Γ.mapHomologicalComplex (ComplexShape.up ℕ)
  let R := (ShortComplex.mk fI.hom gI.hom wI).map F
  let T := (ShortComplex.mk fJ.hom gJ.hom wJ).map F
  have hR : R.ShortExact := hI
  have hT : T.ShortExact := hJ
  obtain ⟨a₁, a₂, a₃, hcomm_f, hcomm_g⟩ :=
    exists_coherent_resolution_comparison S I₁ I₂ I₃ fI gI wI splitI
      J₁ J₂ J₃ fJ gJ wJ splitJ
  have hcomm_f' : R.f ≫ F.map a₂.hom = F.map a₁.hom ≫ T.f := by
    have h := congrArg (fun z => F.map z) hcomm_f
    simp only [Functor.map_comp] at h
    show F.map fI.hom ≫ F.map a₂.hom = F.map a₁.hom ≫ F.map fJ.hom
    exact h
  have hcomm_g' : R.g ≫ F.map a₃.hom = F.map a₂.hom ≫ T.g := by
    have h := congrArg (fun z => F.map z) hcomm_g
    simp only [Functor.map_comp] at h
    show F.map gI.hom ≫ F.map a₃.hom = F.map a₂.hom ≫ F.map gJ.hom
    exact h
  let φ : R ⟶ T := ShortComplex.Hom.mk
    (F.map a₁.hom) (F.map a₂.hom) (F.map a₃.hom) hcomm_f'.symm hcomm_g'.symm
  have h_boundary := HomologicalComplex.HomologySequence.δ_naturality φ hR hT q (q + 1) rfl
  have hcomm₁ : I₁.ι.f 0 ≫ a₁.hom.f 0 = 𝟙 S.X₁ ≫ J₁.ι.f 0 := by
    simpa using congrArg (fun z => z.f 0)
      (InjectiveResolution.Hom.ι_comp_hom a₁)
  have hcomm₃ : I₃.ι.f 0 ≫ a₃.hom.f 0 = 𝟙 S.X₃ ≫ J₃.ι.f 0 := by
    simpa using congrArg (fun z => z.f 0)
      (InjectiveResolution.Hom.ι_comp_hom a₃)
  have hnat₁ := InjectiveResolution.isoRightDerivedObj_hom_naturality
    (𝟙 S.X₁) I₁ J₁ a₁.hom hcomm₁ Γ (q + 1)
  have hnat₃ := InjectiveResolution.isoRightDerivedObj_hom_naturality
    (𝟙 S.X₃) I₃ J₃ a₃.hom hcomm₃ Γ q
  have hnat₁' : (Γ.rightDerived (q + 1)).map (𝟙 S.X₁) ≫
      (J₁.isoRightDerivedObj Γ (q + 1)).hom =
        (I₁.isoRightDerivedObj Γ (q + 1)).hom ≫
          HomologicalComplex.homologyMap (F.map a₁.hom) (q + 1) := by
    simpa only [Functor.comp_map, HomologicalComplex.homologyFunctor] using hnat₁
  have hnat₃' : (Γ.rightDerived q).map (𝟙 S.X₃) ≫
      (J₃.isoRightDerivedObj Γ q).hom =
        (I₃.isoRightDerivedObj Γ q).hom ≫
          HomologicalComplex.homologyMap (F.map a₃.hom) q := by
    simpa only [Functor.comp_map, HomologicalComplex.homologyFunctor] using hnat₃
  have h₁ : HomologicalComplex.homologyMap (F.map a₁.hom) (q + 1) ≫
      (J₁.isoRightDerivedObj Γ (q + 1)).inv =
        (I₁.isoRightDerivedObj Γ (q + 1)).inv := by
    calc
      _ = (I₁.isoRightDerivedObj Γ (q + 1)).inv ≫
          (I₁.isoRightDerivedObj Γ (q + 1)).hom ≫
          HomologicalComplex.homologyMap (F.map a₁.hom) (q + 1) ≫
          (J₁.isoRightDerivedObj Γ (q + 1)).inv := by simp [Category.assoc]
      _ = (I₁.isoRightDerivedObj Γ (q + 1)).inv ≫
          ((I₁.isoRightDerivedObj Γ (q + 1)).hom ≫
            HomologicalComplex.homologyMap (F.map a₁.hom) (q + 1)) ≫
          (J₁.isoRightDerivedObj Γ (q + 1)).inv := by simp [Category.assoc]
      _ = (I₁.isoRightDerivedObj Γ (q + 1)).inv ≫
          ((Γ.rightDerived (q + 1)).map (𝟙 S.X₁) ≫
            (J₁.isoRightDerivedObj Γ (q + 1)).hom) ≫
          (J₁.isoRightDerivedObj Γ (q + 1)).inv := by rw [← hnat₁']
      _ = _ := by simp
  have h₃ : (I₃.isoRightDerivedObj Γ q).hom ≫
      HomologicalComplex.homologyMap (F.map a₃.hom) q =
        (J₃.isoRightDerivedObj Γ q).hom := by
      simpa using hnat₃'.symm
  calc
    (I₃.isoRightDerivedObj Γ q).hom ≫ hR.δ q (q + 1) rfl ≫
        (I₁.isoRightDerivedObj Γ (q + 1)).inv =
      (I₃.isoRightDerivedObj Γ q).hom ≫ hR.δ q (q + 1) rfl ≫
        (HomologicalComplex.homologyMap (F.map a₁.hom) (q + 1) ≫
          (J₁.isoRightDerivedObj Γ (q + 1)).inv) := by rw [h₁]
    _ = (I₃.isoRightDerivedObj Γ q).hom ≫
        (hR.δ q (q + 1) rfl ≫
          HomologicalComplex.homologyMap (F.map a₁.hom) (q + 1)) ≫
          (J₁.isoRightDerivedObj Γ (q + 1)).inv := by simp [Category.assoc]
    _ = (I₃.isoRightDerivedObj Γ q).hom ≫
        (HomologicalComplex.homologyMap (F.map a₃.hom) q ≫ hT.δ q (q + 1) rfl) ≫
          (J₁.isoRightDerivedObj Γ (q + 1)).inv := by rw [h_boundary]
    _ = ((I₃.isoRightDerivedObj Γ q).hom ≫
        HomologicalComplex.homologyMap (F.map a₃.hom) q) ≫
          hT.δ q (q + 1) rfl ≫ (J₁.isoRightDerivedObj Γ (q + 1)).inv := by
      simp [Category.assoc]
    _ = (J₃.isoRightDerivedObj Γ q).hom ≫ hT.δ q (q + 1) rfl ≫
        (J₁.isoRightDerivedObj Γ (q + 1)).inv := by
      rw [h₃]


end HodgeAtoms
