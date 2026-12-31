module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Homology.DerivedCategory.ShortExact
public import Mathlib.Algebra.Homology.DerivedCategory.FullyFaithful
public import Mathlib.Algebra.Homology.Embedding.CochainComplex

public section
open CategoryTheory Limits Pretriangulated

namespace HodgeAtoms

/-- A morphism of two-term resolutions which is invertible in degree zero
and has quotient P in degree minus one gives a triangle with last term P[1]. -/
theorem coneSpecialization_resolutionTriangle_single {B : Type*} [Category* B] [Abelian B]
    [HasDerivedCategory B] {K L : CochainComplex B ℤ}
    [K.IsStrictlyGE (-1)] [K.IsStrictlyLE 0] [L.IsStrictlyGE (-1)] [L.IsStrictlyLE 0]
    (f : K ⟶ L) {P : B} (g : L.X (-1) ⟶ P) (zero : f.f (-1) ≫ g = 0)
    (hf : IsIso (f.f 0)) (hs : (ShortComplex.mk (f.f (-1)) g zero).ShortExact)
 
    (h : ∀ i, (ComplexShape.up ℤ).Rel i (-1) → L.d i (-1) ≫ g = 0) :
    ∃ v : DerivedCategory.Q.obj ((HomologicalComplex.single B (ComplexShape.up ℤ) (-1)).obj P) ⟶
        (DerivedCategory.Q.obj K)⟦(1 : ℤ)⟧,
      Triangle.mk (DerivedCategory.Q.map f)
        (DerivedCategory.Q.map (HomologicalComplex.mkHomToSingle g h)) v ∈
          distTriang (DerivedCategory B) := by
  let π := HomologicalComplex.mkHomToSingle g h
  have w : f ≫ π = 0 := by
    apply HomologicalComplex.Hom.ext
    funext i
    by_cases e : i = -1
    · subst i
      change f.f (-1) ≫ π.f (-1) = 0
      rw [show π.f (-1) = _ from HomologicalComplex.mkHomToSingle_f g h,
        ← Category.assoc, zero, zero_comp]
    · exact (HomologicalComplex.isZero_single_obj_X (ComplexShape.up ℤ) (-1) P i e).eq_of_tgt _ _
  let S := ShortComplex.mk f π w
  have hS : S.ShortExact := by
    apply HomologicalComplex.shortExact_of_degreewise_shortExact
    intro i
    by_cases e : i = -1
    · subst i
      let e := (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) (-1) P).symm
      have hπ : π.f (-1) = g ≫ e.hom := HomologicalComplex.mkHomToSingle_f g h
      have base {X Y Z Z' : B} {a : X ⟶ Y} {b : Y ⟶ Z} {c : Y ⟶ Z'}
          (e : Z ≅ Z') (hc : c = b ≫ e.hom) (h₁ : a ≫ b = 0) (h₂ : a ≫ c = 0)
          (he : (ShortComplex.mk a b h₁).ShortExact) :
          (ShortComplex.mk a c h₂).ShortExact := by
        refine ShortComplex.shortExact_of_iso (S₁ := ShortComplex.mk a b h₁)
          (ShortComplex.isoMk (Iso.refl _) (Iso.refl _) e ?_ ?_) he
        · exact (Category.id_comp _).trans (Category.comp_id _).symm
        · exact (Category.id_comp _).trans hc
      exact base e hπ zero (congrArg (fun t : K ⟶ _ => t.f (-1)) w) hs
    · have hi : IsIso (f.f i) := by
        rcases lt_trichotomy i 0 with hneg|rfl|hpos
        · exact (K.isZero_of_isStrictlyGE (-1) i (by omega)).isIso
            (L.isZero_of_isStrictlyGE (-1) i (by omega)) _
        · exact hf
        · exact (K.isZero_of_isStrictlyLE 0 i hpos).isIso (L.isZero_of_isStrictlyLE 0 i hpos) _
      have hz := HomologicalComplex.isZero_single_obj_X (ComplexShape.up ℤ) (-1) P i e
      let T := S.map (HomologicalComplex.eval B (ComplexShape.up ℤ) i)
      have hT : IsIso T.f := hi
      have hZ : IsZero T.X₃ := hz
      exact { exact := (T.exact_iff_epi (hZ.eq_of_tgt _ _)).2 (by infer_instance)
              mono_f := (inferInstance : Mono T.f)
              epi_g := hZ.epi T.g }
  exact ⟨_, DerivedCategory.triangleOfSES_distinguished hS⟩

theorem coneSpecialization_resolutionTriangle {B : Type*} [Category* B] [Abelian B]
    [HasDerivedCategory B] {K L : CochainComplex B ℤ}
    [K.IsStrictlyGE (-1)] [K.IsStrictlyLE 0] [L.IsStrictlyGE (-1)] [L.IsStrictlyLE 0]
    (f : K ⟶ L) {P : B} (g : L.X (-1) ⟶ P) (zero : f.f (-1) ≫ g = 0)
    (hf : IsIso (f.f 0)) (hs : (ShortComplex.mk (f.f (-1)) g zero).ShortExact) :
    ∃ (Z : DerivedCategory B) (u : DerivedCategory.Q.obj L ⟶ Z)
      (v : Z ⟶ (DerivedCategory.Q.obj K)⟦(1 : ℤ)⟧),
      Triangle.mk (DerivedCategory.Q.map f) u v ∈ distTriang (DerivedCategory B) ∧
      Nonempty (P ≅ (DerivedCategory.homologyFunctor B (-1)).obj Z) := by
  have h : ∀ i, (ComplexShape.up ℤ).Rel i (-1) → L.d i (-1) ≫ g = 0 := by
    intro i hi
    change i + 1 = -1 at hi
    exact (L.isZero_of_isStrictlyGE (-1) i (by omega)).eq_of_src _ _
  obtain ⟨v,hv⟩ := coneSpecialization_resolutionTriangle_single f g zero hf hs h
  refine ⟨_, _, v, hv, ⟨?_⟩⟩
  exact ((DerivedCategory.singleFunctorCompHomologyFunctorIso B (-1)).app P).symm ≪≫
    (DerivedCategory.homologyFunctor B (-1)).mapIso
      ((DerivedCategory.singleFunctorIsoCompQ B (-1)).app P)

end HodgeAtoms
