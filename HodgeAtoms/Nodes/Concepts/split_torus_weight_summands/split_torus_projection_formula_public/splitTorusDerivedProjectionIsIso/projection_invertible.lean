module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Monoidal.Functor
public import Mathlib.CategoryTheory.Adjunction.Basic
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_projection_formula_public.splitTorusDerivedProjectionIsIso.unit_projection

/-!
# The projection morphism and invertible objects

Let `L` be a monoidal functor with right adjoint `R`. If the projection morphism
`R E ⊗ K ⟶ R (E ⊗ L K)` is an isomorphism, it is one after `K` is tensored with an invertible
object.
-/

public section

open CategoryTheory MonoidalCategory

namespace HodgeAtoms

/-- Tensoring on the right with an invertible object is an equivalence. -/
private theorem tensorRight_isEquivalence_of_invertible {C : Type*} [Category* C]
    [MonoidalCategory C] {K K' : C} (e : K ⊗ K' ≅ 𝟙_ C) (e' : K' ⊗ K ≅ 𝟙_ C) :
    (tensorRight K).IsEquivalence :=
  (CategoryTheory.Equivalence.mk (tensorRight K) (tensorRight K')
    ((rightUnitorNatIso C).symm ≪≫ (tensoringRight C).mapIso e.symm ≪≫ tensorRightTensor K K')
    ((tensorRightTensor K' K).symm ≪≫ (tensoringRight C).mapIso e' ≪≫
      rightUnitorNatIso C)).isEquivalence_functor

variable {A B : Type*} [Category* A] [MonoidalCategory A] [Category* B] [MonoidalCategory B]
  (L : A ⥤ B) [L.Monoidal] {R : B ⥤ A} (adj : L ⊣ R)

/-- The projection morphism is an isomorphism at an invertible object. -/
private theorem isIso_projection_of_invertible (E : B) {K K' : A} (e : K ⊗ K' ≅ 𝟙_ A)
    (e' : K' ⊗ K ≅ 𝟙_ A) :
    IsIso (adj.homEquiv (R.obj E ⊗ K) (E ⊗ L.obj K)
      ((Functor.Monoidal.μIso L (R.obj E) K).inv ≫ (adj.counit.app E ⊗ₘ 𝟙 (L.obj K)))) := by
  have hK := tensorRight_isEquivalence_of_invertible e e'
  have hLK := tensorRight_isEquivalence_of_invertible
    (Functor.Monoidal.μIso L K K' ≪≫ L.mapIso e ≪≫ (Functor.Monoidal.εIso L).symm)
    (Functor.Monoidal.μIso L K' K ≪≫ L.mapIso e' ≪≫ (Functor.Monoidal.εIso L).symm)
  rw [isIso_iff_yoneda_map_bijective]
  intro T
  obtain ⟨Z, ⟨i⟩⟩ : ∃ Z : A, Nonempty (Z ⊗ K ≅ T) :=
    ⟨_, ⟨(tensorRight K).objObjPreimageIso T⟩⟩
  have h1 : Function.Bijective (fun d : L.obj Z ⟶ E => adj.homEquiv _ _ d ▷ K) :=
    (Functor.FullyFaithful.ofFullyFaithful (tensorRight K)).homEquiv.bijective.comp
      (adj.homEquiv _ _).bijective
  have h2 : Function.Bijective (fun d : L.obj Z ⟶ E => adj.homEquiv (Z ⊗ K) (E ⊗ L.obj K)
      ((Functor.Monoidal.μIso L Z K).inv ≫ (d ▷ L.obj K))) :=
    (adj.homEquiv _ _).bijective.comp
      (((Functor.Monoidal.μIso L Z K).homFromEquiv).bijective.comp
        (Functor.FullyFaithful.ofFullyFaithful (tensorRight (L.obj K))).homEquiv.bijective)
  have h3 : Function.Bijective (fun x : Z ⊗ K ⟶ R.obj E ⊗ K => x ≫
      adj.homEquiv (R.obj E ⊗ K) (E ⊗ L.obj K)
        ((Functor.Monoidal.μIso L (R.obj E) K).inv ≫ (adj.counit.app E ⊗ₘ 𝟙 (L.obj K)))) := by
    refine (Function.Bijective.of_comp_iff _ h1).mp ?_
    convert h2 using 1
    funext d
    exact homEquiv_whiskerRight_projection L adj d
  constructor
  · intro x y hxy
    refine (cancel_epi i.hom).mp (h3.injective ?_)
    simpa only [Category.assoc] using congrArg (i.hom ≫ ·) hxy
  · intro y
    obtain ⟨x, hx⟩ := h3.surjective (i.hom ≫ y)
    refine ⟨i.inv ≫ x, ?_⟩
    have hx' := congrArg (i.inv ≫ ·) hx
    simpa only [Category.assoc, Iso.inv_hom_id_assoc] using hx'

/-- The projection morphism is an isomorphism at an invertible object (public wrapper). -/
@[blueprint "projection_morphism_iso_of_invertible"]
theorem isIso_projection_of_invertible_public (E : B) {K K' : A} (e : K ⊗ K' ≅ 𝟙_ A)
    (e' : K' ⊗ K ≅ 𝟙_ A) :
    IsIso (adj.homEquiv (R.obj E ⊗ K) (E ⊗ L.obj K)
      ((Functor.Monoidal.μIso L (R.obj E) K).inv ≫ (adj.counit.app E ⊗ₘ 𝟙 (L.obj K)))) :=
  isIso_projection_of_invertible L adj E e e'

/-- The projection morphism at a tensor product `K ⊗ K'` is, up to the associativity and tensor
comparisons, the composite of the projection morphism at `K` and the one at `K'`. -/
private theorem projection_tensor (E : B) (K K' : A) :
    adj.homEquiv (R.obj E ⊗ (K ⊗ K')) (E ⊗ L.obj (K ⊗ K'))
        ((Functor.Monoidal.μIso L (R.obj E) (K ⊗ K')).inv ≫
          (adj.counit.app E ⊗ₘ 𝟙 (L.obj (K ⊗ K')))) ≫
      R.map (E ◁ (Functor.Monoidal.μIso L K K').inv ≫ (α_ E (L.obj K) (L.obj K')).inv) =
    (α_ (R.obj E) K K').inv ≫
      (adj.homEquiv (R.obj E ⊗ K) (E ⊗ L.obj K)
        ((Functor.Monoidal.μIso L (R.obj E) K).inv ≫ (adj.counit.app E ⊗ₘ 𝟙 (L.obj K))) ▷ K') ≫
      adj.homEquiv (R.obj (E ⊗ L.obj K) ⊗ K') ((E ⊗ L.obj K) ⊗ L.obj K')
        ((Functor.Monoidal.μIso L (R.obj (E ⊗ L.obj K)) K').inv ≫
          (adj.counit.app (E ⊗ L.obj K) ⊗ₘ 𝟙 (L.obj K'))) := by
  rw [homEquiv_whiskerRight_projection L adj, ← Adjunction.homEquiv_naturality_right,
    ← Adjunction.homEquiv_naturality_left]
  congr 1
  simp only [Functor.Monoidal.μIso_inv, tensorHom_id, comp_whiskerRight, Category.assoc]
  rw [← whisker_exchange_assoc, associator_inv_naturality_left,
    Functor.OplaxMonoidal.associativity_inv_assoc]

/-- If the projection morphism is an isomorphism at `K`, it is one at `K ⊗ K'` for every invertible
object `K'`, and at every object isomorphic to `K ⊗ K'`. -/
@[blueprint "projection_morphism_iso_tensor_invertible"]
theorem isIso_projection_tensor_of_invertible (E : B) {K K' K₁ : A} {K'' : A}
    (e : K' ⊗ K'' ≅ 𝟙_ A) (e' : K'' ⊗ K' ≅ 𝟙_ A) (i : K ⊗ K' ≅ K₁)
    (hK : IsIso (adj.homEquiv (R.obj E ⊗ K) (E ⊗ L.obj K)
      ((Functor.Monoidal.μIso L (R.obj E) K).inv ≫ (adj.counit.app E ⊗ₘ 𝟙 (L.obj K))))) :
    IsIso (adj.homEquiv (R.obj E ⊗ K₁) (E ⊗ L.obj K₁)
      ((Functor.Monoidal.μIso L (R.obj E) K₁).inv ≫ (adj.counit.app E ⊗ₘ 𝟙 (L.obj K₁)))) := by
  have h1 := isIso_projection_of_invertible L adj (E ⊗ L.obj K) e e'
  have h2 := projection_tensor L adj E K K'
  have h3 : IsIso (adj.homEquiv (R.obj E ⊗ (K ⊗ K')) (E ⊗ L.obj (K ⊗ K'))
        ((Functor.Monoidal.μIso L (R.obj E) (K ⊗ K')).inv ≫
          (adj.counit.app E ⊗ₘ 𝟙 (L.obj (K ⊗ K'))))) := by
    rw [← isIso_comp_right_iff _ (R.map (E ◁ (Functor.Monoidal.μIso L K K').inv ≫
      (α_ E (L.obj K) (L.obj K')).inv)), h2]
    infer_instance
  have h4 : (R.obj E ◁ i.hom) ≫ adj.homEquiv (R.obj E ⊗ K₁) (E ⊗ L.obj K₁)
      ((Functor.Monoidal.μIso L (R.obj E) K₁).inv ≫ (adj.counit.app E ⊗ₘ 𝟙 (L.obj K₁))) =
      adj.homEquiv (R.obj E ⊗ (K ⊗ K')) (E ⊗ L.obj (K ⊗ K'))
        ((Functor.Monoidal.μIso L (R.obj E) (K ⊗ K')).inv ≫
          (adj.counit.app E ⊗ₘ 𝟙 (L.obj (K ⊗ K')))) ≫ R.map (E ◁ L.map i.hom) := by
    rw [← Adjunction.homEquiv_naturality_right, ← Adjunction.homEquiv_naturality_left]
    congr 1
    simp only [Functor.Monoidal.μIso_inv, tensorHom_id, Category.assoc]
    rw [← whisker_exchange, Functor.OplaxMonoidal.δ_natural_right_assoc]
  rw [← isIso_comp_left_iff (R.obj E ◁ i.hom), h4]
  infer_instance

end HodgeAtoms
