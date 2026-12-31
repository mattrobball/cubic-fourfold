module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.Morphisms.FinitePresentation
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import TauCeti.CategoryTheory.Limits.Shapes.Pullback.Section
import HodgeAtoms.Nodes.«def».stack_layer.users.degree_substack.degree_substack_curve_family_proper_flat_bridge

public section

open CategoryTheory AlgebraicGeometry Opposite Limits

namespace HodgeAtoms.Stack

universe u

/-- Refine a finite-presentation model so that properness and flatness hold at the model stage. -/
@[blueprint "degree_substack_curve_family_proper_flat_refinement"]
theorem degree_substack_curve_family_proper_flat_refinement
    (R : Type u) [CommRing R] (A : Type u) [CommRing A] [Algebra R A]
    (C : Scheme.{u}) (π : C ⟶ Spec (.of A))
    (hproper : IsProper π) (hflat : Flat π)
    (n : ℕ) (x : Fin n → (Spec (.of A) ⟶ C))
    (hsection : ∀ i, x i ≫ π = 𝟙 _)
    (A₀ : Subalgebra R A) (hA₀ : A₀.FG)
    (C₀ : Scheme.{u}) (π₀ : C₀ ⟶ Spec (.of A₀))
    (hlfp₀ : LocallyOfFinitePresentation π₀)
    (hqc₀ : QuasiCompact π₀) (hqs₀ : QuasiSeparated π₀)
    (x₀ : Fin n → (Spec (.of A₀) ⟶ C₀))
    (hsection₀ : ∀ i, x₀ i ≫ π₀ = 𝟙 _)
    (φ₀ : Spec (.of A) ⟶ Spec (.of A₀))
    (hφcanonical₀ : φ₀ = Spec.map (CommRingCat.ofHom A₀.val.toRingHom))
    (hφR₀ : φ₀ ≫ Spec.map (CommRingCat.ofHom (algebraMap R A₀)) =
      Spec.map (CommRingCat.ofHom (algebraMap R A)))
    (e₀ : pullback π₀ φ₀ ≅ C)
    (hebase₀ : e₀.hom ≫ π = pullback.snd π₀ φ₀)
    (xU₀ : Fin n → (Spec (.of A) ⟶ pullback π₀ φ₀))
    (hxUfst₀ : ∀ i, xU₀ i ≫ pullback.fst π₀ φ₀ = φ₀ ≫ x₀ i)
    (hxUsnd₀ : ∀ i, xU₀ i ≫ pullback.snd π₀ φ₀ = 𝟙 _)
    (hxUe₀ : ∀ i, xU₀ i ≫ e₀.hom = x i) :
    ∃ A₁ : Subalgebra R A,
      ∃ hA₁ : A₁.FG,
        ∃ hA₀₁ : A₀ ≤ A₁,
          let φ₀₁ : Spec (.of A₁) ⟶ Spec (.of A₀) :=
            Spec.map (CommRingCat.ofHom (Subalgebra.inclusion hA₀₁).toRingHom)
          let C₁ : Scheme.{u} := pullback π₀ φ₀₁
          let π₁ : C₁ ⟶ Spec (.of A₁) := pullback.snd π₀ φ₀₁
          ∃ hproper₁ : IsProper π₁,
            ∃ hflat₁ : Flat π₁,
              ∃ hlfp₁ : LocallyOfFinitePresentation π₁,
                ∃ hqc₁ : QuasiCompact π₁,
                  ∃ hqs₁ : QuasiSeparated π₁,
                    let x₁ : Fin n → (Spec (.of A₁) ⟶ C₁) := fun i =>
                      pullbackSection π₀ φ₀₁ (φ₀₁ ≫ x₀ i) (by
                        rw [Category.assoc, hsection₀ i]
                        simp)
                    ∃ hsection₁ : ∀ i, x₁ i ≫ π₁ = 𝟙 _,
                      ∃ φ₁ : Spec (.of A) ⟶ Spec (.of A₁),
                        ∃ hφcanonical₁ : φ₁ = Spec.map (CommRingCat.ofHom A₁.val.toRingHom),
                          ∃ hφR₁ : φ₁ ≫
                            Spec.map (CommRingCat.ofHom (algebraMap R A₁)) =
                              Spec.map (CommRingCat.ofHom (algebraMap R A)),
                            ∃ e₁ : pullback π₁ φ₁ ≅ C,
                              ∃ hebase₁ : e₁.hom ≫ π = pullback.snd π₁ φ₁,
                                ∃ xU₁ : Fin n → (Spec (.of A) ⟶ pullback π₁ φ₁),
                                  ∃ hxUfst₁ : ∀ i,
                                    xU₁ i ≫ pullback.fst π₁ φ₁ = φ₁ ≫ x₁ i,
                                    ∃ hxUsnd₁ : ∀ i,
                                      xU₁ i ≫ pullback.snd π₁ φ₁ = 𝟙 _,
                                      ∀ i, xU₁ i ≫ e₁.hom = x i := by
  obtain ⟨A₁, hA₁, hA₀₁, hproper₁, hflat₁⟩ :=
    degree_substack_curve_family_proper_flat_bridge R A C π hproper hflat A₀ hA₀ C₀ π₀
      hlfp₀ hqc₀ hqs₀ φ₀ hφcanonical₀ e₀ hebase₀
  have hφcomp : Spec.map (CommRingCat.ofHom A₁.val.toRingHom) ≫
        Spec.map (CommRingCat.ofHom (Subalgebra.inclusion hA₀₁).toRingHom) = φ₀ := by
    rw [hφcanonical₀, ← Spec.map_comp]
    rfl
  have hφR : Spec.map (CommRingCat.ofHom A₁.val.toRingHom) ≫
        Spec.map (CommRingCat.ofHom (algebraMap R A₁)) =
      Spec.map (CommRingCat.ofHom (algebraMap R A)) := by
    rw [← Spec.map_comp]
    rfl
  have hfst_eq : ∀ {a b : Spec (.of A) ⟶ Spec (.of A₀)} (h : a = b),
      eqToHom (congrArg (fun g => pullback π₀ g) h) ≫ pullback.fst π₀ b = pullback.fst π₀ a := by
    intro a b h
    cases h
    simp
  have hsnd_eq : ∀ {a b : Spec (.of A) ⟶ Spec (.of A₀)} (h : a = b),
      eqToHom (congrArg (fun g => pullback π₀ g) h) ≫ pullback.snd π₀ b = pullback.snd π₀ a := by
    intro a b h
    cases h
    simp
  let e₁ : pullback (pullback.snd π₀
        (Spec.map (CommRingCat.ofHom (Subalgebra.inclusion hA₀₁).toRingHom)))
        (Spec.map (CommRingCat.ofHom A₁.val.toRingHom)) ≅ C :=
    pullbackLeftPullbackSndIso π₀ _ _ ≪≫
      eqToIso (congrArg (fun g => pullback π₀ g) hφcomp) ≪≫ e₀
  have hebase₁ : e₁.hom ≫ π =
      pullback.snd (pullback.snd π₀
        (Spec.map (CommRingCat.ofHom (Subalgebra.inclusion hA₀₁).toRingHom)))
        (Spec.map (CommRingCat.ofHom A₁.val.toRingHom)) := by
    have step1 : e₁.hom ≫ π =
        (pullbackLeftPullbackSndIso π₀
          (Spec.map (CommRingCat.ofHom (Subalgebra.inclusion hA₀₁).toRingHom))
          (Spec.map (CommRingCat.ofHom A₁.val.toRingHom))).hom ≫
          pullback.snd π₀ (Spec.map (CommRingCat.ofHom A₁.val.toRingHom) ≫
            Spec.map (CommRingCat.ofHom (Subalgebra.inclusion hA₀₁).toRingHom)) := by
      show ((pullbackLeftPullbackSndIso π₀ _ _).hom ≫
          eqToHom (congrArg (fun g => pullback π₀ g) hφcomp) ≫ e₀.hom) ≫ π = _
      rw [Category.assoc, Category.assoc, hebase₀, hsnd_eq hφcomp]
    rw [step1]
    exact pullbackLeftPullbackSndIso_hom_snd _ _ _
  let u : Fin n → (Spec (.of A) ⟶ pullback π₀
      (Spec.map (CommRingCat.ofHom (Subalgebra.inclusion hA₀₁).toRingHom))) := fun i =>
    pullback.lift (xU₀ i ≫ pullback.fst π₀ φ₀)
      (Spec.map (CommRingCat.ofHom A₁.val.toRingHom)) (by
        rw [Category.assoc, pullback.condition, ← Category.assoc, hxUsnd₀ i,
          Category.id_comp, hφcomp])
  have hu : ∀ i, u i =
      Spec.map (CommRingCat.ofHom A₁.val.toRingHom) ≫
        pullbackSection π₀
          (Spec.map (CommRingCat.ofHom (Subalgebra.inclusion hA₀₁).toRingHom))
          (Spec.map (CommRingCat.ofHom (Subalgebra.inclusion hA₀₁).toRingHom) ≫ x₀ i)
          (by rw [Category.assoc, hsection₀ i]; simp) := by
    intro i
    apply pullback.hom_ext
    · show (pullback.lift _ _ _) ≫ pullback.fst _ _ = _
      rw [pullback.lift_fst, Category.assoc, pullbackSection_fst, ← Category.assoc,
        hφcomp]
      exact hxUfst₀ i
    · show (pullback.lift _ _ _) ≫ pullback.snd _ _ = _
      rw [pullback.lift_snd, Category.assoc, pullbackSection_snd, Category.comp_id]
  let xU₁ : Fin n → (Spec (.of A) ⟶ pullback (pullback.snd π₀
        (Spec.map (CommRingCat.ofHom (Subalgebra.inclusion hA₀₁).toRingHom)))
        (Spec.map (CommRingCat.ofHom A₁.val.toRingHom))) := fun i =>
    pullback.lift (u i) (𝟙 _) (by
      show u i ≫ pullback.snd π₀ _ = 𝟙 _ ≫ _
      rw [Category.id_comp]
      exact pullback.lift_snd _ _ _)
  have hxUfst₁ : ∀ i, xU₁ i ≫ pullback.fst (pullback.snd π₀
        (Spec.map (CommRingCat.ofHom (Subalgebra.inclusion hA₀₁).toRingHom)))
        (Spec.map (CommRingCat.ofHom A₁.val.toRingHom)) =
      Spec.map (CommRingCat.ofHom A₁.val.toRingHom) ≫
        pullbackSection π₀
          (Spec.map (CommRingCat.ofHom (Subalgebra.inclusion hA₀₁).toRingHom))
          (Spec.map (CommRingCat.ofHom (Subalgebra.inclusion hA₀₁).toRingHom) ≫ x₀ i)
          (by rw [Category.assoc, hsection₀ i]; simp) := by
    intro i
    have h1 : xU₁ i ≫ pullback.fst (pullback.snd π₀
          (Spec.map (CommRingCat.ofHom (Subalgebra.inclusion hA₀₁).toRingHom)))
          (Spec.map (CommRingCat.ofHom A₁.val.toRingHom)) = u i :=
      pullback.lift_fst _ _ _
    rw [h1]
    exact hu i
  have hxUsnd₁ : ∀ i, xU₁ i ≫ pullback.snd (pullback.snd π₀
        (Spec.map (CommRingCat.ofHom (Subalgebra.inclusion hA₀₁).toRingHom)))
        (Spec.map (CommRingCat.ofHom A₁.val.toRingHom)) = 𝟙 _ := by
    intro i
    exact pullback.lift_snd _ _ _
  have hxUe₁ : ∀ i, xU₁ i ≫ e₁.hom = x i := by
    intro i
    have hmid : xU₁ i ≫ (pullbackLeftPullbackSndIso π₀
          (Spec.map (CommRingCat.ofHom (Subalgebra.inclusion hA₀₁).toRingHom))
          (Spec.map (CommRingCat.ofHom A₁.val.toRingHom))).hom ≫
        eqToHom (congrArg (fun g => pullback π₀ g) hφcomp) = xU₀ i := by
      apply pullback.hom_ext
      · simp only [Category.assoc]
        rw [hfst_eq hφcomp, pullbackLeftPullbackSndIso_hom_fst, ← Category.assoc]
        have h1 : xU₁ i ≫ pullback.fst (pullback.snd π₀
              (Spec.map (CommRingCat.ofHom (Subalgebra.inclusion hA₀₁).toRingHom)))
              (Spec.map (CommRingCat.ofHom A₁.val.toRingHom)) = u i :=
          pullback.lift_fst _ _ _
        have h2 : u i ≫ pullback.fst π₀
              (Spec.map (CommRingCat.ofHom (Subalgebra.inclusion hA₀₁).toRingHom)) =
            xU₀ i ≫ pullback.fst π₀ φ₀ :=
          pullback.lift_fst _ _ _
        rw [h1, h2]
      · simp only [Category.assoc]
        rw [hsnd_eq hφcomp, pullbackLeftPullbackSndIso_hom_snd]
        rw [hxUsnd₁ i, hxUsnd₀ i]
    calc xU₁ i ≫ e₁.hom =
          (xU₁ i ≫ (pullbackLeftPullbackSndIso π₀ _ _).hom ≫
            eqToHom (congrArg (fun g => pullback π₀ g) hφcomp)) ≫ e₀.hom := by
          show xU₁ i ≫ ((pullbackLeftPullbackSndIso π₀ _ _).hom ≫
              eqToHom (congrArg (fun g => pullback π₀ g) hφcomp) ≫ e₀.hom) = _
          simp only [Category.assoc]
      _ = xU₀ i ≫ e₀.hom := congrArg (· ≫ e₀.hom) hmid
      _ = x i := hxUe₀ i
  refine ⟨A₁, hA₁, hA₀₁, hproper₁, hflat₁, inferInstance, inferInstance, inferInstance,
    fun i => pullbackSection_snd _ _ _
      (by rw [Category.assoc, hsection₀ i]; simp),
    Spec.map (CommRingCat.ofHom A₁.val.toRingHom), rfl, hφR, e₁, hebase₁, xU₁,
    hxUfst₁, hxUsnd₁, hxUe₁⟩

end HodgeAtoms.Stack
