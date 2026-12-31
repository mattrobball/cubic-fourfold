module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.marked_map_groupoids
public import Hironaka.Scheme.ProjectiveBundle.Defs
public import TauCeti.CategoryTheory.Limits.Shapes.Pullback.Section

import HodgeAtoms.Nodes.«def».stack_layer.users.degree_substack.exists_map_descends_fg_subalgebra
import Mathlib.AlgebraicGeometry.Morphisms.QuasiSeparated
import StacksFrontier.AlgebraicGeometry.AmpleLocallyClosed.Basic
import StacksFrontier.AlgebraicGeometry.Chow.RelativeCycles.CompositionPushPull

/-! # Spread out the map after a model of the marked family has been chosen -/

@[expose] public section

open CategoryTheory AlgebraicGeometry Opposite Limits

namespace HodgeAtoms.Stack

universe u

/-- Once the underlying proper flat family and its sections have been spread out, enlarge the
finitely generated base so that the map to a smooth projective target also descends. The family
over the enlarged base is the base change of the supplied model. -/
@[blueprint "degree_substack_map_refinement_spreadout"]
theorem degree_substack_map_refinement_spreadout
    (R : Type u) [CommRing R]
    (Y : Scheme.{u}) (sY : Y ⟶ Spec (.of R))
    [Smooth sY] [IsGrothendieckProjective sY]
    (n : ℕ) (A : Type u) [CommRing A] [Algebra R A]
    (ξ : MarkedMapObject sY (Spec.map (CommRingCat.ofHom (algebraMap R A))) n)
    (A₀ : Subalgebra R A) (hA₀ : A₀.FG)
    (C₀ : Scheme.{u}) (π₀ : C₀ ⟶ Spec (.of A₀))
    (hproper₀ : IsProper π₀) (hflat₀ : Flat π₀)
    (hlfp₀ : LocallyOfFinitePresentation π₀) (hqc₀ : QuasiCompact π₀)
    (hqs₀ : QuasiSeparated π₀)
    (x₀ : Fin n → (Spec (.of A₀) ⟶ C₀))
    (hsection₀ : ∀ i, x₀ i ≫ π₀ = 𝟙 _)
    (φ₀ : Spec (.of A) ⟶ Spec (.of A₀))
    (hφcanonical₀ : φ₀ = Spec.map (CommRingCat.ofHom A₀.val.toRingHom))
    (hφR₀ : φ₀ ≫ Spec.map (CommRingCat.ofHom (algebraMap R A₀)) =
      Spec.map (CommRingCat.ofHom (algebraMap R A)))
    (e₀ : pullback π₀ φ₀ ≅ ξ.of.obj.curve.total)
    (hebase₀ : e₀.hom ≫ ξ.of.obj.curve.toBase = pullback.snd π₀ φ₀)
    (xU₀ : Fin n → (Spec (.of A) ⟶ pullback π₀ φ₀))
    (hxUfst₀ : ∀ i, xU₀ i ≫ pullback.fst π₀ φ₀ = φ₀ ≫ x₀ i)
    (hxUsnd₀ : ∀ i, xU₀ i ≫ pullback.snd π₀ φ₀ = 𝟙 _)
    (hex₀ : ∀ i, xU₀ i ≫ e₀.hom = ξ.of.obj.curve.marking i) :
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
                      ∃ f₁ : C₁ ⟶ Y,
                        ∃ hmapR₁ : f₁ ≫ sY = π₁ ≫
                          Spec.map (CommRingCat.ofHom (algebraMap R A₁)),
                          ∃ φ₁ : Spec (.of A) ⟶ Spec (.of A₁),
                            ∃ hφcanonical₁ : φ₁ =
                              Spec.map (CommRingCat.ofHom A₁.val.toRingHom),
                              ∃ hφR₁ : φ₁ ≫
                                Spec.map (CommRingCat.ofHom (algebraMap R A₁)) =
                                  Spec.map (CommRingCat.ofHom (algebraMap R A)),
                                ∃ e₁ : pullback π₁ φ₁ ≅ ξ.of.obj.curve.total,
                                  ∃ hecompat₁ :
                                    e₁ = pullbackLeftPullbackSndIso π₀ φ₀₁ φ₁ ≪≫
                                      pullback.congrHom rfl (by
                                        rw [hφcanonical₁, hφcanonical₀, ← Spec.map_comp]
                                        rfl) ≪≫ e₀,
                                    ∃ hebase₁ :
                                      e₁.hom ≫ ξ.of.obj.curve.toBase = pullback.snd π₁ φ₁,
                                      ∃ xU₁ : Fin n → (Spec (.of A) ⟶ pullback π₁ φ₁),
                                        ∃ hxUfst₁ : ∀ i,
                                          xU₁ i ≫ pullback.fst π₁ φ₁ = φ₁ ≫ x₁ i,
                                          ∃ hxUsnd₁ : ∀ i,
                                            xU₁ i ≫ pullback.snd π₁ φ₁ = 𝟙 _,
                                            ∃ hex₁ : ∀ i,
                                              xU₁ i ≫ e₁.hom = ξ.of.obj.curve.marking i,
                                              e₁.hom ≫ (ξ.of.obj.map ≫ pullback.fst _ _) =
                                                pullback.fst π₁ φ₁ ≫ f₁ := by
  classical
  haveI := hqc₀
  haveI := hqs₀
  haveI : CompactSpace C₀ :=
    Stacks.AmpleLocallyClosed.compactSpace_of_quasiCompact π₀ hqc₀ inferInstance
  haveI : QuasiSeparatedSpace C₀ := AlgebraicGeometry.quasiSeparatedSpace_of_quasiSeparated π₀
  set hmain : pullback π₀ φ₀ ⟶ Y :=
    e₀.hom ≫ ξ.of.obj.map ≫ pullback.fst sY _ with hhmaindef
  have hhmain : hmain ≫ sY = pullback.snd π₀ φ₀ ≫
      Spec.map (CommRingCat.ofHom (algebraMap R A)) := by
    calc hmain ≫ sY = e₀.hom ≫ ξ.of.obj.map ≫
          pullback.fst sY (Spec.map (CommRingCat.ofHom (algebraMap R A))) ≫ sY := by
          rw [hhmaindef, Category.assoc, Category.assoc]
      _ = e₀.hom ≫ ξ.of.obj.map ≫
          pullback.snd sY (Spec.map (CommRingCat.ofHom (algebraMap R A))) ≫
          Spec.map (CommRingCat.ofHom (algebraMap R A)) := by
          rw [pullback.condition]
      _ = e₀.hom ≫ ξ.of.obj.curve.toBase ≫
          Spec.map (CommRingCat.ofHom (algebraMap R A)) := by
          rw [← Category.assoc ξ.of.obj.map
            (pullback.snd sY (Spec.map (CommRingCat.ofHom (algebraMap R A))))
            (Spec.map (CommRingCat.ofHom (algebraMap R A))), ξ.of.obj.w]
      _ = pullback.snd π₀ φ₀ ≫ Spec.map (CommRingCat.ofHom (algebraMap R A)) := by
          rw [← Category.assoc e₀.hom ξ.of.obj.curve.toBase
            (Spec.map (CommRingCat.ofHom (algebraMap R A))), hebase₀]
  obtain ⟨A₁, hA₁, hA₀₁, f₁, φ₁, hφ₁, hf₁R, l, hlfst, hlsnd, hldesc⟩ :=
    exists_map_descends_fg_subalgebra R A A₀ hA₀ Y sY C₀ π₀ φ₀ hφcanonical₀ hmain hhmain
  haveI := hproper₀
  haveI := hflat₀
  haveI := hlfp₀
  have hproper₁ : IsProper (pullback.snd π₀
      (Spec.map (CommRingCat.ofHom (Subalgebra.inclusion hA₀₁).toRingHom))) :=
    inferInstance
  have hflat₁ : Flat (pullback.snd π₀
      (Spec.map (CommRingCat.ofHom (Subalgebra.inclusion hA₀₁).toRingHom))) :=
    inferInstance
  have hlfp₁ : LocallyOfFinitePresentation (pullback.snd π₀
      (Spec.map (CommRingCat.ofHom (Subalgebra.inclusion hA₀₁).toRingHom))) :=
    inferInstance
  have hqc₁ : QuasiCompact (pullback.snd π₀
      (Spec.map (CommRingCat.ofHom (Subalgebra.inclusion hA₀₁).toRingHom))) :=
    inferInstance
  have hqs₁ : QuasiSeparated (pullback.snd π₀
      (Spec.map (CommRingCat.ofHom (Subalgebra.inclusion hA₀₁).toRingHom))) :=
    inferInstance
  set x₁ : Fin n → (Spec (.of A₁) ⟶ pullback π₀
      (Spec.map (CommRingCat.ofHom (Subalgebra.inclusion hA₀₁).toRingHom))) := fun i =>
    pullbackSection π₀
      (Spec.map (CommRingCat.ofHom (Subalgebra.inclusion hA₀₁).toRingHom)) (Spec.map
        (CommRingCat.ofHom (Subalgebra.inclusion hA₀₁).toRingHom) ≫ x₀ i) (by
      rw [Category.assoc, hsection₀ i]
      simp) with hx₁def
  have hsection₁ : ∀ i, x₁ i ≫ pullback.snd π₀
      (Spec.map (CommRingCat.ofHom (Subalgebra.inclusion hA₀₁).toRingHom)) = 𝟙 _ :=
    fun i => pullbackSection_snd _ _ _ _
  have hφφ : φ₁ ≫ Spec.map (CommRingCat.ofHom (Subalgebra.inclusion hA₀₁).toRingHom) =
      φ₀ := by
    rw [hφ₁, hφcanonical₀, ← Spec.map_comp]
    congr 2
  have hφφ' : ∀ i, φ₁ ≫ Spec.map (CommRingCat.ofHom
      (Subalgebra.inclusion hA₀₁).toRingHom) ≫ x₀ i = φ₀ ≫ x₀ i := fun i => by
    rw [← Category.assoc, hφφ]
  have hφR₁ : φ₁ ≫ Spec.map (CommRingCat.ofHom (algebraMap R A₁)) =
      Spec.map (CommRingCat.ofHom (algebraMap R A)) := by
    rw [hφ₁, ← Spec.map_comp]
    congr 2
  set e₁ : pullback (pullback.snd π₀
        (Spec.map (CommRingCat.ofHom (Subalgebra.inclusion hA₀₁).toRingHom))) φ₁ ≅
      ξ.of.obj.curve.total :=
    pullbackLeftPullbackSndIso π₀
      (Spec.map (CommRingCat.ofHom (Subalgebra.inclusion hA₀₁).toRingHom)) φ₁ ≪≫
      pullback.congrHom rfl hφφ ≪≫ e₀ with he₁def
  have hl_eq : l = (pullbackLeftPullbackSndIso π₀
        (Spec.map (CommRingCat.ofHom (Subalgebra.inclusion hA₀₁).toRingHom)) φ₁).hom ≫
      (pullback.congrHom rfl hφφ).hom := by
    apply pullback.hom_ext
    · rw [hlfst]
      simp only [Category.assoc, Stacks.Chow.pullbackCongrHom_hom_fst,
        pullbackLeftPullbackSndIso_hom_fst]
    · rw [hlsnd]
      simp only [Category.assoc, Stacks.Chow.pullbackCongrHom_hom_snd,
        pullbackLeftPullbackSndIso_hom_snd]
  have he₁hom : e₁.hom = l ≫ e₀.hom := by
    simp only [he₁def, Iso.trans_hom, ← Category.assoc, ← hl_eq]
  have hebase₁ : e₁.hom ≫ ξ.of.obj.curve.toBase =
      pullback.snd (pullback.snd π₀
        (Spec.map (CommRingCat.ofHom (Subalgebra.inclusion hA₀₁).toRingHom))) φ₁ := by
    rw [he₁hom, Category.assoc, hebase₀, hlsnd]
  set xU₁ : Fin n → (Spec (.of A) ⟶ pullback (pullback.snd π₀
      (Spec.map (CommRingCat.ofHom (Subalgebra.inclusion hA₀₁).toRingHom))) φ₁) := fun i =>
    pullbackSection (pullback.snd π₀
      (Spec.map (CommRingCat.ofHom (Subalgebra.inclusion hA₀₁).toRingHom))) φ₁
      (φ₁ ≫ x₁ i) (by
      rw [Category.assoc, hsection₁ i, Category.comp_id]) with hxU₁def
  have hxUfst₁ : ∀ i, xU₁ i ≫ pullback.fst (pullback.snd π₀
      (Spec.map (CommRingCat.ofHom (Subalgebra.inclusion hA₀₁).toRingHom))) φ₁ =
      φ₁ ≫ x₁ i :=
    fun i => pullbackSection_fst _ _ _ _
  have hxUsnd₁ : ∀ i, xU₁ i ≫ pullback.snd (pullback.snd π₀
      (Spec.map (CommRingCat.ofHom (Subalgebra.inclusion hA₀₁).toRingHom))) φ₁ = 𝟙 _ :=
    fun i => pullbackSection_snd _ _ _ _
  have hxUl : ∀ i, xU₁ i ≫ l = xU₀ i := by
    intro i
    apply pullback.hom_ext
    · calc (xU₁ i ≫ l) ≫ pullback.fst π₀ φ₀ = φ₀ ≫ x₀ i := by
            rw [Category.assoc, hlfst, ← Category.assoc]
            simp only [hxU₁def, hx₁def, Category.assoc, pullbackSection_fst, hφφ']
        _ = xU₀ i ≫ pullback.fst π₀ φ₀ := (hxUfst₀ i).symm
    · calc (xU₁ i ≫ l) ≫ pullback.snd π₀ φ₀ = 𝟙 _ := by
            rw [Category.assoc, hlsnd]
            exact pullbackSection_snd _ _ _ _
        _ = xU₀ i ≫ pullback.snd π₀ φ₀ := (hxUsnd₀ i).symm
  have hex₁ : ∀ i, xU₁ i ≫ e₁.hom = ξ.of.obj.curve.marking i := fun i => by
    rw [he₁hom, ← Category.assoc, hxUl i, hex₀ i]
  have hfinal : e₁.hom ≫ (ξ.of.obj.map ≫
        pullback.fst sY (Spec.map (CommRingCat.ofHom (algebraMap R A)))) =
      pullback.fst (pullback.snd π₀
        (Spec.map (CommRingCat.ofHom (Subalgebra.inclusion hA₀₁).toRingHom))) φ₁ ≫ f₁ := by
    calc e₁.hom ≫ (ξ.of.obj.map ≫
          pullback.fst sY (Spec.map (CommRingCat.ofHom (algebraMap R A)))) =
        l ≫ hmain := by rw [he₁hom, hhmaindef, Category.assoc]
      _ = pullback.fst (pullback.snd π₀
          (Spec.map (CommRingCat.ofHom (Subalgebra.inclusion hA₀₁).toRingHom))) φ₁ ≫
          f₁ := hldesc
  exact ⟨A₁, hA₁, hA₀₁, hproper₁, hflat₁, hlfp₁, hqc₁, hqs₁, hsection₁, f₁, hf₁R, φ₁,
    hφ₁, hφR₁, e₁, rfl, hebase₁, xU₁, hxUfst₁, hxUsnd₁, hex₁, hfinal⟩

end HodgeAtoms.Stack
