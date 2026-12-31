module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.of_alg_space
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import Mathlib.AlgebraicGeometry.Morphisms.Integral
import HodgeAtoms.Nodes.«def».stack_layer.etale_atlas_hom_ext
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.integral_coarse_moduli_space.coarse_moduli_space_separated.coarse_map_universally_closed.glue_well_nigh_affine_coarse_spaces.local_overlap_etale_base_descent_diagonal_equalizer
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.integral_coarse_moduli_space.coarse_moduli_space_separated.coarse_map_universally_closed.glue_well_nigh_affine_coarse_spaces.local_overlap_etale_base_descent_iso_of_factor
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.integral_coarse_moduli_space.coarse_moduli_space_separated.coarse_map_universally_closed.glue_well_nigh_affine_coarse_spaces.local_overlap_etale_base_descent_pullback_sections_injective
import StacksFrontier.AlgebraicGeometry.Morphisms.Syntomic.Etale
import StacksFrontier.CategoryTheory.Sites.YonedaRepresentableMorphism

public noncomputable section

open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- Descent for maps into an algebraic space along the base change of an integral,
surjective scheme morphism with injective structure-sheaf sections along an etale
morphism. Integrality is essential: surjectivity with injective sections alone
makes `q` an epimorphism only for scheme targets, not for arbitrary
algebraic-space targets. The base change of `q` along `φ` is integral and
surjective, the hypothesis says the two maps agree after that base change, and
descent along a surjective integral morphism (Stacks Project, Lemma 81.4.3,
Tag 0GFU) gives equality over `F`. -/
@[blueprint "glue_well_nigh_affine_coarse_spaces_local_overlap_etale_base_descent"]
theorem glueWellNighAffine_localOverlap_etaleBaseDescent (A : AlgSpace.{u})
    (U V : Scheme.{u}) (hU : IsAffine U) (hV : IsAffine V)
    (q : V ⟶ U) (hq_int : IsIntegralHom q) (hq_surj : Surjective q)
    (hq_inj : ∀ O : U.Opens, Function.Injective (q.app O))
    {F : SchemePresheaf.{u}} (hF : IsAlgebraicSpace F)
    (φ : F ⟶ yoneda.obj U) (hφ : MorphismProperty.presheaf @Etale φ)
    (α β : F ⟶ A.obj)
    (h : ∀ (T : Scheme.{u}) (x : F.obj (op T)) (v : T ⟶ V),
      φ.app (op T) x = (v ≫ q) → α.app (op T) x = β.app (op T) x) :
    α = β := by
  classical
  obtain ⟨S, a, ha⟩ := hF.exists_etaleAtlas
  set ψ : S ⟶ U := yonedaEquiv (a ≫ φ) with hψ_def
  have hψmap : yoneda.map ψ = a ≫ φ := by
    ext ⟨T⟩ x
    exact CategoryTheory.map_yonedaEquiv (a ≫ φ) x
  have hψet : Etale ψ := by
    have hcomp : MorphismProperty.presheaf @Etale (a ≫ φ) := by
      refine ⟨fun {T} g => ?_, fun {T E} g fst snd hsq => ?_⟩
      · obtain ⟨E1, snd1, fst1, hsq1⟩ := hφ.rep g
        obtain ⟨E2, snd2, fst2, hsq2⟩ := ha.etale.rep fst1
        refine ⟨E2, snd2 ≫ snd1, fst2, ?_⟩
        have hpaste := hsq2.paste_vert hsq1
        simpa [yoneda.map_comp] using hpaste
      · obtain ⟨E1, snd1, fst1, hsq1⟩ := hφ.rep g
        obtain ⟨E2, snd2, fst2, hsq2⟩ := ha.etale.rep fst1
        have hsq2comp := hsq2.paste_vert hsq1
        haveI : Etale snd2 := ha.etale.property _ _ _ hsq2
        haveI : Etale snd1 := hφ.property _ _ _ hsq1
        set θ : E ⟶ E2 := yonedaEquiv (hsq.isoIsPullback _ _ hsq2comp).hom with hθ_def
        have hθmap : yoneda.map θ = (hsq.isoIsPullback _ _ hsq2comp).hom := by
          rw [hθ_def]
          exact Stacks.CategoryTheory.yoneda_map_yonedaEquiv _
        haveI : IsIso (yoneda.map θ) := by
          rw [hθmap]
          infer_instance
        haveI : IsIso θ :=
          CategoryTheory.Yoneda.fullyFaithful.isIso_of_isIso_map θ
        have hsnd_eq : θ ≫ (snd2 ≫ snd1) = snd := by
          apply CategoryTheory.Yoneda.fullyFaithful.map_injective
          rw [yoneda.map_comp, hθmap]
          have hh := hsq.isoIsPullback_hom_snd _ _ hsq2comp
          simpa [yoneda.map_comp] using hh
        rw [← hsnd_eq]
        infer_instance
    rw [← hψmap] at hcomp
    have hrep := hcomp.rep
    have hsq := hrep.isPullback (𝟙 (yoneda.obj U))
    have hfst_iso : IsIso (hrep.fst' (𝟙 (yoneda.obj U))) := by
      have h1 : IsIso (yoneda.map (hrep.fst' (𝟙 (yoneda.obj U)))) := by
        have h2 := hsq.isIso_fst_of_isIso (by infer_instance)
        simpa using h2
      exact CategoryTheory.Yoneda.fullyFaithful.isIso_of_isIso_map
        (hrep.fst' (𝟙 (yoneda.obj U)))
    have hsnd_eq : hrep.snd (𝟙 (yoneda.obj U)) =
        hrep.fst' (𝟙 (yoneda.obj U)) ≫ ψ := by
      have hw1 : yoneda.map (hrep.snd (𝟙 (yoneda.obj U))) =
          yoneda.map (hrep.fst' (𝟙 (yoneda.obj U))) ≫ (a ≫ φ) := by
        have hw := (hrep.w (𝟙 (yoneda.obj U))).symm
        simp only [hψmap, Category.comp_id] at hw
        rw [← Functor.relativelyRepresentable.map_fst'] at hw
        exact hw
      apply CategoryTheory.Yoneda.fullyFaithful.map_injective
      rw [yoneda.map_comp, hw1]
      exact congrArg _ hψmap.symm
    have hsnd_et : Etale (hrep.fst' (𝟙 (yoneda.obj U)) ≫ ψ) := by
      rw [← hsnd_eq]
      exact hcomp.property _ _ _ (hrep.isPullback _)
    haveI := hfst_iso
    have hψeq : ψ = (asIso (hrep.fst' (𝟙 (yoneda.obj U)))).inv ≫
        (hrep.fst' (𝟙 (yoneda.obj U)) ≫ ψ) := by
      simp [← Category.assoc]
    rw [hψeq]
    haveI : Etale (asIso (hrep.fst' (𝟙 (yoneda.obj U)))).inv := inferInstance
    infer_instance
  set aS : yoneda.obj S ⟶ A.obj := a ≫ α with haS_def
  set bS : yoneda.obj S ⟶ A.obj := a ≫ β with hbS_def
  obtain ⟨E, ι, e, hMono, hLFT, hLQF, hSep, hae, hbe, hlift⟩ :=
    glueWellNighAffine_localOverlap_etaleBaseDescent_diagonalEqualizer A S aS bS
  haveI : Mono ι := hMono
  haveI : LocallyOfFiniteType ι := hLFT
  haveI : LocallyQuasiFinite ι := hLQF
  haveI : IsSeparated ι := hSep
  haveI := hq_int
  haveI : IsIntegralHom (pullback.fst ψ q) := inferInstance
  haveI : Surjective (pullback.fst ψ q) := by
    haveI := hq_surj
    infer_instance
  have hpoint : ∀ (T : Scheme.{u}) (x : T ⟶ pullback ψ q),
      φ.app (op T) (a.app (op T) (x ≫ pullback.fst ψ q)) =
        ((x ≫ pullback.snd ψ q) ≫ q) := by
    intro T x
    have h1 : φ.app (op T) (a.app (op T) (x ≫ pullback.fst ψ q)) =
        (x ≫ pullback.fst ψ q) ≫ ψ := by
      show ((a ≫ φ).app (op T)) (x ≫ pullback.fst ψ q) =
        (x ≫ pullback.fst ψ q) ≫ ψ
      rw [← hψmap]
      simp [yoneda_map_app]
    rw [h1, Category.assoc, Category.assoc, pullback.condition]
  have heqP : yoneda.map (pullback.fst ψ q) ≫ aS =
      yoneda.map (pullback.fst ψ q) ≫ bS := by
    ext ⟨T⟩ x
    show α.app (op T) (a.app (op T) (x ≫ pullback.fst ψ q)) =
      β.app (op T) (a.app (op T) (x ≫ pullback.fst ψ q))
    exact h T _ (x ≫ pullback.snd ψ q) (hpoint T x)
  obtain ⟨l, hl⟩ := hlift (pullback ψ q) (pullback.fst ψ q) heqP
  haveI : Etale ψ := hψet
  have hsecP := glueWellNighAffine_localOverlap_etaleBaseDescent_pullback_sections_injective
    U V hU hV q hq_inj S ψ (Stacks.AlgebraicGeometry.flat_of_etale ψ)
  haveI : IsIso ι :=
    glueWellNighAffine_localOverlap_etaleBaseDescent_iso_of_factor ι
      (pullback.fst ψ q) (by infer_instance) hsecP l hl
  have haSbS : aS = bS := by
    have hinv : yoneda.map (asIso ι).inv ≫ yoneda.map ι = 𝟙 (yoneda.obj S) := by
      rw [← yoneda.map_comp]
      simp
    calc aS = (𝟙 (yoneda.obj S)) ≫ aS := (Category.id_comp aS).symm
      _ = yoneda.map (asIso ι).inv ≫ (yoneda.map ι ≫ aS) := by
          conv_rhs => rw [← Category.assoc, hinv]
      _ = yoneda.map (asIso ι).inv ≫ (yoneda.map ι ≫ bS) := by rw [hae, hbe]
      _ = (𝟙 (yoneda.obj S)) ≫ bS := by rw [← Category.assoc, hinv]
      _ = bS := Category.id_comp bS
  exact etaleAtlas_hom_ext ha A.property.isSheaf
    (haS_def.symm.trans (haSbS.trans hbS_def))

end HodgeAtoms.Stack
