module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.Sites.Fpqc
public import Mathlib.CategoryTheory.Sites.Descent.IsStack

public noncomputable section

open CategoryTheory Limits AlgebraicGeometry Opposite

namespace HodgeAtoms.HilbertGraph

/-- Gluing a morphism to a fixed scheme along an fppf covering sieve: given, for every
arrow of the sieve, a morphism from the base change of `πC : C ⟶ S` along the arrow to a
fixed scheme `Z`, compatible on overlaps, there is a morphism `C ⟶ Z` restricting to
each of them. -/
@[blueprint "glue_map_to_scheme_along_sieve"]
theorem glueMapToSchemeAlongSieve {S C Z : Scheme.{0}} (πC : C ⟶ S)
    (R₀ : Sieve S) (hR₀ : R₀ ∈ Scheme.fppfTopology S)
    (ψ : ∀ i : R₀.arrows.category, pullback πC i.obj.hom ⟶ Z)
    (hψ : ∀ {i j : R₀.arrows.category} (w : i ⟶ j),
      pullback.map πC i.obj.hom πC j.obj.hom (𝟙 C) w.hom.left (𝟙 S)
        (by simp) (by simp only [Category.comp_id, Over.w w.hom]) ≫ ψ j = ψ i) :
    ∃ ψ₀ : C ⟶ Z, ∀ i, pullback.fst πC i.obj.hom ≫ ψ₀ = ψ i := by
  classical
  haveI : (Over.pullback πC ⋙ Over.forget C).IsContinuous
      (Scheme.fppfTopology.over S) Scheme.fppfTopology :=
    Functor.isContinuous_comp _ _ _ (Scheme.fppfTopology.over C) _
  have hs : Presieve.IsSheaf (Scheme.fppfTopology.over S)
      ((Over.pullback πC ⋙ Over.forget C).op ⋙ yoneda.obj Z) :=
    (Over.pullback πC ⋙ Over.forget C).op_comp_isSheaf_of_types _ _
      (Scheme.fppfTopology.yoneda.obj Z)
  set R₀' := (Sieve.overEquiv (Over.mk (𝟙 S))).symm R₀ with hR₀'_def
  have hR₀' : R₀' ∈ (Scheme.fppfTopology.over S) (Over.mk (𝟙 S)) := by
    rw [GrothendieckTopology.mem_over_iff]
    show Sieve.overEquiv (Over.mk (𝟙 S)) R₀' ∈ Scheme.fppfTopology S
    rw [hR₀'_def, OrderIso.apply_symm_apply]
    exact hR₀
  have hleft : ∀ {T : Over S} (f : T ⟶ Over.mk (𝟙 S)), f.left = T.hom := by
    intro T f
    rw [← Over.w f]
    simp
  have hx : Presieve.FamilyOfElements.Compatible
      (P := (Over.pullback πC ⋙ Over.forget C).op ⋙ yoneda.obj Z)
      (fun {T : Over S} (f : T ⟶ Over.mk (𝟙 S)) (hf : R₀'.arrows f) =>
        (pullbackSymmetry T.hom πC).hom ≫
          ψ ⟨T, by
            have h1 : R₀.arrows f.left := (Sieve.overEquiv_symm_iff R₀ f).mp hf
            rwa [hleft f] at h1⟩) := by
    intro Y₁ Y₂ W g₁ g₂ f₁ f₂ h₁ h₂ hg
    have hproof : ∀ {Y : Over S} (f : Y ⟶ Over.mk (𝟙 S)), R₀'.arrows f →
        R₀.arrows Y.hom := by
      intro Y f hf
      have h1 : R₀.arrows f.left := (Sieve.overEquiv_symm_iff R₀ f).mp hf
      rwa [hleft f] at h1
    have key : ∀ {W' Y : Over S} (g : W' ⟶ Y) (f : Y ⟶ Over.mk (𝟙 S))
        (hf : R₀'.arrows f),
        ((Over.pullback πC).map g).left ≫
          ((pullbackSymmetry Y.hom πC).hom ≫ ψ ⟨Y, hproof f hf⟩) =
          (pullbackSymmetry W'.hom πC).hom ≫
            ψ ⟨W', by
              have h1 : R₀.arrows (g.left ≫ Y.hom) :=
                R₀.downward_closed (hproof f hf) g.left
              rwa [Over.w g] at h1⟩ := by
      intro W' Y g f hf
      have hW' : R₀.arrows W'.hom := by
        have h1 : R₀.arrows (g.left ≫ Y.hom) :=
          R₀.downward_closed (hproof f hf) g.left
        rwa [Over.w g] at h1
      have hsymm : ((Over.pullback πC).map g).left ≫ (pullbackSymmetry Y.hom πC).hom =
          (pullbackSymmetry W'.hom πC).hom ≫
            pullback.map πC W'.hom πC Y.hom (𝟙 C) g.left (𝟙 S)
              (by simp) (by simp only [Category.comp_id, Over.w g]) := by
        apply pullback.hom_ext <;> simp [Over.pullback]
      calc ((Over.pullback πC).map g).left ≫
            ((pullbackSymmetry Y.hom πC).hom ≫ ψ ⟨Y, hproof f hf⟩) =
          (((Over.pullback πC).map g).left ≫ (pullbackSymmetry Y.hom πC).hom) ≫
            ψ ⟨Y, hproof f hf⟩ := (Category.assoc _ _ _).symm
        _ = ((pullbackSymmetry W'.hom πC).hom ≫
              pullback.map πC W'.hom πC Y.hom (𝟙 C) g.left (𝟙 S)
                (by simp) (by simp only [Category.comp_id, Over.w g])) ≫
              ψ ⟨Y, hproof f hf⟩ :=
            congrArg (· ≫ ψ ⟨Y, hproof f hf⟩) hsymm
        _ = (pullbackSymmetry W'.hom πC).hom ≫ ψ ⟨W', hW'⟩ :=
            (Category.assoc _ _ _).trans
              (congrArg ((pullbackSymmetry W'.hom πC).hom ≫ ·)
                (hψ (ObjectProperty.homMk (X := ⟨W', hW'⟩) (Y := ⟨Y, hproof f hf⟩)
                  (Over.homMk g.left (Over.w g) : W' ⟶ Y))))
    change ((Over.pullback πC).map g₁).left ≫
        ((pullbackSymmetry Y₁.hom πC).hom ≫ ψ ⟨Y₁, hproof f₁ h₁⟩) =
      ((Over.pullback πC).map g₂).left ≫
        ((pullbackSymmetry Y₂.hom πC).hom ≫ ψ ⟨Y₂, hproof f₂ h₂⟩)
    rw [key g₁ f₁ h₁, key g₂ f₂ h₂]
  refine ⟨pullback.lift πC (𝟙 C) (by simp) ≫ (hs R₀' hR₀').amalgamate _ hx,
    fun i => ?_⟩
  have hf : R₀'.arrows (Over.homMk i.obj.hom (by simp) :
      i.obj ⟶ Over.mk (𝟙 S)) := i.property
  have hσ := (hs R₀' hR₀').isAmalgamation hx
    (Over.homMk i.obj.hom (by simp) : i.obj ⟶ Over.mk (𝟙 S)) hf
  have hmap : pullback.fst πC i.obj.hom ≫ pullback.lift πC (𝟙 C) (by simp) =
      (pullbackSymmetry i.obj.hom πC).inv ≫
        ((Over.pullback πC).map (Over.homMk i.obj.hom (by simp) :
          i.obj ⟶ Over.mk (𝟙 S))).left := by
    apply pullback.hom_ext <;> simp [Over.pullback, pullback.condition]
  calc pullback.fst πC i.obj.hom ≫
        (pullback.lift πC (𝟙 C) (by simp) ≫ (hs R₀' hR₀').amalgamate _ hx) =
      (pullback.fst πC i.obj.hom ≫ pullback.lift πC (𝟙 C) (by simp)) ≫
        (hs R₀' hR₀').amalgamate _ hx := (Category.assoc _ _ _).symm
    _ = (pullbackSymmetry i.obj.hom πC).inv ≫
          (((Over.pullback πC).map
            (Over.homMk i.obj.hom (by simp) : i.obj ⟶ Over.mk (𝟙 S))).left ≫
            (hs R₀' hR₀').amalgamate _ hx) := by
        rw [hmap]
        simp only [Category.assoc]
    _ = (pullbackSymmetry i.obj.hom πC).inv ≫
          ((pullbackSymmetry i.obj.hom πC).hom ≫ ψ i) :=
        congrArg ((pullbackSymmetry i.obj.hom πC).inv ≫ ·) hσ
    _ = ψ i := by
        rw [← Category.assoc]
        simp

end HodgeAtoms.HilbertGraph
