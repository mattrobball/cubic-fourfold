module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.extension_path
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.extension_path.api

public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated

namespace HodgeAtoms.Stack

variable {C : Type*} [Category* C] [Preadditive C] [HasZeroObject C] [HasShift C ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]

/-- With a single summand, an object isomorphic to the centre, with partial
sum isomorphic to that summand, is on the way to the total object. -/
theorem bigJFixed_extension_seed (good : C → Prop) {X Z : C} (Pi : Fin 1 → C)
    (mi : ∀ i, Pi i ⟶ X⟦(1 : ℤ)⟧) {G₀ : C} (p₀ : X ⟶ G₀) (w₀ : Z ⟶ G₀) {G P : C}
    {p : X ⟶ G} (t : G ⟶ P) {w : Z ⟶ G} (a : G ≅ G₀) (j : P ≅ Pi 0)
    (hp : p ≫ a.hom = p₀) (hw : w ≫ a.hom = w₀) :
    bigJFixed_extension_path good Pi mi p₀ w₀ p t w (j.hom ≫ biproduct.ι Pi 0) := by
  subst hp hw
  rw [bigJFixed_extension_path_iff]
  intro E hE e U i v u y h2 h3 hiu R Y pc tc dc hc c₀ hc₀ v₀ hv₀
  subst hc₀
  have hz : IsZero (⨁ fun j : Fin 0 => Pi j.succ) :=
    (IsZero.iff_id_eq_zero _).2 (biproduct.hom_ext _ _ fun j => j.elim0)
  have hinr : IsIso (biprod.inr : E ⟶ (⨁ fun j : Fin 0 => Pi j.succ) ⊞ E) :=
    (isoZeroBiprod hz).isIso_hom
  have hcomm : (e ≫ p⟦(1 : ℤ)⟧') ≫ a.hom⟦(1 : ℤ)⟧' =
      (biprod.inr : E ⟶ (⨁ fun j : Fin 0 => Pi j.succ) ⊞ E) ≫
        biprod.desc (biproduct.desc fun j : Fin 0 => mi j.succ) e ≫ (p ≫ a.hom)⟦(1 : ℤ)⟧' := by
    rw [biprod.inr_desc_assoc, Category.assoc, CategoryTheory.Functor.map_comp]
  obtain ⟨C', hC₁, hC₂⟩ : ∃ C' : U ⟶ R, i ≫ C' = a.hom ≫ c₀ ∧ v ≫ biprod.inr = C' ≫ v₀ :=
    complete_distinguished_triangle_morphism₂ _ _ h2 hv₀ a.hom biprod.inr hcomm
  have hC' : IsIso C' := by
    let φ : Triangle.mk i v (e ≫ p⟦(1 : ℤ)⟧') ⟶ Triangle.mk c₀ v₀
        (biprod.desc (biproduct.desc fun j : Fin 0 => mi j.succ) e ≫ (p ≫ a.hom)⟦(1 : ℤ)⟧') :=
      { hom₁ := a.hom
        hom₂ := C'
        hom₃ := biprod.inr
        comm₁ := hC₁
        comm₂ := hC₂
        comm₃ := hcomm }
    exact isIso₂_of_isIso₁₃ φ h2 hv₀ (inferInstanceAs (IsIso a.hom)) hinr
  have h1x : (p ≫ i) ≫ C' = 𝟙 X ≫ (p ≫ a.hom) ≫ c₀ := by
    simp only [Category.assoc, Category.id_comp, hC₁]
  obtain ⟨J₀, hJ₁, hJ₂⟩ : ∃ J₀ : P ⊞ E ⟶ Y, u ≫ J₀ = C' ≫ tc ∧
      y ≫ (𝟙 X)⟦(1 : ℤ)⟧' = J₀ ≫ dc :=
    complete_distinguished_triangle_morphism _ _ h3 hc (𝟙 X) C' h1x
  have hJ₀ : IsIso J₀ := by
    let φ : Triangle.mk (p ≫ i) u y ⟶ Triangle.mk ((p ≫ a.hom) ≫ c₀) tc dc :=
      { hom₁ := 𝟙 X
        hom₂ := C'
        hom₃ := J₀
        comm₁ := h1x
        comm₂ := hJ₁
        comm₃ := hJ₂ }
    exact isIso₃_of_isIso₁₂ φ h3 hc (inferInstanceAs (IsIso (𝟙 X))) hC'
  have hι : IsIso (biproduct.ι Pi 0) := ⟨⟨biproduct.π Pi 0, biproduct.ι_π_self Pi 0, by
    refine biproduct.hom_ext' _ _ fun k => ?_
    obtain rfl : k = 0 := Subsingleton.elim _ _
    rw [biproduct.ι_π_self_assoc, Category.comp_id]⟩⟩
  have hd : IsIso (biprod.map (j.hom ≫ biproduct.ι Pi 0) (𝟙 E)) :=
    (biprod.mapIso (j ≪≫ asIso (biproduct.ι Pi 0)) (Iso.refl E)).isIso_hom
  obtain ⟨J, hJ⟩ : ∃ J : (⨁ Pi) ⊞ E ≅ Y,
      biprod.map (j.hom ≫ biproduct.ι Pi 0) (𝟙 E) ≫ J.hom = J₀ :=
    ⟨(asIso (biprod.map (j.hom ≫ biproduct.ι Pi 0) (𝟙 E))).symm ≪≫ asIso J₀,
      IsIso.hom_inv_id_assoc _ _⟩
  refine ⟨C', J, ?_, ?_, ?_, ?_, fun k => k.elim0⟩
  · simp only [Category.assoc, hC₁]
  · simp only [Category.assoc, hC₁]
  · rw [hJ, hJ₁]
  · rw [reassoc_of% hJ, ← hJ₂, CategoryTheory.Functor.map_id, Category.comp_id]

end HodgeAtoms.Stack
