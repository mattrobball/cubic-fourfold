module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_dualizing_line.local_orientation_comparison_exists.affine_cotangent_comparison_homotopy

public section

open CategoryTheory
open scoped TensorProduct

namespace HodgeAtoms

universe u

/-- Composing two affine cotangent comparison maps, with the self-base-change
identification between them, gives the comparison for the composite lift up
to homotopy. Independence of the final lift is Mathlib's `Hom.sub` homotopy. -/
@[blueprint "affine_cotangent_chain_comp_homotopy"]
theorem affineCotangentChain_comp_homotopy
    {R K L : Type u} [CommRing R] [CommRing K] [CommRing L]
    [Algebra R K] [Algebra R L] [Algebra K L] [IsScalarTower R K L]
    (P : Algebra.Extension.{u} R K) (Q T : Algebra.Extension.{u} R L)
    (φ₁ : P.Hom Q) (φ₂ : Q.Hom T) (φ : P.Hom T) :
    let hRel : (ComplexShape.up ℤ).Rel (-1) 0 := by simp
    let dP := ModuleCat.ofHom (P.cotangentComplex.baseChange L)
    let dQ := ModuleCat.ofHom Q.cotangentComplex
    let dQB := ModuleCat.ofHom (Q.cotangentComplex.baseChange L)
    let dT := ModuleCat.ofHom T.cotangentComplex
    let CP := HomologicalComplex.double dP hRel
    let CQ := HomologicalComplex.double dQ hRel
    let CQB := HomologicalComplex.double dQB hRel
    let CT := HomologicalComplex.double dT hRel
    ∀ (f₁ : CP ⟶ CQ) (m : CQ ⟶ CQB) (f₂ : CQB ⟶ CT) (f : CP ⟶ CT),
      (HomologicalComplex.doubleXIso₀ dP hRel).inv ≫ f₁.f (-1) ≫
          (HomologicalComplex.doubleXIso₀ dQ hRel).hom =
        ModuleCat.ofHom ((Algebra.Extension.Cotangent.map φ₁).liftBaseChange L) →
      (HomologicalComplex.doubleXIso₁ dP hRel (by decide)).inv ≫ f₁.f (0) ≫
          (HomologicalComplex.doubleXIso₁ dQ hRel (by decide)).hom =
        ModuleCat.ofHom ((Algebra.Extension.CotangentSpace.map φ₁).liftBaseChange L) →
      (HomologicalComplex.doubleXIso₀ dQ hRel).inv ≫ m.f (-1) ≫
          (HomologicalComplex.doubleXIso₀ dQB hRel).hom =
        (TensorProduct.lid L Q.Cotangent).symm.toModuleIso.hom →
      (HomologicalComplex.doubleXIso₁ dQ hRel (by decide)).inv ≫ m.f (0) ≫
          (HomologicalComplex.doubleXIso₁ dQB hRel (by decide)).hom =
        (TensorProduct.lid L Q.CotangentSpace).symm.toModuleIso.hom →
      (HomologicalComplex.doubleXIso₀ dQB hRel).inv ≫ f₂.f (-1) ≫
          (HomologicalComplex.doubleXIso₀ dT hRel).hom =
        ModuleCat.ofHom ((Algebra.Extension.Cotangent.map φ₂).liftBaseChange L) →
      (HomologicalComplex.doubleXIso₁ dQB hRel (by decide)).inv ≫ f₂.f (0) ≫
          (HomologicalComplex.doubleXIso₁ dT hRel (by decide)).hom =
        ModuleCat.ofHom ((Algebra.Extension.CotangentSpace.map φ₂).liftBaseChange L) →
      (HomologicalComplex.doubleXIso₀ dP hRel).inv ≫ f.f (-1) ≫
          (HomologicalComplex.doubleXIso₀ dT hRel).hom =
        ModuleCat.ofHom ((Algebra.Extension.Cotangent.map φ).liftBaseChange L) →
      (HomologicalComplex.doubleXIso₁ dP hRel (by decide)).inv ≫ f.f (0) ≫
          (HomologicalComplex.doubleXIso₁ dT hRel (by decide)).hom =
        ModuleCat.ofHom ((Algebra.Extension.CotangentSpace.map φ).liftBaseChange L) →
      Nonempty (Homotopy ((f₁ ≫ m) ≫ f₂) f) := by
  intro hRel dP dQ dQB dT CP CQ CQB CT f₁ m f₂ f hf₁₁ hf₁₀ hm₁ hm₀ hf₂₁ hf₂₀ hf₁ hf₀
  have transport {X₀ X₁ X₂ X₃ Y₀ Y₁ Y₂ Y₃ : ModuleCat.{u} L}
      (e₀ : X₀ ≅ Y₀) (e₁ : X₁ ≅ Y₁) (e₂ : X₂ ≅ Y₂) (e₃ : X₃ ≅ Y₃)
      (a : X₀ ⟶ X₁) (b : X₁ ⟶ X₂) (c : X₂ ⟶ X₃) :
      e₀.inv ≫ a ≫ b ≫ c ≫ e₃.hom =
        (e₀.inv ≫ a ≫ e₁.hom) ≫ (e₁.inv ≫ b ≫ e₂.hom) ≫
          (e₂.inv ≫ c ≫ e₃.hom) := by
    simp [Category.assoc]
  apply affineCotangentComparison_homotopy P T
    (φ₂.comp φ₁) φ ((f₁ ≫ m) ≫ f₂) f
  · simp only [HomologicalComplex.comp_f, Category.assoc]
    rw [transport _ (HomologicalComplex.doubleXIso₀
      (ModuleCat.ofHom Q.cotangentComplex) hRel)
      (HomologicalComplex.doubleXIso₀
        (ModuleCat.ofHom (Q.cotangentComplex.baseChange L)) hRel)]
    rw [hf₁₁, hm₁, hf₂₁]
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    induction x using TensorProduct.inductionOn with
    | tmul r x =>
        simp [LinearMap.liftBaseChange_tmul, Algebra.Extension.Cotangent.map_comp]
    | add x y hx hy => simp only [map_add, hx, hy]
  · simp only [HomologicalComplex.comp_f, Category.assoc]
    rw [transport _ (HomologicalComplex.doubleXIso₁
      (ModuleCat.ofHom Q.cotangentComplex) hRel (by decide))
      (HomologicalComplex.doubleXIso₁
        (ModuleCat.ofHom (Q.cotangentComplex.baseChange L)) hRel (by decide))]
    rw [hf₁₀, hm₀, hf₂₀]
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    induction x using TensorProduct.inductionOn with
    | tmul r x =>
        simp [LinearMap.liftBaseChange_tmul, Algebra.Extension.CotangentSpace.map_comp]
    | add x y hx hy => simp only [map_add, hx, hy]
  · exact hf₁
  · exact hf₀

end HodgeAtoms
