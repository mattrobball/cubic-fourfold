module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_embedding.toric_morphism
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_embedding.toric_variety_over_to_complex
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_embedding.toric_variety_to_over_ring
import HodgeAtoms.Nodes.«def».stack_layer.split_torus_over_spec_iso

/-!
# Toric morphisms and the two forms of a complex toric variety

Passing from a complex toric variety to a toric variety over `Spec ℂ` and back changes the torus
only by an automorphism of group schemes, so it keeps toric morphisms toric.
-/

public section

open AlgebraicGeometry CategoryTheory MonoidalCategory CartesianMonoidalCategory

local notation "𝐒" => Spec (CommRingCat.of ℂ)

namespace HodgeAtoms

/-- Reparametrizing both tori by automorphisms keeps a morphism compatible with the torus embeddings
and the torus actions. -/
private lemma reparametrize {C : Type*} [Category C] [CartesianMonoidalCategory C] {T T' X X' : C}
    {j : T ⟶ X} {j' : T' ⟶ X'} {s : T ⊗ X ⟶ X} {s' : T' ⊗ X' ⟶ X'} {φ : X ⟶ X'} {k : T ⟶ T'}
    (E : T ⟶ T) {E' F' : T' ⟶ T'} (hE : F' ≫ E' = 𝟙 T') (h1 : j ≫ φ = k ≫ j')
    (h2 : (k ⊗ₘ φ) ≫ s' = s ≫ φ) :
    (E ≫ j) ≫ φ = (E ≫ k ≫ F') ≫ E' ≫ j' ∧
      ((E ≫ k ≫ F') ⊗ₘ φ) ≫ (E' ▷ X') ≫ s' = ((E ▷ X) ≫ s) ≫ φ := by
  constructor
  · rw [Category.assoc, h1, Category.assoc, Category.assoc, reassoc_of% hE]
  · rw [Category.assoc, ← h2, ← tensorHom_id, ← tensorHom_id, tensorHom_comp_tensorHom_assoc,
      tensorHom_comp_tensorHom_assoc, Category.assoc, Category.assoc, hE, Category.comp_id,
      Category.comp_id, Category.id_comp]

/-- Reindexing the split torus from `ULift (Fin n)` to `Fin n`. -/
private noncomputable def uliftTorusIso (n : ℕ) :
    TauCeti.SplitTorus.groupScheme ℂ (ULift.{0} (Fin n)) ≅ TauCeti.SplitTorus.groupScheme ℂ (Fin n) :=
  { hom := TauCeti.SplitTorus.ofLinearMap ℂ
      (LinearEquiv.funCongrLeft ℤ ℤ (Equiv.ulift.{0} (α := Fin n))).toLinearMap
    inv := TauCeti.SplitTorus.ofLinearMap ℂ
      (LinearEquiv.funCongrLeft ℤ ℤ (Equiv.ulift.{0} (α := Fin n))).symm.toLinearMap
    hom_inv_id := by
      rw [TauCeti.SplitTorus.ofLinearMap_comp, LinearEquiv.comp_coe,
        LinearEquiv.symm_trans_self, LinearEquiv.refl_toLinearMap, TauCeti.SplitTorus.ofLinearMap_id]
    inv_hom_id := by
      rw [TauCeti.SplitTorus.ofLinearMap_comp, LinearEquiv.comp_coe,
        LinearEquiv.self_trans_symm, LinearEquiv.refl_toLinearMap,
        TauCeti.SplitTorus.ofLinearMap_id] }

/-- The automorphism of the split torus of the round trip through `ToricVarietyOver`. -/
private noncomputable def roundTripIso (n : ℕ) :
    TauCeti.SplitTorus.groupScheme ℂ (Fin n) ≅ TauCeti.SplitTorus.groupScheme ℂ (Fin n) :=
  ((uliftTorusIso n).symm ≪≫ (splitTorusOverSpecIso ℂ (ULift.{0} (Fin n))).symm) ≪≫
    (splitTorusOverSpecIso ℂ (ULift.{0} (Fin n)) ≪≫ uliftTorusIso n)

private lemma toComplex_embedding (X : ToricVariety) :
    X.toToricVarietyOver.toComplex.embedding =
      (roundTripIso X.rank).hom.hom.hom ≫ X.embedding :=
  (Category.assoc _ _ _).symm

private lemma toComplex_smul (X : ToricVariety) :
    X.toToricVarietyOver.toComplex.action.smul =
      ((roundTripIso X.rank).hom.hom.hom ▷ X.X) ≫ X.action.smul := by
  refine Eq.trans ?_ (congrArg (· ≫ X.action.smul) (comp_whiskerRight _ _ X.X)).symm
  exact (Category.assoc _ _ _).symm

/-- A toric morphism of complex toric varieties stays toric after passing to toric varieties over
`Spec ℂ` and back. -/
theorem IsToricMorphism.toToricVarietyOver {X X' : ToricVariety} {φ : X.X ⟶ X'.X}
    (h : IsToricMorphism φ) :
    @IsToricMorphism X.toToricVarietyOver.toComplex X'.toToricVarietyOver.toComplex φ := by
  obtain ⟨g, h1, h2⟩ := h
  have hE : (roundTripIso X'.rank).inv.hom.hom ≫ (roundTripIso X'.rank).hom.hom.hom = 𝟙 _ :=
    congrArg (fun k => k.hom.hom) (roundTripIso X'.rank).inv_hom_id
  obtain ⟨k1, k2⟩ := reparametrize (s := X.action.smul) (s' := X'.action.smul)
    (roundTripIso X.rank).hom.hom.hom hE h1 h2
  refine ⟨(roundTripIso X.rank).hom ≫ g ≫ (roundTripIso X'.rank).inv, ?_, ?_⟩
  · exact (congrArg (· ≫ φ) (toComplex_embedding X)).trans
      (k1.trans (congrArg (_ ≫ ·) (toComplex_embedding X')).symm)
  · exact (congrArg (_ ≫ ·) (toComplex_smul X')).trans
      (k2.trans (congrArg (· ≫ φ) (toComplex_smul X)).symm)

end HodgeAtoms
