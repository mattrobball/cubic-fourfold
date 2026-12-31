module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.transfer_equation
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.trunc_factor
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.coherent_adjust
public import StacksFrontier.Deformation.RingThickening.CotangentObstructionBaseChange
public section
open CategoryTheory CochainComplex DerivedCategory
universe w

namespace HodgeAtoms
open HomologicalComplex
variable {B B' : Type*} [Category* B] [Category* B'] [Abelian B] [Abelian B']
    [HasDerivedCategory B] [HasDerivedCategory B'] [IsGrothendieckAbelian.{w} B']
    (F : B ⥤ B') [F.Additive] (G : DerivedCategory B ⥤ DerivedCategory B')
    [G.CommShift ℤ] [G.IsTriangulated]
    (hG : ∀ (Z : DerivedCategory B) (m : ℤ), Z.IsLE m → (G.obj Z).IsLE m)
    (η : Q ⋙ G ≅ F.mapHomologicalComplex (ComplexShape.up ℤ) ⋙ Q)
    {K L X Y Y' : CochainComplex B ℤ}
    {d : X ⟶ Y} {d' : X ⟶ Y'}
    {p : Q.obj Y ⟶ Q.obj Y'} {k : Q.obj (mappingCone d) ⟶ Q.obj (mappingCone d')}
    [IsIso ((TStructure.t.truncGE (-1)).map p)] [IsIso ((TStructure.t.truncGE (-1)).map k)]
include hG
theorem coneSpecialization_transferTrunc
    (h : CoherentConeMap d d' (𝟙 _) p k) {U V : CochainComplex B' ℤ} {i : U ⟶ V}
    [(Q.obj V).IsGE (-1)] {Z : DerivedCategory B'} [Z.IsGE (-1)]
    {T : DerivedCategory B} {ρ : Q.obj (mappingCone d) ⟶ T}
    {ρ' : Q.obj (mappingCone d') ⟶ T} (hk : k ≫ ρ' = ρ) (z : G.obj T ⟶ Z)
    (q : Q.obj (mappingCone i) ⟶ Z) :
    let R := F.mapHomologicalComplex (ComplexShape.up ℤ)
    let e := fun {A D : CochainComplex B ℤ} (φ : A ⟶ D) =>
      η.app (mappingCone φ) ≪≫ Q.mapIso (mappingCone.mapHomologicalComplexIso φ F)
    ∀ {a b c}, CoherentConeMap (R.map d) i a b c →
      c ≫ q = (e d).inv ≫ G.map ρ ≫ z →
      ∃ b' c', CoherentConeMap (R.map d') i a b' c' ∧
        ((η.app Y).inv ≫ G.map p ≫ (η.app Y').hom) ≫ b' = b ∧
        c' ≫ q = (e d').inv ≫ G.map ρ' ≫ z := by
  intro R e a b c hc eq
  have ht := h.transfer F G η
  have hx : (η.app X).inv ≫ G.map (𝟙 (Q.obj X)) ≫ (η.app X).hom = 𝟙 _ := by
    exact (Iso.inv_comp_eq _).mpr ((congrArg (· ≫ (η.app X).hom) (G.map_id _)).trans
      ((Category.id_comp _).trans (Category.comp_id _).symm))
  have ht₀ : CoherentConeMap (R.map d) (R.map d') (𝟙 _)
      ((η.app Y).inv ≫ G.map p ≫ (η.app Y').hom) ((e d).inv ≫ G.map k ≫ (e d').hom) := by
    exact Eq.mp (congrArg (fun f => CoherentConeMap (R.map d) (R.map d') f
      ((η.app Y).inv ≫ G.map p ≫ (η.app Y').hom) ((e d).inv ≫ G.map k ≫ (e d').hom)) hx) ht
  let τ := (TStructure.t (C := B')).truncGE (-1)
  have hp := Stacks.isIso_truncGE_map_map_of_isIso_truncGE_map G hG p (-1)
  have hki := Stacks.isIso_truncGE_map_map_of_isIso_truncGE_map G hG k (-1)
  have : IsIso (τ.map ((η.app Y).inv ≫ G.map p ≫ (η.app Y').hom)) := by
    rw [Functor.map_comp,Functor.map_comp]
    infer_instance
  obtain ⟨b',c',hc',hb',ec⟩ := ht₀.truncExtend hc
  refine ⟨b',c',hc',hb',?_⟩
  let r := (e d).inv ≫ G.map k ≫ (e d').hom
  have : IsIso (τ.map r) := by
    unfold r
    rw [Functor.map_comp,Functor.map_comp]
    infer_instance
  apply (coneSpecialization_truncFactor r (c ≫ q)).unique
  · rw [← Category.assoc,show r ≫ c' = c from ec]
  · unfold r
    rw [Category.assoc,Category.assoc,Iso.hom_inv_id_assoc,← Category.assoc (G.map k),
      ← G.map_comp,hk,eq]
end HodgeAtoms
