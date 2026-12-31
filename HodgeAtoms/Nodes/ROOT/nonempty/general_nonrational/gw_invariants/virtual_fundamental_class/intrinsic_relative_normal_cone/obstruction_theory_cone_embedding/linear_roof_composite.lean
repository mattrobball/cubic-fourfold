module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».picard_stack_scalar_compatible_morphism
public import Mathlib.CategoryTheory.FiberedCategory.Grothendieck
import HodgeAtoms.Nodes.«def».stack_layer.cogrothendieck_map_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.normal_sheaf_action_model_comparison.scalar_compatibility_comp

public section

open CategoryTheory Opposite
open scoped Bicategory Pseudofunctor.StrongTrans
open Pseudofunctor.CoGrothendieck (map mapIdIso mapCompIso)

namespace HodgeAtoms.Stack

universe v u v' u' w

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  {O : Sheaf J CommRingCat.{w}}
  {P Q B E R : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat.{v', u'}}

/-- The scalar-compatible inverse gives actual inverse functors up to
isomorphism on the two total categories. -/
theorem exists_scalar_inverse_total
    (LP : StructureSheafLinearPicardStack J O P)
    (LQ : StructureSheafLinearPicardStack J O Q)
    (F : PicardStackMorphism P Q
      (fun c => LP.monoidal c.as.unop) (fun c => LQ.monoidal c.as.unop)
      (fun c => LP.symmetric c.as.unop) (fun c => LQ.symmetric c.as.unop)
      (fun f => LP.restrictionMonoidal f) (fun f => LQ.restrictionMonoidal f))
    (kF : PicardStackScalarCompatibility LP LQ F)
    (hF : ∀ c : C, (F.toStrongTrans.app ⟨op c⟩).toFunctor.IsEquivalence) :
    ∃ G : PicardStackMorphism Q P
      (fun c => LQ.monoidal c.as.unop) (fun c => LP.monoidal c.as.unop)
      (fun c => LQ.symmetric c.as.unop) (fun c => LP.symmetric c.as.unop)
      (fun f => LQ.restrictionMonoidal f) (fun f => LP.restrictionMonoidal f),
      Nonempty (PicardStackScalarCompatibility LQ LP G ×
        (map F.toStrongTrans ⋙ map G.toStrongTrans ≅ 𝟭 _) ×
        (map G.toStrongTrans ⋙ map F.toStrongTrans ≅ 𝟭 _)) := by
  obtain ⟨G,kG,h₁,h₂⟩ := PicardStackScalarCompatibility.exists_inverse LP LQ F kF hF
  obtain ⟨m₁,i₁,_⟩ := h₁
  obtain ⟨m₂,i₂,_⟩ := h₂
  refine ⟨G, ⟨kG, ?_, ?_⟩⟩
  · let i : (F.toStrongTrans ≫ G.toStrongTrans) ≅ 𝟙 P :=
      Pseudofunctor.StrongTrans.isoMk (fun z => @asIso _ _ _ _ (m₁.app z) (i₁ z))
        (fun φ => m₁.naturality φ)
    exact (mapCompIso _ _).symm ≪≫ coGrothendieckMapIso i ≪≫ mapIdIso _
  · let i : (G.toStrongTrans ≫ F.toStrongTrans) ≅ 𝟙 Q :=
      Pseudofunctor.StrongTrans.isoMk (fun z => @asIso _ _ _ _ (m₂.app z) (i₂ z))
        (fun φ => m₂.naturality φ)
    exact (mapCompIso _ _).symm ≪≫ coGrothendieckMapIso i ≪≫ mapIdIso _

/-- A roof through linear presentations represents the given total functor
by a scalar-compatible additive map. Only the denominator must be invertible. -/
theorem linearRoofComposite
    (LP : StructureSheafLinearPicardStack J O P)
    (LQ : StructureSheafLinearPicardStack J O Q)
    (LB : StructureSheafLinearPicardStack J O B)
    (LE : StructureSheafLinearPicardStack J O E)
    (LR : StructureSheafLinearPicardStack J O R)
    (F : PicardStackMorphism P B
      (fun c => LP.monoidal c.as.unop) (fun c => LB.monoidal c.as.unop)
      (fun c => LP.symmetric c.as.unop) (fun c => LB.symmetric c.as.unop)
      (fun f => LP.restrictionMonoidal f) (fun f => LB.restrictionMonoidal f))
    (G : PicardStackMorphism Q E
      (fun c => LQ.monoidal c.as.unop) (fun c => LE.monoidal c.as.unop)
      (fun c => LQ.symmetric c.as.unop) (fun c => LE.symmetric c.as.unop)
      (fun f => LQ.restrictionMonoidal f) (fun f => LE.restrictionMonoidal f))
    (U : PicardStackMorphism R B
      (fun c => LR.monoidal c.as.unop) (fun c => LB.monoidal c.as.unop)
      (fun c => LR.symmetric c.as.unop) (fun c => LB.symmetric c.as.unop)
      (fun f => LR.restrictionMonoidal f) (fun f => LB.restrictionMonoidal f))
    (V : PicardStackMorphism R E
      (fun c => LR.monoidal c.as.unop) (fun c => LE.monoidal c.as.unop)
      (fun c => LR.symmetric c.as.unop) (fun c => LE.symmetric c.as.unop)
      (fun f => LR.restrictionMonoidal f) (fun f => LE.restrictionMonoidal f))
    (kF : PicardStackScalarCompatibility LP LB F)
    (kG : PicardStackScalarCompatibility LQ LE G)
    (kU : PicardStackScalarCompatibility LR LB U)
    (kV : PicardStackScalarCompatibility LR LE V)
    (hF : ∀ c : C, (F.toStrongTrans.app ⟨op c⟩).toFunctor.IsEquivalence)
    (hG : ∀ c : C, (G.toStrongTrans.app ⟨op c⟩).toFunctor.IsEquivalence)
    (hU : ∀ c : C, (U.toStrongTrans.app ⟨op c⟩).toFunctor.IsEquivalence)
    (D : B.CoGrothendieck ⥤ P.CoGrothendieck) (T : E.CoGrothendieck ⥤ Q.CoGrothendieck)
    (α : P.CoGrothendieck ⥤ Q.CoGrothendieck)
    (hD : D ⋙ map F.toStrongTrans ≅ 𝟭 _) (hT : T ⋙ map G.toStrongTrans ≅ 𝟭 _)
    (h : map U.toStrongTrans ⋙ D ⋙ α ≅ map V.toStrongTrans ⋙ T) :
    ∃ M : PicardStackMorphism P Q
      (fun c => LP.monoidal c.as.unop) (fun c => LQ.monoidal c.as.unop)
      (fun c => LP.symmetric c.as.unop) (fun c => LQ.symmetric c.as.unop)
      (fun f => LP.restrictionMonoidal f) (fun f => LQ.restrictionMonoidal f),
      Nonempty (PicardStackScalarCompatibility LP LQ M) ∧ Nonempty (map M.toStrongTrans ≅ α) := by
  obtain ⟨Fi, ⟨_,hFi,_⟩⟩ := exists_scalar_inverse_total LP LB F kF hF
  obtain ⟨Gi, ⟨kGi,hGi,_⟩⟩ := exists_scalar_inverse_total LQ LE G kG hG
  obtain ⟨Ui, ⟨kUi,_,hUi⟩⟩ := exists_scalar_inverse_total LR LB U kU hU
  have invIso {X Y : Type (max u u')} [Category.{max v v'} X] [Category.{max v v'} Y] (A : X ⥤ Y) (B C : Y ⥤ X)
      (hB : A ⋙ B ≅ 𝟭 X) (hC : C ⋙ A ≅ 𝟭 Y) : B ≅ C :=
    (Functor.leftUnitor B).symm ≪≫ Functor.isoWhiskerRight hC.symm B ≪≫
      Functor.isoWhiskerLeft C hB ≪≫ Functor.rightUnitor C
  have fd := (Functor.isoWhiskerLeft (map F.toStrongTrans) (invIso _ _ _ hFi hD)).symm ≪≫ hFi
  have gt := invIso _ _ _ hGi hT
  let k₁ := PicardStackScalarCompatibility.comp LB LR LE Ui V kUi kV
  let k₂ := PicardStackScalarCompatibility.comp LB LE LQ _ Gi k₁ kGi
  refine ⟨F.comp ((Ui.comp V).comp Gi), ⟨PicardStackScalarCompatibility.comp _ _ _ _ _ kF k₂⟩, ⟨?_⟩⟩
  change map (F.toStrongTrans ≫ (Ui.toStrongTrans ≫ V.toStrongTrans) ≫ Gi.toStrongTrans) ≅ α
  simp only [Pseudofunctor.CoGrothendieck.map_comp_eq]
  exact Functor.isoWhiskerLeft (map F.toStrongTrans ⋙ map Ui.toStrongTrans ⋙ map V.toStrongTrans) gt ≪≫
    Functor.isoWhiskerLeft (map F.toStrongTrans ⋙ map Ui.toStrongTrans) h.symm ≪≫
    Functor.isoWhiskerLeft (map F.toStrongTrans) (Functor.isoWhiskerRight hUi (D ⋙ α)) ≪≫
    Functor.isoWhiskerRight fd α ≪≫ Functor.leftUnitor _

end HodgeAtoms.Stack
