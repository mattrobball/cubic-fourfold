module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.obstruction_theory_cone_embedding.linear_dual_reindex
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.normal_sheaf_action_model_comparison.scalar_compatibility_comp
import HodgeAtoms.Nodes.«def».stack_layer.cogrothendieck_map_iso
import HodgeAtoms.Nodes.«def».stack_layer.cogrothendieck_precomp.is_equivalence
import Mathlib.CategoryTheory.Whiskering

public noncomputable section
open CategoryTheory Opposite
open scoped Bicategory Pseudofunctor.StrongTrans
open Pseudofunctor.CoGrothendieck (map)
namespace HodgeAtoms.Stack

universe u v u' v' w a b

theorem normalInverseReindex
    {C : Type u} [Category.{v} C] {D : Type u'} [Category.{v'} D]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D}
    (e : C ≌ D) (hJ : e.functor.inducedTopology K = J)
    (R : Sheaf J CommRingCat.{w}) (O : Sheaf K CommRingCat.{w})
    (ρ : R.obj ≅ e.functor.op ⋙ O.obj)
    (P Q : LocallyDiscrete Dᵒᵖ ⥤ᵖ Cat.{a, b})
    (LP : StructureSheafLinearPicardStack K O P)
    (LQ : StructureSheafLinearPicardStack K O Q)
    (F : PicardStackMorphism P Q
      (fun c => LP.monoidal c.as.unop) (fun c => LQ.monoidal c.as.unop)
      (fun c => LP.symmetric c.as.unop) (fun c => LQ.symmetric c.as.unop)
      (fun f => LP.restrictionMonoidal f) (fun f => LQ.restrictionMonoidal f))
    (k : PicardStackScalarCompatibility LP LQ F)
    (hf : ∀ z : D, (F.toStrongTrans.app ⟨op z⟩).toFunctor.IsEquivalence) :
    let LP' := (linearPicard_siteEquivalence e hJ R O ρ P LP).choose
    let LQ' := (linearPicard_siteEquivalence e hJ R O ρ Q LQ).choose
    ∃ G : PicardStackMorphism
        (e.functor.op.toPseudofunctor.comp Q) (e.functor.op.toPseudofunctor.comp P)
        (fun c => LQ'.monoidal c.as.unop) (fun c => LP'.monoidal c.as.unop)
        (fun c => LQ'.symmetric c.as.unop) (fun c => LP'.symmetric c.as.unop)
        (fun f => LQ'.restrictionMonoidal f) (fun f => LP'.restrictionMonoidal f),
      Nonempty (PicardStackScalarCompatibility LQ' LP' G) ∧
      (map G.toStrongTrans).IsEquivalence ∧
      Nonempty (map G.toStrongTrans ⋙ coGrothendieckPrecomp e.functor P ⋙
        map F.toStrongTrans ≅ coGrothendieckPrecomp e.functor Q) := by
  obtain ⟨I, ki, _, hi⟩ := PicardStackScalarCompatibility.exists_inverse LP LQ F k hf
  obtain ⟨G, kg, ⟨hg⟩⟩ := reindex_linear e hJ R O ρ Q P LQ LP I ki
  obtain ⟨m, hm, _⟩ := hi
  let i : (I.toStrongTrans ≫ F.toStrongTrans) ≅ 𝟙 Q :=
    Pseudofunctor.StrongTrans.isoMk (fun x => @asIso _ _ _ _ (m.app x) (hm x))
      (fun φ => m.naturality φ)
  have j := coGrothendieckMapIso i
  rw [Pseudofunctor.CoGrothendieck.map_comp_eq, Pseudofunctor.CoGrothendieck.map_id_eq] at j
  let a := coGrothendieckPrecomp e.functor P
  let b := coGrothendieckPrecomp e.functor Q
  let t : map G.toStrongTrans ⋙ a ⋙ map F.toStrongTrans ≅ b :=
    Functor.isoWhiskerRight hg (map F.toStrongTrans) ≪≫
      Functor.isoWhiskerLeft b j ≪≫ Functor.rightUnitor _
  have ha : a.IsEquivalence := coGrothendieckPrecomp_isEquivalence e.functor P
  have hb : b.IsEquivalence := coGrothendieckPrecomp_isEquivalence e.functor Q
  have := coGrothendieckMap_isEquivalence F.toStrongTrans (fun x => hf x.as.unop)
  have := Functor.isEquivalence_of_iso t.symm
  exact ⟨G, kg, Functor.isEquivalence_of_comp_right _ (a ⋙ map F.toStrongTrans), ⟨t⟩⟩

end HodgeAtoms.Stack
