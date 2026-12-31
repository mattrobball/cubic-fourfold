module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.glued_transport
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.cut_gluing
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.obstruction_theory_cone_embedding.scalar_action.total_iso

public import HodgeAtoms.Nodes.«def».qrr_flow.grr.boundary_postcomp
import HodgeAtoms.Nodes.«def».qrr_flow.grr.boundary_vertical
import HodgeAtoms.Nodes.«def».qrr_flow.grr.boundary_family
import HodgeAtoms.Nodes.«def».stack_layer.total_cartesian_square
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.glued_arrow
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.cut_diagonal_model_transport
import HodgeAtoms.Nodes.«def».stack_layer.coherent_action_morphism.shear_api.general.api
import HodgeAtoms.Nodes.Concepts.coherent_action_realization.api
public section
open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated Opposite AlgebraicGeometry
open TauCeti.AlgebraicGeometry

open scoped Bicategory Pseudofunctor.StrongTrans Classical
namespace HodgeAtoms
open Stack
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
local notation "H₂(" Y ")" =>
  AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint (SmoothProjectiveComplexVariety.over Y))
local notation "M(" Y "," n "," β ")" => stableMapDMRealization Y n β
local notation "dimY(" Y ")" => TopologicalSpace.dim (SmoothProjectiveComplexVariety.over Y).left
local notation "Cell(" Y "," X ";" f "," g ")" => @Iso _
  (Pseudofunctor.StrongTrans.homCategory
    (F := StackInGroupoids.toSchPseudofunctor Y) (G := StackInGroupoids.toSchPseudofunctor X)) f g
local notation "fam(" f "," Y "," n "," β ")" =>
  Pseudofunctor.CoGrothendieck.map (Over.Hom.left f) ⋙ stableMapFamily Y n β
/-- Gluing the same two families along the same sections produces naturally isomorphic marked maps over the identity of the base. -/
theorem qrrGluedFamilyUnique {Y : SmoothProjectiveComplexVariety} {β₁ β₂ β : H₂(Y)}
  {n₁ n₂ k : ℕ} {i₁ : Fin n₁} {i₂ : Fin n₂} {e : OneNodeMarks i₁ i₂ ≃ Fin k}



    {Q : StackOver (Spec (.of ℂ))}
    {x : StackOver.Hom Q M(Y,n₁,β₁)} {y : StackOver.Hom Q M(Y,n₂,β₂)}
    {g : StackOver.Hom Q M(Y,k,β)}
    {g' : StackOver.Hom Q M(Y,k,β)}
    (G : OneNodeCutGluing Y i₁ i₂ e x y g) (H : OneNodeCutGluing Y i₁ i₂ e x y g') :
    ∃ η : fam(g,Y,k,β) ≅ fam(g',Y,k,β), ∀ z, ∃ h, (η.hom.app z).base.left = eqToHom h := by
  have famBase : ∀ {n : ℕ} {β' : H₂(Y)} (p : StackOver.Hom Q M(Y,n,β'))
      {z w : Q.X.toSchPseudofunctor.CoGrothendieck} (f : z ⟶ w),
      ∃ (a : (fam(p,Y,n,β').obj z).base.left = z.base)
        (b : (fam(p,Y,n,β').obj w).base.left = w.base),
        (fam(p,Y,n,β').map f).base.left = eqToHom a ≫ f.base ≫ eqToHom b.symm := by
    intro n β' p z w f
    refine ⟨((Pseudofunctor.CoGrothendieck.map p.left).obj z).fiber.2,
      ((Pseudofunctor.CoGrothendieck.map p.left).obj w).fiber.2, ?_⟩
    exact sliceExtensionTotalComparison_map_base_left_map p.left f
  have comp : ∀ z, ∃ u : (fam(g,Y,k,β).obj z) ≅ (fam(g',Y,k,β).obj z),
      u.hom.base = (G.glue z).baseLeft.inv ≫ (H.glue z).baseLeft.hom ∧
      (G.glue z).left ≫ markedMapCurveMap u.hom = (H.glue z).left ∧
      (G.glue z).right ≫ markedMapCurveMap u.hom = (H.glue z).right ∧
      ∃ h, u.hom.base.left = eqToHom h := by
    intro z
    obtain ⟨p, hp⟩ := G.baseLeft z
    obtain ⟨p₂, hp₂⟩ := G.baseRight z
    obtain ⟨q, hq⟩ := H.baseLeft z
    obtain ⟨q₂, hq₂⟩ := H.baseRight z
    have hinv : (G.glue z).baseLeft.inv.left = eqToHom p.symm := by
      have h2 : (G.glue z).baseLeft.hom.left ≫ (G.glue z).baseLeft.inv.left = 𝟙 _ :=
        congrArg (·.left) (G.glue z).baseLeft.hom_inv_id
      refine (cancel_epi (eqToHom p)).mp ?_
      rw [← hp, h2, hp, eqToHom_trans, Subsingleton.elim (p.trans p.symm) rfl, eqToHom_refl]
    have ht : ∃ h, ((G.glue z).baseLeft.inv ≫ (H.glue z).baseLeft.hom).left = eqToHom h :=
      ⟨p.symm.trans q, by simp only [Over.comp_left, hinv, hq, eqToHom_trans]⟩
    obtain ⟨f, hf, -⟩ := (G.glue z).arrow (H.glue z) (𝟙 _) (𝟙 _)
      ((G.glue z).baseLeft.inv ≫ (H.glue z).baseLeft.hom)
      (by
        apply Over.OverMorphism.ext
        simp only [Over.comp_left, hp, hq, hinv, eqToHom_trans,
          CategoryTheory.Pseudofunctor.CoGrothendieck.categoryStruct_id_base, Category.id_comp])
      (by
        apply Over.OverMorphism.ext
        simp only [Over.comp_left, hp₂, hq, hq₂, hinv, eqToHom_trans,
          CategoryTheory.Pseudofunctor.CoGrothendieck.categoryStruct_id_base, Category.id_comp])
    have hinv1 : ((G.glue z).baseLeft.inv ≫ (H.glue z).baseLeft.hom) ≫
        ((H.glue z).baseLeft.inv ≫ (G.glue z).baseLeft.hom) = 𝟙 _ := by
      rw [Category.assoc, ← Category.assoc (H.glue z).baseLeft.hom, Iso.hom_inv_id,
        Category.id_comp, Iso.inv_hom_id]
    have hinv2 : ((H.glue z).baseLeft.inv ≫ (G.glue z).baseLeft.hom) ≫
        ((G.glue z).baseLeft.inv ≫ (H.glue z).baseLeft.hom) = 𝟙 _ := by
      rw [Category.assoc, ← Category.assoc (G.glue z).baseLeft.hom, Iso.hom_inv_id,
        Category.id_comp, Iso.inv_hom_id]
    obtain ⟨u, hu, -⟩ := markedMapFamily_iso f
      ((H.glue z).baseLeft.inv ≫ (G.glue z).baseLeft.hom)
      (by rw [hf.1]; exact hinv1)
      (by rw [hf.1]; exact hinv2)
    refine ⟨u, ?_, ?_, ?_, ?_⟩
    · rw [hu]; exact hf.1
    · rw [hu, hf.2.1, markedMapCurveMap_id, Category.id_comp]
    · rw [hu, hf.2.2, markedMapCurveMap_id, Category.id_comp]
    · obtain ⟨h, hh⟩ := ht
      have hbase : u.hom.base = (G.glue z).baseLeft.inv ≫ (H.glue z).baseLeft.hom := by
        rw [hu]; exact hf.1
      exact ⟨h, (congrArg (·.left) hbase).trans hh⟩
  choose u hu using comp
  refine ⟨NatIso.ofComponents u ?_, fun z => (hu z).2.2.2⟩
  intro z w f
  have h₁' : (G.glue z).baseLeft.hom ≫
        ((fam(g,Y,k,β).map f).base ≫ (G.glue w).baseLeft.inv ≫ (H.glue w).baseLeft.hom) =
      (fam(x,Y,n₁,β₁).map f).base ≫ (H.glue w).baseLeft.hom := by
    obtain ⟨p, hp⟩ := G.baseLeft z
    obtain ⟨pw, hpw⟩ := G.baseLeft w
    obtain ⟨q, hq⟩ := H.baseLeft w
    have hinvw : (G.glue w).baseLeft.inv.left = eqToHom pw.symm := by
      have h2 : (G.glue w).baseLeft.hom.left ≫ (G.glue w).baseLeft.inv.left = 𝟙 _ :=
        congrArg (·.left) (G.glue w).baseLeft.hom_inv_id
      refine (cancel_epi (eqToHom pw)).mp ?_
      rw [← hpw, h2, hpw, eqToHom_trans, Subsingleton.elim (pw.trans pw.symm) rfl, eqToHom_refl]
    obtain ⟨axz, axw, hax⟩ := famBase x f
    obtain ⟨agz, agw, hag⟩ := famBase g f
    apply Over.OverMorphism.ext
    simp only [Over.comp_left, hp, hq, hinvw, hax, hag, eqToHom_trans, eqToHom_trans_assoc,
      Category.assoc]
  have h₂' : (G.glue z).baseRight.hom ≫
        ((fam(g,Y,k,β).map f).base ≫ (G.glue w).baseLeft.inv ≫ (H.glue w).baseLeft.hom) =
      (fam(y,Y,n₂,β₂).map f).base ≫ (H.glue w).baseRight.hom := by
    obtain ⟨p₂, hp₂⟩ := G.baseRight z
    obtain ⟨pw, hpw⟩ := G.baseLeft w
    obtain ⟨q₂, hq₂⟩ := H.baseRight w
    obtain ⟨q, hq⟩ := H.baseLeft w
    have hinvw : (G.glue w).baseLeft.inv.left = eqToHom pw.symm := by
      have h2 : (G.glue w).baseLeft.hom.left ≫ (G.glue w).baseLeft.inv.left = 𝟙 _ :=
        congrArg (·.left) (G.glue w).baseLeft.hom_inv_id
      refine (cancel_epi (eqToHom pw)).mp ?_
      rw [← hpw, h2, hpw, eqToHom_trans, Subsingleton.elim (pw.trans pw.symm) rfl, eqToHom_refl]
    obtain ⟨ayz, ayw, hay⟩ := famBase y f
    obtain ⟨agz, agw, hag⟩ := famBase g f
    apply Over.OverMorphism.ext
    simp only [Over.comp_left, hp₂, hq₂, hq, hinvw, hay, hag, eqToHom_trans, eqToHom_trans_assoc,
      Category.assoc]
  have key := (G.glue z).arrow (H.glue w) (fam(x,Y,n₁,β₁).map f) (fam(y,Y,n₂,β₂).map f)
    ((fam(g,Y,k,β).map f).base ≫ (G.glue w).baseLeft.inv ≫ (H.glue w).baseLeft.hom) h₁' h₂'
  refine key.unique ?_ ?_
  · refine ⟨?_, ?_, ?_⟩
    · rw [CategoryTheory.Pseudofunctor.CoGrothendieck.categoryStruct_comp_base, (hu w).1]
    · rw [markedMapCurveMap_comp, ← Category.assoc, G.left_comm f, Category.assoc, (hu w).2.1]
    · rw [markedMapCurveMap_comp, ← Category.assoc, G.right_comm f, Category.assoc, (hu w).2.2.1]

  · refine ⟨?_, ?_, ?_⟩
    · obtain ⟨p, hp⟩ := G.baseLeft z
      obtain ⟨q, hq⟩ := H.baseLeft z
      obtain ⟨pw, hpw⟩ := G.baseLeft w
      obtain ⟨qw, hqw⟩ := H.baseLeft w
      have hinvz : (G.glue z).baseLeft.inv.left = eqToHom p.symm := by
        have h2 : (G.glue z).baseLeft.hom.left ≫ (G.glue z).baseLeft.inv.left = 𝟙 _ :=
          congrArg (·.left) (G.glue z).baseLeft.hom_inv_id
        refine (cancel_epi (eqToHom p)).mp ?_
        rw [← hp, h2, hp, eqToHom_trans, Subsingleton.elim (p.trans p.symm) rfl, eqToHom_refl]
      have hinvw : (G.glue w).baseLeft.inv.left = eqToHom pw.symm := by
        have h2 : (G.glue w).baseLeft.hom.left ≫ (G.glue w).baseLeft.inv.left = 𝟙 _ :=
          congrArg (·.left) (G.glue w).baseLeft.hom_inv_id
        refine (cancel_epi (eqToHom pw)).mp ?_
        rw [← hpw, h2, hpw, eqToHom_trans, Subsingleton.elim (pw.trans pw.symm) rfl, eqToHom_refl]
      obtain ⟨agz, agw, hag⟩ := famBase g f
      obtain ⟨bgz, bgw, hbg⟩ := famBase g' f
      apply Over.OverMorphism.ext
      have huzl : (u z).hom.base.left =
          (G.glue z).baseLeft.inv.left ≫ (H.glue z).baseLeft.hom.left :=
        congrArg (·.left) (hu z).1
      simp only [CategoryTheory.Pseudofunctor.CoGrothendieck.categoryStruct_comp_base,
        Over.comp_left, huzl, hq, hinvz, hinvw, hqw, hag, hbg, eqToHom_trans, eqToHom_trans_assoc,
        Category.assoc]
    · rw [markedMapCurveMap_comp, ← Category.assoc, (hu z).2.1, H.left_comm f]
    · rw [markedMapCurveMap_comp, ← Category.assoc, (hu z).2.2.1, H.right_comm f]

end HodgeAtoms
