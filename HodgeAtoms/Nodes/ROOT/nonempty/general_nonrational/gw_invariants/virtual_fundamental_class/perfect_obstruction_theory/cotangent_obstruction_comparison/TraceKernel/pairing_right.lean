module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.obstruction_group_identification_public.dmModulePullbackObj
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_foundations.dm_pullback_laws
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.representable_projection_descent.dm_etale_derived_pullback_coherence

public noncomputable section

namespace HodgeAtoms.Stack

open CategoryTheory CategoryTheory.Sheaf MonoidalCategory AlgebraicGeometry
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans

attribute [local instance] HasDerivedCategory.standard _root_.Child1
set_option backward.isDefEq.respectTransparency false


local notation "Ret[" X "]" => structureSheafCommRing (StackInGroupoids.toSchPseudofunctor X)
local notation "Der[" X "]" => DerivedCategory (DifferentialStackModules X)


local notation "Cell(" Y "," X ";" f "," g ")" => @Iso _
  (Pseudofunctor.StrongTrans.homCategory
    (F := StackInGroupoids.toSchPseudofunctor Y) (G := StackInGroupoids.toSchPseudofunctor X)) f g

@[blueprint "HodgeAtoms.Stack.dmTraceKernel_pairing_right"]
theorem dmTraceKernel_pairing_right
    {Y U P P₁ : StackInGroupoids.{0}}
    (hY : IsDeligneMumford Y) (hU : IsDeligneMumford U)
    (hP : IsDeligneMumford P) (hP₁ : IsDeligneMumford P₁)
    (F : StackInGroupoids.Hom U Y)
    (r : StackInGroupoids.Hom P U) (r₁ : StackInGroupoids.Hom P₁ U)
    (v : StackInGroupoids.Hom P₁ P) (er : Cell(P₁, U; v.vcomp r, r₁))
    (D : Der[Y]) (A : Der[U]) (b : (dmStackDerivedPullback F hY hU).obj D ⟶ A) :
    let ef := (Pseudofunctor.StrongTrans.associator v r F).symm ≪≫
      Bicategory.whiskerRightIso (B := SchPseudofunctor.{0}) er F
    let d := (dmDerivedPullbackCompIso r v hU hP hP₁).symm ≪≫ dmEtaleDerivedTwoMorphism hU hP₁ er
    let σ := (dmDerivedPullbackCompIso (r.vcomp F) v hY hP hP₁).symm ≪≫
      dmEtaleDerivedTwoMorphism hY hP₁ ef
    let q := (dmEtaleDerivedPullbackCoherence.{0}.choose_spec.choose hY hU hP F r).hom.app D ≫
      (dmStackDerivedPullback r hU hP).map b
    let q₁ := (dmEtaleDerivedPullbackCoherence.{0}.choose_spec.choose hY hU hP₁ F r₁).hom.app D ≫
      (dmStackDerivedPullback r₁ hU hP₁).map b
    (dmStackDerivedPullback v hP hP₁).map q ≫ d.hom.app A = σ.hom.app D ≫ q₁ := by
  intro ef d σ q q₁
  have hn : (dmStackDerivedPullback v hP hP₁).map ((dmStackDerivedPullback r hU hP).map b) ≫
      d.hom.app A = d.hom.app _ ≫ (dmStackDerivedPullback r₁ hU hP₁).map b := d.hom.naturality b
  dsimp only [q, q₁]
  rw [dmEtaleDerivedPullbackCoherence.{0}.choose_spec.choose_spec.2.2.2.2.2.2.2 hY hU hP F r,
    dmEtaleDerivedPullbackCoherence.{0}.choose_spec.choose_spec.2.2.2.2.2.2.2 hY hU hP₁ F r₁,
    Functor.map_comp, Category.assoc, hn, ← Category.assoc, ← Category.assoc (σ.hom.app D)]
  apply congrArg (· ≫ (dmStackDerivedPullback r₁ hU hP₁).map b)
  let a := Bicategory.associator (B := SchPseudofunctor.{0}) v r F
  have hi : (dmEtaleDerivedTwoMorphism hY hP₁ a).hom.app D ≫
      (dmEtaleDerivedTwoMorphism hY hP₁ a.symm).hom.app D = 𝟙 _ := by
    rw [← dmEtaleDerivedTwoMorphism_trans_app, Iso.self_symm_id, dmEtaleDerivedTwoMorphism_refl_app]
  have ha := dmDerivedPullbackCompIso_whiskerRight_app hY hU hP₁ F er D
  have hj := dmDerivedPullbackCompIso_assoc_app hY hU hP hP₁ F r v D
  apply (cancel_epi ((dmEtaleDerivedTwoMorphism hY hP₁ a).hom.app D ≫
    (dmDerivedPullbackCompIso (r.vcomp F) v hY hP hP₁).hom.app D)).mp
  dsimp only [d, σ, ef, Iso.trans_hom, Iso.symm_hom, NatTrans.comp_app]
  simp only [dmEtaleDerivedTwoMorphism_trans_app, Category.assoc, Iso.hom_inv_id_app_assoc]
  erw [reassoc_of% hj, Iso.hom_inv_id_app_assoc, reassoc_of% hi]
  exact ha.symm

end HodgeAtoms.Stack
