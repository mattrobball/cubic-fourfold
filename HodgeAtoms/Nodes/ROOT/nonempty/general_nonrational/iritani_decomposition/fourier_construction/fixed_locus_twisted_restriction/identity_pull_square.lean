module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.nodalCartesianDerivedComparison
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.representable_projection_descent.dm_derived_base_change_comparison_of_cell.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.representable_projection_descent.dm_etale_derived_pullback_coherence
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.representable_projection_descent.dm_etale_derived_pullback_coherence.dmEtaleDerivedPullbackLeftUnit
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.dm_derived_pullback_comparison_public.dmDerivedPullbackIdentityIso
import StacksFrontier.AlgebraicGeometry.FunctorsAndMorphisms.IntegralTransformQcoh.SourceChangeCoherence.ChainComp

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.cartesianSquareCell.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_refinement_base_change.isTwoCartesianWithCell_identity
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.value_base_change
public section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
  TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open CategoryTheory.Sheaf TauCeti.AlgebraicGeometry.Spaces
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans
open scoped MonoidalCategory
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image
namespace HodgeAtoms.Stack
universe u v u₁ v₁
attribute [local instance] HasDerivedCategory.standard _root_.Child1
set_option synthInstance.maxSize 512
local notation "Mod[" X "]" => HodgeAtoms.Stack.DifferentialStackModules X
local notation "Square[" Y ";" k "," p ";" f "," a "]" => @HodgeAtoms.Stack.TwoCartesianSquareAt _ _ _ _ _ Y f a k p

/-- The identity square has the canonical unitor cell and transports a map
out of the pullback by the two identity comparisons. -/
theorem bigJFixed_identity_pull_square {X S : StackInGroupoids.{0}}
    (f : StackInGroupoids.Hom X S) (hX : IsDeligneMumford X) (hS : IsDeligneMumford S) :
    let idX := Pseudofunctor.StrongTrans.id X.toSchPseudofunctor
    let idS := Pseudofunctor.StrongTrans.id S.toSchPseudofunctor
    ∃ sq : Square[X.toSchPseudofunctor; idX,f;f,idS],
      cartesianSquareCell sq = Pseudofunctor.StrongTrans.leftUnitor f ≪≫
        (Pseudofunctor.StrongTrans.rightUnitor f).symm ∧
      let θ := (dmDerivedPullbackCompIso idS f hS hS hX).symm ≪≫
        (dmEtaleDerivedTwoMorphism hS hX (cartesianSquareCell sq)).symm ≪≫
        dmDerivedPullbackCompIso f idX hS hX hX
      ∀ {K : DerivedCategory Mod[S]} {N : DerivedCategory Mod[X]} (c : (dmStackDerivedPullback f hS hX).obj K ⟶ N),
        (dmStackDerivedPullback f hS hX).map ((dmDerivedPullbackIdentityIso S hS).inv.app K) ≫
          θ.hom.app K ≫ (dmStackDerivedPullback idX hX hX).map c =
          c ≫ (dmDerivedPullbackIdentityIso X hX).inv.app N := by
  intro idX idS
  obtain ⟨Q,h,h₁,h₂,h₃⟩ := (isTwoCartesianWithCell_identity f).exists_square
  have pack (Y : SchPseudofunctor.{0}) (k : Y ⟶ X.toSchPseudofunctor) (p : Y ⟶ S.toSchPseudofunctor)
      (c : k ≫ f ≅ p ≫ idS) (ha : Q.apex = Y) (hk : HEq Q.fst k) (hp : HEq Q.snd p)
      (he : HEq Q.comm c) : ∃ sq : Square[Y;k,p;f,idS], cartesianSquareCell sq = c := by
    subst Y
    cases eq_of_heq hk
    cases eq_of_heq hp
    exact ⟨TwoCartesianSquareAt.mk Q rfl HEq.rfl HEq.rfl,
      (cartesianSquareCell_eq_comm _).trans ((TwoCartesianSquareAt.comm_mk_self Q _ _ _).trans
        (eq_of_heq he))⟩
  obtain ⟨sq,hcell⟩ := pack X.toSchPseudofunctor idX f
    (Pseudofunctor.StrongTrans.leftUnitor f ≪≫ (Pseudofunctor.StrongTrans.rightUnitor f).symm) h h₁ h₂ h₃
  refine ⟨sq,hcell,?_⟩
  obtain ⟨-, -, hvert, -⟩ := dmEtaleDerivedPullbackCoherence.choose_spec.choose_spec
  have hsymm : ∀ {Y Z : StackInGroupoids.{0}} {t t' : StackInGroupoids.Hom Z Y}
      (hY : IsDeligneMumford Y) (hZ : IsDeligneMumford Z)
      (b : @Iso _ (Pseudofunctor.StrongTrans.homCategory
        (F := Z.toSchPseudofunctor) (G := Y.toSchPseudofunctor)) t t'),
      dmEtaleDerivedTwoMorphism hY hZ b.symm = (dmEtaleDerivedTwoMorphism hY hZ b).symm := by
    intro Y Z t t' hY hZ b
    exact Iso.ext (NatTrans.ext (funext fun K => dmEtaleDerivedTwoMorphism_symm_hom_app hY hZ b K))
  have htm : dmEtaleDerivedTwoMorphism hS hX (cartesianSquareCell sq) =
      (dmDerivedPullbackCompIso f idX hS hX hX ≪≫
        Functor.isoWhiskerLeft (dmStackDerivedPullback f hS hX)
          (HodgeAtoms.Stack.dmDerivedPullbackIdentityIso X hX) ≪≫
        Functor.rightUnitor _) ≪≫
      (dmDerivedPullbackCompIso idS f hS hS hX ≪≫
        Functor.isoWhiskerRight (HodgeAtoms.Stack.dmDerivedPullbackIdentityIso S hS)
          (dmStackDerivedPullback f hS hX) ≪≫
        Functor.leftUnitor _).symm := by
    rw [hcell, hvert hS hX (Pseudofunctor.StrongTrans.leftUnitor f)
      (Pseudofunctor.StrongTrans.rightUnitor f).symm,
      hsymm hS hX (Pseudofunctor.StrongTrans.rightUnitor f),
      show Pseudofunctor.StrongTrans.leftUnitor f =
        Bicategory.leftUnitor (a := X.toSchPseudofunctor) (b := S.toSchPseudofunctor) f from rfl,
      show Pseudofunctor.StrongTrans.rightUnitor f =
        Bicategory.rightUnitor (a := X.toSchPseudofunctor) (b := S.toSchPseudofunctor) f from rfl,
      dmEtaleDerivedPullbackLeftUnit hS hX f,
      dmEtaleDerivedPullbackRightUnit hS hX f]
    rfl
  have hθ : (dmDerivedPullbackCompIso idS f hS hS hX).symm ≪≫
        (dmEtaleDerivedTwoMorphism hS hX (cartesianSquareCell sq)).symm ≪≫
        dmDerivedPullbackCompIso f idX hS hX hX =
      Functor.isoWhiskerRight (HodgeAtoms.Stack.dmDerivedPullbackIdentityIso S hS)
          (dmStackDerivedPullback f hS hX) ≪≫
        Functor.leftUnitor _ ≪≫ (Functor.rightUnitor (dmStackDerivedPullback f hS hX)).symm ≪≫
        (Functor.isoWhiskerLeft (dmStackDerivedPullback f hS hX)
          (HodgeAtoms.Stack.dmDerivedPullbackIdentityIso X hX)).symm := by
    rw [htm]
    simp only [Iso.trans_symm, Iso.symm_symm_eq, Iso.trans_assoc, Iso.symm_self_id, Iso.symm_self_id_assoc,
      Iso.trans_refl]
  dsimp only
  rw [hθ]
  intro K N c
  simp only [Iso.trans_hom, Iso.symm_hom, NatTrans.comp_app, Functor.isoWhiskerRight_hom,
    Functor.isoWhiskerLeft_inv, Functor.whiskerRight_app, Functor.whiskerLeft_app,
    Functor.leftUnitor_hom_app, Functor.rightUnitor_inv_app, Category.id_comp]
  erw [Category.id_comp, Category.assoc, ← Category.assoc, ← Functor.map_comp, Iso.inv_hom_id_app, CategoryTheory.Functor.map_id, Category.id_comp]
  exact ((dmDerivedPullbackIdentityIso X hX).inv.naturality c).symm
end HodgeAtoms.Stack
