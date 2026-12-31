module

public import HodgeAtoms.Nodes.«def».iritani.torus_gromov_witten.roof_square.cotangent
import HodgeAtoms.Nodes.Concepts.relative_dm_cotangent_change_base_map.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_foundations.cotangent_descent_paste
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_foundations.dm_pullback_laws
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_pasting

public section
open CategoryTheory CategoryTheory.Bicategory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack
attribute [local instance] smallEtaleHasDerivedCategory
local notation "St" => StackInGroupoids.toSchPseudofunctor

/-- The base comparison on a test induced by the lift to the node chart. -/
noncomputable def bigJFixed_loop_leg {A : Type*} [Bicategory A] {N S Q Z Y T R : A}
    {v : N ⟶ S} {p : Q ⟶ S} {w : Z ⟶ Y} {s : T ⟶ R} {n : Z ⟶ N} {b : Y ⟶ S}
    {r : Q ⟶ N} {t : T ⟶ Q} {j : T ⟶ Z} {φ : R ⟶ Y}
    (ρ : r ≫ v ≅ p ≫ 𝟙 _) (e : n ≫ v ≅ w ≫ b) (ν : t ≫ r ≅ j ≫ n)
    (c : j ≫ w ≅ s ≫ φ) : t ≫ p ≅ s ≫ (φ ≫ b) :=
  whiskerLeftIso t ((ρ ≪≫ (ρ_ p)).symm) ≪≫ (α_ t r v).symm ≪≫ whiskerRightIso ν v ≪≫
    (α_ j n v) ≪≫ whiskerLeftIso j e ≪≫ (α_ j w b).symm ≪≫ whiskerRightIso c b ≪≫ α_ s φ b

/-- Pull the node comparison to the test through either face of the chart. -/
theorem bigJFixed_loop_face {N S Q Z Y T R : StackInGroupoids.{0}}
    (hN : IsDeligneMumford N) (hQ : IsDeligneMumford Q) (hZ : IsDeligneMumford Z)
    (hT : IsDeligneMumford T) (hS : IsAlgebraicStack S) (hY : IsAlgebraicStack Y)
    (hR : IsAlgebraicStack R)
    {v : St N ⟶ St S} {p : St Q ⟶ St S} {w : St Z ⟶ St Y} {s : St T ⟶ St R}
    {n : St Z ⟶ St N} {b : St Y ⟶ St S} {r : St Q ⟶ St N} {t : St T ⟶ St Q}
    {j : St T ⟶ St Z} {φ : St R ⟶ St Y}
    (ρ : r ≫ v ≅ p ≫ 𝟙 _) (e : n ≫ v ≅ w ≫ b) (ν : t ≫ r ≅ j ≫ n)
    (c : j ≫ w ≅ s ≫ φ)
    (E : RelativeDmCotangentPresentation v) (B : RelativeDmCotangentPresentation p)
    (P : RelativeDmCotangentPresentation w) (J : RelativeDmCotangentPresentation s) :
    (dmDerivedPullbackCompIso r t hN hQ hT).hom.app (E.cotangentObject hN hS) ≫
      (dmStackDerivedPullback t hQ hT).map (RelativeDmCotangentDescent hN hQ hS hS v p r (𝟙 _) ρ E B).val ≫
      (RelativeDmCotangentDescent hQ hT hS hR p s t (φ ≫ b) (bigJFixed_loop_leg ρ e ν c) B J).val =
    (dmEtaleDerivedTwoMorphism hN hT ν).hom.app (E.cotangentObject hN hS) ≫
      (dmDerivedPullbackCompIso n j hN hZ hT).hom.app (E.cotangentObject hN hS) ≫
      (dmStackDerivedPullback j hZ hT).map (RelativeDmCotangentDescent hN hZ hS hY v w n b e E P).val ≫
      (RelativeDmCotangentDescent hZ hT hY hR w s j φ c P J).val := by
  refine relativeDmCotangentDescent_comp_eq_comp hN hQ hZ hT hS hS hY hR
    ν (ρ_ (φ ≫ b)) ?_ E B P J
  apply Iso.ext
  simp only [Iso.symm_hom,Iso.trans_hom,whiskerRightIso_hom,whiskerLeftIso_hom,Category.assoc]
  rw [← rightUnitor_comp, rightUnitor_naturality,
      rightUnitor_comp, Category.assoc, Iso.inv_hom_id_assoc, ← whiskerLeft_comp_assoc, ← Iso.trans_hom ρ (ρ_ p)]
  unfold bigJFixed_loop_leg
  simp only [Iso.trans_hom,Iso.symm_hom,whiskerLeftIso_hom,whiskerRightIso_hom]
  rw [← Iso.trans_hom ρ (ρ_ p),← whiskerLeft_comp_assoc, Iso.hom_inv_id,whiskerLeft_id,
    Category.id_comp,Iso.hom_inv_id_assoc]

end HodgeAtoms.Stack
