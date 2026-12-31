module
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.good_pair_torsor_frame.unit_naturality
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_quotient_derived_pullback_descent_public.IsEquivariantDerivedHom
import HodgeAtoms.Nodes.Concepts.is_restricted_action_groupoid_iso.uniqueness
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_quotient_derived_pullback_descent_public.IsEquivariantDerivedHom.api

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms

universe u
attribute [local instance] smallEtaleHasDerivedCategory Pseudofunctor.StrongTrans.homCategory
set_option backward.isDefEq.respectTransparency false

local notation "Cell(" A ", " B "; " a ", " b ")" =>
  @CategoryTheory.Iso (StackInGroupoids.toSchPseudofunctor A ⟶ StackInGroupoids.toSchPseudofunctor B)
    (Pseudofunctor.StrongTrans.homCategory) a b

theorem isEquivariantDerivedHom_of_restricted_comparisons
    {S : Scheme.{u}} {G H : Over S} [GrpObj G] [GrpObj H]
    {X F : StackOver S}
    (hX : IsDeligneMumford X.X) (hF : IsDeligneMumford F.X)
    (a : DmStackGroupAction (G := H) X.X X.toBase)
    (b : DmStackGroupAction (G := G) F.X F.toBase)
    (hXG : IsDeligneMumford (groupSchemeActionProduct H X).X)
    (hFG : IsDeligneMumford (groupSchemeActionProduct G F).X)
    (hFT : IsDeligneMumford (tripDom (G := G) F.toBase))
    (i : StackInGroupoids.Hom F.X X.X)
    (coord : StackInGroupoids.Hom (schemeStack G.left) (schemeStack H.left))
    (rigid : ∀ α β : Cell((groupSchemeActionProduct G F).X, X.X; b.smul.vcomp i, b.smul.vcomp i),
      Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) b.unitMap α =
      Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) b.unitMap β → α = β)
    {K : DerivedCategory (DifferentialStackModules X.X)}
    {L M : DerivedCategory (DifferentialStackModules F.X)}
    (d : EquivariantActionGroupoidDescent S G hF b L hFG (smallEtaleHasDerivedCategory _)
      hFT (smallEtaleHasDerivedCategory _))
    (e : EquivariantActionGroupoidDescent S G hF b M hFG (smallEtaleHasDerivedCategory _)
      hFT (smallEtaleHasDerivedCategory _))
    (δ : (@dmStackDerivedPullback X.X (groupSchemeActionProduct H X).X
      (groupSchemeActionProjectionPseudofunctor H X) hX hXG (smallEtaleHasDerivedCategory _) (smallEtaleHasDerivedCategory _)).obj K ≅
      (@dmStackDerivedPullback X.X (groupSchemeActionProduct H X).X
      a.smul hX hXG (smallEtaleHasDerivedCategory _) (smallEtaleHasDerivedCategory _)).obj K)
    (l : (@dmStackDerivedPullback X.X F.X
      i hX hF (smallEtaleHasDerivedCategory _) (smallEtaleHasDerivedCategory _)).obj K ≅ L)
    (m : (@dmStackDerivedPullback X.X F.X
      i hX hF (smallEtaleHasDerivedCategory _) (smallEtaleHasDerivedCategory _)).obj K ≅ M) :
    let P := @dmStackDerivedPullback F.X (groupSchemeActionProduct G F).X
      (groupSchemeActionProjectionPseudofunctor G F) hF hFG (smallEtaleHasDerivedCategory _) (smallEtaleHasDerivedCategory _)
    let A := @dmStackDerivedPullback F.X (groupSchemeActionProduct G F).X
      b.smul hF hFG (smallEtaleHasDerivedCategory _) (smallEtaleHasDerivedCategory _)
    IsRestrictedActionGroupoidIso i coord (actFst (G := H) X.toBase) (actFst (G := G) F.toBase)
      (groupSchemeActionProjectionPseudofunctor H X) a.smul
      (groupSchemeActionProjectionPseudofunctor G F) b.smul hX hF hXG hFG K δ
      (P.mapIso l ≪≫ d.descentIso ≪≫ (A.mapIso l).symm) →
    IsRestrictedActionGroupoidIso i coord (actFst (G := H) X.toBase) (actFst (G := G) F.toBase)
      (groupSchemeActionProjectionPseudofunctor H X) a.smul
      (groupSchemeActionProjectionPseudofunctor G F) b.smul hX hF hXG hFG K δ
      (P.mapIso m ≪≫ e.descentIso ≪≫ (A.mapIso m).symm) →
    IsEquivariantDerivedHom hF b d e (l.symm ≪≫ m).hom := by
  intro P A h₁ h₂
  have hEq := HodgeAtoms.IsRestrictedActionGroupoidIso.eq_of_unit
    (exists_twoFibreProductCell (groupToBase (G := H)) X.toBase) b.one_smul rigid h₁ h₂ (by
      apply Iso.ext
      have hu : (@dmStackDerivedPullback _ _ b.unitMap hFG hF (smallEtaleHasDerivedCategory _)
            (smallEtaleHasDerivedCategory _)).map
            (P.map (l.symm ≪≫ m).hom ≫ e.descentIso.hom) =
          (@dmStackDerivedPullback _ _ b.unitMap hFG hF (smallEtaleHasDerivedCategory _)
            (smallEtaleHasDerivedCategory _)).map
            (d.descentIso.hom ≫ A.map (l.symm ≪≫ m).hom) :=
        EquivariantActionGroupoidDescent.unit_naturality hF b d e (l.symm ≪≫ m).hom
      simp only [Functor.map_comp, Iso.trans_hom, Iso.symm_hom, Category.assoc] at hu
      have hPP : (@dmStackDerivedPullback _ _ b.unitMap hFG hF (smallEtaleHasDerivedCategory _)
            (smallEtaleHasDerivedCategory _)).map (P.map l.hom) ≫
          (@dmStackDerivedPullback _ _ b.unitMap hFG hF (smallEtaleHasDerivedCategory _)
            (smallEtaleHasDerivedCategory _)).map (P.map l.inv) = 𝟙 _ := by
        rw [← Functor.map_comp, ← Functor.map_comp, Iso.hom_inv_id,
          CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id]
      have hAA : (@dmStackDerivedPullback _ _ b.unitMap hFG hF (smallEtaleHasDerivedCategory _)
            (smallEtaleHasDerivedCategory _)).map (A.map m.hom) ≫
          (@dmStackDerivedPullback _ _ b.unitMap hFG hF (smallEtaleHasDerivedCategory _)
            (smallEtaleHasDerivedCategory _)).map (A.map m.inv) = 𝟙 _ := by
        rw [← Functor.map_comp, ← Functor.map_comp, Iso.hom_inv_id,
          CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id]
      have key := congrArg (fun t =>
        (@dmStackDerivedPullback _ _ b.unitMap hFG hF (smallEtaleHasDerivedCategory _)
          (smallEtaleHasDerivedCategory _)).map (P.map l.hom) ≫ t ≫
        (@dmStackDerivedPullback _ _ b.unitMap hFG hF (smallEtaleHasDerivedCategory _)
          (smallEtaleHasDerivedCategory _)).map (A.map m.inv)) hu
      simp only [← Category.assoc, hPP, Category.id_comp] at key
      simp only [Category.assoc, hAA, Category.comp_id] at key
      simp only [Functor.mapIso_hom, Iso.trans_hom, Iso.symm_hom, Functor.mapIso_inv,
        Functor.map_comp]
      exact key.symm)
  rw [isEquivariantDerivedHom_iff hF b d e (l.symm ≪≫ m).hom]
  have hC := congrArg Iso.hom hEq
  show P.map (l.symm ≪≫ m).hom ≫ e.descentIso.hom =
    d.descentIso.hom ≫ A.map (l.symm ≪≫ m).hom
  have hPP : P.map l.inv ≫ P.map l.hom = 𝟙 _ := by
    rw [← Functor.map_comp, Iso.inv_hom_id, CategoryTheory.Functor.map_id]
  have hAA : A.map m.inv ≫ A.map m.hom = 𝟙 _ := by
    rw [← Functor.map_comp, Iso.inv_hom_id, CategoryTheory.Functor.map_id]
  have key := congrArg (fun t => P.map l.inv ≫ t ≫ A.map m.hom) hC
  simp only [Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom, Functor.mapIso_inv,
    ← Category.assoc, hPP, Category.id_comp] at key
  simp only [Category.assoc, hAA] at key
  rw [Category.comp_id] at key
  simp only [Iso.trans_hom, Iso.symm_hom, Functor.map_comp, Category.assoc]
  exact key.symm

end HodgeAtoms
