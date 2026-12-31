module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.flat_matching.cartesian_lift
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.flat_matching.chart_rotate
import HodgeAtoms.Nodes.«def».chow.virtual_localization.induced_normal_cone_embedding_public.schemeStackMapCompIso

public section
namespace HodgeAtoms.Stack
open AlgebraicGeometry CategoryTheory Bicategory Limits TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans

universe u

attribute [local instance] CategoryTheory.uliftCategory

local notation "SchemeMap" k:arg =>
  HodgeAtoms.Stack.ofPresheafHom (yoneda.map k)

/-- The identity lifts on both sides of a square respect the chart cell. -/
theorem chartIdentity_coherence {C : Type*} [Bicategory C]
    {Z X W S : C} (x : Z ⟶ X) (y : Z ⟶ W) (f : X ⟶ S) (c : W ⟶ S)
    (b : W ⟶ W) (u : b ≅ 𝟙 W) (t : y ≫ c ≅ x ≫ f)
    (z : Z ⟶ Z) (v : z ≅ 𝟙 Z) (r : y ≫ b ≅ z ≫ y)
    (hr : r ≪≫ whiskerRightIso v y ≪≫ λ_ y = whiskerLeftIso y u ≪≫ ρ_ y) :
    let ep := whiskerRightIso u c ≪≫ λ_ c ≪≫ (ρ_ c).symm
    let ez := whiskerRightIso v x ≪≫ λ_ x ≪≫ (ρ_ x).symm
    whiskerRightIso ez f ≪≫ α_ x (𝟙 X) f ≪≫ whiskerLeftIso x (λ_ f ≪≫ (ρ_ f).symm) ≪≫
      (α_ x f (𝟙 S)).symm ≪≫ whiskerRightIso t.symm (𝟙 S) ≪≫
      α_ y c (𝟙 S) ≪≫ whiskerLeftIso y ep.symm ≪≫ (α_ y b c).symm ≪≫
      whiskerRightIso r c =
      α_ z x f ≪≫ whiskerLeftIso z t.symm ≪≫ (α_ z y c).symm := by
  intro ep ez
  apply Iso.ext
  have hc := congrArg (fun m => m.hom ▷ c) hr
  simp at hc
  apply (cancel_mono ((whiskerRightIso v y ≪≫ λ_ y) ▷ᵢ c).hom).mp
  simp [ez, ep, hc]
  rw [associator_naturality_left_assoc v.hom x, associator_naturality_left_assoc v.hom y,
    Iso.inv_hom_id_assoc, whisker_exchange_assoc, leftUnitor_naturality]

set_option backward.isDefEq.respectTransparency false in
/-- The identity square of a presentation with both atlas maps fixed. -/
theorem chartIdentity_presentation {X S : StackInGroupoids.{u}}
    {f : X.toSchPseudofunctor ⟶ S.toSchPseudofunctor}
    (A : RelativeDmCotangentPresentation f) :
    let u : (SchemeMap (𝟙 A.base.U) :
        (schemeStack A.base.U).toSchPseudofunctor ⟶ (schemeStack A.base.U).toSchPseudofunctor) ≅ 𝟙 _ :=
      eqToIso (congrArg (fun s => HodgeAtoms.Stack.ofPresheafHom s)
        (yoneda.map_id A.base.U)) ≪≫ Pseudofunctor.ofPresheafMapId (yoneda.obj A.base.U)
    let ep := Bicategory.whiskerRightIso u A.base.map ≪≫
      (Bicategory.leftUnitor (a := (schemeStack A.base.U).toSchPseudofunctor) (b := S.toSchPseudofunctor) A.base.map) ≪≫ (Bicategory.rightUnitor (a := (schemeStack A.base.U).toSchPseudofunctor) (b := S.toSchPseudofunctor) A.base.map).symm
    let v : (SchemeMap (𝟙 A.source.U) :
        (schemeStack A.source.U).toSchPseudofunctor ⟶ (schemeStack A.source.U).toSchPseudofunctor) ≅ 𝟙 _ :=
      eqToIso (congrArg (fun s => HodgeAtoms.Stack.ofPresheafHom s)
        (yoneda.map_id A.source.U)) ≪≫ Pseudofunctor.ofPresheafMapId (yoneda.obj A.source.U)
    let ez := Bicategory.whiskerRightIso v A.source.map ≪≫
      (Bicategory.leftUnitor (B := SchPseudofunctor.{u}) A.source.map) ≪≫
      (Bicategory.rightUnitor (B := SchPseudofunctor.{u}) A.source.map).symm
    ∃ R : RelativeDmCotangentPresentationMap A A (𝟙 X.toSchPseudofunctor) (𝟙 S.toSchPseudofunctor)
        ((Bicategory.leftUnitor (a := X.toSchPseudofunctor) (b := S.toSchPseudofunctor) f) ≪≫
          (Bicategory.rightUnitor (a := X.toSchPseudofunctor) (b := S.toSchPseudofunctor) f).symm),
      R.sourceMap = 𝟙 A.source.U ∧ R.baseMap = 𝟙 A.base.U ∧
      HEq R.sourceComm ez ∧ HEq R.baseComm ep := by
  intro u ep v ez
  have hb : 𝟙 A.source.U ≫ A.chartMap = A.chartMap ≫ 𝟙 A.base.U := by simp
  refine ⟨⟨𝟙 _, 𝟙 _, ez, ep, hb, ?_⟩, rfl, rfl, HEq.rfl, HEq.rfl⟩
  let r : SchemeMap A.chartMap ≫ SchemeMap (𝟙 A.base.U) ≅ SchemeMap (𝟙 A.source.U) ≫ SchemeMap A.chartMap :=
    (Pseudofunctor.ofPresheafMapComp (yoneda.map A.chartMap) (yoneda.map (𝟙 A.base.U))).symm ≪≫
      eqToIso (congrArg (fun s => HodgeAtoms.Stack.ofPresheafHom s)
        (by simp only [← Functor.map_comp]; exact congrArg yoneda.map hb.symm)) ≪≫
      Pseudofunctor.ofPresheafMapComp (yoneda.map (𝟙 A.source.U)) (yoneda.map A.chartMap)
  have H := chartIdentity_coherence (C := SchPseudofunctor.{u}) A.source.map
    (SchemeMap A.chartMap) f A.base.map _ u A.chartComm _ v r (by
      apply Iso.ext
      exact (subsingleton_strongTrans_hom_schemeStack (C := A.source.U) (T := A.base.U) _ _).elim _ _)
  apply Iso.ext
  have hh := congrArg Iso.hom H
  dsimp only at hh ⊢
  simp only [Iso.trans_hom, Category.assoc] at hh ⊢
  exact hh

end HodgeAtoms.Stack
