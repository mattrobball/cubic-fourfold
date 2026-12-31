module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.squareZeroFibreComparison
import TauCeti.AlgebraicGeometry.Stack.Yoneda

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TauCeti.AlgebraicGeometry
open Opposite
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

set_option quotPrecheck false in
local notation "restrict" X:max i:max =>
  ((StackInGroupoids.toSchPseudofunctor X).map (Quiver.Hom.op i).toLoc).toFunctor
set_option quotPrecheck false in
local notation "component" p:max T:max => (Pseudofunctor.StrongTrans.app p (.mk (op T))).toFunctor

/-- Let `β : h ≅ h'` be a 2-isomorphism between bottom arrows of the lifting
square. A 2-cell `γ'` of the square with bottom arrow `h'` is `γ` followed by `β`
whiskered with `h_i` exactly when its fibre comparison is the fibre comparison
of `γ` followed by the restriction along `i` of `β` evaluated at the identity
point of `T'`. -/
theorem squareZeroFibreComparison_whiskerLeft
    {X S : StackInGroupoids.{u}} {T T' : Scheme.{u}} (i : T ⟶ T')
    (p : X.toSchPseudofunctor ⟶ S.toSchPseudofunctor)
    (g : (schemeStack T).toSchPseudofunctor ⟶ X.toSchPseudofunctor)
    {h h' : (schemeStack T').toSchPseudofunctor ⟶ S.toSchPseudofunctor}
    (γ : g ≫ p ≅ schemeStackMap i ≫ h) (β : h ≅ h') (γ' : g ≫ p ≅ schemeStackMap i ≫ h') :
    γ' = γ ≪≫ Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) (schemeStackMap i) β ↔
    squareZeroFibreComparison i p g h' γ' =
      squareZeroFibreComparison i p g h γ ≪≫
        (restrict S i).mapIso
          ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp β ⟨op T'⟩)).app
            (ULift.up (Discrete.mk (𝟙 T')))) := by
  let idT : (StackInGroupoids.toSchPseudofunctor (schemeStack T)).obj (.mk (op T)) :=
    ULift.up (Discrete.mk (𝟙 T))
  let idT' : (StackInGroupoids.toSchPseudofunctor (schemeStack T')).obj (.mk (op T')) :=
    ULift.up (Discrete.mk (𝟙 T'))
  let eci : (component (schemeStackMap i) T).obj idT ≅
      (restrict (schemeStack T') i).obj idT' :=
    eqToIso (congrArg (fun f : T ⟶ T' => ULift.up (Discrete.mk f))
      ((Category.id_comp i).trans (Category.comp_id i).symm))
  -- naturality of the component of `β` at `T` along `eci`
  have hnat := (β.hom.as.app ⟨op T⟩).toNatTrans.naturality eci.hom
  -- the modification condition of `β` along `i`, evaluated at the identity point
  have hmod := congrArg (fun t => t.toNatTrans.app idT') (β.hom.as.naturality i.op.toLoc)
  simp only [Cat.Hom₂.comp_app, Cat.whiskerLeft_app, Cat.whiskerRight_app] at hmod
  have key : (β.hom.as.app ⟨op T⟩).toNatTrans.app ((component (schemeStackMap i) T).obj idT) ≫
        (component h' T).map eci.hom ≫ (h'.naturality i.op.toLoc).hom.toNatTrans.app idT' =
      (component h T).map eci.hom ≫ (h.naturality i.op.toLoc).hom.toNatTrans.app idT' ≫
        (restrict S i).map ((β.hom.as.app ⟨op T'⟩).toNatTrans.app idT') := by
    rw [← Category.assoc, ← hnat, Category.assoc, hmod]
  have heq : squareZeroFibreComparison i p g h'
      (γ ≪≫ Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) (schemeStackMap i) β) =
      squareZeroFibreComparison i p g h γ ≪≫
        (restrict S i).mapIso
          ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp β ⟨op T'⟩)).app idT') := by
    apply Iso.ext
    change ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp
          (γ ≪≫ Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) (schemeStackMap i) β)
            ⟨op T⟩)).app idT).hom ≫
        (component h' T).map eci.hom ≫ (h'.naturality i.op.toLoc).hom.toNatTrans.app idT' =
      (((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp γ ⟨op T⟩)).app idT).hom ≫
        (component h T).map eci.hom ≫ (h.naturality i.op.toLoc).hom.toNatTrans.app idT') ≫
        (restrict S i).map
          ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp β ⟨op T'⟩)).app idT').hom
    rw [Iso.app_hom, Cat.Hom.toNatIso_hom, Pseudofunctor.StrongTrans.isoApp_hom,
      Iso.app_hom, Cat.Hom.toNatIso_hom, Pseudofunctor.StrongTrans.isoApp_hom,
      Iso.app_hom, Cat.Hom.toNatIso_hom, Pseudofunctor.StrongTrans.isoApp_hom]
    rw [Iso.trans_hom, Bicategory.whiskerLeftIso_hom,
      Pseudofunctor.StrongTrans.homCategory_comp_as_app,
      Pseudofunctor.StrongTrans.whiskerLeft_as_app]
    erw [Cat.Hom₂.comp_app, Cat.whiskerLeft_app]
    exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) key).trans
      ((congrArg (_ ≫ ·) (Category.assoc _ _ _).symm).trans (Category.assoc _ _ _).symm))
  -- the evaluation of a 2-cell at the identity point of `T` determines it
  have hinj : ∀ γ₁ γ₂ : g ≫ p ≅ schemeStackMap i ≫ h',
      squareZeroFibreComparison i p g h' γ₁ = squareZeroFibreComparison i p g h' γ₂ →
        γ₁ = γ₂ := by
    intro γ₁ γ₂ hc
    have hc' := congrArg Iso.hom hc
    change ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp γ₁ ⟨op T⟩)).app idT).hom ≫
        ((component h' T).mapIso eci ≪≫
          (Cat.Hom.toNatIso (h'.naturality i.op.toLoc)).app idT').hom =
      ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp γ₂ ⟨op T⟩)).app idT).hom ≫
        ((component h' T).mapIso eci ≪≫
          (Cat.Hom.toNatIso (h'.naturality i.op.toLoc)).app idT').hom at hc'
    have hA := (Iso.cancel_iso_hom_right _ _ ((component h' T).mapIso eci ≪≫
      (Cat.Hom.toNatIso (h'.naturality i.op.toLoc)).app idT')).1 hc'
    rw [Iso.app_hom, Cat.Hom.toNatIso_hom, Pseudofunctor.StrongTrans.isoApp_hom,
      Iso.app_hom, Cat.Hom.toNatIso_hom, Pseudofunctor.StrongTrans.isoApp_hom] at hA
    have hev : ∀ γ₀ : g ≫ p ≅ schemeStackMap i ≫ h',
        (γ₀.hom.as.app ⟨op T⟩).toNatTrans.app idT =
          (StackInGroupoids.yonedaEquiv T S).functor.map γ₀.hom := fun γ₀ =>
      (Pseudofunctor.yonedaEvaluation_map (F := S.toSchPseudofunctor) (X := T) γ₀.hom).symm
    rw [hev, hev] at hA
    exact Iso.ext ((StackInGroupoids.yonedaEquiv T S).functor.map_injective hA)
  constructor
  · rintro rfl
    exact heq
  · intro hc
    exact hinj _ _ (hc.trans heq.symm)

end HodgeAtoms.Stack
