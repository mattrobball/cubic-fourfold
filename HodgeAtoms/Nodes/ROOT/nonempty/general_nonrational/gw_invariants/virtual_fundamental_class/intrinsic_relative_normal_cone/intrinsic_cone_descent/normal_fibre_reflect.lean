module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.local_cone_closed_substack_data

public section

open CategoryTheory AlgebraicGeometry Opposite Bicategory Limits
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

set_option backward.isDefEq.respectTransparency false in
/-- Objects in a normal fibre with the same scheme point are isomorphic if
their images under a change of base are isomorphic. -/
@[blueprint "HodgeAtoms.Stack.normalFibreRestriction_reflectsIso"]
theorem normalFibreRestriction_reflectsIso
    {X N S : StackInGroupoids.{0}} {p : StackInGroupoids.Hom X S} {W : Scheme.{0}}
    (π : StackInGroupoids.Hom N X)
    {w : StackInGroupoids.Hom (schemeStack W) X} (b : RelativeConeChartLift (p := p) w)
    {T : Scheme.{0}} (x y : (twoFibreProductStack π w).toSchPseudofunctor.obj ⟨op T⟩)
    (hs : x.snd = y.snd) :
    let F := ((coneNormalOver π b).app ⟨op T⟩).toFunctor
    (F.obj x ≅ F.obj y) → Nonempty (x ≅ y) := by
  obtain ⟨x, a, ex⟩ := x
  obtain ⟨y, b₁, ey⟩ := y
  change a = b₁ at hs
  subst b₁
  intro F e
  let δ := (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp b.overSource.symm ⟨op T⟩)).app a
  have comp (z : (twoFibreProductStack π w).toSchPseudofunctor.obj ⟨op T⟩) :
      (F.obj z).iso.hom = z.iso.hom ≫ (b.overSource.inv.as.app ⟨op T⟩).toNatTrans.app z.snd := by
    have h1 : (F.obj z).iso.hom =
        ((twoFibreProductComm π w ≪≫
          Bicategory.whiskerLeftIso (TauCeti.Stack.twoFiberProduct.snd π w)
            b.overSource.symm ≪≫
          (α_ (TauCeti.Stack.twoFiberProduct.snd π w) (schemeStackMap b.map)
            b.chart.toSource).symm).hom.as.app ⟨op T⟩).toNatTrans.app z := rfl
    rw [h1]
    change z.iso.hom ≫ (b.overSource.inv.as.app ⟨op T⟩).toNatTrans.app z.snd ≫ 𝟙 _ = _
    rw [Category.comp_id]
  have he := e.hom.w
  have hs' : e.hom.snd = 𝟙 _ := by
    let v := ((schemeStackMap b.map).app ⟨op T⟩).toFunctor.obj a
    exact Discrete.hom_eq (X := v.down) (Y := v.down)
  rw [hs', CategoryTheory.Functor.map_id, Category.comp_id, comp, comp] at he
  refine ⟨CategoricalPullback.mkIso (asIso e.hom.fst) (Iso.refl a) ?_⟩
  rw [Iso.refl_hom, CategoryTheory.Functor.map_id, Category.comp_id]
  apply (cancel_mono δ.hom).mp
  rw [Category.assoc]
  dsimp only [δ]
  simp only [Iso.app_hom, Cat.Hom.toNatIso_hom, Pseudofunctor.StrongTrans.isoApp_hom, Iso.symm_hom]
  exact he

end HodgeAtoms.Stack
