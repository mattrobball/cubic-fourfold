module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.folded_clause_defs
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.closed_substack_etale_descent.cone_and_action_structures.pointed_contracting_a1_action_m
public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite Limits
open TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack
universe v₁ u₁ v₂ u₂ v₃ u₃

section gen
variable {Base : Scheme.{0}} {X N₁ N₂ : StackInGroupoids.{0}}
    {baseMap : X.toSchPseudofunctor ⟶ (schemeStack Base).toSchPseudofunctor}
    {π₁ : N₁.toSchPseudofunctor ⟶ X.toSchPseudofunctor}
    {π₂ : N₂.toSchPseudofunctor ⟶ X.toSchPseudofunctor}
    {A : Cones.PointedContractingA1Action X N₁ π₁ baseMap}
    {B : Cones.PointedContractingA1Action X N₂ π₂ baseMap}
    {E : Type u₁} [Category.{v₁} E] {E' : Type u₂} [Category.{v₂} E']
    (m : N₁.toSchPseudofunctor.CoGrothendieck ⥤ E)
    (d : (Cones.actionDomain X N₁ π₁ baseMap).CoGrothendieck ⥤ E')

set_option quotPrecheck false in
local notation "pt₁(" T ", " s ", " y ")" =>
  (Pseudofunctor.CoGrothendieck.ι (Cones.actionDomain X N₁ π₁ baseMap) T).obj
    ((Cones.scalarSectionOnTest π₁ baseMap T s).obj y)

variable {D : Type u₃} [Category.{v₃} D]
set_option backward.isDefEq.respectTransparency false in
/-- To check the zero clause it suffices to check the pasting on total objects, with the action and zero arrows bundled separately. -/
theorem normalZeroClauseForOf (qA qS : E' ⥤ E) (sec : E → E') (σ : ∀ y : E, y ⟶ qS.obj (sec y))
    (c : X.toSchPseudofunctor.CoGrothendieck ⥤ D) (zs : D ⥤ E) (p : E ⥤ D)
    (ζ : ∀ y : E, qA.obj (sec y) ⟶ zs.obj (p.obj y))
    (κA : Pseudofunctor.CoGrothendieck.map A.action ⋙ m ≅ d ⋙ qA)
    (κS : Pseudofunctor.CoGrothendieck.map (TauCeti.Stack.twoFiberProduct.snd.{1, 0} _ π₁) ⋙ m ≅ d ⋙ qS)
    (zero₁ : Pseudofunctor.CoGrothendieck.map A.zeroSection ⋙ m ≅ c ⋙ zs)
    (proj₁ : Pseudofunctor.CoGrothendieck.map π₁ ⋙ c ≅ m ⋙ p)
    (h : ∀ z : N₁.toSchPseudofunctor.CoGrothendieck,
      let a := d.obj pt₁(z.base, 0, z.fiber)
      let f : m.obj ⟨z.base, (A.m z.base 0).obj z.fiber⟩ ⟶ qA.obj a :=
        κA.hom.app pt₁(z.base, 0, z.fiber)
      let g : m.obj ⟨z.base, (A.zeroSection.app ⟨op z.base⟩).toFunctor.obj
          ((π₁.app ⟨op z.base⟩).toFunctor.obj z.fiber)⟩ ⟶ zs.obj (p.obj (m.obj z)) :=
        zero₁.hom.app ((Pseudofunctor.CoGrothendieck.map π₁).obj z) ≫ zs.map (proj₁.hom.app z)
      ∃ u : a ≅ sec (m.obj z),
        qS.map u.hom = κS.inv.app pt₁(z.base, 0, z.fiber) ≫ σ (m.obj z) ∧
        f ≫ qA.map u.hom ≫ ζ (m.obj z) =
          m.map ((Pseudofunctor.CoGrothendieck.ι N₁.toSchPseudofunctor z.base).map
            ((A.zeroIso z.base).hom.app z.fiber)) ≫ g) :
    ZeroClauseFor (A := A) m d qA qS sec σ c zs p ζ κA κS zero₁ proj₁ := by
  exact ⟨fun T y => h ⟨T,y⟩⟩

end gen
end HodgeAtoms.Stack
