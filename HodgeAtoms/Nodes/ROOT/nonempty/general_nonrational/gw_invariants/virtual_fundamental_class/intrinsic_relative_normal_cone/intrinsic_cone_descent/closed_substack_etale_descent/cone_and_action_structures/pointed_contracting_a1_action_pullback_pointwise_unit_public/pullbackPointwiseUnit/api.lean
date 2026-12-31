module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.closed_substack_etale_descent.cone_and_action_structures.pointed_contracting_a1_action_pullback_pointwise_unit_public.pullbackPointwiseUnit
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.closed_substack_etale_descent.cone_and_action_structures.pointed_contracting_a1_action_pullback_pointwise_unit_public.pullbackPointwiseUnit

@[expose] public noncomputable section

open CategoryTheory Limits Bicategory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open HodgeAtoms.Stack CategoricalPullback
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Cones

universe u

set_option quotPrecheck false
local notation "atTest(" f ", " T ")" => ((f).app ⟨op T⟩).toFunctor
local notation "fibre(" X ", " T ")" => (X).toSchPseudofunctor.obj ⟨op T⟩
set_option hygiene false in
local notation "over(" T ", " s ", " w ")" =>
  scalarOverAt (S := S) (X := Y) (Z := W) qY pY maps.2.1 maps.2.2 T s w



set_option backward.isDefEq.respectTransparency false in
/-- The canonical pulled-back unit comparison satisfies the unit law. -/
@[blueprint "pointed_contracting_a1_action_pullback_pointwise_unit_law"]
theorem PointedContractingA1Action.pullbackPointwiseUnitLaw {S : Scheme.{u}} {X Y Z : StackInGroupoids.{u}}
    {q : Z.toSchPseudofunctor ⟶ X.toSchPseudofunctor}
    {p : X.toSchPseudofunctor ⟶ (schemeStack S).toSchPseudofunctor}
    (A : PointedContractingA1Action X Z q p)
    (g : Y.toSchPseudofunctor ⟶ X.toSchPseudofunctor)
    (pY : Y.toSchPseudofunctor ⟶ (schemeStack S).toSchPseudofunctor)
    (gOver : g ≫ p ≅ pY) :
    let W := twoFibreProductStack q g
    let qY := TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} q g
    let maps := A.pullbackMaps g pY gOver
    let first := TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} q g
    let m := fun (T : Scheme.{u}) (s : Γ(T, ⊤)) =>
      scalarSectionOnTest (S := S) (X := Y) (Z := W) qY pY T s ⋙ atTest(maps.2.1, T)
    ∀ (eProj : maps.1.1 ≫ first ≅ g ≫ A.zeroSection)
      (mProj : ∀ (T : Scheme.{u}) (s : Γ(T, ⊤)),
        m T s ⋙ atTest(first, T) ≅ atTest(first, T) ⋙ A.m T s),
    ∀ (hMult : ∀ (T : Scheme.{u}) (s : Γ(T, ⊤)) (w : fibre(W, T)),
      atTest(q, T).map ((mProj T s).hom.app w) ≫
        scalarOverAt (S := S) (X := X) (Z := Z) q p A.action A.action_over T s w.fst ≫ w.iso.hom =
      ((m T s).obj w).iso.hom ≫ atTest(g, T).map (over(T, s, w))),
    ∀ (T : Scheme.{u}),
      (∀ (z : fibre(W, T)),
        atTest(qY, T).map
          ((A.pullbackPointwiseUnit g pY gOver maps rfl mProj hMult T).hom.app z) ≫
          over(T, 1, z) = 𝟙 _) ∧
      (∀ (w : fibre(W, T)),
        atTest(first, T).map
          ((A.pullbackPointwiseUnit g pY gOver maps rfl mProj hMult T).hom.app w) ≫
          (mProj T 1).hom.app w = (A.unitIso T).hom.app w.fst) := by
  intro W qY maps first m _eProj mProj hMult T
  constructor
  · intro z
    simp [PointedContractingA1Action.pullbackPointwiseUnit, qY, maps, TauCeti.Stack.twoFiberProduct.snd,
      CategoricalPullback.mkNatIso_hom_app_snd, over]
  · intro w
    simp [PointedContractingA1Action.pullbackPointwiseUnit, first, maps, TauCeti.Stack.twoFiberProduct.fst,
      CategoricalPullback.mkNatIso_hom_app_fst, Category.assoc]
    rfl


end HodgeAtoms.Cones
