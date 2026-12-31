module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.closed_substack_etale_descent.cone_and_action_structures.pointed_contracting_a1_action_pullback_maps
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.closed_substack_etale_descent.cone_and_action_structures.pointed_contracting_a1_action_m
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.closed_substack_etale_descent.cone_and_action_structures.pointed_contracting_a1_action_pullback_pointwise_zero_components
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.closed_substack_etale_descent.cone_and_action_structures.pointed_contracting_a1_action_pullback_pointwise_zero_naturality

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
/-- The pulled-back zero comparison and its coherence with the zero section. -/
@[blueprint "pointed_contracting_a1_action_pullback_pointwise_zero"]
theorem PointedContractingA1Action.pullbackPointwiseZero {S : Scheme.{u}} {X Y Z : StackInGroupoids.{u}}
    {q : Z.toSchPseudofunctor ⟶ X.toSchPseudofunctor}
    {p : X.toSchPseudofunctor ⟶ (schemeStack S).toSchPseudofunctor}
    (A : PointedContractingA1Action X Z q p)
    (g : Y.toSchPseudofunctor ⟶ X.toSchPseudofunctor)
    (pY : Y.toSchPseudofunctor ⟶ (schemeStack S).toSchPseudofunctor)
    (gOver : g ≫ p ≅ pY) :
    let W := twoFibreProductStack q g
    let qY := TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} q g
    let D := actionDomain Y W qY pY
    let line := HodgeAtoms.schemeStackMap (AffineSpace PUnit.{u + 1} S ↘ S)
    let proj := TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} line pY) qY
    ∀ (maps : (Σ e : Y.toSchPseudofunctor ⟶ W.toSchPseudofunctor,
          e ≫ qY ≅ 𝟙 Y.toSchPseudofunctor) ×
        (Σ m : D ⟶ W.toSchPseudofunctor, m ≫ qY ≅ proj ≫ qY)),
      maps = A.pullbackMaps g pY gOver →
    let first := TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} q g
    let m := fun (T : Scheme.{u}) (s : Γ(T, ⊤)) =>
      scalarSectionOnTest (S := S) (X := Y) (Z := W) qY pY T s ⋙ atTest(maps.2.1, T)
    ∀ (eProj : maps.1.1 ≫ first ≅ g ≫ A.zeroSection)
      (mProj : ∀ (T : Scheme.{u}) (s : Γ(T, ⊤)),
        m T s ⋙ atTest(first, T) ≅ atTest(first, T) ⋙ A.m T s),
    (∀ (T : Scheme.{u}) (y : fibre(Y, T)),
      let e := atTest(maps.1.1, T).obj y
      let η := (eProj.hom.as.app ⟨op T⟩).toNatTrans.app y
      atTest(q, T).map η ≫
        (A.zeroSection_over.hom.as.app ⟨op T⟩).toNatTrans.app (atTest(g, T).obj y) =
      e.iso.hom ≫ atTest(g, T).map ((maps.1.2.hom.as.app ⟨op T⟩).toNatTrans.app y)) →
    (∀ (T : Scheme.{u}) (w : fibre(W, T)),
      atTest(q, T).map ((mProj T 0).hom.app w) ≫
        scalarOverAt (S := S) (X := X) (Z := Z) q p A.action A.action_over T 0 w.fst ≫ w.iso.hom =
      ((m T 0).obj w).iso.hom ≫ atTest(g, T).map (over(T, 0, w))) →
    ∃ (zeroIso : ∀ (T : Scheme.{u}),
        m T 0 ≅ atTest(qY, T) ⋙ atTest(maps.1.1, T)),
    (∀ (T : Scheme.{u}) (z : fibre(W, T)),
      atTest(qY, T).map ((zeroIso T).hom.app z) ≫
        (maps.1.2.hom.as.app ⟨op T⟩).toNatTrans.app (atTest(qY, T).obj z) =
          over(T, 0, z)) ∧
    (∀ (T : Scheme.{u}) (w : fibre(W, T)),
      atTest(first, T).map ((zeroIso T).hom.app w) ≫
        (eProj.hom.as.app ⟨op T⟩).toNatTrans.app w.snd =
      (mProj T 0).hom.app w ≫ (A.zeroIso T).hom.app w.fst ≫
        atTest(A.zeroSection, T).map w.iso.hom) := by
  intro W qY D line proj maps hMaps first m eProj mProj hZero hActionZero
  subst maps
  let maps := A.pullbackMaps g pY gOver
  obtain ⟨component, hOver, hFirst⟩ :=
    A.pullbackPointwiseZeroComponents g pY gOver eProj mProj hZero hActionZero
  obtain ⟨zeroIso, hApp⟩ :=
    A.pullbackPointwiseZeroNaturality g pY gOver eProj mProj component hOver hFirst
  refine ⟨zeroIso, ?_, ?_⟩
  · intro T z
    rw [hApp T z]
    exact hOver T z
  · intro T w
    rw [hApp T w]
    exact hFirst T w
end HodgeAtoms.Cones
