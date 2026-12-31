module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.closed_substack_etale_descent.cone_and_action_structures.pointed_contracting_a1_action_pullback_maps
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.closed_substack_etale_descent.cone_and_action_structures.pointed_contracting_a1_action_m
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.closed_substack_etale_descent.cone_and_action_structures.scalar_section_restriction_comparison
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.closed_substack_etale_descent.cone_and_action_structures.pointed_contracting_a1_action_pullback_lift_data
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.closed_substack_etale_descent.cone_and_action_structures.pointed_contracting_a1_action_pullback_pointwise_isos
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.closed_substack_etale_descent.cone_and_action_structures.pointed_contracting_a1_action_pullback_restriction_coherence

@[expose] public noncomputable section

open CategoryTheory Limits Bicategory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open HodgeAtoms.Stack CategoricalPullback
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Cones

universe u

set_option quotPrecheck false
local notation "atTest(" f ", " T ")" => ((f).app ⟨op T⟩).toFunctor
local notation "fibre(" X ", " T ")" => (X).toSchPseudofunctor.obj ⟨op T⟩

set_option maxHeartbeats 2400000 in
set_option backward.isDefEq.respectTransparency false in
/-- The zero and multiplication maps obtained by base change admit coherent comparisons. -/
@[blueprint "pointed_contracting_a1_action_pullback_comparisons"]
theorem PointedContractingA1Action.pullbackComparisons {S : Scheme.{u}} {X Y Z : StackInGroupoids.{u}}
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
    ∃ (isos : _ × _ × _ × _),
      let unitIso := isos.1
      let zeroIso := isos.2.1
      let assocIso := isos.2.2.1
      let restrictSection := isos.2.2.2
      coherentComparisons Y W qY pY maps.1.1 maps.1.2 maps.2.1 maps.2.2
        unitIso zeroIso assocIso restrictSection ∧
      ∃ (eProj : maps.1.1 ≫ first ≅ g ≫ A.zeroSection)
        (mProj : ∀ (T : Scheme.{u}) (s : Γ(T, ⊤)),
          m T s ⋙ atTest(first, T) ≅ atTest(first, T) ⋙ A.m T s),
      (∀ (T : Scheme.{u}) (y : fibre(Y, T)),
        let e := atTest(maps.1.1, T).obj y
        let η := (eProj.hom.as.app ⟨op T⟩).toNatTrans.app y
        atTest(q, T).map η ≫
          (A.zeroSection_over.hom.as.app ⟨op T⟩).toNatTrans.app (atTest(g, T).obj y) =
        e.iso.hom ≫ atTest(g, T).map ((maps.1.2.hom.as.app ⟨op T⟩).toNatTrans.app y)) ∧
      (∀ (T : Scheme.{u}) (s : Γ(T, ⊤)) (w : fibre(W, T)),
        atTest(q, T).map ((mProj T s).hom.app w) ≫
          scalarOverAt (S := S) (X := X) (Z := Z) q p A.action A.action_over T s w.fst ≫ w.iso.hom =
        ((m T s).obj w).iso.hom ≫
          atTest(g, T).map (scalarOverAt (S := S) (X := Y) (Z := W) qY pY maps.2.1 maps.2.2 T s w)) ∧
      (∀ (T : Scheme.{u}) (w : fibre(W, T)),
        atTest(first, T).map ((unitIso T).hom.app w) ≫ (mProj T 1).hom.app w =
          (A.unitIso T).hom.app w.fst) ∧
      (∀ (T : Scheme.{u}) (w : fibre(W, T)),
        atTest(first, T).map ((zeroIso T).hom.app w) ≫
          (eProj.hom.as.app ⟨op T⟩).toNatTrans.app w.snd =
        (mProj T 0).hom.app w ≫ (A.zeroIso T).hom.app w.fst ≫
          atTest(A.zeroSection, T).map w.iso.hom) ∧
      (∀ (T : Scheme.{u}) (s t : Γ(T, ⊤)) (w : fibre(W, T)),
        (mProj T (s * t)).hom.app w ≫ (A.assocIso T s t).hom.app w.fst =
        atTest(first, T).map ((assocIso T s t).hom.app w) ≫
          (mProj T s).hom.app ((m T t).obj w) ≫ (A.m T s).map ((mProj T t).hom.app w)) ∧
      (∀ {T T' : Scheme.{u}} (f : T' ⟶ T) (s : Γ(T, ⊤)) (w : fibre(W, T)),
        let w' := ((W.toSchPseudofunctor.map f.op.toLoc).toFunctor).obj w
        (scalarActionPullbackAt (S := S) (X := Y) (Z := W) qY pY maps.2.1 f s (restrictSection f s) w).fst ≫
          (Z.toSchPseudofunctor.map f.op.toLoc).toFunctor.map ((mProj T s).hom.app w) =
        (mProj T' (f.appTop s)).hom.app w' ≫
          scalarActionPullbackAt (S := S) (X := X) (Z := Z) q p A.action f s (A.restrictSection f s) w.fst) := by
  intro W qY maps first m
  obtain ⟨restrictSection, hSection⟩ := scalarSectionRestrictionComparison Y W qY pY
  obtain ⟨eProj, mProj, hLift⟩ := A.pullbackLiftData g pY gOver
  obtain ⟨unitIso, zeroIso, assocIso, hPointwise⟩ :=
    A.pullbackPointwiseIsos g pY gOver eProj mProj hLift.1 hLift.2.1
  have hRestriction {T T' : Scheme.{u}} (f : T' ⟶ T) (s : Γ(T, ⊤)) (w : fibre(W, T)) :=
    hLift.2.2 restrictSection hSection f s w
  have hCoherence := A.pullbackRestrictionCoherence g pY gOver unitIso zeroIso assocIso
    restrictSection eProj mProj hPointwise hRestriction hSection
  have ⟨hUnit, hZero, hMul⟩ := hPointwise.2.2.2.2.2.2
  exact ⟨⟨unitIso, zeroIso, assocIso, restrictSection⟩, hCoherence, eProj, mProj,
    hLift.1, hLift.2.1, hUnit, hZero, hMul, hRestriction⟩

end HodgeAtoms.Cones
