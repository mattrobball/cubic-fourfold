module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.closed_substack_etale_descent.cone_and_action_structures.pointed_contracting_a1_action_pullback_maps
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.closed_substack_etale_descent.cone_and_action_structures.pointed_contracting_a1_action_m
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.closed_substack_etale_descent.cone_and_action_structures.pointed_contracting_a1_action_pullback_pointwise_assoc_components
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.closed_substack_etale_descent.cone_and_action_structures.pointed_contracting_a1_action_pullback_pointwise_assoc_naturality
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.closed_substack_etale_descent.cone_and_action_structures.pointed_contracting_a1_action_pullback_pointwise_assoc_coherence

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
/-- The pulled-back multiplication comparison and its unit and associativity coherence. -/
@[blueprint "pointed_contracting_a1_action_pullback_pointwise_assoc"]
theorem PointedContractingA1Action.pullbackPointwiseAssoc {S : Scheme.{u}} {X Y Z : StackInGroupoids.{u}}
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
    ∀ (mProj : ∀ (T : Scheme.{u}) (s : Γ(T, ⊤)),
        m T s ⋙ atTest(first, T) ≅ atTest(first, T) ⋙ A.m T s),
    (∀ (T : Scheme.{u}) (s : Γ(T, ⊤)) (w : fibre(W, T)),
      atTest(q, T).map ((mProj T s).hom.app w) ≫
        scalarOverAt (S := S) (X := X) (Z := Z) q p A.action A.action_over T s w.fst ≫ w.iso.hom =
      ((m T s).obj w).iso.hom ≫ atTest(g, T).map (over(T, s, w))) →
    (unitIso : ∀ (T : Scheme.{u}), 𝟭 (fibre(W, T)) ≅ m T 1) →
    (coherentUnitOver Y W qY pY maps.2.1 maps.2.2 unitIso) →
    (∀ (T : Scheme.{u}) (w : fibre(W, T)),
      atTest(first, T).map ((unitIso T).hom.app w) ≫ (mProj T 1).hom.app w =
        (A.unitIso T).hom.app w.fst) →
    ∃ (assocIso : ∀ (T : Scheme.{u}) (s t : Γ(T, ⊤)),
        m T (s * t) ≅ m T t ⋙ m T s),
    coherentMulOver Y W qY pY maps.2.1 maps.2.2 assocIso ∧
    coherentUnitTriangleOuter Y W qY pY maps.2.1 unitIso assocIso ∧
    coherentUnitTriangleInner Y W qY pY maps.2.1 unitIso assocIso ∧
    coherentAssocPentagon Y W qY pY maps.2.1 assocIso ∧
    (∀ (T : Scheme.{u}) (s t : Γ(T, ⊤)) (w : fibre(W, T)),
      (mProj T (s * t)).hom.app w ≫ (A.assocIso T s t).hom.app w.fst =
      atTest(first, T).map ((assocIso T s t).hom.app w) ≫
        (mProj T s).hom.app ((m T t).obj w) ≫
        (A.m T s).map ((mProj T t).hom.app w)) := fun maps hMaps mProj hMult unitIso hUnit hUnitProj => by
  subst maps
  let maps := A.pullbackMaps g pY gOver
  obtain ⟨component, hOver, hFirst⟩ :=
    A.pullbackPointwiseAssocComponents g pY gOver mProj hMult
  obtain ⟨assocIso, hApp⟩ :=
    A.pullbackPointwiseAssocNaturality g pY gOver mProj component hOver hFirst
  obtain ⟨hMul, hOuter, hInner, hPent⟩ :=
    A.pullbackPointwiseAssocCoherence g pY gOver mProj hMult unitIso hUnit hUnitProj
      component hOver hFirst assocIso hApp
  exact ⟨assocIso, hMul, hOuter, hInner, hPent,
    fun T s t w => (hApp T s t w) ▸ (hFirst T s t w).symm⟩

end HodgeAtoms.Cones
