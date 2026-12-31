module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.closed_substack_etale_descent.cone_and_action_structures.pointed_contracting_a1_action_pullback_maps
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.closed_substack_etale_descent.cone_and_action_structures.pointed_contracting_a1_action_m
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.closed_substack_etale_descent.cone_and_action_structures.pointed_contracting_a1_action_pullback_pointwise_isos_assembly
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.closed_substack_etale_descent.cone_and_action_structures.pointed_contracting_a1_action_pullback_pointwise_unit_public.pullbackPointwiseUnit.api

@[expose] public noncomputable section

open CategoryTheory Limits Bicategory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open HodgeAtoms.Stack CategoricalPullback
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Cones

universe u

set_option quotPrecheck false
local notation "atTest(" f ", " T ")" => ((f).app ⟨op T⟩).toFunctor
local notation "fibre(" X ", " T ")" => (X).toSchPseudofunctor.obj ⟨op T⟩

local notation "restriction(" F ", " f ")" => ((F).map (f).op.toLoc).toFunctor
set_option hygiene false in
local notation "over(" T ", " s ", " w ")" =>
  scalarOverAt (S := S) (X := Y) (Z := W) qY pY maps.2.1 maps.2.2 T s w

/-- Reorder a unit comparison, a zero comparison and a multiplication comparison, with their
laws, into one existential statement in the order the pulled-back pointwise isos use. -/
private theorem pointwiseIsosRepack {U Z A : Sort*} (u : U)
    {Pu1 Pu2 : U → Prop} {Pz1 Pz2 : Z → Prop} {Pa1 Pa4 Pa5 : A → Prop}
    {Pa2 Pa3 : U → A → Prop}
    (h : Pu1 u ∧ Pu2 u ∧ (∃ z, Pz1 z ∧ Pz2 z) ∧
      (∃ a, Pa1 a ∧ Pa2 u a ∧ Pa3 u a ∧ Pa4 a ∧ Pa5 a)) :
    ∃ u z a, Pu1 u ∧ Pz1 z ∧ Pa1 a ∧ Pa2 u a ∧ Pa3 u a ∧ Pa4 a ∧ Pu2 u ∧ Pz2 z ∧ Pa5 a := by
  obtain ⟨h1, h2, ⟨z, hz1, hz2⟩, ⟨a, ha1, ha2, ha3, ha4, ha5⟩⟩ := h
  exact ⟨u, z, a, h1, hz1, ha1, ha2, ha3, ha4, h2, hz2, ha5⟩

set_option backward.isDefEq.respectTransparency false in
/-- Construct the unit, zero and multiplication comparisons on each test fibre. -/
@[blueprint "pointed_contracting_a1_action_pullback_pointwise_isos"]
theorem PointedContractingA1Action.pullbackPointwiseIsos {S : Scheme.{u}} {X Y Z : StackInGroupoids.{u}}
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
    (∀ (T : Scheme.{u}) (y : fibre(Y, T)),
      let e := atTest(maps.1.1, T).obj y
      let η := (eProj.hom.as.app ⟨op T⟩).toNatTrans.app y
      atTest(q, T).map η ≫
        (A.zeroSection_over.hom.as.app ⟨op T⟩).toNatTrans.app (atTest(g, T).obj y) =
      e.iso.hom ≫ atTest(g, T).map ((maps.1.2.hom.as.app ⟨op T⟩).toNatTrans.app y)) →
    (∀ (T : Scheme.{u}) (s : Γ(T, ⊤)) (w : fibre(W, T)),
      atTest(q, T).map ((mProj T s).hom.app w) ≫
        scalarOverAt (S := S) (X := X) (Z := Z) q p A.action A.action_over T s w.fst ≫ w.iso.hom =
      ((m T s).obj w).iso.hom ≫
        atTest(g, T).map (over(T, s, w))) →
    ∃ (unitIso : ∀ (T : Scheme.{u}), 𝟭 (fibre(W, T)) ≅ m T 1)
      (zeroIso : ∀ (T : Scheme.{u}),
        m T 0 ≅ atTest(qY, T) ⋙ atTest(maps.1.1, T))
      (assocIso : ∀ (T : Scheme.{u}) (s t : Γ(T, ⊤)),
        m T (s * t) ≅ m T t ⋙ m T s),
    (coherentUnitOver Y W qY pY maps.2.1 maps.2.2 unitIso) ∧
    (coherentZeroOver Y W qY pY maps.1.1 maps.1.2 maps.2.1 maps.2.2 zeroIso) ∧
    (coherentMulOver Y W qY pY maps.2.1 maps.2.2 assocIso) ∧
    (coherentUnitTriangleOuter Y W qY pY maps.2.1 unitIso assocIso) ∧
    (coherentUnitTriangleInner Y W qY pY maps.2.1 unitIso assocIso) ∧
    (coherentAssocPentagon Y W qY pY maps.2.1 assocIso) ∧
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
        (mProj T s).hom.app ((m T t).obj w) ≫ (A.m T s).map ((mProj T t).hom.app w)) :=
  -- Term mode on purpose: a tactic `intro` of the statement's `let`s makes the kernel check
  -- far slower (over the time limit); this form keeps the check cheap.
  fun eProj mProj hZero hMult =>
    pointwiseIsosRepack _ (A.pullbackPointwiseIsosAssembly g pY gOver eProj mProj hZero hMult
      (fun T => (A.pullbackPointwiseUnitLaw g pY gOver eProj mProj hMult T).1)
      (fun T => (A.pullbackPointwiseUnitLaw g pY gOver eProj mProj hMult T).2))

end HodgeAtoms.Cones
