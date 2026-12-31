module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.closed_substack_etale_descent.cone_and_action_structures.pointed_contracting_a1_action_pullback_comparisons
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.closed_substack_etale_descent.cone_and_action_structures.pointed_contracting_a1_action_pullback_action_lift_data_canonical
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.closed_substack_etale_descent.cone_and_action_structures.pointed_contracting_a1_action_pullback_pointwise_unit_public.pullbackPointwiseUnit.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.closed_substack_etale_descent.cone_and_action_structures.pointed_contracting_a1_action_pullback_pointwise_zero
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.closed_substack_etale_descent.cone_and_action_structures.pointed_contracting_a1_action_pullback_pointwise_assoc
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.closed_substack_etale_descent.cone_and_action_structures.pointed_contracting_a1_action_pullback_restriction_coherence
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_foundations.two_fibre_product_universal_comm_app

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Bicategory Opposite TauCeti.AlgebraicGeometry
open HodgeAtoms.Stack
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Cones

universe u

set_option quotPrecheck false
local notation "atTest(" f ", " T ")" => ((f).app ⟨op T⟩).toFunctor
local notation "fibre(" X ", " T ")" => (X).toSchPseudofunctor.obj ⟨op T⟩

set_option backward.isDefEq.respectTransparency false in
/-- The canonical comparisons of the base-changed action, with the laws they satisfy: the unit
comparison is `pullbackPointwiseUnit`, the zero and multiplication comparisons are the pointwise
comparisons for `pullbackActionProjectionCanonical`, and coherence is assembled by
`pullbackRestrictionCoherence`. The body is not exposed: use the laws. -/
@[no_expose]
def PointedContractingA1Action.pullbackCanonicalComparisons {S : Scheme.{u}} {X Y Z : StackInGroupoids.{u}}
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
    {isos : _ × _ × _ × _ //
      let unitIso := isos.1
      let zeroIso := isos.2.1
      let assocIso := isos.2.2.1
      let restrictSection := isos.2.2.2
      coherentComparisons Y W qY pY maps.1.1 maps.1.2 maps.2.1 maps.2.2
        unitIso zeroIso assocIso restrictSection ∧
      let eProj : maps.1.1 ≫ first ≅ g ≫ A.zeroSection :=
        twoFibreProductLift_fstIso.{u, u + 1} q g (g ≫ A.zeroSection) (𝟙 _)
          (α_ g A.zeroSection q ≪≫ whiskerLeftIso g A.zeroSection_over ≪≫ ρ_ g ≪≫ (λ_ g).symm)
      let mProj : ∀ (T : Scheme.{u}) (s : Γ(T, ⊤)),
          m T s ⋙ atTest(first, T) ≅ atTest(first, T) ⋙ A.m T s :=
        A.pullbackActionProjectionCanonical g pY gOver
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
          scalarActionPullbackAt (S := S) (X := X) (Z := Z) q p A.action f s (A.restrictSection f s) w.fst)} := by
  intro W qY maps first m
  let θ := α_ g A.zeroSection q ≪≫ whiskerLeftIso g A.zeroSection_over ≪≫ ρ_ g ≪≫ (λ_ g).symm
  let eProj : (A.pullbackMaps g pY gOver).1.1 ≫
        TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} q g ≅ g ≫ A.zeroSection :=
    twoFibreProductLift_fstIso.{u, u + 1} q g (g ≫ A.zeroSection) (𝟙 _) θ
  have hEOver : ∀ (T : Scheme.{u}) (y : Y.toSchPseudofunctor.obj ⟨op T⟩),
      let e := ((A.pullbackMaps g pY gOver).1.1.app ⟨op T⟩).toFunctor.obj y
      let η := (eProj.hom.as.app ⟨op T⟩).toNatTrans.app y
      ((q).app ⟨op T⟩).toFunctor.map η ≫
          (A.zeroSection_over.hom.as.app ⟨op T⟩).toNatTrans.app
            (((g).app ⟨op T⟩).toFunctor.obj y) =
        e.iso.hom ≫ ((g).app ⟨op T⟩).toFunctor.map
          (((A.pullbackMaps g pY gOver).1.2.hom.as.app ⟨op T⟩).toNatTrans.app y) := by
    intro T y
    have hθ : (θ.hom.as.app ⟨op T⟩).toNatTrans.app y =
        (A.zeroSection_over.hom.as.app ⟨op T⟩).toNatTrans.app
          (((g).app ⟨op T⟩).toFunctor.obj y) := by
      simp [θ]
      erw [Category.comp_id]
    have h := HodgeAtoms.Stack.twoFibreProduct_universal_comm_app.{u, u + 1} q g _ θ
      (twoFibreProductLift.{u, u + 1} q g (g ≫ A.zeroSection) (𝟙 _) θ)
      eProj
      (twoFibreProductLift_sndIso.{u, u + 1} q g (g ≫ A.zeroSection) (𝟙 _) θ)
      (twoFibreProductLift_comm.{u, u + 1} q g (g ≫ A.zeroSection) (𝟙 _) θ) ⟨op T⟩ y
    rw [hθ] at h
    exact h
  have hMOver := (A.pullbackActionLiftDataCanonicalRestriction g pY gOver).1
  let unitIso := fun T => A.pullbackPointwiseUnit g pY gOver (A.pullbackMaps g pY gOver) rfl
    (A.pullbackActionProjectionCanonical g pY gOver) hMOver T
  have hUnitLaw := fun T => A.pullbackPointwiseUnitLaw g pY gOver eProj
    (A.pullbackActionProjectionCanonical g pY gOver) hMOver T
  let zeroData := A.pullbackPointwiseZero g pY gOver
    (A.pullbackMaps g pY gOver) rfl eProj
    (A.pullbackActionProjectionCanonical g pY gOver) hEOver (fun T w => hMOver T 0 w)
  let zeroIso := zeroData.choose
  have hZeroOver := zeroData.choose_spec.1
  have hZeroFst := zeroData.choose_spec.2
  let assocData := A.pullbackPointwiseAssoc g pY gOver (A.pullbackMaps g pY gOver) rfl
      (A.pullbackActionProjectionCanonical g pY gOver) hMOver unitIso
      (fun T => (hUnitLaw T).1) (fun T => (hUnitLaw T).2)
  let assocIso := assocData.choose
  have hMulOver := assocData.choose_spec.1
  have hOuter := assocData.choose_spec.2.1
  have hInner := assocData.choose_spec.2.2.1
  have hPent := assocData.choose_spec.2.2.2.1
  have hAssocFst := assocData.choose_spec.2.2.2.2
  let restrictSection := fun {T T' : Scheme.{u}} (f : T' ⟶ T) (s : Γ(T, ⊤)) =>
    scalarSectionRestrictionIso Y (twoFibreProductStack q g)
      (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} q g) pY f s
  have hPullback := fun {T T' : Scheme.{u}} (f : T' ⟶ T) (s : Γ(T, ⊤))
      (w : (twoFibreProductStack q g).toSchPseudofunctor.obj ⟨op T⟩) =>
    (A.pullbackActionLiftDataCanonicalRestriction g pY gOver).2 T T' f s w
  have hSection : coherentRestrictSectionIdentity Y (twoFibreProductStack q g)
      (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} q g) pY restrictSection :=
    fun f s z => scalarSectionRestrictionIso_hom_snd Y (twoFibreProductStack q g)
      (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} q g) pY f s z
  have hCoh := A.pullbackRestrictionCoherence g pY gOver unitIso zeroIso assocIso
    restrictSection eProj (A.pullbackActionProjectionCanonical g pY gOver)
    ⟨fun T => (hUnitLaw T).1, hZeroOver, hMulOver, hOuter, hInner, hPent,
      fun T => (hUnitLaw T).2, hZeroFst, hAssocFst⟩ hPullback hSection
  exact ⟨⟨unitIso, zeroIso, assocIso, restrictSection⟩, hCoh, hEOver, hMOver,
    fun T w => (hUnitLaw T).2 w, hZeroFst, hAssocFst, hPullback⟩

set_option backward.isDefEq.respectTransparency false in
/-- Base change of a pointed contracting affine-line action along a map over the ground scheme,
with the canonical comparisons `pullbackCanonicalComparisons`. -/
@[blueprint "pointed_contracting_a1_action_pullback"]
def PointedContractingA1Action.pullback {S : Scheme.{u}} {X Y Z : StackInGroupoids.{u}}
    {q : Z.toSchPseudofunctor ⟶ X.toSchPseudofunctor}
    {p : X.toSchPseudofunctor ⟶ (schemeStack S).toSchPseudofunctor}
    (A : PointedContractingA1Action X Z q p)
    (g : Y.toSchPseudofunctor ⟶ X.toSchPseudofunctor)
    (pY : Y.toSchPseudofunctor ⟶ (schemeStack S).toSchPseudofunctor)
    (gOver : g ≫ p ≅ pY) :
    PointedContractingA1Action Y (twoFibreProductStack q g)
      (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} q g) pY  :=
  let maps := A.pullbackMaps g pY gOver
  let isos := A.pullbackCanonicalComparisons g pY gOver
  { zeroSection := maps.1.1
    zeroSection_over := maps.1.2
    action := maps.2.1
    action_over := maps.2.2
    unitIso := isos.1.1
    zeroIso := isos.1.2.1
    assocIso := isos.1.2.2.1
    restrictSection := isos.1.2.2.2
    coherence := isos.2.1 }

end HodgeAtoms.Cones
