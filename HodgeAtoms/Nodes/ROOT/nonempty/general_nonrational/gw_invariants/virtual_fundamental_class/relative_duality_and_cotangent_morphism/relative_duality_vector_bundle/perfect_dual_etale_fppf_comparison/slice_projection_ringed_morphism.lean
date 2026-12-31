module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback

import TauCeti.CategoryTheory.Sites.Continuous

@[expose] public noncomputable section

open CategoryTheory Opposite
open CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory
open TauCeti.SheafOfModules (ringCatSheaf)
open Sheaf.RingedToposMorphism (underlyingInverseImageIdentification)

namespace HodgeAtoms.Stack

attribute [local instance high] SemiCartesianMonoidalCategory.toMonoidalCategory

universe w

/-- The slice projection for a ringed topos: restriction of the structure sheaf to the
slice site is a ringed-topos morphism whose inverse image on sheaves of sets is the
slice pullback, with the tautological section of the restricted sheafified
representable and the module pullback identified with ordinary restriction of modules. -/
@[blueprint "slice_projection_ringed_morphism"]
theorem sliceProjectionRingedMorphism
    {C : Type w} [SmallCategory C]
    {J : GrothendieckTopology C}
    [HasSheafify J (Type w)]
    (R : Sheaf J CommRingCat.{w}) (U : C)
    [HasWeakSheafify (J.over U) AddCommGrpCat.{w}]
    [(J.over U).WEqualsLocallyBijective AddCommGrpCat.{w}] :
    ∃ (r : Sheaf.RingedToposMorphism R (R.over U))
      (e : r.geometric.L ≅ J.overPullback (Type w) U)
      (t : ⊤_ (Sheaf (J.over U) (Type w)) ⟶
        r.geometric.L.obj ((presheafToSheaf J (Type w)).obj (yoneda.obj U))),
      (underlyingInverseImageIdentification r.geometric).hom.app R ≫
          (sheafCompose (J.over U) (forget CommRingCat.{w})).map r.structureMap =
        e.hom.app ((sheafCompose J (forget CommRingCat.{w})).obj R) ∧
      (∀ (B : Over U) x, ((t ≫ e.hom.app ((presheafToSheaf J (Type w)).obj (yoneda.obj U))).hom.app (op B)) x =
        ((sheafificationAdjunction J (Type w)).unit.app (yoneda.obj U)).app (op B.left) B.hom) ∧
      Nonempty (Sheaf.modulePullback R (R.over U) r ≅
        SheafOfModules.overFunctor (ringCatSheaf R) U) := by
  let g : GeometricMorphism J (J.over U) := {
    L := J.overPullback (Type w) U
    R := (Over.forget U).sheafPushforwardCocontinuous (Type w) (J.over U) J
    adj := (Over.forget U).sheafAdjunctionCocontinuous (Type w) (J.over U) J }
  let e : g.L ≅ J.overPullback (Type w) U := Iso.refl _
  let : @BraidedCategory (Sheaf J (Type w)) _
      CartesianMonoidalCategory.toSemiCartesianMonoidalCategory.toMonoidalCategory :=
    BraidedCategory.ofCartesianMonoidalCategory
  let : @BraidedCategory (Sheaf (J.over U) (Type w)) _
      CartesianMonoidalCategory.toSemiCartesianMonoidalCategory.toMonoidalCategory :=
    BraidedCategory.ofCartesianMonoidalCategory
  let : PreservesFiniteLimits g.L := g.preservesFiniteLimits
  let : g.L.Braided := Functor.Braided.ofChosenFiniteProducts g.L
  have hμ (X Z : Sheaf J (Type w)) :
      Functor.LaxMonoidal.μ g.L X Z = 𝟙 (g.L.obj X ⊗ g.L.obj Z) := by
    refine CartesianMonoidalCategory.hom_ext (X := g.L.obj X) (Y := g.L.obj Z)
      (Functor.LaxMonoidal.μ g.L X Z) (𝟙 _) ?_ ?_
    · exact (Functor.Monoidal.μ_fst g.L X Z).trans (Category.id_comp _).symm
    · exact (Functor.Monoidal.μ_snd g.L X Z).trans (Category.id_comp _).symm
  let A := (Sheaf.sheafCommRingEquivCommRingObj J).functor.obj R
  let : CommRingObj A.X := A.commRingObj
  let B := (Sheaf.ringedInverseImage g).obj R
  let s : B ≅ R.over U := ObjectProperty.isoMk _ (NatIso.ofComponents (fun V =>
    RingEquiv.toCommRingCatIso (R := B.obj.obj V) (S := (R.over U).obj.obj V)
      { toFun := fun x => x
        invFun := fun x => x
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        map_mul' := by
          intro a b
          change (Functor.LaxMonoidal.μ g.L A.X A.X ≫
            g.L.map (MonObj.mul (X := A.X))).hom.app V (a, b) = _
          rw [hμ]
          rfl
        map_add' := by
          intro a b
          change (Functor.LaxMonoidal.μ g.L A.X A.X ≫
            g.L.map (AddMonObj.add (X := A.X))).hom.app V (a, b) = _
          rw [hμ]
          rfl })
    (by intro V W f; ext x; rfl))
  let r : Sheaf.RingedToposMorphism R (R.over U) := ⟨g, s.hom⟩
  let Y := (presheafToSheaf J (Type w)).obj (yoneda.obj U)
  let η : yoneda.obj U ⟶ Y.obj :=
    (sheafificationAdjunction J (Type w)).unit.app (yoneda.obj U)
  let t : ⊤_ (Sheaf (J.over U) (Type w)) ⟶ g.L.obj Y := ObjectProperty.homMk
    { app := fun V => ↾(fun _ => η.app (op V.unop.left) V.unop.hom)
      naturality := by
        intro V W f
        ext x
        change η.app (op W.unop.left) W.unop.hom =
          Y.obj.map f.unop.left.op (η.app (op V.unop.left) V.unop.hom)
        calc
          _ = η.app (op W.unop.left) (f.unop.left ≫ V.unop.hom) :=
            congrArg (η.app (op W.unop.left)) (Over.w f.unop).symm
          _ = _ := ConcreteCategory.congr_hom (CC := fun X => X)
            (η.naturality f.unop.left.op) V.unop.hom }
  refine ⟨r, e, t, ?_, ?_, ?_⟩
  · ext V x
    rfl
  · intro B x
    rfl
  · let P := ringCatSheaf B
    let Q := ringCatSheaf (R.over U)
    let O := SheafOfModules.overFunctor (ringCatSheaf R) U
    let σ := (sheafCompose (J.over U) (forget₂ CommRingCat RingCat.{w})).mapIso s
    let α : P ⟶ ((𝟭 (Over U)).sheafPushforwardContinuous RingCat.{w} (J.over U) (J.over U)).obj Q :=
      σ.hom ≫ (Functor.sheafPushforwardContinuousId RingCat.{w} (J.over U)).inv.app Q
    let β : Q ⟶ ((𝟭 (Over U)).sheafPushforwardContinuous RingCat.{w} (J.over U) (J.over U)).obj P := σ.inv
    have hαβ : α ≫ β = 𝟙 P := by
      change (σ.hom ≫ 𝟙 _) ≫ σ.inv = 𝟙 P
      simp
      rfl
    have hβα : β ≫ α = 𝟙 Q := by
      change σ.inv ≫ (σ.hom ≫ 𝟙 _) = 𝟙 Q
      simp
      rfl
    let d : Over U ≌ Over U := CategoryTheory.Equivalence.refl
    let : d.functor.IsContinuous (J.over U) (J.over U) := by
      change (𝟭 (Over U)).IsContinuous (J.over U) (J.over U)
      infer_instance
    let : d.inverse.IsContinuous (J.over U) (J.over U) := by
      change (𝟭 (Over U)).IsContinuous (J.over U) (J.over U)
      infer_instance
    let E := SheafOfModules.pushforwardPushforwardEquivalence (S := Q) (R := P) d β α
      (by
        apply NatTrans.ext
        funext V
        change P.obj.map (𝟙 V) = α.hom.app V ≫ β.hom.app V
        rw [P.obj.map_id V]
        exact (congrArg (fun f : P ⟶ P => f.hom.app V) hαβ).symm)
      (by
        apply NatTrans.ext
        funext V
        let a : P.obj.obj V ⟶ Q.obj.obj V := α.hom.app V
        let b : Q.obj.obj V ⟶ P.obj.obj V := β.hom.app V
        change b ≫ a ≫ Q.obj.map (𝟙 V) = 𝟙 (Q.obj.obj V)
        have h : b ≫ a = 𝟙 (Q.obj.obj V) :=
          congrArg (fun f : Q ⟶ Q => f.hom.app V) hβα
        rw [Q.obj.map_id V, Category.comp_id, h])
    have hs : (underlyingInverseImageIdentification g).inv.app R = 𝟙 (g.L.obj A.X) := by
      ext V x
      rfl
    have comparison : Sheaf.moduleInverseImage g R ≅
        O ⋙ SheafOfModules.pushforward (F := 𝟭 (Over U)) α := by
      refine NatIso.ofComponents (fun M => ?_) ?_
      · let I := (Sheaf.moduleInverseImage g R).obj M
        let N := (O ⋙ SheafOfModules.pushforward (F := 𝟭 (Over U)) α).obj M
        let X := (SheafOfModules.toSheaf (ringCatSheaf R) ⋙
          sheafCompose J (forget AddCommGrpCat.{w})).obj M
        let : AddGrpObj X := Sheaf.moduleSheafAdditiveObject R M
        refine (SheafOfModules.fullyFaithfulForget P).preimageIso
          (PresheafOfModules.isoMk (M₁ := I.val) (M₂ := N.val) (fun V => ?_) ?_)
        · exact (show I.val.obj V ≃ₗ[P.obj.obj V] N.val.obj V from
            { toFun := fun x => x
              invFun := fun x => x
              left_inv := fun _ => rfl
              right_inv := fun _ => rfl
              map_add' := by
                intro a b
                change (Functor.LaxMonoidal.μ g.L X X ≫
                  g.L.map (AddMonObj.add (X := X))).hom.app V (a, b) = _
                rw [hμ]
                rfl
              map_smul' := by
                intro c x
                change (((underlyingInverseImageIdentification g).inv.app R ▷ g.L.obj X) ≫
                  Functor.LaxMonoidal.μ g.L A.X X ≫
                  g.L.map (Sheaf.moduleSheafScalarAction R M)).hom.app V (c, x) = _
                rw [hs, hμ]
                rfl }).toModuleIso
        · intro V W f
          ext x
          rfl
      · intro M N f
        ext V x
        rfl
    let : (SheafOfModules.pushforward (F := 𝟭 (Over U)) α).IsRightAdjoint :=
      E.toAdjunction.isRightAdjoint
    let pull := SheafOfModules.pullback (F := 𝟭 (Over U)) (J := J.over U) (K := J.over U) α
    let pullIso : pull ≅ E.functor :=
      Adjunction.leftAdjointUniq (SheafOfModules.pullbackPushforwardAdjunction α)
        E.toAdjunction
    exact ⟨Functor.isoWhiskerRight comparison pull ≪≫
      Functor.associator O E.inverse pull ≪≫
      Functor.isoWhiskerLeft O (Functor.isoWhiskerLeft E.inverse pullIso ≪≫ E.counitIso) ≪≫
      Functor.rightUnitor O⟩

end HodgeAtoms.Stack
