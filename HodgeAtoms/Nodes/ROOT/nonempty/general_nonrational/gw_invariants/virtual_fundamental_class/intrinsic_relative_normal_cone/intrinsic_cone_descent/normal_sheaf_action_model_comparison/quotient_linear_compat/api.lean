module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.quotient_linear_scalar_compatibility
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.quotient_linear_scalar_compatibility
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.vector_quotient_stack_algebraic.scalar_compatibility_public.QuotientScalarCompatibility
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.vector_quotient_stack_algebraic.scalar_compatibility
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.vector_quotient_stack_algebraic.scalar_compatibility_public.zero
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.vector_quotient_stack_algebraic.scalar_compatibility_public.mul

public noncomputable section

open CategoryTheory Limits MonoidalCategory Opposite
open scoped Bicategory Pseudofunctor.StrongTrans
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms.Stack

universe u v w uD vD

set_option backward.isDefEq.respectTransparency false in
/-- Unfolding equation for `QuotientLinearScalarCompatibility`. -/
theorem quotientLinearScalarCompatibility_def
    {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
    (O : Sheaf J CommRingCat.{w})
    [J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
    [∀ U : C, HasWeakSheafify (J.over U) (Type w)]
    [∀ U : C, (J.over U).WEqualsLocallyBijective (Type w)]
    {M₀ M₁ : SheafOfModules.{w} (ringCatSheaf O)}
    (d : M₀ ⟶ M₁)
    (L : StructureSheafLinearPicardStack J O
      (abelianQuotientStack J
        ((SheafOfModules.toSheaf (ringCatSheaf O)).obj M₀)
        ((SheafOfModules.toSheaf (ringCatSheaf O)).obj M₁)
        ((SheafOfModules.toSheaf (ringCatSheaf O)).map d))) :
    QuotientLinearScalarCompatibility O d L =
      (let ORing : Sheaf J RingCat.{w} := ringCatSheaf O
       let hORing : Presheaf.IsSheaf J (O.obj ⋙ forget₂ CommRingCat.{w} RingCat.{w}) := ORing.property
       let A := (SheafOfModules.toSheaf ORing).obj M₀
       let B := (SheafOfModules.toSheaf ORing).obj M₁
       let d' := (SheafOfModules.toSheaf ORing).map d
       let dA := Arrow.mk d'
       let pic := PicardStackDiagram.ofArrow J dA
       let hPic := quotientPicardRestriction J dA
       let P := abelianQuotientStack J A B d'
       ∃ hMon : ∀ U : C, L.monoidal U = pic.monoidal ⟨op U⟩,
         (∀ U : C, HEq (L.symmetric U) (pic.symmetric ⟨op U⟩)) ∧
         (∀ ⦃U V : LocallyDiscrete Cᵒᵖ⦄ (f : U ⟶ V),
           HEq (L.restrictionMonoidal f) (hPic f)) ∧
         let F (U : C) : P.obj ⟨op U⟩ ⥤ sliceQuotientObjects J A B d' U := 𝟭 _
         let m (U : C) :
             @Functor.Monoidal _ _ (L.monoidal U) _ _ (pic.monoidal ⟨op U⟩) (F U) :=
           cast (congrArg (fun m' =>
             @Functor.Monoidal _ _ m' _ _ (pic.monoidal ⟨op U⟩) (F U)) (hMon U).symm)
             (letI : MonoidalCategory (sliceQuotientObjects J A B d' U) := pic.monoidal ⟨op U⟩
              (inferInstance : (𝟭 (sliceQuotientObjects J A B d' U)).Monoidal))
         let restriction {U V : C} (f : V ⟶ U) :
             (P.map f.op.toLoc).toFunctor ⋙ F V ≅ F U ⋙ QuotientObject.pullbackFunctor J A B d' f :=
           Functor.rightUnitor _ ≪≫ (Functor.leftUnitor _).symm
         QuotientScalarCompatibility O hORing d L F m restriction) := by
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- Unfolding equation for `QuotientScalarCompatibility`. -/
theorem quotientScalarCompatibility_def
    {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
    (O : Sheaf J CommRingCat.{w})
    (hORing : Presheaf.IsSheaf J (O.obj ⋙ forget₂ CommRingCat.{w} RingCat.{w}))
    {M₀ M₁ : SheafOfModules.{w} (⟨_, hORing⟩ : Sheaf J RingCat.{w})}
    (d : M₀ ⟶ M₁)
    [∀ U : C, HasWeakSheafify (J.over U) (Type w)]
    [∀ U : C, (J.over U).WEqualsLocallyBijective (Type w)]
    {P : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat.{vD, uD}}
    (L : StructureSheafLinearPicardStack J O P)
    (F : ∀ U : C, P.obj ⟨op U⟩ ⥤
      sliceQuotientObjects J ((SheafOfModules.toSheaf (⟨_, hORing⟩ : Sheaf J RingCat.{w})).obj M₀)
        ((SheafOfModules.toSheaf (⟨_, hORing⟩ : Sheaf J RingCat.{w})).obj M₁)
        ((SheafOfModules.toSheaf (⟨_, hORing⟩ : Sheaf J RingCat.{w})).map d) U)
    (m : ∀ U : C,
      @Functor.Monoidal _ _ (L.monoidal U) _ _
        (quotientPicardMonoidal J
          (Arrow.mk ((SheafOfModules.toSheaf (⟨_, hORing⟩ : Sheaf J RingCat.{w})).map d)) ⟨op U⟩)
        (F U))
    (restriction : ∀ {U V : C} (f : V ⟶ U),
      (P.map f.op.toLoc).toFunctor ⋙ F V ≅
        F U ⋙ QuotientObject.pullbackFunctor J
          ((SheafOfModules.toSheaf (⟨_, hORing⟩ : Sheaf J RingCat.{w})).obj M₀)
          ((SheafOfModules.toSheaf (⟨_, hORing⟩ : Sheaf J RingCat.{w})).obj M₁)
          ((SheafOfModules.toSheaf (⟨_, hORing⟩ : Sheaf J RingCat.{w})).map d) f) :
    QuotientScalarCompatibility O hORing d L F m restriction =
      (let ForgetModule := SheafOfModules.toSheaf (⟨_, hORing⟩ : Sheaf J RingCat.{w})
       let Differential := ForgetModule.map d
       ∃ comm : ∀ (U : C) (s : O.obj.obj (op U)),
           (J.overPullback AddCommGrpCat U).map Differential ≫ _root_.SheafOfModules.sliceSMul M₁ U s =
             _root_.SheafOfModules.sliceSMul M₀ U s ≫ (J.overPullback AddCommGrpCat U).map Differential,
         let h (U : C) (s : O.obj.obj (op U)) :=
           QuotientObject.pushforward (J := J.over U)
             (_root_.SheafOfModules.sliceSMul M₀ U s)
             (_root_.SheafOfModules.sliceSMul M₁ U s) (comm U s)
         ∃ (χ : ∀ (U : C) (s : O.obj.obj (op U)), L.scalar U s ⋙ F U ≅ F U ⋙ h U s),
           (∀ (U : C) (s : O.obj.obj (op U)),
             letI := L.monoidal
             letI : ∀ U : C, MonoidalCategory
                 (sliceQuotientObjects J (ForgetModule.obj M₀) (ForgetModule.obj M₁) Differential U) :=
               fun U => quotientPicardMonoidal J (Arrow.mk Differential) ⟨op U⟩
             letI := m U
             letI := L.scalarMonoidal U s
             let a := _root_.SheafOfModules.sliceSMul M₀ U s
             let b := _root_.SheafOfModules.sliceSMul M₁ U s
             letI : (h U s).Monoidal :=
               (QuotientObject.pushforward_local_additive (d := Differential) (d' := Differential)
                 U a a b b (comm U s) (comm U s)).1.choose.toMonoidal
             NatTrans.IsMonoidal (χ U s).hom) ∧
           (∀ U : C,
             letI := L.monoidal U
             QuotientScalarOperationComparison.one O hORing d U (comm U)
               (F U) (L.scalar U) (χ U) (L.scalarOne U) ∧
             QuotientScalarOperationComparison.zero O hORing d U (comm U)
               (F U) (L.scalar U) (χ U) (m U) (L.scalarZero U) ∧
             QuotientScalarOperationComparison.mul O hORing d U (comm U)
               (F U) (L.scalar U) (χ U) (L.scalarMul U) ∧
             QuotientScalarOperationComparison.add O hORing d U (comm U)
               (F U) (L.scalar U) (χ U) (m U) (L.scalarAdd U)) ∧
           ∀ {U V : C} (f : V ⟶ U) (s : O.obj.obj (op U)),
             let r := O.obj.map f.op s
             let pf := QuotientObject.pullbackFunctor J (ForgetModule.obj M₀)
               (ForgetModule.obj M₁) Differential f
             let p₀f := (P.map f.op.toLoc).toFunctor
             ∃ e : h U s ⋙ pf ≅ pf ⋙ h V r,
               (∀ (x : sliceQuotientObjects J (ForgetModule.obj M₀) (ForgetModule.obj M₁) Differential U)
                   (W : Over V) (p : x.torsor.sheaf.obj.obj (op ((Over.map f).obj W))),
                 let y := pf.obj x
                 let source := ((abelianSheafToGrpSheaf (J.over V)).map
                   (_root_.SheafOfModules.sliceSMul M₀ V r))
                 let target := ((abelianSheafToGrpSheaf (J.over U)).map
                   (_root_.SheafOfModules.sliceSMul M₀ U s))
                 (e.inv.app x).toIso.hom.hom.hom.app (op W)
                     ((y.torsor.toMap source).hom.app (op W) p) =
                   (x.torsor.toMap target).hom.app (op ((Over.map f).obj W)) p) ∧
               ∀ x : P.obj ⟨op U⟩,
                 let t := O.obj.map f.op s
                 let ρ := (restriction f).hom
                 (F V).map ((L.scalarRestriction f s).hom.app x) ≫
                     (χ V t).hom.app (p₀f.obj x) ≫ (h V t).map (ρ.app x) =
                   ρ.app ((L.scalar U s).obj x) ≫
                     pf.map ((χ U s).hom.app x) ≫ e.hom.app ((F U).obj x)) := by
  rfl

/-- Unfolding equation for `QuotientScalarOperationComparison.one`. -/
theorem quotientScalarOperationComparison_one_def
    {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
    (O : Sheaf J CommRingCat.{w})
    (hORing : Presheaf.IsSheaf J (O.obj ⋙ forget₂ CommRingCat.{w} RingCat.{w}))
    {M₀ M₁ : SheafOfModules.{w} (⟨_, hORing⟩ : Sheaf J RingCat.{w})}
    (d : M₀ ⟶ M₁)
    [∀ U : C, HasWeakSheafify (J.over U) (Type w)]
    [∀ U : C, (J.over U).WEqualsLocallyBijective (Type w)]
    {D : Type uD} [Category.{vD} D] (U : C)
    (comm : ∀ s : O.obj.obj (op U),
      (J.overPullback AddCommGrpCat U).map
          ((SheafOfModules.toSheaf (⟨_, hORing⟩ : Sheaf J RingCat.{w})).map d) ≫
          _root_.SheafOfModules.sliceSMul M₁ U s =
        _root_.SheafOfModules.sliceSMul M₀ U s ≫
          (J.overPullback AddCommGrpCat U).map
            ((SheafOfModules.toSheaf (⟨_, hORing⟩ : Sheaf J RingCat.{w})).map d))
    (F : D ⥤ sliceQuotientObjects J
      ((SheafOfModules.toSheaf (⟨_, hORing⟩ : Sheaf J RingCat.{w})).obj M₀)
      ((SheafOfModules.toSheaf (⟨_, hORing⟩ : Sheaf J RingCat.{w})).obj M₁)
      ((SheafOfModules.toSheaf (⟨_, hORing⟩ : Sheaf J RingCat.{w})).map d) U)
    (scalar : O.obj.obj (op U) → D ⥤ D)
    (χ : ∀ s, scalar s ⋙ F ≅ F ⋙ QuotientObject.pushforward (J := J.over U)
      (_root_.SheafOfModules.sliceSMul M₀ U s)
      (_root_.SheafOfModules.sliceSMul M₁ U s) (comm s))
    (identityUnit : scalar 1 ≅ 𝟭 D) :
    QuotientScalarOperationComparison.one O hORing d U comm F scalar χ identityUnit =
      (let dU := (J.overPullback AddCommGrpCat U).map
          ((SheafOfModules.toSheaf (⟨_, hORing⟩ : Sheaf J RingCat.{w})).map d)
       ∃ eq : QuotientObject.pushforward (J := J.over U)
           (_root_.SheafOfModules.sliceSMul M₀ U 1)
           (_root_.SheafOfModules.sliceSMul M₁ U 1) (comm 1) =
           QuotientObject.pushforward (𝟙 _) (𝟙 _) (by simp : dU ≫ 𝟙 _ = 𝟙 _ ≫ dU),
         let canonical := eqToIso eq ≪≫
           (QuotientObject.pushforward_coherence (J := J.over U)).choose dU
         ∀ x : D, (χ 1).hom.app x ≫ canonical.hom.app (F.obj x) =
           F.map (identityUnit.hom.app x)) := by
  rfl

/-- Unfolding equation for `QuotientScalarOperationComparison.zero`. -/
theorem quotientScalarOperationComparison_zero_def
    {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
    (O : Sheaf J CommRingCat.{w})
    (hORing : Presheaf.IsSheaf J (O.obj ⋙ forget₂ CommRingCat.{w} RingCat.{w}))
    {M₀ M₁ : SheafOfModules.{w} (⟨_, hORing⟩ : Sheaf J RingCat.{w})}
    (d : M₀ ⟶ M₁)
    [∀ U : C, HasWeakSheafify (J.over U) (Type w)]
    [∀ U : C, (J.over U).WEqualsLocallyBijective (Type w)]
    {D : Type uD} [Category.{vD} D] [MonoidalCategory D] (U : C)
    (comm : ∀ s : O.obj.obj (op U),
      (J.overPullback AddCommGrpCat U).map
          ((SheafOfModules.toSheaf (⟨_, hORing⟩ : Sheaf J RingCat.{w})).map d) ≫
          _root_.SheafOfModules.sliceSMul M₁ U s =
        _root_.SheafOfModules.sliceSMul M₀ U s ≫
          (J.overPullback AddCommGrpCat U).map
            ((SheafOfModules.toSheaf (⟨_, hORing⟩ : Sheaf J RingCat.{w})).map d))
    (F : D ⥤ sliceQuotientObjects J
      ((SheafOfModules.toSheaf (⟨_, hORing⟩ : Sheaf J RingCat.{w})).obj M₀)
      ((SheafOfModules.toSheaf (⟨_, hORing⟩ : Sheaf J RingCat.{w})).obj M₁)
      ((SheafOfModules.toSheaf (⟨_, hORing⟩ : Sheaf J RingCat.{w})).map d) U)
    (scalar : O.obj.obj (op U) → D ⥤ D)
    (χ : ∀ s, scalar s ⋙ F ≅ F ⋙ QuotientObject.pushforward (J := J.over U)
      (_root_.SheafOfModules.sliceSMul M₀ U s)
      (_root_.SheafOfModules.sliceSMul M₁ U s) (comm s))
    (m : letI : MonoidalCategory (sliceQuotientObjects J
          ((SheafOfModules.toSheaf (⟨_, hORing⟩ : Sheaf J RingCat.{w})).obj M₀)
          ((SheafOfModules.toSheaf (⟨_, hORing⟩ : Sheaf J RingCat.{w})).obj M₁)
          ((SheafOfModules.toSheaf (⟨_, hORing⟩ : Sheaf J RingCat.{w})).map d) U) :=
        quotientPicardMonoidal J
          (Arrow.mk ((SheafOfModules.toSheaf (⟨_, hORing⟩ : Sheaf J RingCat.{w})).map d)) ⟨op U⟩
      F.Monoidal)
    (zero : scalar 0 ≅ 𝟙_ (D ⥤ D)) :
    QuotientScalarOperationComparison.zero O hORing d U comm F scalar χ m zero =
      (let ForgetModule := SheafOfModules.toSheaf (⟨_, hORing⟩ : Sheaf J RingCat.{w})
       let Differential := ForgetModule.map d
       letI : MonoidalCategory (sliceQuotientObjects J
         (ForgetModule.obj M₀) (ForgetModule.obj M₁) Differential U) :=
         quotientPicardMonoidal J (Arrow.mk Differential) ⟨op U⟩
       letI := m
       let dU := (J.overPullback AddCommGrpCat U).map Differential
       let trivial := trivialQuotientObject_exists J _ _ Differential U 0
       let picard := abelianQuotientStack_picardStructure J _ _ Differential
       let spec := (picard.choose_spec.choose_spec.choose_spec.1 U).2.2.2.1
       ∃ (eq : QuotientObject.pushforward (J := J.over U)
           (_root_.SheafOfModules.sliceSMul M₀ U 0)
           (_root_.SheafOfModules.sliceSMul M₁ U 0) (comm 0) =
           QuotientObject.pushforward (0 : _ ⟶ _) (0 : _ ⟶ _) (by simp : dU ≫ 0 = 0 ≫ dU))
         (κ : QuotientObject.pushforward (J := J.over U) (0 : _ ⟶ _) (0 : _ ⟶ _)
             (by simp : dU ≫ 0 = 0 ≫ dU) ≅ (Functor.const _).obj trivial.choose)
         (z : trivial.choose ≅ 𝟙_ (sliceQuotientObjects J
           (ForgetModule.obj M₀) (ForgetModule.obj M₁) Differential U)),
         (∀ (x : sliceQuotientObjects J (ForgetModule.obj M₀) (ForgetModule.obj M₁) Differential U)
             (W : Over U) (p : x.torsor.sheaf.obj.obj (op W)),
           (κ.hom.app x).toIso.hom.hom.hom.app (op W)
               ((x.torsor.toMap ((abelianSheafToGrpSheaf (J.over U)).map
                 (0 : ((ForgetModule).obj M₀).over U ⟶ ((ForgetModule).obj M₀).over U))).hom.app
                   (op W) p) =
             trivial.choose_spec.choose.hom.hom.hom.app (op W)
               (abelianSheafToGrpSheafObjEquiv (((ForgetModule).obj M₀).over U) (op W)
                 (Multiplicative.ofAdd 0))) ∧
         z.hom.toIso = trivial.choose_spec.choose.symm ≪≫ spec.choose.iso ∧
         ∀ x : D, (χ 0).hom.app x ≫ (eqToIso eq ≪≫ κ).hom.app (F.obj x) ≫ z.hom =
           F.map (zero.hom.app x) ≫ Functor.OplaxMonoidal.η F) := by
  rfl

/-- Unfolding equation for `QuotientScalarOperationComparison.mul`. -/
theorem quotientScalarOperationComparison_mul_def
    {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
    (O : Sheaf J CommRingCat.{w})
    (hORing : Presheaf.IsSheaf J (O.obj ⋙ forget₂ CommRingCat.{w} RingCat.{w}))
    {M₀ M₁ : SheafOfModules.{w} (⟨_, hORing⟩ : Sheaf J RingCat.{w})}
    (d : M₀ ⟶ M₁)
    [∀ U : C, HasWeakSheafify (J.over U) (Type w)]
    [∀ U : C, (J.over U).WEqualsLocallyBijective (Type w)]
    {D : Type uD} [Category.{vD} D] (U : C)
    (comm : ∀ s : O.obj.obj (op U),
      (J.overPullback AddCommGrpCat U).map
          ((SheafOfModules.toSheaf (⟨_, hORing⟩ : Sheaf J RingCat.{w})).map d) ≫
          _root_.SheafOfModules.sliceSMul M₁ U s =
        _root_.SheafOfModules.sliceSMul M₀ U s ≫
          (J.overPullback AddCommGrpCat U).map
            ((SheafOfModules.toSheaf (⟨_, hORing⟩ : Sheaf J RingCat.{w})).map d))
    (F : D ⥤ sliceQuotientObjects J
      ((SheafOfModules.toSheaf (⟨_, hORing⟩ : Sheaf J RingCat.{w})).obj M₀)
      ((SheafOfModules.toSheaf (⟨_, hORing⟩ : Sheaf J RingCat.{w})).obj M₁)
      ((SheafOfModules.toSheaf (⟨_, hORing⟩ : Sheaf J RingCat.{w})).map d) U)
    (scalar : O.obj.obj (op U) → D ⥤ D)
    (χ : ∀ s, scalar s ⋙ F ≅ F ⋙ QuotientObject.pushforward (J := J.over U)
      (_root_.SheafOfModules.sliceSMul M₀ U s)
      (_root_.SheafOfModules.sliceSMul M₁ U s) (comm s))
    (product : ∀ s t, scalar (s * t) ≅ scalar t ⋙ scalar s) :
    QuotientScalarOperationComparison.mul O hORing d U comm F scalar χ product =
      (let a := _root_.SheafOfModules.sliceSMul M₀ U
       let b := _root_.SheafOfModules.sliceSMul M₁ U
       ∀ (s t : O.obj.obj (op U)),
         ∃ eq : QuotientObject.pushforward (J := J.over U)
             (a (s * t)) (b (s * t)) (comm (s * t)) =
             QuotientObject.pushforward (a t ≫ a s) (b t ≫ b s)
               (by rw [← Category.assoc, comm t, Category.assoc, comm s, Category.assoc]),
           let canonical := eqToIso eq ≪≫
             (QuotientObject.pushforward_coherence (J := J.over U)).choose_spec.choose
               (a t) (b t) (comm t) (a s) (b s) (comm s)
           ∀ x : D, (χ (s * t)).hom.app x ≫ canonical.hom.app (F.obj x) =
             F.map ((product s t).hom.app x) ≫ (χ s).hom.app ((scalar t).obj x) ≫
               (QuotientObject.pushforward (J := J.over U) (a s) (b s) (comm s)).map
                 ((χ t).hom.app x)) := by
  rfl

end HodgeAtoms.Stack
