module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.normal_sheaf_action_model_comparison.quotient_linear_compat.api
public import HodgeAtoms.Nodes.«def».structure_sheaf_linear_picard_stack
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.abelian_quotient_stack_pseudofunctor_public.abelianQuotientStack
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.picard_stack_diagram_public.ofArrow

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.normal_sheaf_action_model_comparison.module_quotient_derived_comparison

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.normal_sheaf_action_model_comparison.scalar_interchange

public noncomputable section

set_option linter.style.haveILetI false

open CategoryTheory Limits MonoidalCategory Opposite
open scoped Bicategory Pseudofunctor.StrongTrans
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms.Stack

universe u v w

section Unpack

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  (O : Sheaf J CommRingCat.{w})
  [J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
  [∀ U : C, HasWeakSheafify (J.over U) (Type w)]
  [∀ U : C, (J.over U).WEqualsLocallyBijective (Type w)]
  {M₀ M₁ : SheafOfModules.{w} (ringCatSheaf O)} (d : M₀ ⟶ M₁)
  (L : StructureSheafLinearPicardStack J O
    (abelianQuotientStack J
      ((SheafOfModules.toSheaf (ringCatSheaf O)).obj M₀)
      ((SheafOfModules.toSheaf (ringCatSheaf O)).obj M₁)
      ((SheafOfModules.toSheaf (ringCatSheaf O)).map d)))

set_option backward.isDefEq.respectTransparency false in
/-- Monoidality, the scalar operations and restriction for the chosen comparison. -/
structure QuotientScalarLaws (W : QuotientScalarWitness O d L) : Prop where
  monoidal :
    let mon := W.mon
    let comm := W.comm
    let chi := W.chi
    let ORing : Sheaf J RingCat.{w} := ringCatSheaf O
    let hORing : Presheaf.IsSheaf J (O.obj ⋙ forget₂ CommRingCat.{w} RingCat.{w}) := ORing.property
    let A := (SheafOfModules.toSheaf ORing).obj M₀
    let B := (SheafOfModules.toSheaf ORing).obj M₁
    let d' := (SheafOfModules.toSheaf ORing).map d
    let dA := Arrow.mk d'
    let pic := PicardStackDiagram.ofArrow J dA
    let P := abelianQuotientStack J A B d'
    let F (U : C) : P.obj ⟨op U⟩ ⥤ sliceQuotientObjects J A B d' U := 𝟭 _
    let m (U : C) :
        @Functor.Monoidal _ _ (L.monoidal U) _ _ (pic.monoidal ⟨op U⟩) (F U) :=
      cast (congrArg (fun m' =>
        @Functor.Monoidal _ _ m' _ _ (pic.monoidal ⟨op U⟩) (F U)) (mon U).symm)
        (letI : MonoidalCategory (sliceQuotientObjects J A B d' U) := pic.monoidal ⟨op U⟩
         (inferInstance : (𝟭 (sliceQuotientObjects J A B d' U)).Monoidal))
    let restriction {U V : C} (f : V ⟶ U) :
        (P.map f.op.toLoc).toFunctor ⋙ F V ≅ F U ⋙ QuotientObject.pullbackFunctor J A B d' f :=
      Functor.rightUnitor _ ≪≫ (Functor.leftUnitor _).symm
    let ForgetModule := SheafOfModules.toSheaf ORing
    let Differential := ForgetModule.map d
    let h (U : C) (s : O.obj.obj (op U)) :=
      QuotientObject.pushforward (J := J.over U)
        (_root_.SheafOfModules.sliceSMul M₀ U s)
        (_root_.SheafOfModules.sliceSMul M₁ U s) (comm U s)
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
      NatTrans.IsMonoidal (chi U s).hom)
  operations :
    let mon := W.mon
    let comm := W.comm
    let chi := W.chi
    let ORing : Sheaf J RingCat.{w} := ringCatSheaf O
    let hORing : Presheaf.IsSheaf J (O.obj ⋙ forget₂ CommRingCat.{w} RingCat.{w}) := ORing.property
    let A := (SheafOfModules.toSheaf ORing).obj M₀
    let B := (SheafOfModules.toSheaf ORing).obj M₁
    let d' := (SheafOfModules.toSheaf ORing).map d
    let dA := Arrow.mk d'
    let pic := PicardStackDiagram.ofArrow J dA
    let P := abelianQuotientStack J A B d'
    let F (U : C) : P.obj ⟨op U⟩ ⥤ sliceQuotientObjects J A B d' U := 𝟭 _
    let m (U : C) :
        @Functor.Monoidal _ _ (L.monoidal U) _ _ (pic.monoidal ⟨op U⟩) (F U) :=
      cast (congrArg (fun m' =>
        @Functor.Monoidal _ _ m' _ _ (pic.monoidal ⟨op U⟩) (F U)) (mon U).symm)
        (letI : MonoidalCategory (sliceQuotientObjects J A B d' U) := pic.monoidal ⟨op U⟩
         (inferInstance : (𝟭 (sliceQuotientObjects J A B d' U)).Monoidal))
    (∀ U : C,
      letI := L.monoidal U
      QuotientScalarOperationComparison.one O hORing d U (comm U)
        (F U) (L.scalar U) (chi U) (L.scalarOne U) ∧
      QuotientScalarOperationComparison.zero O hORing d U (comm U)
        (F U) (L.scalar U) (chi U) (m U) (L.scalarZero U) ∧
      QuotientScalarOperationComparison.mul O hORing d U (comm U)
        (F U) (L.scalar U) (chi U) (L.scalarMul U) ∧
      QuotientScalarOperationComparison.add O hORing d U (comm U)
        (F U) (L.scalar U) (chi U) (m U) (L.scalarAdd U))
  restrictionLaw :
    let mon := W.mon
    let comm := W.comm
    let chi := W.chi
    let ORing : Sheaf J RingCat.{w} := ringCatSheaf O
    let hORing : Presheaf.IsSheaf J (O.obj ⋙ forget₂ CommRingCat.{w} RingCat.{w}) := ORing.property
    let A := (SheafOfModules.toSheaf ORing).obj M₀
    let B := (SheafOfModules.toSheaf ORing).obj M₁
    let d' := (SheafOfModules.toSheaf ORing).map d
    let dA := Arrow.mk d'
    let pic := PicardStackDiagram.ofArrow J dA
    let P := abelianQuotientStack J A B d'
    let F (U : C) : P.obj ⟨op U⟩ ⥤ sliceQuotientObjects J A B d' U := 𝟭 _
    let restriction {U V : C} (f : V ⟶ U) :
        (P.map f.op.toLoc).toFunctor ⋙ F V ≅ F U ⋙ QuotientObject.pullbackFunctor J A B d' f :=
      Functor.rightUnitor _ ≪≫ (Functor.leftUnitor _).symm
    let ForgetModule := SheafOfModules.toSheaf ORing
    let Differential := ForgetModule.map d
    let h (U : C) (s : O.obj.obj (op U)) :=
      QuotientObject.pushforward (J := J.over U)
        (_root_.SheafOfModules.sliceSMul M₀ U s)
        (_root_.SheafOfModules.sliceSMul M₁ U s) (comm U s)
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
              (chi V t).hom.app (p₀f.obj x) ≫ (h V t).map (ρ.app x) =
            ρ.app ((L.scalar U s).obj x) ≫
              pf.map ((chi U s).hom.app x) ≫ e.hom.app ((F U).obj x)

set_option backward.isDefEq.respectTransparency false in
/-- Extract compatible witnesses for calculations on individual slices. -/
theorem exists_quotientScalarWitness (hL : QuotientLinearScalarCompatibility O d L) :
    ∃ W : QuotientScalarWitness O d L, QuotientScalarLaws O d L W := by
  obtain ⟨mon, sym, res, hs⟩ := (quotientLinearScalarCompatibility_def O d L).mp hL
  obtain ⟨comm, chi, laws⟩ :=
    (quotientScalarCompatibility_def O (ringCatSheaf O).property d L _ _ _).mp hs
  exact ⟨⟨mon, sym, res, comm, chi⟩, ⟨laws.1, laws.2.1, laws.2.2⟩⟩

end Unpack

end HodgeAtoms.Stack
