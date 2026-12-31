module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.derived_picard_scalar_extension.scalar_chosen_data
import all HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.derived_picard_scalar_extension.scalar_chosen_data
import HodgeAtoms.Nodes.def.stack_layer.users.normal_cone.module_scalar_data.api
import all HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.module_scalar_data
import all HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.picard_stack_diagram_public.quotientPicardRestriction
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.abelian_quotient_stack_pseudofunctor.api

public section

open CategoryTheory Opposite MonoidalCategory

namespace HodgeAtoms.Stack

universe u v w

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  [∀ U : C, HasWeakSheafify (J.over U) (Type w)]
  [∀ U : C, (J.over U).WEqualsLocallyBijective (Type w)]
  {O : Sheaf J RingCat.{w}} {M N : SheafOfModules.{w} O}

/-- The tensor comparison of `scalarChosenBraided` sends the contracted section of shifted
scalar generators to the shifted scalar generator of the contracted section, for the chosen
Picard structures. -/
theorem scalarChosenBraided_spec (δ : M ⟶ N) (U : C) (s : O.obj.obj (op U)) :
    letI : MonoidalCategory (sliceQuotientObjects J _ _ ((SheafOfModules.toSheaf O).map δ) U) :=
      Classical.choose (abelianQuotientStack_picardStructure J _ _
        ((SheafOfModules.toSheaf O).map δ)) U
    letI : SymmetricCategory (sliceQuotientObjects J _ _ ((SheafOfModules.toSheaf O).map δ) U) :=
      Classical.choose (Classical.choose_spec
        (abelianQuotientStack_picardStructure J _ _ ((SheafOfModules.toSheaf O).map δ))) U
    letI : (moduleScalar δ U s).Braided := scalarChosenBraided δ U s
    ∀ (x y : sliceQuotientObjects J _ _ ((SheafOfModules.toSheaf O).map δ) U) (W : Over U)
      (p : x.torsor.sheaf.obj.obj (op W)) (q : y.torsor.sheaf.obj.obj (op W))
      (ν ν' : (((SheafOfModules.toSheaf O).obj M).over U).obj.obj (op W)),
      (Functor.LaxMonoidal.μ (moduleScalar δ U s) x y).toIso.hom.hom.hom.app (op W)
          (quotientPicardSection J _ _ ((SheafOfModules.toSheaf O).map δ) U _ _ W
            (abelianSheafToGrpSheafObjEquiv (((SheafOfModules.toSheaf O).obj M).over U)
                (op W) (Multiplicative.ofAdd ν) • moduleScalarGen δ U s x W p)
            (abelianSheafToGrpSheafObjEquiv (((SheafOfModules.toSheaf O).obj M).over U)
                (op W) (Multiplicative.ofAdd ν') • moduleScalarGen δ U s y W q)) =
        abelianSheafToGrpSheafObjEquiv (((SheafOfModules.toSheaf O).obj M).over U)
            (op W) (Multiplicative.ofAdd (ν + ν')) •
          moduleScalarGen δ U s (x ⊗ y) W
            (quotientPicardSection J _ _ ((SheafOfModules.toSheaf O).map δ) U x y W p q) := by
  refine fun x y W p q ν ν' => ?_
  rw [quotientPicardSection_eq_choose]
  exact Classical.choose_spec (QuotientObject.pushforward_local_additive_braided_part U
    (_root_.SheafOfModules.sliceSMul M U s) (_root_.SheafOfModules.sliceSMul M U s)
    (_root_.SheafOfModules.sliceSMul N U s) (_root_.SheafOfModules.sliceSMul N U s)
    (sliceSMul_comm δ U s) (sliceSMul_comm δ U s)) x y W p q ν ν'

/-- The chosen scalar-restriction comparison sends the generator class `[p, 0]` at `s` to the
generator class at the restriction of `s`. -/
theorem scalarRestrictionIso_gen (δ : M ⟶ N) {U V : C} (g : V ⟶ U) (s : O.obj.obj (op U))
    (x : sliceQuotientObjects J _ _ ((SheafOfModules.toSheaf O).map δ) U) (W : Over V)
    (p : x.torsor.sheaf.obj.obj (op ((Over.map g).obj W))) :
    ((scalarRestrictionIso δ g s).hom.app x).toIso.hom.hom.hom.app (op W)
        (moduleScalarGen δ U s x ((Over.map g).obj W) p) =
      moduleScalarGen δ V (O.obj.map g.op s)
        ((QuotientObject.pullbackFunctor J _ _ ((SheafOfModules.toSheaf O).map δ) g).obj x) W p :=
  Classical.choose_spec (moduleScalar_restriction_comparison δ g s) x W p

/-- For the chosen Picard structure on the fibre at `U`, the scalar unit comparison
`h(1) ≅ id` is monoidal. -/
theorem scalarChosenOneMonoidal (δ : M ⟶ N) :
    letI : ∀ c : C, MonoidalCategory
        (sliceQuotientObjects J _ _ ((SheafOfModules.toSheaf O).map δ) c) :=
      fun c => Classical.choose (abelianQuotientStack_picardStructure J _ _
        ((SheafOfModules.toSheaf O).map δ)) c
    letI : ∀ c : C, SymmetricCategory
        (sliceQuotientObjects J _ _ ((SheafOfModules.toSheaf O).map δ) c) :=
      fun c => Classical.choose (Classical.choose_spec
        (abelianQuotientStack_picardStructure J _ _ ((SheafOfModules.toSheaf O).map δ))) c
    letI : ∀ (c : C) (s : O.obj.obj (op c)), (moduleScalar δ c s).Braided :=
      scalarChosenBraided δ
    ∀ U : C, NatTrans.IsMonoidal (moduleScalarOne δ U).hom := by
  letI : ∀ c : C, MonoidalCategory
      (sliceQuotientObjects J _ _ ((SheafOfModules.toSheaf O).map δ) c) :=
    fun c => Classical.choose (abelianQuotientStack_picardStructure J _ _
      ((SheafOfModules.toSheaf O).map δ)) c
  letI : ∀ c : C, SymmetricCategory
      (sliceQuotientObjects J _ _ ((SheafOfModules.toSheaf O).map δ) c) :=
    fun c => Classical.choose (Classical.choose_spec
      (abelianQuotientStack_picardStructure J _ _ ((SheafOfModules.toSheaf O).map δ))) c
  letI : ∀ {c e : C} (f : e ⟶ c),
      (QuotientObject.pullbackFunctor J _ _ ((SheafOfModules.toSheaf O).map δ) f).Monoidal :=
    fun f => quotientPicardRestriction J (Arrow.mk ((SheafOfModules.toSheaf O).map δ))
      f.op.toLoc
  letI : ∀ (c : C) (s : O.obj.obj (op c)), (moduleScalar δ c s).Braided :=
    scalarChosenBraided δ
  have hspec := quotientPicardSection_spec (J := J)
    (A := (SheafOfModules.toSheaf O).obj M) (B := (SheafOfModules.toSheaf O).obj N)
    (d := (SheafOfModules.toSheaf O).map δ)
  have hμnat : ∀ (U : C)
      (x y : sliceQuotientObjects J _ _ ((SheafOfModules.toSheaf O).map δ) U)
      {W W' : Over U} (h : W' ⟶ W)
      (p : x.torsor.sheaf.obj.obj (op W)) (q : y.torsor.sheaf.obj.obj (op W)),
      (x ⊗ y).torsor.sheaf.obj.map h.op
          (quotientPicardSection J _ _ ((SheafOfModules.toSheaf O).map δ) U x y W p q) =
        quotientPicardSection J _ _ ((SheafOfModules.toSheaf O).map δ) U x y W'
          (x.torsor.sheaf.obj.map h.op p) (y.torsor.sheaf.obj.map h.op q) := by
    intro U x y W W' h p q
    exact (hspec.1 U).1 x y h p q
  have hbal : ∀ (U : C)
      (x y : sliceQuotientObjects J _ _ ((SheafOfModules.toSheaf O).map δ) U) (W : Over U)
      (a : (((SheafOfModules.toSheaf O).obj M).over U).obj.obj (op W))
      (p : x.torsor.sheaf.obj.obj (op W)) (q : y.torsor.sheaf.obj.obj (op W)),
      quotientPicardSection J _ _ ((SheafOfModules.toSheaf O).map δ) U x y W
          (abelianSheafToGrpSheafObjEquiv (((SheafOfModules.toSheaf O).obj M).over U)
            (op W) (Multiplicative.ofAdd a) • p) q =
        abelianSheafToGrpSheafObjEquiv (((SheafOfModules.toSheaf O).obj M).over U)
          (op W) (Multiplicative.ofAdd a) •
          quotientPicardSection J _ _ ((SheafOfModules.toSheaf O).map δ) U x y W p q ∧
      quotientPicardSection J _ _ ((SheafOfModules.toSheaf O).map δ) U x y W p
          (abelianSheafToGrpSheafObjEquiv (((SheafOfModules.toSheaf O).obj M).over U)
            (op W) (Multiplicative.ofAdd a) • q) =
        abelianSheafToGrpSheafObjEquiv (((SheafOfModules.toSheaf O).obj M).over U)
          (op W) (Multiplicative.ofAdd a) •
          quotientPicardSection J _ _ ((SheafOfModules.toSheaf O).map δ) U x y W p q :=
    fun U x y W a p q => (hspec.1 U).2.1 x y W a p q
  have htens : ∀ (U : C)
      {x x' y y' : sliceQuotientObjects J _ _ ((SheafOfModules.toSheaf O).map δ) U}
      (f : x ⟶ x') (g' : y ⟶ y') (W : Over U)
      (p : x.torsor.sheaf.obj.obj (op W)) (q : y.torsor.sheaf.obj.obj (op W)),
      (f ⊗ₘ g').toIso.hom.hom.hom.app (op W)
          (quotientPicardSection J _ _ ((SheafOfModules.toSheaf O).map δ) U x y W p q) =
        quotientPicardSection J _ _ ((SheafOfModules.toSheaf O).map δ) U x' y' W
          (f.toIso.hom.hom.hom.app (op W) p) (g'.toIso.hom.hom.hom.app (op W) q) := by
    intro U x x' y y' f g' W p q
    exact (hspec.1 U).2.2.2.2.2.2.2.2 f g' W p q
  have tensor_ext : ∀ (U : C)
      (x y z : sliceQuotientObjects J _ _ ((SheafOfModules.toSheaf O).map δ) U)
      {φ ψ : x ⊗ y ⟶ z},
      (∀ (W : Over U) (p : x.torsor.sheaf.obj.obj (op W))
        (q : y.torsor.sheaf.obj.obj (op W)),
        φ.toIso.hom.hom.hom.app (op W)
            (quotientPicardSection J _ _ ((SheafOfModules.toSheaf O).map δ) U x y W p q) =
          ψ.toIso.hom.hom.hom.app (op W)
            (quotientPicardSection J _ _ ((SheafOfModules.toSheaf O).map δ) U x y W p q)) →
      φ = ψ := by
    intro U x y z φ ψ htest
    apply QuotientIso.ext (Iso.ext (Sheaf.Torsor.hom_ext ?_))
    ext X r
    have hS := (J.over U).intersection_covering (x.torsor.coversTop X.unop)
      (y.torsor.coversTop X.unop)
    apply (z.torsor.sheaf.property.isSheafFor _ hS).isSeparatedFor.ext
    rintro Z k ⟨⟨⟨X', ⟨p⟩⟩, ⟨i⟩⟩, ⟨⟨Y', ⟨q⟩⟩, ⟨j⟩⟩⟩
    change z.torsor.sheaf.obj.map k.op (φ.toIso.hom.hom.hom.app X r) =
      z.torsor.sheaf.obj.map k.op (ψ.toIso.hom.hom.hom.app X r)
    rw [← φ.toIso.hom.hom.hom.naturality_apply, ← ψ.toIso.hom.hom.hom.naturality_apply]
    let p' := x.torsor.sheaf.obj.map i.op p
    let q' := y.torsor.sheaf.obj.map j.op q
    obtain ⟨g, hg⟩ := MulAction.exists_smul_eq
      (((abelianSheafToGrpSheaf (J.over U)).obj
        (((SheafOfModules.toSheaf O).obj M).over U)).obj.obj (op Z))
      (quotientPicardSection J _ _ ((SheafOfModules.toSheaf O).map δ) U x y Z p' q')
      ((x ⊗ y).torsor.sheaf.obj.map k.op r)
    rw [← hg, φ.toIso.hom.map_smul, ψ.toIso.hom.map_smul]
    exact congrArg (g • ·) (htest Z p' q')
  have hμshift : ∀ (U : C)
      (x y : sliceQuotientObjects J _ _ ((SheafOfModules.toSheaf O).map δ) U) (W : Over U)
      (a b : (((SheafOfModules.toSheaf O).obj M).over U).obj.obj (op W))
      (p : x.torsor.sheaf.obj.obj (op W)) (q : y.torsor.sheaf.obj.obj (op W)),
      quotientPicardSection J _ _ ((SheafOfModules.toSheaf O).map δ) U x y W
          (abelianSheafToGrpSheafObjEquiv (((SheafOfModules.toSheaf O).obj M).over U)
            (op W) (Multiplicative.ofAdd a) • p)
          (abelianSheafToGrpSheafObjEquiv (((SheafOfModules.toSheaf O).obj M).over U)
            (op W) (Multiplicative.ofAdd b) • q) =
        abelianSheafToGrpSheafObjEquiv (((SheafOfModules.toSheaf O).obj M).over U)
          (op W) (Multiplicative.ofAdd (a + b)) •
          quotientPicardSection J _ _ ((SheafOfModules.toSheaf O).map δ) U x y W p q := by
    intro U x y W a b p q
    rw [(hbal U x y W a p _).1, (hbal U x y W b p q).2, smul_smul,
      ← map_mul, ← ofAdd_add]
  have extGenT : ∀ {U : C} {s t : O.obj.obj (op U)}
      {x y : sliceQuotientObjects J _ _ ((SheafOfModules.toSheaf O).map δ) U}
      {z : sliceQuotientObjects J _ _ ((SheafOfModules.toSheaf O).map δ) U}
      {φ ψ : (moduleScalar δ U s).obj x ⊗ (moduleScalar δ U t).obj y ⟶ z},
      (∀ (W : Over U) (p : x.torsor.sheaf.obj.obj (op W))
        (q : y.torsor.sheaf.obj.obj (op W)),
        φ.toIso.hom.hom.hom.app (op W)
            (quotientPicardSection J _ _ ((SheafOfModules.toSheaf O).map δ) U _ _ W
              (moduleScalarGen δ U s x W p) (moduleScalarGen δ U t y W q)) =
          ψ.toIso.hom.hom.hom.app (op W)
            (quotientPicardSection J _ _ ((SheafOfModules.toSheaf O).map δ) U _ _ W
              (moduleScalarGen δ U s x W p) (moduleScalarGen δ U t y W q))) →
      φ = ψ := by
    intro U s t x y z φ ψ htest
    refine tensor_ext U _ _ _ (fun W p q => ?_)
    have hS := (J.over U).intersection_covering (x.torsor.coversTop W)
      (y.torsor.coversTop W)
    apply (z.torsor.sheaf.property.isSheafFor _ hS).isSeparatedFor.ext
    rintro Z k ⟨⟨⟨X', ⟨p₀⟩⟩, ⟨i⟩⟩, ⟨⟨Y', ⟨q₀⟩⟩, ⟨j⟩⟩⟩
    change z.torsor.sheaf.obj.map k.op
        (φ.toIso.hom.hom.hom.app (op W)
          (quotientPicardSection J _ _ ((SheafOfModules.toSheaf O).map δ) U _ _ W p q)) =
      z.torsor.sheaf.obj.map k.op
        (ψ.toIso.hom.hom.hom.app (op W)
          (quotientPicardSection J _ _ ((SheafOfModules.toSheaf O).map δ) U _ _ W p q))
    rw [← φ.toIso.hom.hom.hom.naturality_apply, ← ψ.toIso.hom.hom.hom.naturality_apply,
      hμnat U _ _ k p q]
    obtain ⟨ν₁, hν₁⟩ := MulAction.exists_smul_eq
      (((abelianSheafToGrpSheaf (J.over U)).obj
        (((SheafOfModules.toSheaf O).obj M).over U)).obj.obj (op Z))
      (moduleScalarGen δ U s x Z (x.torsor.sheaf.obj.map i.op p₀))
      (((moduleScalar δ U s).obj x).torsor.sheaf.obj.map k.op p)
    obtain ⟨ν₂, hν₂⟩ := MulAction.exists_smul_eq
      (((abelianSheafToGrpSheaf (J.over U)).obj
        (((SheafOfModules.toSheaf O).obj M).over U)).obj.obj (op Z))
      (moduleScalarGen δ U t y Z (y.torsor.sheaf.obj.map j.op q₀))
      (((moduleScalar δ U t).obj y).torsor.sheaf.obj.map k.op q)
    obtain ⟨a₁, rfl⟩ := (abelianSheafToGrpSheafObjEquiv
      (((SheafOfModules.toSheaf O).obj M).over U) (op Z)).surjective ν₁
    obtain ⟨a₂, rfl⟩ := (abelianSheafToGrpSheafObjEquiv
      (((SheafOfModules.toSheaf O).obj M).over U) (op Z)).surjective ν₂
    obtain ⟨b₁, rfl⟩ := Multiplicative.ofAdd.surjective a₁
    obtain ⟨b₂, rfl⟩ := Multiplicative.ofAdd.surjective a₂
    rw [← hν₁, ← hν₂, hμshift, φ.toIso.hom.map_smul, ψ.toIso.hom.map_smul,
      htest Z (x.torsor.sheaf.obj.map i.op p₀) (y.torsor.sheaf.obj.map j.op q₀)]
  have hcompSec : ∀ {U : C}
      {a b c : sliceQuotientObjects J _ _ ((SheafOfModules.toSheaf O).map δ) U}
      (φ : a ⟶ b) (ψ : b ⟶ c) (W : Over U)
      (r : a.torsor.sheaf.obj.obj (op W)),
      ((φ ≫ ψ).toIso.hom.hom.hom.app (op W)) r =
        ψ.toIso.hom.hom.hom.app (op W) (φ.toIso.hom.hom.hom.app (op W) r) :=
    fun φ ψ W r => rfl
  have hμid : ∀ {U : C}
      (x y : sliceQuotientObjects J _ _ ((SheafOfModules.toSheaf O).map δ) U) (W : Over U)
      (r : (x ⊗ y).torsor.sheaf.obj.obj (op W)),
      (Functor.LaxMonoidal.μ
          (𝟭 (sliceQuotientObjects J _ _ ((SheafOfModules.toSheaf O).map δ) U))
          x y).toIso.hom.hom.hom.app (op W) r = r :=
    fun x y W r => rfl
  have hbraided0 : ∀ (U : C) (s : O.obj.obj (op U))
      (x y : sliceQuotientObjects J _ _ ((SheafOfModules.toSheaf O).map δ) U) (W : Over U)
      (p : x.torsor.sheaf.obj.obj (op W)) (q : y.torsor.sheaf.obj.obj (op W)),
      (Functor.LaxMonoidal.μ (moduleScalar δ U s) x y).toIso.hom.hom.hom.app (op W)
          (quotientPicardSection J _ _ ((SheafOfModules.toSheaf O).map δ) U _ _ W
            (moduleScalarGen δ U s x W p) (moduleScalarGen δ U s y W q)) =
        moduleScalarGen δ U s (x ⊗ y) W
          (quotientPicardSection J _ _ ((SheafOfModules.toSheaf O).map δ) U x y W p q) := by
    intro U s x y W p q
    have h := scalarChosenBraided_spec δ U s x y W p q 0 0
    simp only [ofAdd_zero, map_one, one_smul, add_zero] at h
    exact h
  refine fun U => NatTrans.IsMonoidal.of_tensor _ (fun x y => ?_)
  refine extGenT (s := 1) (t := 1) (fun W p q => ?_)
  refine Eq.trans (hcompSec _ _ W _) ?_
  refine Eq.trans (congrArg _ (hbraided0 U 1 x y W p q)) ?_
  refine Eq.trans (moduleScalarOne_hom_gen δ U (x ⊗ y) W _) ?_
  refine Eq.symm ?_
  refine Eq.trans (hcompSec _ _ W _) ?_
  refine Eq.trans (congrArg _ (htens U _ _ W _ _)) ?_
  refine Eq.trans (congrArg _ (congrArg₂
    (quotientPicardSection J _ _ ((SheafOfModules.toSheaf O).map δ) U
      ((𝟭 (sliceQuotientObjects J _ _ ((SheafOfModules.toSheaf O).map δ) U)).obj x)
      ((𝟭 (sliceQuotientObjects J _ _ ((SheafOfModules.toSheaf O).map δ) U)).obj y) W)
    (moduleScalarOne_hom_gen δ U x W p)
    (moduleScalarOne_hom_gen δ U y W q))) ?_
  exact hμid x y W _

/-- For the chosen Picard structure on the fibre at `U`, every scalar product comparison
`h(st) ≅ h(t) ⋙ h(s)` is monoidal. -/
theorem scalarChosenMulMonoidal (δ : M ⟶ N) :
    letI : ∀ c : C, MonoidalCategory
        (sliceQuotientObjects J _ _ ((SheafOfModules.toSheaf O).map δ) c) :=
      fun c => Classical.choose (abelianQuotientStack_picardStructure J _ _
        ((SheafOfModules.toSheaf O).map δ)) c
    letI : ∀ c : C, SymmetricCategory
        (sliceQuotientObjects J _ _ ((SheafOfModules.toSheaf O).map δ) c) :=
      fun c => Classical.choose (Classical.choose_spec
        (abelianQuotientStack_picardStructure J _ _ ((SheafOfModules.toSheaf O).map δ))) c
    letI : ∀ (c : C) (s : O.obj.obj (op c)), (moduleScalar δ c s).Braided :=
      scalarChosenBraided δ
    ∀ (U : C) (s t : O.obj.obj (op U)),
      NatTrans.IsMonoidal (moduleScalarMul δ U s t).hom := by
  letI : ∀ c : C, MonoidalCategory
      (sliceQuotientObjects J _ _ ((SheafOfModules.toSheaf O).map δ) c) :=
    fun c => Classical.choose (abelianQuotientStack_picardStructure J _ _
      ((SheafOfModules.toSheaf O).map δ)) c
  letI : ∀ c : C, SymmetricCategory
      (sliceQuotientObjects J _ _ ((SheafOfModules.toSheaf O).map δ) c) :=
    fun c => Classical.choose (Classical.choose_spec
      (abelianQuotientStack_picardStructure J _ _ ((SheafOfModules.toSheaf O).map δ))) c
  letI : ∀ {c e : C} (f : e ⟶ c),
      (QuotientObject.pullbackFunctor J _ _ ((SheafOfModules.toSheaf O).map δ) f).Monoidal :=
    fun f => quotientPicardRestriction J (Arrow.mk ((SheafOfModules.toSheaf O).map δ))
      f.op.toLoc
  letI : ∀ (c : C) (s : O.obj.obj (op c)), (moduleScalar δ c s).Braided :=
    scalarChosenBraided δ
  have hspec := quotientPicardSection_spec (J := J)
    (A := (SheafOfModules.toSheaf O).obj M) (B := (SheafOfModules.toSheaf O).obj N)
    (d := (SheafOfModules.toSheaf O).map δ)
  have hμnat : ∀ (U : C)
      (x y : sliceQuotientObjects J _ _ ((SheafOfModules.toSheaf O).map δ) U)
      {W W' : Over U} (h : W' ⟶ W)
      (p : x.torsor.sheaf.obj.obj (op W)) (q : y.torsor.sheaf.obj.obj (op W)),
      (x ⊗ y).torsor.sheaf.obj.map h.op
          (quotientPicardSection J _ _ ((SheafOfModules.toSheaf O).map δ) U x y W p q) =
        quotientPicardSection J _ _ ((SheafOfModules.toSheaf O).map δ) U x y W'
          (x.torsor.sheaf.obj.map h.op p) (y.torsor.sheaf.obj.map h.op q) := by
    intro U x y W W' h p q
    exact (hspec.1 U).1 x y h p q
  have hbal : ∀ (U : C)
      (x y : sliceQuotientObjects J _ _ ((SheafOfModules.toSheaf O).map δ) U) (W : Over U)
      (a : (((SheafOfModules.toSheaf O).obj M).over U).obj.obj (op W))
      (p : x.torsor.sheaf.obj.obj (op W)) (q : y.torsor.sheaf.obj.obj (op W)),
      quotientPicardSection J _ _ ((SheafOfModules.toSheaf O).map δ) U x y W
          (abelianSheafToGrpSheafObjEquiv (((SheafOfModules.toSheaf O).obj M).over U)
            (op W) (Multiplicative.ofAdd a) • p) q =
        abelianSheafToGrpSheafObjEquiv (((SheafOfModules.toSheaf O).obj M).over U)
          (op W) (Multiplicative.ofAdd a) •
          quotientPicardSection J _ _ ((SheafOfModules.toSheaf O).map δ) U x y W p q ∧
      quotientPicardSection J _ _ ((SheafOfModules.toSheaf O).map δ) U x y W p
          (abelianSheafToGrpSheafObjEquiv (((SheafOfModules.toSheaf O).obj M).over U)
            (op W) (Multiplicative.ofAdd a) • q) =
        abelianSheafToGrpSheafObjEquiv (((SheafOfModules.toSheaf O).obj M).over U)
          (op W) (Multiplicative.ofAdd a) •
          quotientPicardSection J _ _ ((SheafOfModules.toSheaf O).map δ) U x y W p q :=
    fun U x y W a p q => (hspec.1 U).2.1 x y W a p q
  have htens : ∀ (U : C)
      {x x' y y' : sliceQuotientObjects J _ _ ((SheafOfModules.toSheaf O).map δ) U}
      (f : x ⟶ x') (g' : y ⟶ y') (W : Over U)
      (p : x.torsor.sheaf.obj.obj (op W)) (q : y.torsor.sheaf.obj.obj (op W)),
      (f ⊗ₘ g').toIso.hom.hom.hom.app (op W)
          (quotientPicardSection J _ _ ((SheafOfModules.toSheaf O).map δ) U x y W p q) =
        quotientPicardSection J _ _ ((SheafOfModules.toSheaf O).map δ) U x' y' W
          (f.toIso.hom.hom.hom.app (op W) p) (g'.toIso.hom.hom.hom.app (op W) q) := by
    intro U x x' y y' f g' W p q
    exact (hspec.1 U).2.2.2.2.2.2.2.2 f g' W p q
  have tensor_ext : ∀ (U : C)
      (x y z : sliceQuotientObjects J _ _ ((SheafOfModules.toSheaf O).map δ) U)
      {φ ψ : x ⊗ y ⟶ z},
      (∀ (W : Over U) (p : x.torsor.sheaf.obj.obj (op W))
        (q : y.torsor.sheaf.obj.obj (op W)),
        φ.toIso.hom.hom.hom.app (op W)
            (quotientPicardSection J _ _ ((SheafOfModules.toSheaf O).map δ) U x y W p q) =
          ψ.toIso.hom.hom.hom.app (op W)
            (quotientPicardSection J _ _ ((SheafOfModules.toSheaf O).map δ) U x y W p q)) →
      φ = ψ := by
    intro U x y z φ ψ htest
    apply QuotientIso.ext (Iso.ext (Sheaf.Torsor.hom_ext ?_))
    ext X r
    have hS := (J.over U).intersection_covering (x.torsor.coversTop X.unop)
      (y.torsor.coversTop X.unop)
    apply (z.torsor.sheaf.property.isSheafFor _ hS).isSeparatedFor.ext
    rintro Z k ⟨⟨⟨X', ⟨p⟩⟩, ⟨i⟩⟩, ⟨⟨Y', ⟨q⟩⟩, ⟨j⟩⟩⟩
    change z.torsor.sheaf.obj.map k.op (φ.toIso.hom.hom.hom.app X r) =
      z.torsor.sheaf.obj.map k.op (ψ.toIso.hom.hom.hom.app X r)
    rw [← φ.toIso.hom.hom.hom.naturality_apply, ← ψ.toIso.hom.hom.hom.naturality_apply]
    let p' := x.torsor.sheaf.obj.map i.op p
    let q' := y.torsor.sheaf.obj.map j.op q
    obtain ⟨g, hg⟩ := MulAction.exists_smul_eq
      (((abelianSheafToGrpSheaf (J.over U)).obj
        (((SheafOfModules.toSheaf O).obj M).over U)).obj.obj (op Z))
      (quotientPicardSection J _ _ ((SheafOfModules.toSheaf O).map δ) U x y Z p' q')
      ((x ⊗ y).torsor.sheaf.obj.map k.op r)
    rw [← hg, φ.toIso.hom.map_smul, ψ.toIso.hom.map_smul]
    exact congrArg (g • ·) (htest Z p' q')
  have hμshift : ∀ (U : C)
      (x y : sliceQuotientObjects J _ _ ((SheafOfModules.toSheaf O).map δ) U) (W : Over U)
      (a b : (((SheafOfModules.toSheaf O).obj M).over U).obj.obj (op W))
      (p : x.torsor.sheaf.obj.obj (op W)) (q : y.torsor.sheaf.obj.obj (op W)),
      quotientPicardSection J _ _ ((SheafOfModules.toSheaf O).map δ) U x y W
          (abelianSheafToGrpSheafObjEquiv (((SheafOfModules.toSheaf O).obj M).over U)
            (op W) (Multiplicative.ofAdd a) • p)
          (abelianSheafToGrpSheafObjEquiv (((SheafOfModules.toSheaf O).obj M).over U)
            (op W) (Multiplicative.ofAdd b) • q) =
        abelianSheafToGrpSheafObjEquiv (((SheafOfModules.toSheaf O).obj M).over U)
          (op W) (Multiplicative.ofAdd (a + b)) •
          quotientPicardSection J _ _ ((SheafOfModules.toSheaf O).map δ) U x y W p q := by
    intro U x y W a b p q
    rw [(hbal U x y W a p _).1, (hbal U x y W b p q).2, smul_smul,
      ← map_mul, ← ofAdd_add]
  have extGenT : ∀ {U : C} {s t : O.obj.obj (op U)}
      {x y : sliceQuotientObjects J _ _ ((SheafOfModules.toSheaf O).map δ) U}
      {z : sliceQuotientObjects J _ _ ((SheafOfModules.toSheaf O).map δ) U}
      {φ ψ : (moduleScalar δ U s).obj x ⊗ (moduleScalar δ U t).obj y ⟶ z},
      (∀ (W : Over U) (p : x.torsor.sheaf.obj.obj (op W))
        (q : y.torsor.sheaf.obj.obj (op W)),
        φ.toIso.hom.hom.hom.app (op W)
            (quotientPicardSection J _ _ ((SheafOfModules.toSheaf O).map δ) U _ _ W
              (moduleScalarGen δ U s x W p) (moduleScalarGen δ U t y W q)) =
          ψ.toIso.hom.hom.hom.app (op W)
            (quotientPicardSection J _ _ ((SheafOfModules.toSheaf O).map δ) U _ _ W
              (moduleScalarGen δ U s x W p) (moduleScalarGen δ U t y W q))) →
      φ = ψ := by
    intro U s t x y z φ ψ htest
    refine tensor_ext U _ _ _ (fun W p q => ?_)
    have hS := (J.over U).intersection_covering (x.torsor.coversTop W)
      (y.torsor.coversTop W)
    apply (z.torsor.sheaf.property.isSheafFor _ hS).isSeparatedFor.ext
    rintro Z k ⟨⟨⟨X', ⟨p₀⟩⟩, ⟨i⟩⟩, ⟨⟨Y', ⟨q₀⟩⟩, ⟨j⟩⟩⟩
    change z.torsor.sheaf.obj.map k.op
        (φ.toIso.hom.hom.hom.app (op W)
          (quotientPicardSection J _ _ ((SheafOfModules.toSheaf O).map δ) U _ _ W p q)) =
      z.torsor.sheaf.obj.map k.op
        (ψ.toIso.hom.hom.hom.app (op W)
          (quotientPicardSection J _ _ ((SheafOfModules.toSheaf O).map δ) U _ _ W p q))
    rw [← φ.toIso.hom.hom.hom.naturality_apply, ← ψ.toIso.hom.hom.hom.naturality_apply,
      hμnat U _ _ k p q]
    obtain ⟨ν₁, hν₁⟩ := MulAction.exists_smul_eq
      (((abelianSheafToGrpSheaf (J.over U)).obj
        (((SheafOfModules.toSheaf O).obj M).over U)).obj.obj (op Z))
      (moduleScalarGen δ U s x Z (x.torsor.sheaf.obj.map i.op p₀))
      (((moduleScalar δ U s).obj x).torsor.sheaf.obj.map k.op p)
    obtain ⟨ν₂, hν₂⟩ := MulAction.exists_smul_eq
      (((abelianSheafToGrpSheaf (J.over U)).obj
        (((SheafOfModules.toSheaf O).obj M).over U)).obj.obj (op Z))
      (moduleScalarGen δ U t y Z (y.torsor.sheaf.obj.map j.op q₀))
      (((moduleScalar δ U t).obj y).torsor.sheaf.obj.map k.op q)
    obtain ⟨a₁, rfl⟩ := (abelianSheafToGrpSheafObjEquiv
      (((SheafOfModules.toSheaf O).obj M).over U) (op Z)).surjective ν₁
    obtain ⟨a₂, rfl⟩ := (abelianSheafToGrpSheafObjEquiv
      (((SheafOfModules.toSheaf O).obj M).over U) (op Z)).surjective ν₂
    obtain ⟨b₁, rfl⟩ := Multiplicative.ofAdd.surjective a₁
    obtain ⟨b₂, rfl⟩ := Multiplicative.ofAdd.surjective a₂
    rw [← hν₁, ← hν₂, hμshift, φ.toIso.hom.map_smul, ψ.toIso.hom.map_smul,
      htest Z (x.torsor.sheaf.obj.map i.op p₀) (y.torsor.sheaf.obj.map j.op q₀)]
  have hcompSec : ∀ {U : C}
      {a b c : sliceQuotientObjects J _ _ ((SheafOfModules.toSheaf O).map δ) U}
      (φ : a ⟶ b) (ψ : b ⟶ c) (W : Over U)
      (r : a.torsor.sheaf.obj.obj (op W)),
      ((φ ≫ ψ).toIso.hom.hom.hom.app (op W)) r =
        ψ.toIso.hom.hom.hom.app (op W) (φ.toIso.hom.hom.hom.app (op W) r) :=
    fun φ ψ W r => rfl
  have hμcomp : ∀ {U V W : C}
      {F : sliceQuotientObjects J _ _ ((SheafOfModules.toSheaf O).map δ) U ⥤
        sliceQuotientObjects J _ _ ((SheafOfModules.toSheaf O).map δ) V}
      {G : sliceQuotientObjects J _ _ ((SheafOfModules.toSheaf O).map δ) V ⥤
        sliceQuotientObjects J _ _ ((SheafOfModules.toSheaf O).map δ) W}
      [F.LaxMonoidal] [G.LaxMonoidal]
      (x y : sliceQuotientObjects J _ _ ((SheafOfModules.toSheaf O).map δ) U) (aW : Over W)
      (a : ((F ⋙ G).obj x ⊗ (F ⋙ G).obj y).torsor.sheaf.obj.obj (op aW)),
      (Functor.LaxMonoidal.μ (F ⋙ G) x y).toIso.hom.hom.hom.app (op aW) a =
        (G.map (Functor.LaxMonoidal.μ F x y)).toIso.hom.hom.hom.app (op aW)
          ((Functor.LaxMonoidal.μ G (F.obj x) (F.obj y)).toIso.hom.hom.hom.app
            (op aW) a) := by
    intro U V W F G _ _ x y aW a
    have h : (Functor.LaxMonoidal.μ (F ⋙ G) x y) =
        Functor.LaxMonoidal.μ G (F.obj x) (F.obj y) ≫
          G.map (Functor.LaxMonoidal.μ F x y) := rfl
    rw [h, hcompSec]
  have hbraided0 : ∀ (U : C) (s : O.obj.obj (op U))
      (x y : sliceQuotientObjects J _ _ ((SheafOfModules.toSheaf O).map δ) U) (W : Over U)
      (p : x.torsor.sheaf.obj.obj (op W)) (q : y.torsor.sheaf.obj.obj (op W)),
      (Functor.LaxMonoidal.μ (moduleScalar δ U s) x y).toIso.hom.hom.hom.app (op W)
          (quotientPicardSection J _ _ ((SheafOfModules.toSheaf O).map δ) U _ _ W
            (moduleScalarGen δ U s x W p) (moduleScalarGen δ U s y W q)) =
        moduleScalarGen δ U s (x ⊗ y) W
          (quotientPicardSection J _ _ ((SheafOfModules.toSheaf O).map δ) U x y W p q) := by
    intro U s x y W p q
    have h := scalarChosenBraided_spec δ U s x y W p q 0 0
    simp only [ofAdd_zero, map_one, one_smul, add_zero] at h
    exact h
  refine fun U s t => NatTrans.IsMonoidal.of_tensor _ (fun x y => ?_)
  refine extGenT (s := s * t) (t := s * t) (fun W p q => ?_)
  refine Eq.trans (hcompSec _ _ W _) ?_
  refine Eq.trans (congrArg _ (hbraided0 U (s * t) x y W p q)) ?_
  refine Eq.trans (moduleScalarMul_hom_gen δ U s t (x ⊗ y) W _) ?_
  refine Eq.symm ?_
  refine Eq.trans (hcompSec _ _ W _) ?_
  refine Eq.trans (congrArg _ (htens U _ _ W _ _)) ?_
  refine Eq.trans (congrArg _ (congrArg₂
    (quotientPicardSection J _ _ ((SheafOfModules.toSheaf O).map δ) U
      (((moduleScalar δ U t) ⋙ (moduleScalar δ U s)).obj x)
      (((moduleScalar δ U t) ⋙ (moduleScalar δ U s)).obj y) W)
    (moduleScalarMul_hom_gen δ U s t x W p)
    (moduleScalarMul_hom_gen δ U s t y W q))) ?_
  refine Eq.trans (hμcomp x y W _) ?_
  refine Eq.trans (congrArg _
    (hbraided0 U s ((moduleScalar δ U t).obj x) ((moduleScalar δ U t).obj y) W _ _)) ?_
  refine Eq.trans (moduleScalar_map_gen δ U s
    (Functor.LaxMonoidal.μ (moduleScalar δ U t) x y) W _) ?_
  exact congrArg _ (hbraided0 U t x y W p q)

/-- The chosen strong monoidal structure on restriction carries contracted sections to
contracted sections. -/
theorem quotientPicardRestriction_section (δ : M ⟶ N) {U V : C} (g : V ⟶ U)
    (x y : sliceQuotientObjects J _ _ ((SheafOfModules.toSheaf O).map δ) U) (W : Over V)
    (p : x.torsor.sheaf.obj.obj (op ((Over.map g).obj W)))
    (q : y.torsor.sheaf.obj.obj (op ((Over.map g).obj W))) :
    letI : ∀ c : C, MonoidalCategory
        (sliceQuotientObjects J _ _ ((SheafOfModules.toSheaf O).map δ) c) :=
      fun c => Classical.choose (abelianQuotientStack_picardStructure J _ _
        ((SheafOfModules.toSheaf O).map δ)) c
    letI : ∀ {c e : C} (f : e ⟶ c),
        (QuotientObject.pullbackFunctor J _ _ ((SheafOfModules.toSheaf O).map δ) f).Monoidal :=
      fun f => quotientPicardRestriction J (Arrow.mk ((SheafOfModules.toSheaf O).map δ))
        f.op.toLoc
    (Functor.LaxMonoidal.μ
          (QuotientObject.pullbackFunctor J _ _ ((SheafOfModules.toSheaf O).map δ) g)
          x y).toIso.hom.hom.hom.app (op W)
          (quotientPicardSection J _ _ ((SheafOfModules.toSheaf O).map δ) V _ _ W p q) =
        quotientPicardSection J _ _ ((SheafOfModules.toSheaf O).map δ) U x y
          ((Over.map g).obj W) p q := by
    letI : ∀ c : C, MonoidalCategory
        (sliceQuotientObjects J _ _ ((SheafOfModules.toSheaf O).map δ) c) :=
      fun c => Classical.choose (abelianQuotientStack_picardStructure J _ _
        ((SheafOfModules.toSheaf O).map δ)) c
    letI : ∀ {c e : C} (f : e ⟶ c),
        (QuotientObject.pullbackFunctor J _ _ ((SheafOfModules.toSheaf O).map δ) f).Monoidal :=
      fun f => quotientPicardRestriction J (Arrow.mk ((SheafOfModules.toSheaf O).map δ))
        f.op.toLoc
    rw [quotientPicardSection_eq_choose, quotientPicardSection_eq_choose]
    exact Classical.choose_spec ((Classical.choose_spec (Classical.choose_spec
        (Classical.choose_spec (abelianQuotientStack_picardStructure J _ _
          ((SheafOfModules.toSheaf O).map δ))))).2 g) x y W p q

/-- Morphisms out of a tensor of pulled-back scalar objects are determined by their
values on contracted sections of pulled-back scalar generators. -/
theorem tensorExt_pullbackScalarGen (δ : M ⟶ N) :
    letI : ∀ c : C, MonoidalCategory
        (sliceQuotientObjects J _ _ ((SheafOfModules.toSheaf O).map δ) c) :=
      fun c => Classical.choose (abelianQuotientStack_picardStructure J _ _
        ((SheafOfModules.toSheaf O).map δ)) c
    letI : ∀ c : C, SymmetricCategory
        (sliceQuotientObjects J _ _ ((SheafOfModules.toSheaf O).map δ) c) :=
      fun c => Classical.choose (Classical.choose_spec
        (abelianQuotientStack_picardStructure J _ _ ((SheafOfModules.toSheaf O).map δ))) c
    ∀ {U V : C} (g : V ⟶ U) (s : O.obj.obj (op U))
      {x y : sliceQuotientObjects J _ _ ((SheafOfModules.toSheaf O).map δ) U}
      {z : sliceQuotientObjects J _ _ ((SheafOfModules.toSheaf O).map δ) V}
      {φ ψ : (QuotientObject.pullbackFunctor J _ _ ((SheafOfModules.toSheaf O).map δ) g).obj
          ((moduleScalar δ U s).obj x) ⊗
        (QuotientObject.pullbackFunctor J _ _ ((SheafOfModules.toSheaf O).map δ) g).obj
          ((moduleScalar δ U s).obj y) ⟶ z},
      (∀ (W : Over V) (p : x.torsor.sheaf.obj.obj (op ((Over.map g).obj W)))
        (q : y.torsor.sheaf.obj.obj (op ((Over.map g).obj W))),
        φ.toIso.hom.hom.hom.app (op W)
            (quotientPicardSection J _ _ ((SheafOfModules.toSheaf O).map δ) V _ _ W
              (moduleScalarGen δ U s x ((Over.map g).obj W) p)
              (moduleScalarGen δ U s y ((Over.map g).obj W) q)) =
          ψ.toIso.hom.hom.hom.app (op W)
            (quotientPicardSection J _ _ ((SheafOfModules.toSheaf O).map δ) V _ _ W
              (moduleScalarGen δ U s x ((Over.map g).obj W) p)
              (moduleScalarGen δ U s y ((Over.map g).obj W) q))) →
      φ = ψ := by
  letI : ∀ c : C, MonoidalCategory
      (sliceQuotientObjects J _ _ ((SheafOfModules.toSheaf O).map δ) c) :=
    fun c => Classical.choose (abelianQuotientStack_picardStructure J _ _
      ((SheafOfModules.toSheaf O).map δ)) c
  letI : ∀ c : C, SymmetricCategory
      (sliceQuotientObjects J _ _ ((SheafOfModules.toSheaf O).map δ) c) :=
    fun c => Classical.choose (Classical.choose_spec
      (abelianQuotientStack_picardStructure J _ _ ((SheafOfModules.toSheaf O).map δ))) c
  letI : ∀ {c e : C} (f : e ⟶ c),
      (QuotientObject.pullbackFunctor J _ _ ((SheafOfModules.toSheaf O).map δ) f).Monoidal :=
    fun f => quotientPicardRestriction J (Arrow.mk ((SheafOfModules.toSheaf O).map δ))
      f.op.toLoc
  letI : ∀ (c : C) (s : O.obj.obj (op c)), (moduleScalar δ c s).Braided :=
    scalarChosenBraided δ
  have hspec := quotientPicardSection_spec (J := J)
    (A := (SheafOfModules.toSheaf O).obj M) (B := (SheafOfModules.toSheaf O).obj N)
    (d := (SheafOfModules.toSheaf O).map δ)
  have hμnat : ∀ (U : C)
      (x y : sliceQuotientObjects J _ _ ((SheafOfModules.toSheaf O).map δ) U)
      {W W' : Over U} (h : W' ⟶ W)
      (p : x.torsor.sheaf.obj.obj (op W)) (q : y.torsor.sheaf.obj.obj (op W)),
      (x ⊗ y).torsor.sheaf.obj.map h.op
          (quotientPicardSection J _ _ ((SheafOfModules.toSheaf O).map δ) U x y W p q) =
        quotientPicardSection J _ _ ((SheafOfModules.toSheaf O).map δ) U x y W'
          (x.torsor.sheaf.obj.map h.op p) (y.torsor.sheaf.obj.map h.op q) := by
    intro U x y W W' h p q
    exact (hspec.1 U).1 x y h p q
  have hbal : ∀ (U : C)
      (x y : sliceQuotientObjects J _ _ ((SheafOfModules.toSheaf O).map δ) U) (W : Over U)
      (a : (((SheafOfModules.toSheaf O).obj M).over U).obj.obj (op W))
      (p : x.torsor.sheaf.obj.obj (op W)) (q : y.torsor.sheaf.obj.obj (op W)),
      quotientPicardSection J _ _ ((SheafOfModules.toSheaf O).map δ) U x y W
          (abelianSheafToGrpSheafObjEquiv (((SheafOfModules.toSheaf O).obj M).over U)
            (op W) (Multiplicative.ofAdd a) • p) q =
        abelianSheafToGrpSheafObjEquiv (((SheafOfModules.toSheaf O).obj M).over U)
          (op W) (Multiplicative.ofAdd a) •
          quotientPicardSection J _ _ ((SheafOfModules.toSheaf O).map δ) U x y W p q ∧
      quotientPicardSection J _ _ ((SheafOfModules.toSheaf O).map δ) U x y W p
          (abelianSheafToGrpSheafObjEquiv (((SheafOfModules.toSheaf O).obj M).over U)
            (op W) (Multiplicative.ofAdd a) • q) =
        abelianSheafToGrpSheafObjEquiv (((SheafOfModules.toSheaf O).obj M).over U)
          (op W) (Multiplicative.ofAdd a) •
          quotientPicardSection J _ _ ((SheafOfModules.toSheaf O).map δ) U x y W p q :=
    fun U x y W a p q => (hspec.1 U).2.1 x y W a p q
  have tensor_ext : ∀ (U : C)
      (x y z : sliceQuotientObjects J _ _ ((SheafOfModules.toSheaf O).map δ) U)
      {φ ψ : x ⊗ y ⟶ z},
      (∀ (W : Over U) (p : x.torsor.sheaf.obj.obj (op W))
        (q : y.torsor.sheaf.obj.obj (op W)),
        φ.toIso.hom.hom.hom.app (op W)
            (quotientPicardSection J _ _ ((SheafOfModules.toSheaf O).map δ) U x y W p q) =
          ψ.toIso.hom.hom.hom.app (op W)
            (quotientPicardSection J _ _ ((SheafOfModules.toSheaf O).map δ) U x y W p q)) →
      φ = ψ := by
    intro U x y z φ ψ htest
    apply QuotientIso.ext (Iso.ext (Sheaf.Torsor.hom_ext ?_))
    ext X r
    have hS := (J.over U).intersection_covering (x.torsor.coversTop X.unop)
      (y.torsor.coversTop X.unop)
    apply (z.torsor.sheaf.property.isSheafFor _ hS).isSeparatedFor.ext
    rintro Z k ⟨⟨⟨X', ⟨p⟩⟩, ⟨i⟩⟩, ⟨⟨Y', ⟨q⟩⟩, ⟨j⟩⟩⟩
    change z.torsor.sheaf.obj.map k.op (φ.toIso.hom.hom.hom.app X r) =
      z.torsor.sheaf.obj.map k.op (ψ.toIso.hom.hom.hom.app X r)
    rw [← φ.toIso.hom.hom.hom.naturality_apply, ← ψ.toIso.hom.hom.hom.naturality_apply]
    let p' := x.torsor.sheaf.obj.map i.op p
    let q' := y.torsor.sheaf.obj.map j.op q
    obtain ⟨g, hg⟩ := MulAction.exists_smul_eq
      (((abelianSheafToGrpSheaf (J.over U)).obj
        (((SheafOfModules.toSheaf O).obj M).over U)).obj.obj (op Z))
      (quotientPicardSection J _ _ ((SheafOfModules.toSheaf O).map δ) U x y Z p' q')
      ((x ⊗ y).torsor.sheaf.obj.map k.op r)
    rw [← hg, φ.toIso.hom.map_smul, ψ.toIso.hom.map_smul]
    exact congrArg (g • ·) (htest Z p' q')
  have hμshift : ∀ (U : C)
      (x y : sliceQuotientObjects J _ _ ((SheafOfModules.toSheaf O).map δ) U) (W : Over U)
      (a b : (((SheafOfModules.toSheaf O).obj M).over U).obj.obj (op W))
      (p : x.torsor.sheaf.obj.obj (op W)) (q : y.torsor.sheaf.obj.obj (op W)),
      quotientPicardSection J _ _ ((SheafOfModules.toSheaf O).map δ) U x y W
          (abelianSheafToGrpSheafObjEquiv (((SheafOfModules.toSheaf O).obj M).over U)
            (op W) (Multiplicative.ofAdd a) • p)
          (abelianSheafToGrpSheafObjEquiv (((SheafOfModules.toSheaf O).obj M).over U)
            (op W) (Multiplicative.ofAdd b) • q) =
        abelianSheafToGrpSheafObjEquiv (((SheafOfModules.toSheaf O).obj M).over U)
          (op W) (Multiplicative.ofAdd (a + b)) •
          quotientPicardSection J _ _ ((SheafOfModules.toSheaf O).map δ) U x y W p q := by
    intro U x y W a b p q
    rw [(hbal U x y W a p _).1, (hbal U x y W b p q).2, smul_smul,
      ← map_mul, ← ofAdd_add]
  have over_eq : ∀ {c : C} {W₁ W₂ : Over c},
      W₁.left = W₂.left → HEq W₁.hom W₂.hom → W₁ = W₂ := by
    intro c ⟨l₁, ⟨r₁⟩, h₁⟩ ⟨l₂, ⟨r₂⟩, h₂⟩ hl hh
    cases r₁; cases r₂; subst hl; cases eq_of_heq hh; rfl
  refine fun {U V} g s x y z φ ψ htest => ?_
  refine tensor_ext V _ _ _ (fun W p q => ?_)
  have hS : Sieve.ofObjects
      (fun i : {W' : Over V //
          Nonempty (x.torsor.sheaf.obj.obj (op ((Over.map g).obj W'))) ∧
        Nonempty (y.torsor.sheaf.obj.obj (op ((Over.map g).obj W')))} => i.val) W ∈
      (J.over V) W := by
    show Sieve.overEquiv W _ ∈ J W.left
    have himg : Sieve.overEquiv ((Over.map g).obj W)
        (Sieve.ofObjects (fun i : {W' : Over U // Nonempty
            (x.torsor.sheaf.obj.obj (op W'))} => i.val) ((Over.map g).obj W) ⊓
         Sieve.ofObjects (fun i : {W' : Over U // Nonempty
            (y.torsor.sheaf.obj.obj (op W'))} => i.val) ((Over.map g).obj W)) ∈ J W.left :=
      (J.over U).intersection_covering (x.torsor.coversTop ((Over.map g).obj W))
        (y.torsor.coversTop ((Over.map g).obj W))
    refine J.superset_covering ?_ himg
    intro Z a ha
    rw [Sieve.overEquiv_iff] at ha ⊢
    obtain ⟨hxmem, hymem⟩ := ha
    obtain ⟨⟨Zx, ⟨px⟩⟩, ⟨b⟩⟩ := hxmem
    obtain ⟨⟨Zy, ⟨py⟩⟩, ⟨b'⟩⟩ := hymem
    have hover : (Over.map g).obj (Over.mk (a ≫ W.hom)) =
        Over.mk (a ≫ (W.hom ≫ g)) :=
      over_eq rfl (heq_of_eq (Category.assoc a W.hom g))
    refine ⟨⟨Over.mk (a ≫ W.hom),
      ⟨⟨x.torsor.sheaf.obj.map (eqToHom hover).op (x.torsor.sheaf.obj.map b.op px)⟩,
       ⟨y.torsor.sheaf.obj.map (eqToHom hover).op (y.torsor.sheaf.obj.map b'.op py)⟩⟩⟩,
      ⟨𝟙 _⟩⟩
  apply (z.torsor.sheaf.property.isSheafFor _ hS).isSeparatedFor.ext
  rintro Z k ⟨⟨W', hx, hy⟩, ⟨f⟩⟩
  obtain ⟨p₀⟩ := hx
  obtain ⟨q₀⟩ := hy
  change z.torsor.sheaf.obj.map k.op
      (φ.toIso.hom.hom.hom.app (op W)
        (quotientPicardSection J _ _ ((SheafOfModules.toSheaf O).map δ) V _ _ W p q)) =
    z.torsor.sheaf.obj.map k.op
      (ψ.toIso.hom.hom.hom.app (op W)
        (quotientPicardSection J _ _ ((SheafOfModules.toSheaf O).map δ) V _ _ W p q))
  rw [← φ.toIso.hom.hom.hom.naturality_apply, ← ψ.toIso.hom.hom.hom.naturality_apply,
    hμnat V _ _ k p q]
  obtain ⟨ν₁, hν₁⟩ := MulAction.exists_smul_eq
    (((abelianSheafToGrpSheaf (J.over U)).obj
      (((SheafOfModules.toSheaf O).obj M).over U)).obj.obj (op ((Over.map g).obj Z)))
    (moduleScalarGen δ U s x ((Over.map g).obj Z)
      (x.torsor.sheaf.obj.map ((Over.map g).map f).op p₀))
    (((QuotientObject.pullbackFunctor J _ _ ((SheafOfModules.toSheaf O).map δ) g).obj
      ((moduleScalar δ U s).obj x)).torsor.sheaf.obj.map k.op p)
  obtain ⟨ν₂, hν₂⟩ := MulAction.exists_smul_eq
    (((abelianSheafToGrpSheaf (J.over U)).obj
      (((SheafOfModules.toSheaf O).obj M).over U)).obj.obj (op ((Over.map g).obj Z)))
    (moduleScalarGen δ U s y ((Over.map g).obj Z)
      (y.torsor.sheaf.obj.map ((Over.map g).map f).op q₀))
    (((QuotientObject.pullbackFunctor J _ _ ((SheafOfModules.toSheaf O).map δ) g).obj
      ((moduleScalar δ U s).obj y)).torsor.sheaf.obj.map k.op q)
  obtain ⟨a₁, rfl⟩ := (abelianSheafToGrpSheafObjEquiv
    (((SheafOfModules.toSheaf O).obj M).over U) (op ((Over.map g).obj Z))).surjective ν₁
  obtain ⟨a₂, rfl⟩ := (abelianSheafToGrpSheafObjEquiv
    (((SheafOfModules.toSheaf O).obj M).over U) (op ((Over.map g).obj Z))).surjective ν₂
  obtain ⟨b₁, rfl⟩ := Multiplicative.ofAdd.surjective a₁
  obtain ⟨b₂, rfl⟩ := Multiplicative.ofAdd.surjective a₂
  rw [← hν₁, ← hν₂]
  refine Eq.trans (congrArg _ (hμshift V _ _ Z b₁ b₂ _ _)) ?_
  refine Eq.trans ?_ (congrArg _ (hμshift V _ _ Z b₁ b₂ _ _)).symm
  rw [φ.toIso.hom.map_smul, ψ.toIso.hom.map_smul,
    htest Z (x.torsor.sheaf.obj.map ((Over.map g).map f).op p₀)
      (y.torsor.sheaf.obj.map ((Over.map g).map f).op q₀)]

/-- The tensor product of morphisms sends contracted sections to contracted sections,
for the chosen Picard structures. -/
theorem quotientPicardSection_tensor (δ : M ⟶ N) :
    letI : ∀ c : C, MonoidalCategory
        (sliceQuotientObjects J _ _ ((SheafOfModules.toSheaf O).map δ) c) :=
      fun c => Classical.choose (abelianQuotientStack_picardStructure J _ _
        ((SheafOfModules.toSheaf O).map δ)) c
    letI : ∀ c : C, SymmetricCategory
        (sliceQuotientObjects J _ _ ((SheafOfModules.toSheaf O).map δ) c) :=
      fun c => Classical.choose (Classical.choose_spec
        (abelianQuotientStack_picardStructure J _ _ ((SheafOfModules.toSheaf O).map δ))) c
    letI : ∀ {c e : C} (f : e ⟶ c),
        (QuotientObject.pullbackFunctor J _ _ ((SheafOfModules.toSheaf O).map δ) f).Monoidal :=
      fun f => quotientPicardRestriction J (Arrow.mk ((SheafOfModules.toSheaf O).map δ))
        f.op.toLoc
    letI : ∀ (c : C) (s : O.obj.obj (op c)), (moduleScalar δ c s).Braided :=
      scalarChosenBraided δ
    ∀ (U : C)
      {x x' y y' : sliceQuotientObjects J _ _ ((SheafOfModules.toSheaf O).map δ) U}
      (f : x ⟶ x') (g' : y ⟶ y') (W : Over U)
      (p : x.torsor.sheaf.obj.obj (op W)) (q : y.torsor.sheaf.obj.obj (op W)),
      (f ⊗ₘ g').toIso.hom.hom.hom.app (op W)
          (quotientPicardSection J _ _ ((SheafOfModules.toSheaf O).map δ) U x y W p q) =
        quotientPicardSection J _ _ ((SheafOfModules.toSheaf O).map δ) U x' y' W
          (f.toIso.hom.hom.hom.app (op W) p) (g'.toIso.hom.hom.hom.app (op W) q) := by
  have hspec := quotientPicardSection_spec (J := J)
    (A := (SheafOfModules.toSheaf O).obj M) (B := (SheafOfModules.toSheaf O).obj N)
    (d := (SheafOfModules.toSheaf O).map δ)
  refine fun U x x' y y' f g' W p q => ?_
  exact (hspec.1 U).2.2.2.2.2.2.2.2 f g' W p q

/-- The tensor comparison of `scalarChosenBraided` sends the contracted section of
scalar generators to the scalar generator of the contracted section, for the chosen Picard
structures. -/
theorem scalarChosenBraided_zero (δ : M ⟶ N) :
    letI : ∀ c : C, MonoidalCategory
        (sliceQuotientObjects J _ _ ((SheafOfModules.toSheaf O).map δ) c) :=
      fun c => Classical.choose (abelianQuotientStack_picardStructure J _ _
        ((SheafOfModules.toSheaf O).map δ)) c
    letI : ∀ c : C, SymmetricCategory
        (sliceQuotientObjects J _ _ ((SheafOfModules.toSheaf O).map δ) c) :=
      fun c => Classical.choose (Classical.choose_spec
        (abelianQuotientStack_picardStructure J _ _ ((SheafOfModules.toSheaf O).map δ))) c
    letI : ∀ (c : C) (s : O.obj.obj (op c)), (moduleScalar δ c s).Braided :=
      scalarChosenBraided δ
    ∀ (U : C) (s : O.obj.obj (op U))
      (x y : sliceQuotientObjects J _ _ ((SheafOfModules.toSheaf O).map δ) U) (W : Over U)
      (p : x.torsor.sheaf.obj.obj (op W)) (q : y.torsor.sheaf.obj.obj (op W)),
      (Functor.LaxMonoidal.μ (moduleScalar δ U s) x y).toIso.hom.hom.hom.app (op W)
          (quotientPicardSection J _ _ ((SheafOfModules.toSheaf O).map δ) U _ _ W
            (moduleScalarGen δ U s x W p) (moduleScalarGen δ U s y W q)) =
        moduleScalarGen δ U s (x ⊗ y) W
          (quotientPicardSection J _ _ ((SheafOfModules.toSheaf O).map δ) U x y W p q) := by
  letI : ∀ c : C, MonoidalCategory
      (sliceQuotientObjects J _ _ ((SheafOfModules.toSheaf O).map δ) c) :=
    fun c => Classical.choose (abelianQuotientStack_picardStructure J _ _
      ((SheafOfModules.toSheaf O).map δ)) c
  letI : ∀ c : C, SymmetricCategory
      (sliceQuotientObjects J _ _ ((SheafOfModules.toSheaf O).map δ) c) :=
    fun c => Classical.choose (Classical.choose_spec
      (abelianQuotientStack_picardStructure J _ _ ((SheafOfModules.toSheaf O).map δ))) c
  letI : ∀ (c : C) (s : O.obj.obj (op c)), (moduleScalar δ c s).Braided :=
    scalarChosenBraided δ
  refine fun U s x y W p q => ?_
  have h := scalarChosenBraided_spec δ U s x y W p q 0 0
  simp only [ofAdd_zero, map_one, one_smul, add_zero] at h
  exact h

/-- First half of the left section computation for the tensor compatibility of the
scalar-restriction comparison, for the chosen Picard structures. -/
theorem scalarRestrictionIso_tensor_left1 (δ : M ⟶ N) :
    letI : ∀ c : C, MonoidalCategory
        (sliceQuotientObjects J _ _ ((SheafOfModules.toSheaf O).map δ) c) :=
      fun c => Classical.choose (abelianQuotientStack_picardStructure J _ _
        ((SheafOfModules.toSheaf O).map δ)) c
    letI : ∀ c : C, SymmetricCategory
        (sliceQuotientObjects J _ _ ((SheafOfModules.toSheaf O).map δ) c) :=
      fun c => Classical.choose (Classical.choose_spec
        (abelianQuotientStack_picardStructure J _ _ ((SheafOfModules.toSheaf O).map δ))) c
    letI : ∀ {c e : C} (f : e ⟶ c),
        (QuotientObject.pullbackFunctor J _ _ ((SheafOfModules.toSheaf O).map δ) f).Monoidal :=
      fun f => quotientPicardRestriction J (Arrow.mk ((SheafOfModules.toSheaf O).map δ))
        f.op.toLoc
    letI : ∀ (c : C) (s : O.obj.obj (op c)), (moduleScalar δ c s).Braided :=
      scalarChosenBraided δ
    ∀ {U V : C} (g : V ⟶ U) (s : O.obj.obj (op U))
      (x y : sliceQuotientObjects J _ _ ((SheafOfModules.toSheaf O).map δ) U) (W : Over V)
      (p : x.torsor.sheaf.obj.obj (op ((Over.map g).obj W)))
      (q : y.torsor.sheaf.obj.obj (op ((Over.map g).obj W))),
      (Functor.LaxMonoidal.μ
          ((moduleScalar δ U s) ⋙
            QuotientObject.pullbackFunctor J _ _ ((SheafOfModules.toSheaf O).map δ) g) x y ≫
          (scalarRestrictionIso δ g s).hom.app (x ⊗ y)).toIso.hom.hom.hom.app (op W)
        (quotientPicardSection J _ _ ((SheafOfModules.toSheaf O).map δ) V _ _ W
          (moduleScalarGen δ U s x ((Over.map g).obj W) p)
          (moduleScalarGen δ U s y ((Over.map g).obj W) q)) =
        ((scalarRestrictionIso δ g s).hom.app (x ⊗ y)).toIso.hom.hom.hom.app (op W)
        (((QuotientObject.pullbackFunctor J _ _ ((SheafOfModules.toSheaf O).map δ) g).map
          (Functor.LaxMonoidal.μ (moduleScalar δ U s) x y)).toIso.hom.hom.hom.app (op W)
          ((Functor.LaxMonoidal.μ
            (QuotientObject.pullbackFunctor J _ _ ((SheafOfModules.toSheaf O).map δ) g)
            ((moduleScalar δ U s).obj x) ((moduleScalar δ U s).obj y)).toIso.hom.hom.hom.app
            (op W)
            (quotientPicardSection J _ _ ((SheafOfModules.toSheaf O).map δ) V _ _ W
              (moduleScalarGen δ U s x ((Over.map g).obj W) p)
              (moduleScalarGen δ U s y ((Over.map g).obj W) q)))) := by
  letI : ∀ c : C, MonoidalCategory
      (sliceQuotientObjects J _ _ ((SheafOfModules.toSheaf O).map δ) c) :=
    fun c => Classical.choose (abelianQuotientStack_picardStructure J _ _
      ((SheafOfModules.toSheaf O).map δ)) c
  letI : ∀ c : C, SymmetricCategory
      (sliceQuotientObjects J _ _ ((SheafOfModules.toSheaf O).map δ) c) :=
    fun c => Classical.choose (Classical.choose_spec
      (abelianQuotientStack_picardStructure J _ _ ((SheafOfModules.toSheaf O).map δ))) c
  letI : ∀ {c e : C} (f : e ⟶ c),
      (QuotientObject.pullbackFunctor J _ _ ((SheafOfModules.toSheaf O).map δ) f).Monoidal :=
    fun f => quotientPicardRestriction J (Arrow.mk ((SheafOfModules.toSheaf O).map δ))
      f.op.toLoc
  letI : ∀ (c : C) (s : O.obj.obj (op c)), (moduleScalar δ c s).Braided :=
    scalarChosenBraided δ
  have hcompSec : ∀ {U : C}
      {a b c : sliceQuotientObjects J _ _ ((SheafOfModules.toSheaf O).map δ) U}
      (φ : a ⟶ b) (ψ : b ⟶ c) (W : Over U)
      (r : a.torsor.sheaf.obj.obj (op W)),
      ((φ ≫ ψ).toIso.hom.hom.hom.app (op W)) r =
        ψ.toIso.hom.hom.hom.app (op W) (φ.toIso.hom.hom.hom.app (op W) r) :=
    fun φ ψ W r => rfl
  have hμcomp : ∀ {U V W : C}
      {F : sliceQuotientObjects J _ _ ((SheafOfModules.toSheaf O).map δ) U ⥤
        sliceQuotientObjects J _ _ ((SheafOfModules.toSheaf O).map δ) V}
      {G : sliceQuotientObjects J _ _ ((SheafOfModules.toSheaf O).map δ) V ⥤
        sliceQuotientObjects J _ _ ((SheafOfModules.toSheaf O).map δ) W}
      [F.LaxMonoidal] [G.LaxMonoidal]
      (x y : sliceQuotientObjects J _ _ ((SheafOfModules.toSheaf O).map δ) U) (aW : Over W)
      (a : ((F ⋙ G).obj x ⊗ (F ⋙ G).obj y).torsor.sheaf.obj.obj (op aW)),
      (Functor.LaxMonoidal.μ (F ⋙ G) x y).toIso.hom.hom.hom.app (op aW) a =
        (G.map (Functor.LaxMonoidal.μ F x y)).toIso.hom.hom.hom.app (op aW)
          ((Functor.LaxMonoidal.μ G (F.obj x) (F.obj y)).toIso.hom.hom.hom.app
            (op aW) a) := by
    intro U V W F G _ _ x y aW a
    have h : (Functor.LaxMonoidal.μ (F ⋙ G) x y) =
        Functor.LaxMonoidal.μ G (F.obj x) (F.obj y) ≫
          G.map (Functor.LaxMonoidal.μ F x y) := rfl
    rw [h, hcompSec]
  refine fun {U V} g s x y W p q => ?_
  refine Eq.trans (hcompSec _ _ W _) ?_
  refine Eq.trans (congrArg _ (hμcomp x y W _)) ?_
  rfl

/-- Second half of the left section computation for the tensor compatibility of the
scalar-restriction comparison, for the chosen Picard structures. -/
theorem scalarRestrictionIso_tensor_left2 (δ : M ⟶ N) :
    letI : ∀ c : C, MonoidalCategory
        (sliceQuotientObjects J _ _ ((SheafOfModules.toSheaf O).map δ) c) :=
      fun c => Classical.choose (abelianQuotientStack_picardStructure J _ _
        ((SheafOfModules.toSheaf O).map δ)) c
    letI : ∀ c : C, SymmetricCategory
        (sliceQuotientObjects J _ _ ((SheafOfModules.toSheaf O).map δ) c) :=
      fun c => Classical.choose (Classical.choose_spec
        (abelianQuotientStack_picardStructure J _ _ ((SheafOfModules.toSheaf O).map δ))) c
    letI : ∀ {c e : C} (f : e ⟶ c),
        (QuotientObject.pullbackFunctor J _ _ ((SheafOfModules.toSheaf O).map δ) f).Monoidal :=
      fun f => quotientPicardRestriction J (Arrow.mk ((SheafOfModules.toSheaf O).map δ))
        f.op.toLoc
    letI : ∀ (c : C) (s : O.obj.obj (op c)), (moduleScalar δ c s).Braided :=
      scalarChosenBraided δ
    ∀ {U V : C} (g : V ⟶ U) (s : O.obj.obj (op U))
      (x y : sliceQuotientObjects J _ _ ((SheafOfModules.toSheaf O).map δ) U) (W : Over V)
      (p : x.torsor.sheaf.obj.obj (op ((Over.map g).obj W)))
      (q : y.torsor.sheaf.obj.obj (op ((Over.map g).obj W))),
      ((scalarRestrictionIso δ g s).hom.app (x ⊗ y)).toIso.hom.hom.hom.app (op W)
        (((QuotientObject.pullbackFunctor J _ _ ((SheafOfModules.toSheaf O).map δ) g).map
          (Functor.LaxMonoidal.μ (moduleScalar δ U s) x y)).toIso.hom.hom.hom.app (op W)
          ((Functor.LaxMonoidal.μ
            (QuotientObject.pullbackFunctor J _ _ ((SheafOfModules.toSheaf O).map δ) g)
            ((moduleScalar δ U s).obj x) ((moduleScalar δ U s).obj y)).toIso.hom.hom.hom.app
            (op W)
            (quotientPicardSection J _ _ ((SheafOfModules.toSheaf O).map δ) V _ _ W
              (moduleScalarGen δ U s x ((Over.map g).obj W) p)
              (moduleScalarGen δ U s y ((Over.map g).obj W) q)))) =
        moduleScalarGen δ V (O.obj.map g.op s)
        ((QuotientObject.pullbackFunctor J _ _ ((SheafOfModules.toSheaf O).map δ) g).obj (x ⊗ y)) W
        (quotientPicardSection J _ _ ((SheafOfModules.toSheaf O).map δ) U x y
          ((Over.map g).obj W) p q) := by
  letI : ∀ c : C, MonoidalCategory
      (sliceQuotientObjects J _ _ ((SheafOfModules.toSheaf O).map δ) c) :=
    fun c => Classical.choose (abelianQuotientStack_picardStructure J _ _
      ((SheafOfModules.toSheaf O).map δ)) c
  letI : ∀ c : C, SymmetricCategory
      (sliceQuotientObjects J _ _ ((SheafOfModules.toSheaf O).map δ) c) :=
    fun c => Classical.choose (Classical.choose_spec
      (abelianQuotientStack_picardStructure J _ _ ((SheafOfModules.toSheaf O).map δ))) c
  letI : ∀ {c e : C} (f : e ⟶ c),
      (QuotientObject.pullbackFunctor J _ _ ((SheafOfModules.toSheaf O).map δ) f).Monoidal :=
    fun f => quotientPicardRestriction J (Arrow.mk ((SheafOfModules.toSheaf O).map δ))
      f.op.toLoc
  letI : ∀ (c : C) (s : O.obj.obj (op c)), (moduleScalar δ c s).Braided :=
    scalarChosenBraided δ
  have hPb : ∀ {U V : C} (g : V ⟶ U)
      {y z : sliceQuotientObjects J _ _ ((SheafOfModules.toSheaf O).map δ) U} (u : y ⟶ z)
      (W : Over V)
      (q : ((QuotientObject.pullbackFunctor J _ _
          ((SheafOfModules.toSheaf O).map δ) g).obj y).torsor.sheaf.obj.obj (op W)),
      (((QuotientObject.pullbackFunctor J _ _ ((SheafOfModules.toSheaf O).map δ) g).map
          u).toIso.hom.hom.hom.app (op W) q) =
        u.toIso.hom.hom.hom.app (op ((Over.map g).obj W)) q := by
    intro U V g y z u W q
    have h := congrArg (fun η => η.hom.app (op W) q)
      (QuotientObject.pullbackFunctor_map_hom J _ _ ((SheafOfModules.toSheaf O).map δ) g u)
    exact h
  refine fun {U V} g s x y W p q => ?_
  refine Eq.trans (congrArg
    (fun z => ((scalarRestrictionIso δ g s).hom.app (x ⊗ y)).toIso.hom.hom.hom.app (op W)
      (((QuotientObject.pullbackFunctor J _ _ ((SheafOfModules.toSheaf O).map δ) g).map
        (Functor.LaxMonoidal.μ (moduleScalar δ U s) x y)).toIso.hom.hom.hom.app (op W) z))
    (quotientPicardRestriction_section δ g ((moduleScalar δ U s).obj x) ((moduleScalar δ U s).obj y) W
      (moduleScalarGen δ U s x ((Over.map g).obj W) p)
      (moduleScalarGen δ U s y ((Over.map g).obj W) q))) ?_
  refine Eq.trans (congrArg _ (hPb g (Functor.LaxMonoidal.μ (moduleScalar δ U s) x y) W _)) ?_
  refine Eq.trans (congrArg _ (scalarChosenBraided_zero δ U s x y ((Over.map g).obj W) p q)) ?_
  refine Eq.trans (scalarRestrictionIso_gen δ g s (x ⊗ y) W _) ?_
  rfl

/-- Left section computation for the tensor compatibility of the scalar-restriction
comparison, for the chosen Picard structures. -/
theorem scalarRestrictionIso_tensor_left (δ : M ⟶ N) :
    letI : ∀ c : C, MonoidalCategory
        (sliceQuotientObjects J _ _ ((SheafOfModules.toSheaf O).map δ) c) :=
      fun c => Classical.choose (abelianQuotientStack_picardStructure J _ _
        ((SheafOfModules.toSheaf O).map δ)) c
    letI : ∀ c : C, SymmetricCategory
        (sliceQuotientObjects J _ _ ((SheafOfModules.toSheaf O).map δ) c) :=
      fun c => Classical.choose (Classical.choose_spec
        (abelianQuotientStack_picardStructure J _ _ ((SheafOfModules.toSheaf O).map δ))) c
    letI : ∀ {c e : C} (f : e ⟶ c),
        (QuotientObject.pullbackFunctor J _ _ ((SheafOfModules.toSheaf O).map δ) f).Monoidal :=
      fun f => quotientPicardRestriction J (Arrow.mk ((SheafOfModules.toSheaf O).map δ))
        f.op.toLoc
    letI : ∀ (c : C) (s : O.obj.obj (op c)), (moduleScalar δ c s).Braided :=
      scalarChosenBraided δ
    ∀ {U V : C} (g : V ⟶ U) (s : O.obj.obj (op U))
      (x y : sliceQuotientObjects J _ _ ((SheafOfModules.toSheaf O).map δ) U) (W : Over V)
      (p : x.torsor.sheaf.obj.obj (op ((Over.map g).obj W)))
      (q : y.torsor.sheaf.obj.obj (op ((Over.map g).obj W))),
      (Functor.LaxMonoidal.μ
          ((moduleScalar δ U s) ⋙
            QuotientObject.pullbackFunctor J _ _ ((SheafOfModules.toSheaf O).map δ) g) x y ≫
          (scalarRestrictionIso δ g s).hom.app (x ⊗ y)).toIso.hom.hom.hom.app (op W)
        (quotientPicardSection J _ _ ((SheafOfModules.toSheaf O).map δ) V _ _ W
          (moduleScalarGen δ U s x ((Over.map g).obj W) p)
          (moduleScalarGen δ U s y ((Over.map g).obj W) q)) =
        moduleScalarGen δ V (O.obj.map g.op s)
        ((QuotientObject.pullbackFunctor J _ _ ((SheafOfModules.toSheaf O).map δ) g).obj (x ⊗ y)) W
        (quotientPicardSection J _ _ ((SheafOfModules.toSheaf O).map δ) U x y
          ((Over.map g).obj W) p q) := by
  refine fun {U V} g s x y W p q => ?_
  exact Eq.trans (scalarRestrictionIso_tensor_left1 δ g s x y W p q)
    (scalarRestrictionIso_tensor_left2 δ g s x y W p q)

/-- Right section computation for the tensor compatibility of the scalar-restriction
comparison, for the chosen Picard structures. -/

theorem scalarRestrictionIso_tensor_right (δ : M ⟶ N) :
    letI : ∀ c : C, MonoidalCategory
        (sliceQuotientObjects J _ _ ((SheafOfModules.toSheaf O).map δ) c) :=
      fun c => Classical.choose (abelianQuotientStack_picardStructure J _ _
        ((SheafOfModules.toSheaf O).map δ)) c
    letI : ∀ c : C, SymmetricCategory
        (sliceQuotientObjects J _ _ ((SheafOfModules.toSheaf O).map δ) c) :=
      fun c => Classical.choose (Classical.choose_spec
        (abelianQuotientStack_picardStructure J _ _ ((SheafOfModules.toSheaf O).map δ))) c
    letI : ∀ {c e : C} (f : e ⟶ c),
        (QuotientObject.pullbackFunctor J _ _ ((SheafOfModules.toSheaf O).map δ) f).Monoidal :=
      fun f => quotientPicardRestriction J (Arrow.mk ((SheafOfModules.toSheaf O).map δ))
        f.op.toLoc
    letI : ∀ (c : C) (s : O.obj.obj (op c)), (moduleScalar δ c s).Braided :=
      scalarChosenBraided δ
    ∀ {U V : C} (g : V ⟶ U) (s : O.obj.obj (op U))
      (x y : sliceQuotientObjects J _ _ ((SheafOfModules.toSheaf O).map δ) U) (W : Over V)
      (p : x.torsor.sheaf.obj.obj (op ((Over.map g).obj W)))
      (q : y.torsor.sheaf.obj.obj (op ((Over.map g).obj W))),
      (((scalarRestrictionIso δ g s).hom.app x ⊗ₘ (scalarRestrictionIso δ g s).hom.app y) ≫
          Functor.LaxMonoidal.μ
            ((QuotientObject.pullbackFunctor J _ _ ((SheafOfModules.toSheaf O).map δ) g) ⋙
              (moduleScalar δ V (O.obj.map g.op s))) x y).toIso.hom.hom.hom.app (op W)
        (quotientPicardSection J _ _ ((SheafOfModules.toSheaf O).map δ) V _ _ W
          (moduleScalarGen δ U s x ((Over.map g).obj W) p)
          (moduleScalarGen δ U s y ((Over.map g).obj W) q)) =
        moduleScalarGen δ V (O.obj.map g.op s)
        ((QuotientObject.pullbackFunctor J _ _ ((SheafOfModules.toSheaf O).map δ) g).obj (x ⊗ y)) W
        (quotientPicardSection J _ _ ((SheafOfModules.toSheaf O).map δ) U x y
          ((Over.map g).obj W) p q) := by
  letI : ∀ c : C, MonoidalCategory
      (sliceQuotientObjects J _ _ ((SheafOfModules.toSheaf O).map δ) c) :=
    fun c => Classical.choose (abelianQuotientStack_picardStructure J _ _
      ((SheafOfModules.toSheaf O).map δ)) c
  letI : ∀ c : C, SymmetricCategory
      (sliceQuotientObjects J _ _ ((SheafOfModules.toSheaf O).map δ) c) :=
    fun c => Classical.choose (Classical.choose_spec
      (abelianQuotientStack_picardStructure J _ _ ((SheafOfModules.toSheaf O).map δ))) c
  letI : ∀ {c e : C} (f : e ⟶ c),
      (QuotientObject.pullbackFunctor J _ _ ((SheafOfModules.toSheaf O).map δ) f).Monoidal :=
    fun f => quotientPicardRestriction J (Arrow.mk ((SheafOfModules.toSheaf O).map δ))
      f.op.toLoc
  letI : ∀ (c : C) (s : O.obj.obj (op c)), (moduleScalar δ c s).Braided :=
    scalarChosenBraided δ
  have hcompSec : ∀ {U : C}
      {a b c : sliceQuotientObjects J _ _ ((SheafOfModules.toSheaf O).map δ) U}
      (φ : a ⟶ b) (ψ : b ⟶ c) (W : Over U)
      (r : a.torsor.sheaf.obj.obj (op W)),
      ((φ ≫ ψ).toIso.hom.hom.hom.app (op W)) r =
        ψ.toIso.hom.hom.hom.app (op W) (φ.toIso.hom.hom.hom.app (op W) r) :=
    fun φ ψ W r => rfl
  have hμcomp : ∀ {U V W : C}
      {F : sliceQuotientObjects J _ _ ((SheafOfModules.toSheaf O).map δ) U ⥤
        sliceQuotientObjects J _ _ ((SheafOfModules.toSheaf O).map δ) V}
      {G : sliceQuotientObjects J _ _ ((SheafOfModules.toSheaf O).map δ) V ⥤
        sliceQuotientObjects J _ _ ((SheafOfModules.toSheaf O).map δ) W}
      [F.LaxMonoidal] [G.LaxMonoidal]
      (x y : sliceQuotientObjects J _ _ ((SheafOfModules.toSheaf O).map δ) U) (aW : Over W)
      (a : ((F ⋙ G).obj x ⊗ (F ⋙ G).obj y).torsor.sheaf.obj.obj (op aW)),
      (Functor.LaxMonoidal.μ (F ⋙ G) x y).toIso.hom.hom.hom.app (op aW) a =
        (G.map (Functor.LaxMonoidal.μ F x y)).toIso.hom.hom.hom.app (op aW)
          ((Functor.LaxMonoidal.μ G (F.obj x) (F.obj y)).toIso.hom.hom.hom.app
            (op aW) a) := by
    intro U V W F G _ _ x y aW a
    have h : (Functor.LaxMonoidal.μ (F ⋙ G) x y) =
        Functor.LaxMonoidal.μ G (F.obj x) (F.obj y) ≫
          G.map (Functor.LaxMonoidal.μ F x y) := rfl
    rw [h, hcompSec]
  have hPb : ∀ {U V : C} (g : V ⟶ U)
      {y z : sliceQuotientObjects J _ _ ((SheafOfModules.toSheaf O).map δ) U} (u : y ⟶ z)
      (W : Over V)
      (q : ((QuotientObject.pullbackFunctor J _ _
          ((SheafOfModules.toSheaf O).map δ) g).obj y).torsor.sheaf.obj.obj (op W)),
      (((QuotientObject.pullbackFunctor J _ _ ((SheafOfModules.toSheaf O).map δ) g).map
          u).toIso.hom.hom.hom.app (op W) q) =
        u.toIso.hom.hom.hom.app (op ((Over.map g).obj W)) q := by
    intro U V g y z u W q
    have h := congrArg (fun η => η.hom.app (op W) q)
      (QuotientObject.pullbackFunctor_map_hom J _ _ ((SheafOfModules.toSheaf O).map δ) g u)
    exact h
  have hbraided0 : ∀ (U : C) (s : O.obj.obj (op U))
      (x y : sliceQuotientObjects J _ _ ((SheafOfModules.toSheaf O).map δ) U) (W : Over U)
      (p : x.torsor.sheaf.obj.obj (op W)) (q : y.torsor.sheaf.obj.obj (op W)),
      (Functor.LaxMonoidal.μ (moduleScalar δ U s) x y).toIso.hom.hom.hom.app (op W)
          (quotientPicardSection J _ _ ((SheafOfModules.toSheaf O).map δ) U _ _ W
            (moduleScalarGen δ U s x W p) (moduleScalarGen δ U s y W q)) =
        moduleScalarGen δ U s (x ⊗ y) W
          (quotientPicardSection J _ _ ((SheafOfModules.toSheaf O).map δ) U x y W p q) := by
    intro U s x y W p q
    have h := scalarChosenBraided_spec δ U s x y W p q 0 0
    simp only [ofAdd_zero, map_one, one_smul, add_zero] at h
    exact h
  refine fun {U V} g s x y W p q => ?_
  refine Eq.trans (hcompSec _ _ W _) ?_
  refine Eq.trans (congrArg _ (quotientPicardSection_tensor δ V _ _ W _ _)) ?_
  refine Eq.trans (congrArg _ (congrArg₂
    (quotientPicardSection J _ _ ((SheafOfModules.toSheaf O).map δ) V
      (((QuotientObject.pullbackFunctor J _ _ ((SheafOfModules.toSheaf O).map δ) g) ⋙
        (moduleScalar δ V (O.obj.map g.op s))).obj x)
      (((QuotientObject.pullbackFunctor J _ _ ((SheafOfModules.toSheaf O).map δ) g) ⋙
        (moduleScalar δ V (O.obj.map g.op s))).obj y) W)
    (scalarRestrictionIso_gen δ g s x W p)
    (scalarRestrictionIso_gen δ g s y W q))) ?_
  refine Eq.trans (hμcomp x y W _) ?_
  refine Eq.trans (congrArg _
    (hbraided0 V (O.obj.map g.op s) _ _ W _ _)) ?_
  refine Eq.trans (moduleScalar_map_gen δ V _
    (Functor.LaxMonoidal.μ
      (QuotientObject.pullbackFunctor J _ _ ((SheafOfModules.toSheaf O).map δ) g) x y) W _) ?_
  rw [quotientPicardRestriction_section δ g x y W p q]


/-- The tensor compatibility equation for the scalar-restriction comparison, for the
chosen Picard structures. -/
theorem scalarRestrictionIso_tensor (δ : M ⟶ N) :
    letI : ∀ c : C, MonoidalCategory
        (sliceQuotientObjects J _ _ ((SheafOfModules.toSheaf O).map δ) c) :=
      fun c => Classical.choose (abelianQuotientStack_picardStructure J _ _
        ((SheafOfModules.toSheaf O).map δ)) c
    letI : ∀ c : C, SymmetricCategory
        (sliceQuotientObjects J _ _ ((SheafOfModules.toSheaf O).map δ) c) :=
      fun c => Classical.choose (Classical.choose_spec
        (abelianQuotientStack_picardStructure J _ _ ((SheafOfModules.toSheaf O).map δ))) c
    letI : ∀ {c e : C} (f : e ⟶ c),
        (QuotientObject.pullbackFunctor J _ _ ((SheafOfModules.toSheaf O).map δ) f).Monoidal :=
      fun f => quotientPicardRestriction J (Arrow.mk ((SheafOfModules.toSheaf O).map δ))
        f.op.toLoc
    letI : ∀ (c : C) (s : O.obj.obj (op c)), (moduleScalar δ c s).Braided :=
      scalarChosenBraided δ
    ∀ {U V : C} (g : V ⟶ U) (s : O.obj.obj (op U))
      (x y : sliceQuotientObjects J _ _ ((SheafOfModules.toSheaf O).map δ) U),
      Functor.LaxMonoidal.μ
          ((moduleScalar δ U s) ⋙
            QuotientObject.pullbackFunctor J _ _ ((SheafOfModules.toSheaf O).map δ) g) x y ≫
          (scalarRestrictionIso δ g s).hom.app (x ⊗ y) =
        ((scalarRestrictionIso δ g s).hom.app x ⊗ₘ (scalarRestrictionIso δ g s).hom.app y) ≫
          Functor.LaxMonoidal.μ
            ((QuotientObject.pullbackFunctor J _ _ ((SheafOfModules.toSheaf O).map δ) g) ⋙
              (moduleScalar δ V (O.obj.map g.op s))) x y := by
  refine fun {U V} g s x y => ?_
  refine tensorExt_pullbackScalarGen δ g s (fun W p q => ?_)
  exact Eq.trans (scalarRestrictionIso_tensor_left δ g s x y W p q)
    (scalarRestrictionIso_tensor_right δ g s x y W p q).symm


/-- For the chosen Picard structures, every scalar-restriction comparison is monoidal. -/
theorem scalarChosenRhoMonoidal (δ : M ⟶ N) :
    letI : ∀ c : C, MonoidalCategory
        (sliceQuotientObjects J _ _ ((SheafOfModules.toSheaf O).map δ) c) :=
      fun c => Classical.choose (abelianQuotientStack_picardStructure J _ _
        ((SheafOfModules.toSheaf O).map δ)) c
    letI : ∀ c : C, SymmetricCategory
        (sliceQuotientObjects J _ _ ((SheafOfModules.toSheaf O).map δ) c) :=
      fun c => Classical.choose (Classical.choose_spec
        (abelianQuotientStack_picardStructure J _ _ ((SheafOfModules.toSheaf O).map δ))) c
    letI : ∀ {c e : C} (f : e ⟶ c),
        (QuotientObject.pullbackFunctor J _ _ ((SheafOfModules.toSheaf O).map δ) f).Monoidal :=
      fun f => quotientPicardRestriction J (Arrow.mk ((SheafOfModules.toSheaf O).map δ))
        f.op.toLoc
    letI : ∀ (c : C) (t : O.obj.obj (op c)), (moduleScalar δ c t).Braided :=
      scalarChosenBraided δ
    ∀ {U V : C} (g : V ⟶ U) (s : O.obj.obj (op U)),
      NatTrans.IsMonoidal (scalarRestrictionIso δ g s).hom := by
  letI : ∀ c : C, MonoidalCategory
      (sliceQuotientObjects J _ _ ((SheafOfModules.toSheaf O).map δ) c) :=
    fun c => Classical.choose (abelianQuotientStack_picardStructure J _ _
      ((SheafOfModules.toSheaf O).map δ)) c
  letI : ∀ c : C, SymmetricCategory
      (sliceQuotientObjects J _ _ ((SheafOfModules.toSheaf O).map δ) c) :=
    fun c => Classical.choose (Classical.choose_spec
      (abelianQuotientStack_picardStructure J _ _ ((SheafOfModules.toSheaf O).map δ))) c
  letI : ∀ {c e : C} (f : e ⟶ c),
      (QuotientObject.pullbackFunctor J _ _ ((SheafOfModules.toSheaf O).map δ) f).Monoidal :=
    fun f => quotientPicardRestriction J (Arrow.mk ((SheafOfModules.toSheaf O).map δ))
      f.op.toLoc
  letI : ∀ (c : C) (s : O.obj.obj (op c)), (moduleScalar δ c s).Braided :=
    scalarChosenBraided δ
  refine fun {U V} g s => NatTrans.IsMonoidal.of_tensor _
    (scalarRestrictionIso_tensor δ g s)

/-- For the chosen Picard structures on the quotient fibres, the scalar unit and product
comparisons and the scalar-restriction comparison are monoidal. -/
theorem scalarChosenMonoidal (δ : M ⟶ N) :
    letI : ∀ c : C, MonoidalCategory
        (sliceQuotientObjects J _ _ ((SheafOfModules.toSheaf O).map δ) c) :=
      fun c => Classical.choose (abelianQuotientStack_picardStructure J _ _
        ((SheafOfModules.toSheaf O).map δ)) c
    letI : ∀ c : C, SymmetricCategory
        (sliceQuotientObjects J _ _ ((SheafOfModules.toSheaf O).map δ) c) :=
      fun c => Classical.choose (Classical.choose_spec
        (abelianQuotientStack_picardStructure J _ _ ((SheafOfModules.toSheaf O).map δ))) c
    letI : ∀ {c e : C} (f : e ⟶ c),
        (QuotientObject.pullbackFunctor J _ _ ((SheafOfModules.toSheaf O).map δ) f).Monoidal :=
      fun f => quotientPicardRestriction J (Arrow.mk ((SheafOfModules.toSheaf O).map δ))
        f.op.toLoc
    letI : ∀ (c : C) (s : O.obj.obj (op c)), (moduleScalar δ c s).Braided :=
      scalarChosenBraided δ
    (∀ U : C, NatTrans.IsMonoidal (moduleScalarOne δ U).hom) ∧
    (∀ (U : C) (s t : O.obj.obj (op U)), NatTrans.IsMonoidal (moduleScalarMul δ U s t).hom) ∧
    (∀ {U V : C} (g : V ⟶ U) (s : O.obj.obj (op U)),
      NatTrans.IsMonoidal (scalarRestrictionIso δ g s).hom) := by
  exact ⟨scalarChosenOneMonoidal δ, scalarChosenMulMonoidal δ,
    scalarChosenRhoMonoidal δ⟩

end HodgeAtoms.Stack
