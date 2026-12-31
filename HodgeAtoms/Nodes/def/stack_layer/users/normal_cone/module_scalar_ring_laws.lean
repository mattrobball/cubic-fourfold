module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.module_scalar_zero_comparison
import HodgeAtoms.Nodes.def.stack_layer.users.normal_cone.module_scalar_data.api

@[expose] public noncomputable section

open CategoryTheory Opposite MonoidalCategory

namespace HodgeAtoms.Stack

universe u v w

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  [∀ U : C, HasWeakSheafify (J.over U) (Type w)]
  [∀ U : C, (J.over U).WEqualsLocallyBijective (Type w)]
  {O : Sheaf J RingCat.{w}} {M N : SheafOfModules.{w} O}

/-- The product, unit, sum and zero comparisons of the scalar functors on one fibre satisfy the
associativity, unit, commutativity and distributivity laws of a ring action. -/
@[blueprint "module_scalar_ring_laws"]
theorem moduleScalar_ring_laws (δ : M ⟶ N) (U : C) :
    letI : MonoidalCategory (sliceQuotientObjects J _ _ ((SheafOfModules.toSheaf O).map δ) U) :=
      sliceContractedMonoidal J _ _ ((SheafOfModules.toSheaf O).map δ) U
    letI : SymmetricCategory (sliceQuotientObjects J _ _ ((SheafOfModules.toSheaf O).map δ) U) :=
      sliceContractedSymmetric J _ _ ((SheafOfModules.toSheaf O).map δ) U
    ∀ (μ : ∀ (x y : sliceQuotientObjects J _ _ ((SheafOfModules.toSheaf O).map δ) U) (W : Over U),
        x.torsor.sheaf.obj.obj (op W) → y.torsor.sheaf.obj.obj (op W) →
          (x ⊗ y).torsor.sheaf.obj.obj (op W))
      (e : QuotientObject.Trivialization J ((SheafOfModules.toSheaf O).obj M)
        ((SheafOfModules.toSheaf O).obj N) ((SheafOfModules.toSheaf O).map δ) U
        (𝟙_ (sliceQuotientObjects J ((SheafOfModules.toSheaf O).obj M)
          ((SheafOfModules.toSheaf O).obj N) ((SheafOfModules.toSheaf O).map δ) U)) 0)
      (hbal : ∀ (x y : sliceQuotientObjects J _ _ ((SheafOfModules.toSheaf O).map δ) U)
        (W : Over U) (a : (((SheafOfModules.toSheaf O).obj M).over U).obj.obj (op W))
        (p : x.torsor.sheaf.obj.obj (op W)) (q : y.torsor.sheaf.obj.obj (op W)),
        μ x y W (abelianSheafToGrpSheafObjEquiv (((SheafOfModules.toSheaf O).obj M).over U)
          (op W) (Multiplicative.ofAdd a) • p) q =
          abelianSheafToGrpSheafObjEquiv (((SheafOfModules.toSheaf O).obj M).over U)
            (op W) (Multiplicative.ofAdd a) • μ x y W p q)
      (hunit : ∀ (y : sliceQuotientObjects J _ _ ((SheafOfModules.toSheaf O).map δ) U)
        (W : Over U) (q : y.torsor.sheaf.obj.obj (op W)),
        (λ_ y).hom.toIso.hom.hom.hom.app (op W)
          (μ _ y W (e.iso.hom.hom.hom.app (op W)
            (abelianSheafToGrpSheafObjEquiv (((SheafOfModules.toSheaf O).obj M).over U)
              (op W) (Multiplicative.ofAdd 0))) q) = q)
      (hμ : μ = sliceContractedSection J _ _ ((SheafOfModules.toSheaf O).map δ) U),
    letI : ∀ s : O.obj.obj (op U), (moduleScalar δ U s).Braided := moduleScalarBraided δ U
    (∀ (s t r : O.obj.obj (op U)) (x : sliceQuotientObjects J _ _ ((SheafOfModules.toSheaf O).map δ) U),
    (moduleScalarMul δ U (s * t) r).hom.app x ≫
        (moduleScalarMul δ U s t).hom.app ((moduleScalar δ U r).obj x) =
      eqToHom (congrArg (fun a => (moduleScalar δ U a).obj x) (_root_.mul_assoc s t r)) ≫
        (moduleScalarMul δ U s (t * r)).hom.app x ≫
        (moduleScalar δ U s).map ((moduleScalarMul δ U t r).hom.app x)) ∧
    (∀ (s : O.obj.obj (op U)) (x : sliceQuotientObjects J _ _ ((SheafOfModules.toSheaf O).map δ) U),
    (moduleScalarMul δ U 1 s).hom.app x ≫ (moduleScalarOne δ U).hom.app ((moduleScalar δ U s).obj x) =
      eqToHom (congrArg (fun a => (moduleScalar δ U a).obj x) (_root_.one_mul s))) ∧
    (∀ (s : O.obj.obj (op U)) (x : sliceQuotientObjects J _ _ ((SheafOfModules.toSheaf O).map δ) U),
    (moduleScalarMul δ U s 1).hom.app x ≫ (moduleScalar δ U s).map ((moduleScalarOne δ U).hom.app x) =
      eqToHom (congrArg (fun a => (moduleScalar δ U a).obj x) (_root_.mul_one s))) ∧
    (∀ (s t r : O.obj.obj (op U)) (x : sliceQuotientObjects J _ _ ((SheafOfModules.toSheaf O).map δ) U),
    (moduleScalarAdd δ U (s + t) r).hom.app x ≫
        ((moduleScalarAdd δ U s t).hom.app x ▷ (moduleScalar δ U r).obj x) ≫
        (α_ ((moduleScalar δ U s).obj x) ((moduleScalar δ U t).obj x) ((moduleScalar δ U r).obj x)).hom =
      eqToHom (congrArg (fun a => (moduleScalar δ U a).obj x) (_root_.add_assoc s t r)) ≫
        (moduleScalarAdd δ U s (t + r)).hom.app x ≫
        ((moduleScalar δ U s).obj x ◁ (moduleScalarAdd δ U t r).hom.app x)) ∧
    (∀ (s : O.obj.obj (op U)) (x : sliceQuotientObjects J _ _ ((SheafOfModules.toSheaf O).map δ) U),
    (moduleScalarAdd δ U 0 s).hom.app x ≫
        ((moduleScalarZero δ U μ e hbal hunit).hom.app x ▷ (moduleScalar δ U s).obj x) ≫
        (λ_ ((moduleScalar δ U s).obj x)).hom =
      eqToHom (congrArg (fun a => (moduleScalar δ U a).obj x) (_root_.zero_add s))) ∧
    (∀ (s : O.obj.obj (op U)) (x : sliceQuotientObjects J _ _ ((SheafOfModules.toSheaf O).map δ) U),
    (moduleScalarAdd δ U s 0).hom.app x ≫
        ((moduleScalar δ U s).obj x ◁ (moduleScalarZero δ U μ e hbal hunit).hom.app x) ≫
        (ρ_ ((moduleScalar δ U s).obj x)).hom =
      eqToHom (congrArg (fun a => (moduleScalar δ U a).obj x) (_root_.add_zero s))) ∧
    (∀ (s t : O.obj.obj (op U)) (x : sliceQuotientObjects J _ _ ((SheafOfModules.toSheaf O).map δ) U),
    (moduleScalarAdd δ U s t).hom.app x ≫
        (β_ ((moduleScalar δ U s).obj x) ((moduleScalar δ U t).obj x)).hom =
      eqToHom (congrArg (fun a => (moduleScalar δ U a).obj x) (_root_.add_comm s t)) ≫
        (moduleScalarAdd δ U t s).hom.app x) ∧
    (∀ (s t r : O.obj.obj (op U)) (x : sliceQuotientObjects J _ _ ((SheafOfModules.toSheaf O).map δ) U),
    (moduleScalarMul δ U s (t + r)).hom.app x ≫
        (moduleScalar δ U s).map ((moduleScalarAdd δ U t r).hom.app x) ≫
        Functor.OplaxMonoidal.δ (moduleScalar δ U s) ((moduleScalar δ U t).obj x) ((moduleScalar δ U r).obj x) =
      eqToHom (congrArg (fun a => (moduleScalar δ U a).obj x) (_root_.mul_add s t r)) ≫
        (moduleScalarAdd δ U (s * t) (s * r)).hom.app x ≫
        ((moduleScalarMul δ U s t).hom.app x ⊗ₘ (moduleScalarMul δ U s r).hom.app x)) ∧
    (∀ (s t r : O.obj.obj (op U)) (x : sliceQuotientObjects J _ _ ((SheafOfModules.toSheaf O).map δ) U),
    (moduleScalarMul δ U (s + t) r).hom.app x ≫
        (moduleScalarAdd δ U s t).hom.app ((moduleScalar δ U r).obj x) =
      eqToHom (congrArg (fun a => (moduleScalar δ U a).obj x) (_root_.add_mul s t r)) ≫
        (moduleScalarAdd δ U (s * r) (t * r)).hom.app x ≫
        ((moduleScalarMul δ U s r).hom.app x ⊗ₘ (moduleScalarMul δ U t r).hom.app x)) ∧
    (∀ (s : O.obj.obj (op U)) (x : sliceQuotientObjects J _ _ ((SheafOfModules.toSheaf O).map δ) U),
    (moduleScalarMul δ U s 0).hom.app x ≫
        (moduleScalar δ U s).map ((moduleScalarZero δ U μ e hbal hunit).hom.app x) ≫
        Functor.OplaxMonoidal.η (moduleScalar δ U s) =
      eqToHom (congrArg (fun a => (moduleScalar δ U a).obj x) (MulZeroClass.mul_zero s)) ≫
        (moduleScalarZero δ U μ e hbal hunit).hom.app x) ∧
    (∀ (s : O.obj.obj (op U)) (x : sliceQuotientObjects J _ _ ((SheafOfModules.toSheaf O).map δ) U),
    (moduleScalarMul δ U 0 s).hom.app x ≫ (moduleScalarZero δ U μ e hbal hunit).hom.app ((moduleScalar δ U s).obj x) =
      eqToHom (congrArg (fun a => (moduleScalar δ U a).obj x) (MulZeroClass.zero_mul s)) ≫
        (moduleScalarZero δ U μ e hbal hunit).hom.app x) := by
  intro μ e hbal hunit hμ
  letI : MonoidalCategory (sliceQuotientObjects J _ _ ((SheafOfModules.toSheaf O).map δ) U) :=
    sliceContractedMonoidal J _ _ ((SheafOfModules.toSheaf O).map δ) U
  letI : SymmetricCategory (sliceQuotientObjects J _ _ ((SheafOfModules.toSheaf O).map δ) U) :=
    sliceContractedSymmetric J _ _ ((SheafOfModules.toSheaf O).map δ) U
  letI : ∀ s : O.obj.obj (op U), (moduleScalar δ U s).Braided := moduleScalarBraided δ U
  obtain ⟨⟨-, hbalCPfull, -, -, hassocCP, hbraidCP⟩, -, tensorMapCP⟩ :=
    contractedProductSliceLaws J ((SheafOfModules.toSheaf O).obj M)
      ((SheafOfModules.toSheaf O).obj N) ((SheafOfModules.toSheaf O).map δ) U
  have hbalCP : ∀ (x y : sliceQuotientObjects J _ _ ((SheafOfModules.toSheaf O).map δ) U)
      (W : Over U) (a : (((SheafOfModules.toSheaf O).obj M).over U).obj.obj (op W))
      (p : x.torsor.sheaf.obj.obj (op W)) (q : y.torsor.sheaf.obj.obj (op W)),
      sliceContractedSection J _ _ ((SheafOfModules.toSheaf O).map δ) U x y W
        (abelianSheafToGrpSheafObjEquiv (((SheafOfModules.toSheaf O).obj M).over U)
          (op W) (Multiplicative.ofAdd a) • p) q =
      abelianSheafToGrpSheafObjEquiv (((SheafOfModules.toSheaf O).obj M).over U)
        (op W) (Multiplicative.ofAdd a) •
        sliceContractedSection J _ _ ((SheafOfModules.toSheaf O).map δ) U x y W p q :=
    fun x y W a p q => (hbalCPfull x y W a p q).1
  have hunit' : ∀ (y : sliceQuotientObjects J _ _ ((SheafOfModules.toSheaf O).map δ) U)
      (W : Over U) (q : y.torsor.sheaf.obj.obj (op W)),
      (λ_ y).hom.toIso.hom.hom.hom.app (op W)
        (sliceContractedSection J _ _ ((SheafOfModules.toSheaf O).map δ) U _ y W
          (e.iso.hom.hom.hom.app (op W)
            (abelianSheafToGrpSheafObjEquiv (((SheafOfModules.toSheaf O).obj M).over U)
              (op W) (Multiplicative.ofAdd 0))) q) = q := by
    intro y W q
    rw [← hμ]
    exact hunit y W q
  refine ⟨moduleScalar_mul_assoc_conjunct δ U, ?_⟩
  obtain ⟨hunit1, hunit2⟩ := moduleScalar_unit_conjuncts δ U
  refine ⟨hunit1, hunit2, ?_, ?_, ?_, moduleScalar_add_comm_conjunct δ U, ?_, ?_, ?_, ?_⟩
  · -- conjunct 4
    intro s t r x
    apply QuotientIso.ext
    apply Iso.ext
    refine CategoryTheory.Sheaf.Torsor.hom_ext_of_coversTop
      (I := {W : Over U // Nonempty (x.torsor.sheaf.obj.obj (op W))})
      (Y := fun i => i.val) (x.torsor.coversTop)
      (fun i => moduleScalarGen δ U ((s + t) + r) x i.val (Classical.choice i.property)) ?_
    intro i
    let W := i.val
    let p := Classical.choice i.property
    let hs := (moduleScalar δ U s).obj x
    let ht := (moduleScalar δ U t).obj x
    let hr := (moduleScalar δ U r).obj x
    let qs := moduleScalarGen δ U s x W p
    let qt := moduleScalarGen δ U t x W p
    let qr := moduleScalarGen δ U r x W p
    let qst := moduleScalarGen δ U (s + t) x W p
    let qtr := moduleScalarGen δ U (t + r) x W p
    show (α_ hs ht hr).hom.toIso.hom.hom.hom.app (op W)
          (((moduleScalarAdd δ U s t).hom.app x ▷ hr).toIso.hom.hom.hom.app (op W)
            (((moduleScalarAdd δ U (s + t) r).hom.app x).toIso.hom.hom.hom.app (op W)
              (moduleScalarGen δ U ((s + t) + r) x W p))) =
        (hs ◁ (moduleScalarAdd δ U t r).hom.app x).toIso.hom.hom.hom.app (op W)
          (((moduleScalarAdd δ U s (t + r)).hom.app x).toIso.hom.hom.hom.app (op W)
            ((eqToHom (congrArg (fun a => (moduleScalar δ U a).obj x)
              (_root_.add_assoc s t r))).toIso.hom.hom.hom.app (op W)
              (moduleScalarGen δ U ((s + t) + r) x W p)))
    have hwhiskR : ((moduleScalarAdd δ U s t).hom.app x ▷ hr).toIso.hom.hom.hom.app (op W)
        (sliceContractedSection J _ _ ((SheafOfModules.toSheaf O).map δ) U
          ((moduleScalar δ U (s + t)).obj x) hr W qst qr) =
        sliceContractedSection J _ _ ((SheafOfModules.toSheaf O).map δ) U
          (hs ⊗ ht) hr W
          (sliceContractedSection J _ _ ((SheafOfModules.toSheaf O).map δ) U hs ht W qs qt)
          qr := by
      have h1 : ((moduleScalarAdd δ U s t).hom.app x ▷ hr) =
          ((moduleScalarAdd δ U s t).hom.app x ⊗ₘ 𝟙 hr) :=
        (CategoryTheory.MonoidalCategory.tensorHom_id _ _).symm
      rw [h1]
      rw [tensorMapCP ((moduleScalarAdd δ U s t).hom.app x) (𝟙 hr) W qst qr]
      rw [moduleScalarAdd_hom_gen δ U s t x W p]
      rfl
    have hwhiskL : (hs ◁ (moduleScalarAdd δ U t r).hom.app x).toIso.hom.hom.hom.app (op W)
        (sliceContractedSection J _ _ ((SheafOfModules.toSheaf O).map δ) U
          hs ((moduleScalar δ U (t + r)).obj x) W qs qtr) =
        sliceContractedSection J _ _ ((SheafOfModules.toSheaf O).map δ) U
          hs (ht ⊗ hr) W qs
          (sliceContractedSection J _ _ ((SheafOfModules.toSheaf O).map δ) U ht hr W qt qr) := by
      have h1 : (hs ◁ (moduleScalarAdd δ U t r).hom.app x) =
          (𝟙 hs ⊗ₘ (moduleScalarAdd δ U t r).hom.app x) :=
        (CategoryTheory.MonoidalCategory.id_tensorHom hs _).symm
      rw [h1]
      rw [tensorMapCP (𝟙 hs) ((moduleScalarAdd δ U t r).hom.app x) W qs qtr]
      rw [moduleScalarAdd_hom_gen δ U t r x W p]
      rfl
    rw [moduleScalarAdd_hom_gen δ U (s + t) r x W p]
    rw [hwhiskR]
    rw [hassocCP hs ht hr W qs qt qr]
    rw [moduleScalar_eqToHom_gen δ U (_root_.add_assoc s t r) x W p]
    rw [moduleScalarAdd_hom_gen δ U s (t + r) x W p]
    rw [hwhiskL]
  · -- conjunct 5
    intro s x
    apply QuotientIso.ext
    apply Iso.ext
    refine CategoryTheory.Sheaf.Torsor.hom_ext_of_coversTop
      (I := {W : Over U // Nonempty (x.torsor.sheaf.obj.obj (op W))})
      (Y := fun i => i.val) (x.torsor.coversTop)
      (fun i => moduleScalarGen δ U (0 + s) x i.val (Classical.choice i.property)) ?_
    intro i
    let W := i.val
    let p := Classical.choice i.property
    let hs := (moduleScalar δ U s).obj x
    let q0 := moduleScalarGen δ U (0 : O.obj.obj (op U)) x W p
    let qs := moduleScalarGen δ U s x W p
    let e0 := e.iso.hom.hom.hom.app (op W)
      (abelianSheafToGrpSheafObjEquiv (((SheafOfModules.toSheaf O).obj M).over U)
        (op W) (Multiplicative.ofAdd 0))
    show (λ_ hs).hom.toIso.hom.hom.hom.app (op W)
          (((moduleScalarZero δ U μ e hbal hunit).hom.app x ▷ hs).toIso.hom.hom.hom.app (op W)
            (((moduleScalarAdd δ U 0 s).hom.app x).toIso.hom.hom.hom.app (op W)
              (moduleScalarGen δ U (0 + s) x W p))) =
        (eqToHom (congrArg (fun a => (moduleScalar δ U a).obj x)
          (_root_.zero_add s))).toIso.hom.hom.hom.app (op W)
          (moduleScalarGen δ U (0 + s) x W p)
    have hz : ((moduleScalarZero δ U μ e hbal hunit).hom.app x).toIso.hom.hom.hom.app
        (op W) q0 = e0 := moduleScalarZero_hom_gen δ U μ e hbal hunit x W p
    have hwhisk : ((moduleScalarZero δ U μ e hbal hunit).hom.app x ▷ hs).toIso.hom.hom.hom.app
        (op W) (sliceContractedSection J _ _ ((SheafOfModules.toSheaf O).map δ) U
          ((moduleScalar δ U 0).obj x) hs W q0 qs) =
        sliceContractedSection J _ _ ((SheafOfModules.toSheaf O).map δ) U
          (𝟙_ (sliceQuotientObjects J _ _ ((SheafOfModules.toSheaf O).map δ) U)) hs W e0 qs := by
      have h1 : ((moduleScalarZero δ U μ e hbal hunit).hom.app x ▷ hs) =
          ((moduleScalarZero δ U μ e hbal hunit).hom.app x ⊗ₘ 𝟙 hs) :=
        (CategoryTheory.MonoidalCategory.tensorHom_id _ _).symm
      rw [h1]
      rw [tensorMapCP ((moduleScalarZero δ U μ e hbal hunit).hom.app x) (𝟙 hs) W q0 qs]
      rw [hz]
      rfl
    rw [moduleScalarAdd_hom_gen δ U 0 s x W p]
    rw [hwhisk]
    rw [hunit' hs W qs]
    rw [moduleScalar_eqToHom_gen δ U (_root_.zero_add s) x W p]
  · -- conjunct 6
    intro s x
    apply QuotientIso.ext
    apply Iso.ext
    refine CategoryTheory.Sheaf.Torsor.hom_ext_of_coversTop
      (I := {W : Over U // Nonempty (x.torsor.sheaf.obj.obj (op W))})
      (Y := fun i => i.val) (x.torsor.coversTop)
      (fun i => moduleScalarGen δ U (s + 0) x i.val (Classical.choice i.property)) ?_
    intro i
    let W := i.val
    let p := Classical.choice i.property
    let hs := (moduleScalar δ U s).obj x
    let q0 := moduleScalarGen δ U (0 : O.obj.obj (op U)) x W p
    let qs := moduleScalarGen δ U s x W p
    let e0 := e.iso.hom.hom.hom.app (op W)
      (abelianSheafToGrpSheafObjEquiv (((SheafOfModules.toSheaf O).obj M).over U)
        (op W) (Multiplicative.ofAdd 0))
    show (ρ_ hs).hom.toIso.hom.hom.hom.app (op W)
          ((hs ◁ (moduleScalarZero δ U μ e hbal hunit).hom.app x).toIso.hom.hom.hom.app (op W)
            (((moduleScalarAdd δ U s 0).hom.app x).toIso.hom.hom.hom.app (op W)
              (moduleScalarGen δ U (s + 0) x W p))) =
        (eqToHom (congrArg (fun a => (moduleScalar δ U a).obj x)
          (_root_.add_zero s))).toIso.hom.hom.hom.app (op W)
          (moduleScalarGen δ U (s + 0) x W p)
    have hz : ((moduleScalarZero δ U μ e hbal hunit).hom.app x).toIso.hom.hom.hom.app
        (op W) q0 = e0 := moduleScalarZero_hom_gen δ U μ e hbal hunit x W p
    have hwhisk : (hs ◁ (moduleScalarZero δ U μ e hbal hunit).hom.app x).toIso.hom.hom.hom.app
        (op W) (sliceContractedSection J _ _ ((SheafOfModules.toSheaf O).map δ) U
          hs ((moduleScalar δ U 0).obj x) W qs q0) =
        sliceContractedSection J _ _ ((SheafOfModules.toSheaf O).map δ) U
          hs (𝟙_ (sliceQuotientObjects J _ _ ((SheafOfModules.toSheaf O).map δ) U)) W qs e0 := by
      have h1 : (hs ◁ (moduleScalarZero δ U μ e hbal hunit).hom.app x) =
          (𝟙 hs ⊗ₘ (moduleScalarZero δ U μ e hbal hunit).hom.app x) :=
        (CategoryTheory.MonoidalCategory.id_tensorHom hs _).symm
      rw [h1]
      rw [tensorMapCP (𝟙 hs) ((moduleScalarZero δ U μ e hbal hunit).hom.app x) W qs q0]
      rw [hz]
      rfl
    have hρ : (ρ_ hs).hom = ((β_ hs (𝟙_ (sliceQuotientObjects J _ _ ((SheafOfModules.toSheaf O).map δ) U))).hom ≫ (λ_ hs).hom) := by
      rw [CategoryTheory.braiding_tensorUnit_right]
      simp
    have hρapply : (ρ_ hs).hom.toIso.hom.hom.hom.app (op W)
        (sliceContractedSection J _ _ ((SheafOfModules.toSheaf O).map δ) U
          hs (𝟙_ (sliceQuotientObjects J _ _ ((SheafOfModules.toSheaf O).map δ) U)) W qs e0) =
        (λ_ hs).hom.toIso.hom.hom.hom.app (op W)
          (((β_ hs (𝟙_ (sliceQuotientObjects J _ _ ((SheafOfModules.toSheaf O).map δ) U))).hom).toIso.hom.hom.hom.app (op W)
            (sliceContractedSection J _ _ ((SheafOfModules.toSheaf O).map δ) U
              hs (𝟙_ (sliceQuotientObjects J _ _ ((SheafOfModules.toSheaf O).map δ) U)) W qs e0)) := by
      have h := congrArg (fun η => η.toIso.hom.hom.hom.app (op W)
        (sliceContractedSection J _ _ ((SheafOfModules.toSheaf O).map δ) U
          hs (𝟙_ (sliceQuotientObjects J _ _ ((SheafOfModules.toSheaf O).map δ) U)) W qs e0)) hρ
      exact h
    rw [moduleScalarAdd_hom_gen δ U s 0 x W p]
    rw [hwhisk]
    rw [hρapply]
    rw [hbraidCP hs (𝟙_ _) W qs e0]
    rw [hunit' hs W qs]
    rw [moduleScalar_eqToHom_gen δ U (_root_.add_zero s) x W p]
  · -- conjunct 8
    intro s t r x
    apply QuotientIso.ext
    apply Iso.ext
    refine CategoryTheory.Sheaf.Torsor.hom_ext_of_coversTop
      (I := {W : Over U // Nonempty (x.torsor.sheaf.obj.obj (op W))})
      (Y := fun i => i.val) (x.torsor.coversTop)
      (fun i => moduleScalarGen δ U (s * (t + r)) x i.val (Classical.choice i.property)) ?_
    intro i
    let W := i.val
    let p := Classical.choice i.property
    let ht := (moduleScalar δ U t).obj x
    let hr := (moduleScalar δ U r).obj x
    let htr := (moduleScalar δ U (t + r)).obj x
    let qt := moduleScalarGen δ U t x W p
    let qr := moduleScalarGen δ U r x W p
    let qtr := moduleScalarGen δ U (t + r) x W p
    let qst := moduleScalarGen δ U (s * t) x W p
    let qsr := moduleScalarGen δ U (s * r) x W p
    show (Functor.OplaxMonoidal.δ (moduleScalar δ U s) ht hr).toIso.hom.hom.hom.app (op W)
          (((moduleScalar δ U s).map ((moduleScalarAdd δ U t r).hom.app x)).toIso.hom.hom.hom.app (op W)
            (((moduleScalarMul δ U s (t + r)).hom.app x).toIso.hom.hom.hom.app (op W)
              (moduleScalarGen δ U (s * (t + r)) x W p))) =
        (((moduleScalarMul δ U s t).hom.app x ⊗ₘ (moduleScalarMul δ U s r).hom.app x).toIso.hom.hom.hom.app (op W))
          (((moduleScalarAdd δ U (s * t) (s * r)).hom.app x).toIso.hom.hom.hom.app (op W)
            ((eqToHom (congrArg (fun a => (moduleScalar δ U a).obj x)
              (_root_.mul_add s t r))).toIso.hom.hom.hom.app (op W)
              (moduleScalarGen δ U (s * (t + r)) x W p)))
    have hmap1 : ((moduleScalar δ U s).map ((moduleScalarAdd δ U t r).hom.app x)).toIso.hom.hom.hom.app
        (op W) (moduleScalarGen δ U s htr W qtr) =
        moduleScalarGen δ U s (ht ⊗ hr) W
          (sliceContractedSection J _ _ ((SheafOfModules.toSheaf O).map δ) U ht hr W qt qr) := by
      rw [moduleScalar_map_gen δ U s ((moduleScalarAdd δ U t r).hom.app x) W qtr]
      rw [moduleScalarAdd_hom_gen δ U t r x W p]
      rfl
    have htensor : ((moduleScalarMul δ U s t).hom.app x ⊗ₘ (moduleScalarMul δ U s r).hom.app x).toIso.hom.hom.hom.app
        (op W) (sliceContractedSection J _ _ ((SheafOfModules.toSheaf O).map δ) U
          ((moduleScalar δ U (s * t)).obj x) ((moduleScalar δ U (s * r)).obj x) W qst qsr) =
        sliceContractedSection J _ _ ((SheafOfModules.toSheaf O).map δ) U
          ((moduleScalar δ U s).obj ht) ((moduleScalar δ U s).obj hr) W
          (moduleScalarGen δ U s ht W qt) (moduleScalarGen δ U s hr W qr) := by
      rw [tensorMapCP ((moduleScalarMul δ U s t).hom.app x)
        ((moduleScalarMul δ U s r).hom.app x) W qst qsr]
      rw [moduleScalarMul_hom_gen δ U s t x W p]
      rw [moduleScalarMul_hom_gen δ U s r x W p]
      rfl
    rw [moduleScalarMul_hom_gen δ U s (t + r) x W p]
    rw [hmap1]
    rw [moduleScalarBraided_δ_gen δ U s ht hr W qt qr]
    rw [moduleScalar_eqToHom_gen δ U (_root_.mul_add s t r) x W p]
    rw [moduleScalarAdd_hom_gen δ U (s * t) (s * r) x W p]
    rw [htensor]
  · -- conjunct 9
    intro s t r x
    apply QuotientIso.ext
    apply Iso.ext
    refine CategoryTheory.Sheaf.Torsor.hom_ext_of_coversTop
      (I := {W : Over U // Nonempty (x.torsor.sheaf.obj.obj (op W))})
      (Y := fun i => i.val) (x.torsor.coversTop)
      (fun i => moduleScalarGen δ U ((s + t) * r) x i.val (Classical.choice i.property)) ?_
    intro i
    let W := i.val
    let p := Classical.choice i.property
    let hrx := (moduleScalar δ U r).obj x
    let qr := moduleScalarGen δ U r x W p
    let qsr := moduleScalarGen δ U (s * r) x W p
    let qtr := moduleScalarGen δ U (t * r) x W p
    show ((moduleScalarAdd δ U s t).hom.app hrx).toIso.hom.hom.hom.app (op W)
          (((moduleScalarMul δ U (s + t) r).hom.app x).toIso.hom.hom.hom.app (op W)
            (moduleScalarGen δ U ((s + t) * r) x W p)) =
        (((moduleScalarMul δ U s r).hom.app x ⊗ₘ (moduleScalarMul δ U t r).hom.app x).toIso.hom.hom.hom.app (op W))
          (((moduleScalarAdd δ U (s * r) (t * r)).hom.app x).toIso.hom.hom.hom.app (op W)
            ((eqToHom (congrArg (fun a => (moduleScalar δ U a).obj x)
              (_root_.add_mul s t r))).toIso.hom.hom.hom.app (op W)
              (moduleScalarGen δ U ((s + t) * r) x W p)))
    have htensor : ((moduleScalarMul δ U s r).hom.app x ⊗ₘ (moduleScalarMul δ U t r).hom.app x).toIso.hom.hom.hom.app
        (op W) (sliceContractedSection J _ _ ((SheafOfModules.toSheaf O).map δ) U
          ((moduleScalar δ U (s * r)).obj x) ((moduleScalar δ U (t * r)).obj x) W qsr qtr) =
        sliceContractedSection J _ _ ((SheafOfModules.toSheaf O).map δ) U
          ((moduleScalar δ U s).obj hrx) ((moduleScalar δ U t).obj hrx) W
          (moduleScalarGen δ U s hrx W qr) (moduleScalarGen δ U t hrx W qr) := by
      rw [tensorMapCP ((moduleScalarMul δ U s r).hom.app x)
        ((moduleScalarMul δ U t r).hom.app x) W qsr qtr]
      rw [moduleScalarMul_hom_gen δ U s r x W p]
      rw [moduleScalarMul_hom_gen δ U t r x W p]
      rfl
    rw [moduleScalarMul_hom_gen δ U (s + t) r x W p]
    rw [moduleScalarAdd_hom_gen δ U s t hrx W qr]
    rw [moduleScalar_eqToHom_gen δ U (_root_.add_mul s t r) x W p]
    rw [moduleScalarAdd_hom_gen δ U (s * r) (t * r) x W p]
    rw [htensor]
  · -- conjunct 10
    intro s x
    apply QuotientIso.ext
    apply Iso.ext
    refine CategoryTheory.Sheaf.Torsor.hom_ext_of_coversTop
      (I := {W : Over U // Nonempty (x.torsor.sheaf.obj.obj (op W))})
      (Y := fun i => i.val) (x.torsor.coversTop)
      (fun i => moduleScalarGen δ U (s * 0) x i.val (Classical.choice i.property)) ?_
    intro i
    let W := i.val
    let p := Classical.choice i.property
    let U0 := 𝟙_ (sliceQuotientObjects J _ _ ((SheafOfModules.toSheaf O).map δ) U)
    let e0 := e.iso.hom.hom.hom.app (op W)
      (abelianSheafToGrpSheafObjEquiv (((SheafOfModules.toSheaf O).obj M).over U)
        (op W) (Multiplicative.ofAdd 0))
    let b := moduleScalarGen δ U s U0 W e0
    have hz0 : ((moduleScalarZero δ U μ e hbal hunit).hom.app x).toIso.hom.hom.hom.app
        (op W) (moduleScalarGen δ U (0 : O.obj.obj (op U)) x W p) = e0 :=
      moduleScalarZero_hom_gen δ U μ e hbal hunit x W p
    have hmapz : ((moduleScalar δ U s).map
          ((moduleScalarZero δ U μ e hbal hunit).hom.app x)).toIso.hom.hom.hom.app
        (op W) (moduleScalarGen δ U s ((moduleScalar δ U 0).obj x) W
          (moduleScalarGen δ U (0 : O.obj.obj (op U)) x W p)) =
        b := by
      rw [moduleScalar_map_gen δ U s ((moduleScalarZero δ U μ e hbal hunit).hom.app x) W
        (moduleScalarGen δ U (0 : O.obj.obj (op U)) x W p)]
      rw [hz0]
      rfl
    have hη : (Functor.OplaxMonoidal.η (moduleScalar δ U s)).toIso.hom.hom.hom.app (op W) b = e0 := by
      let F := moduleScalar δ U s
      have hleft := Functor.OplaxMonoidal.left_unitality_hom F U0
      have hleftapp := congrArg (fun η => η.toIso.hom.hom.hom.app (op W)
        (moduleScalarGen δ U s (U0 ⊗ U0) W
          (sliceContractedSection J _ _ ((SheafOfModules.toSheaf O).map δ) U U0 U0 W e0 e0))) hleft
      have hδsrc := moduleScalarBraided_δ_gen δ U s U0 U0 W e0 e0
      have hηtensor : (Functor.OplaxMonoidal.η F ▷ F.obj U0).toIso.hom.hom.hom.app (op W)
          (sliceContractedSection J _ _ ((SheafOfModules.toSheaf O).map δ) U
            (F.obj U0) (F.obj U0) W b b) =
          sliceContractedSection J _ _ ((SheafOfModules.toSheaf O).map δ) U
            U0 (F.obj U0) W
            ((Functor.OplaxMonoidal.η F).toIso.hom.hom.hom.app (op W) b) b := by
        have h1 : (Functor.OplaxMonoidal.η F ▷ F.obj U0) =
            ((Functor.OplaxMonoidal.η F) ⊗ₘ 𝟙 (F.obj U0)) :=
          (CategoryTheory.MonoidalCategory.tensorHom_id _ _).symm
        rw [h1]
        rw [tensorMapCP (Functor.OplaxMonoidal.η F) (𝟙 (F.obj U0)) W b b]
        rfl
      have hRHSmap : (F.map ((λ_ U0).hom)).toIso.hom.hom.hom.app (op W)
          (moduleScalarGen δ U s (U0 ⊗ U0) W
            (sliceContractedSection J _ _ ((SheafOfModules.toSheaf O).map δ) U U0 U0 W e0 e0)) =
          b := by
        rw [moduleScalar_map_gen δ U s ((λ_ U0).hom) W
          (sliceContractedSection J _ _ ((SheafOfModules.toSheaf O).map δ) U U0 U0 W e0 e0)]
        have hlam : ((λ_ U0).hom).toIso.hom.hom.hom.app (op W)
            (sliceContractedSection J _ _ ((SheafOfModules.toSheaf O).map δ) U U0 U0 W e0 e0) = e0 :=
          hunit' U0 W e0
        rw [hlam]
      have happ : (λ_ (F.obj U0)).hom.toIso.hom.hom.hom.app (op W)
          (sliceContractedSection J _ _ ((SheafOfModules.toSheaf O).map δ) U
            U0 (F.obj U0) W
            ((Functor.OplaxMonoidal.η F).toIso.hom.hom.hom.app (op W) b) b) = b := by
        rw [← hηtensor, ← hδsrc]
        rw [← hRHSmap]
        exact hleftapp
      let G := ((abelianSheafToGrpSheaf (J.over U)).obj
        (((SheafOfModules.toSheaf O).obj M).over U)).obj.obj (op W)
      let a := (Functor.OplaxMonoidal.η F).toIso.hom.hom.hom.app (op W) b
      obtain ⟨g, hg⟩ := MulAction.exists_smul_eq G e0 a
      obtain ⟨α, hα⟩ := (abelianSheafToGrpSheafObjEquiv
        (((SheafOfModules.toSheaf O).obj M).over U) (op W)).surjective g
      have hμa : sliceContractedSection J _ _ ((SheafOfModules.toSheaf O).map δ) U
          U0 (F.obj U0) W a b =
          g • sliceContractedSection J _ _ ((SheafOfModules.toSheaf O).map δ) U
            U0 (F.obj U0) W e0 b := by
        rw [show a = g • e0 from hg.symm]
        rw [← hα]
        exact hbalCP U0 (F.obj U0) W (Multiplicative.toAdd α) e0 b
      have hlamab : (λ_ (F.obj U0)).hom.toIso.hom.hom.hom.app (op W)
          (sliceContractedSection J _ _ ((SheafOfModules.toSheaf O).map δ) U
            U0 (F.obj U0) W a b) = g • b := by
        rw [hμa]
        rw [(λ_ (F.obj U0)).hom.toIso.hom.map_smul (op W) g
          (sliceContractedSection J _ _ ((SheafOfModules.toSheaf O).map δ) U
            U0 (F.obj U0) W e0 b)]
        rw [hunit' (F.obj U0) W b]
      have hgb : g • b = b := by
        rw [← hlamab]
        exact happ
      have hgb' : g • b = (1 : G) • b := by
        rw [hgb, one_smul]
      have hg1 : g = 1 := (F.obj U0).torsor.smul_left_injective b hgb' 
      have : a = e0 := by
        rw [← hg, hg1, one_smul]
      exact this
    show (Functor.OplaxMonoidal.η (moduleScalar δ U s)).toIso.hom.hom.hom.app (op W)
          (((moduleScalar δ U s).map ((moduleScalarZero δ U μ e hbal hunit).hom.app x)).toIso.hom.hom.hom.app
            (op W) (((moduleScalarMul δ U s 0).hom.app x).toIso.hom.hom.hom.app (op W)
              (moduleScalarGen δ U (s * 0) x W p))) =
        ((moduleScalarZero δ U μ e hbal hunit).hom.app x).toIso.hom.hom.hom.app (op W)
          ((eqToHom (congrArg (fun a => (moduleScalar δ U a).obj x)
            (MulZeroClass.mul_zero s))).toIso.hom.hom.hom.app (op W)
            (moduleScalarGen δ U (s * 0) x W p))
    rw [moduleScalarMul_hom_gen δ U s 0 x W p]
    rw [hmapz]
    rw [hη]
    rw [moduleScalar_eqToHom_gen δ U (MulZeroClass.mul_zero s) x W p]
    exact hz0.symm
  · -- conjunct 11
    intro s x
    apply QuotientIso.ext
    apply Iso.ext
    refine CategoryTheory.Sheaf.Torsor.hom_ext_of_coversTop
      (I := {W : Over U // Nonempty (x.torsor.sheaf.obj.obj (op W))})
      (Y := fun i => i.val) (x.torsor.coversTop)
      (fun i => moduleScalarGen δ U (0 * s) x i.val (Classical.choice i.property)) ?_
    intro i
    let W := i.val
    let p := Classical.choice i.property
    let hsx := (moduleScalar δ U s).obj x
    have hz0 : ((moduleScalarZero δ U μ e hbal hunit).hom.app x).toIso.hom.hom.hom.app
        (op W) (moduleScalarGen δ U (0 : O.obj.obj (op U)) x W p) =
        e.iso.hom.hom.hom.app (op W)
          (abelianSheafToGrpSheafObjEquiv (((SheafOfModules.toSheaf O).obj M).over U)
            (op W) (Multiplicative.ofAdd 0)) :=
      moduleScalarZero_hom_gen δ U μ e hbal hunit x W p
    show ((moduleScalarZero δ U μ e hbal hunit).hom.app hsx).toIso.hom.hom.hom.app (op W)
          (((moduleScalarMul δ U 0 s).hom.app x).toIso.hom.hom.hom.app (op W)
            (moduleScalarGen δ U (0 * s) x W p)) =
        ((moduleScalarZero δ U μ e hbal hunit).hom.app x).toIso.hom.hom.hom.app (op W)
          ((eqToHom (congrArg (fun a => (moduleScalar δ U a).obj x)
            (MulZeroClass.zero_mul s))).toIso.hom.hom.hom.app (op W)
            (moduleScalarGen δ U (0 * s) x W p))
    rw [moduleScalarMul_hom_gen δ U 0 s x W p]
    rw [moduleScalarZero_hom_gen δ U μ e hbal hunit hsx W (moduleScalarGen δ U s x W p)]
    rw [moduleScalar_eqToHom_gen δ U (MulZeroClass.zero_mul s) x W p]
    exact hz0.symm

end HodgeAtoms.Stack
