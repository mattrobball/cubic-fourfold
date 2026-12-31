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

/-- The product and unit isomorphisms selected by `moduleScalarMul` and `moduleScalarOne` are
monoidal. The sum isomorphism selected by `moduleScalarAdd` and the zero isomorphism
`moduleScalarZero` satisfy their unit and tensor compatibilities. The braided structure on each
scalar endofunctor is `moduleScalarBraided`. -/
@[blueprint "module_scalar_monoidal_laws"]
theorem moduleScalar_monoidal_laws (δ : M ⟶ N) (U : C) :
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
    (∀ s t : O.obj.obj (op U), NatTrans.IsMonoidal (moduleScalarMul δ U s t).hom) ∧
    NatTrans.IsMonoidal (moduleScalarOne δ U).hom ∧
    (∀ s t : O.obj.obj (op U),
      Functor.LaxMonoidal.ε (moduleScalar δ U (s + t)) ≫
          (moduleScalarAdd δ U s t).hom.app (𝟙_ _) =
        (λ_ (𝟙_ _)).inv ≫
          (Functor.LaxMonoidal.ε (moduleScalar δ U s) ⊗ₘ
            Functor.LaxMonoidal.ε (moduleScalar δ U t))) ∧
    (∀ (s t : O.obj.obj (op U)) (x y : sliceQuotientObjects J _ _ ((SheafOfModules.toSheaf O).map δ) U),
      Functor.LaxMonoidal.μ (moduleScalar δ U (s + t)) x y ≫
          (moduleScalarAdd δ U s t).hom.app (x ⊗ y) =
        ((moduleScalarAdd δ U s t).hom.app x ⊗ₘ (moduleScalarAdd δ U s t).hom.app y) ≫
          tensorμ ((moduleScalar δ U s).obj x) ((moduleScalar δ U t).obj x)
            ((moduleScalar δ U s).obj y) ((moduleScalar δ U t).obj y) ≫
          (Functor.LaxMonoidal.μ (moduleScalar δ U s) x y ⊗ₘ
            Functor.LaxMonoidal.μ (moduleScalar δ U t) x y)) ∧
    (Functor.LaxMonoidal.ε (moduleScalar δ U (0 : O.obj.obj (op U))) ≫
        (moduleScalarZero δ U μ e hbal hunit).hom.app (𝟙_ _) = 𝟙 _) ∧
    (∀ x y : sliceQuotientObjects J _ _ ((SheafOfModules.toSheaf O).map δ) U,
      Functor.LaxMonoidal.μ (moduleScalar δ U (0 : O.obj.obj (op U))) x y ≫
          (moduleScalarZero δ U μ e hbal hunit).hom.app (x ⊗ y) =
        ((moduleScalarZero δ U μ e hbal hunit).hom.app x ⊗ₘ (moduleScalarZero δ U μ e hbal hunit).hom.app y) ≫
          (λ_ (𝟙_ _)).hom) := by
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
  have hinvGen : ∀ {P Q : sliceQuotientObjects J _ _ ((SheafOfModules.toSheaf O).map δ) U}
      (ι : P ≅ Q) (W : Over U) (r : P.torsor.sheaf.obj.obj (op W))
      (s : Q.torsor.sheaf.obj.obj (op W)),
      (ι.hom).toIso.hom.hom.hom.app (op W) r = s →
      (ι.inv).toIso.hom.hom.hom.app (op W) s = r := by
    intro P Q ι W r s hr
    have h := congrArg (fun φ => φ.toIso.hom.hom.hom.app (op W) r) ι.hom_inv_id
    change (ι.inv).toIso.hom.hom.hom.app (op W)
        ((ι.hom).toIso.hom.hom.hom.app (op W) r) = r at h
    rw [hr] at h
    exact h
  have hαinv : ∀ (A B C' : sliceQuotientObjects J _ _ ((SheafOfModules.toSheaf O).map δ) U)
      (W : Over U) (a : A.torsor.sheaf.obj.obj (op W)) (b : B.torsor.sheaf.obj.obj (op W))
      (c : C'.torsor.sheaf.obj.obj (op W)),
      ((α_ A B C').inv).toIso.hom.hom.hom.app (op W)
          (sliceContractedSection J _ _ ((SheafOfModules.toSheaf O).map δ) U A (B ⊗ C') W a
            (sliceContractedSection J _ _ ((SheafOfModules.toSheaf O).map δ) U B C' W b c)) =
        sliceContractedSection J _ _ ((SheafOfModules.toSheaf O).map δ) U (A ⊗ B) C' W
          (sliceContractedSection J _ _ ((SheafOfModules.toSheaf O).map δ) U A B W a b) c := by
    intro A B C' W a b c
    exact hinvGen (α_ A B C') W _ _ (hassocCP A B C' W a b c)
  have htensorμGen : ∀ (A B C' D : sliceQuotientObjects J _ _ ((SheafOfModules.toSheaf O).map δ) U)
      (W : Over U) (a : A.torsor.sheaf.obj.obj (op W)) (b : B.torsor.sheaf.obj.obj (op W))
      (c : C'.torsor.sheaf.obj.obj (op W)) (d : D.torsor.sheaf.obj.obj (op W)),
      (tensorμ A B C' D).toIso.hom.hom.hom.app (op W)
          (sliceContractedSection J _ _ ((SheafOfModules.toSheaf O).map δ) U (A ⊗ B) (C' ⊗ D) W
            (sliceContractedSection J _ _ ((SheafOfModules.toSheaf O).map δ) U A B W a b)
            (sliceContractedSection J _ _ ((SheafOfModules.toSheaf O).map δ) U C' D W c d)) =
        sliceContractedSection J _ _ ((SheafOfModules.toSheaf O).map δ) U (A ⊗ C') (B ⊗ D) W
          (sliceContractedSection J _ _ ((SheafOfModules.toSheaf O).map δ) U A C' W a c)
          (sliceContractedSection J _ _ ((SheafOfModules.toSheaf O).map δ) U B D W b d) := by
    intro A B C' D W a b c d
    have h2 : (A ◁ ((β_ B C').hom ▷ D)) =
        ((𝟙 A) ⊗ₘ ((β_ B C').hom ⊗ₘ 𝟙 D)) := by
      simp only [CategoryTheory.MonoidalCategory.tensorHom_id,
        CategoryTheory.MonoidalCategory.id_tensorHom]
    show ((α_ A C' (B ⊗ D)).inv).toIso.hom.hom.hom.app (op W)
          (((A ◁ (α_ C' B D).hom).toIso.hom.hom.hom.app (op W))
            (((A ◁ ((β_ B C').hom ▷ D)).toIso.hom.hom.hom.app (op W))
              (((A ◁ (α_ B C' D).inv).toIso.hom.hom.hom.app (op W))
                (((α_ A B (C' ⊗ D)).hom).toIso.hom.hom.hom.app (op W)
                  (sliceContractedSection J _ _ ((SheafOfModules.toSheaf O).map δ) U (A ⊗ B)
                    (C' ⊗ D) W
                    (sliceContractedSection J _ _ ((SheafOfModules.toSheaf O).map δ) U A B W a b)
                    (sliceContractedSection J _ _ ((SheafOfModules.toSheaf O).map δ) U C' D W
                      c d)))))) =
        sliceContractedSection J _ _ ((SheafOfModules.toSheaf O).map δ) U (A ⊗ C') (B ⊗ D) W
          (sliceContractedSection J _ _ ((SheafOfModules.toSheaf O).map δ) U A C' W a c)
          (sliceContractedSection J _ _ ((SheafOfModules.toSheaf O).map δ) U B D W b d)
    rw [hassocCP A B (C' ⊗ D) W a b
      (sliceContractedSection J _ _ ((SheafOfModules.toSheaf O).map δ) U C' D W c d)]
    have hstep2 : ((A ◁ (α_ B C' D).inv).toIso.hom.hom.hom.app (op W))
          (sliceContractedSection J _ _ ((SheafOfModules.toSheaf O).map δ) U A (B ⊗ (C' ⊗ D)) W a
            (sliceContractedSection J _ _ ((SheafOfModules.toSheaf O).map δ) U B (C' ⊗ D) W b
              (sliceContractedSection J _ _ ((SheafOfModules.toSheaf O).map δ) U C' D W c d))) =
        sliceContractedSection J _ _ ((SheafOfModules.toSheaf O).map δ) U A ((B ⊗ C') ⊗ D) W a
          (sliceContractedSection J _ _ ((SheafOfModules.toSheaf O).map δ) U (B ⊗ C') D W
            (sliceContractedSection J _ _ ((SheafOfModules.toSheaf O).map δ) U B C' W b c) d) := by
      have h1 : (A ◁ (α_ B C' D).inv) = ((𝟙 A) ⊗ₘ (α_ B C' D).inv) :=
        (CategoryTheory.MonoidalCategory.id_tensorHom A _).symm
      rw [h1, tensorMapCP (𝟙 A) ((α_ B C' D).inv) W a
        (sliceContractedSection J _ _ ((SheafOfModules.toSheaf O).map δ) U B (C' ⊗ D) W b
          (sliceContractedSection J _ _ ((SheafOfModules.toSheaf O).map δ) U C' D W c d)),
        hαinv B C' D W b c d]
      rfl
    rw [hstep2]
    have hstep3 : ((A ◁ ((β_ B C').hom ▷ D)).toIso.hom.hom.hom.app (op W))
          (sliceContractedSection J _ _ ((SheafOfModules.toSheaf O).map δ) U A ((B ⊗ C') ⊗ D) W a
            (sliceContractedSection J _ _ ((SheafOfModules.toSheaf O).map δ) U (B ⊗ C') D W
              (sliceContractedSection J _ _ ((SheafOfModules.toSheaf O).map δ) U B C' W b c) d)) =
        sliceContractedSection J _ _ ((SheafOfModules.toSheaf O).map δ) U A ((C' ⊗ B) ⊗ D) W a
          (sliceContractedSection J _ _ ((SheafOfModules.toSheaf O).map δ) U (C' ⊗ B) D W
            (sliceContractedSection J _ _ ((SheafOfModules.toSheaf O).map δ) U C' B W c b) d) := by
      rw [h2, tensorMapCP (𝟙 A) ((β_ B C').hom ⊗ₘ 𝟙 D) W a
        (sliceContractedSection J _ _ ((SheafOfModules.toSheaf O).map δ) U (B ⊗ C') D W
          (sliceContractedSection J _ _ ((SheafOfModules.toSheaf O).map δ) U B C' W b c) d),
        tensorMapCP ((β_ B C').hom) (𝟙 D) W
          (sliceContractedSection J _ _ ((SheafOfModules.toSheaf O).map δ) U B C' W b c) d,
        hbraidCP B C' W b c]
      rfl
    rw [hstep3]
    have hstep4 : ((A ◁ (α_ C' B D).hom).toIso.hom.hom.hom.app (op W))
          (sliceContractedSection J _ _ ((SheafOfModules.toSheaf O).map δ) U A ((C' ⊗ B) ⊗ D) W a
            (sliceContractedSection J _ _ ((SheafOfModules.toSheaf O).map δ) U (C' ⊗ B) D W
              (sliceContractedSection J _ _ ((SheafOfModules.toSheaf O).map δ) U C' B W c b) d)) =
        sliceContractedSection J _ _ ((SheafOfModules.toSheaf O).map δ) U A (C' ⊗ (B ⊗ D)) W a
          (sliceContractedSection J _ _ ((SheafOfModules.toSheaf O).map δ) U C' (B ⊗ D) W c
            (sliceContractedSection J _ _ ((SheafOfModules.toSheaf O).map δ) U B D W b d)) := by
      have h3 : (A ◁ (α_ C' B D).hom) = ((𝟙 A) ⊗ₘ (α_ C' B D).hom) :=
        (CategoryTheory.MonoidalCategory.id_tensorHom A _).symm
      rw [h3, tensorMapCP (𝟙 A) ((α_ C' B D).hom) W a
        (sliceContractedSection J _ _ ((SheafOfModules.toSheaf O).map δ) U (C' ⊗ B) D W
          (sliceContractedSection J _ _ ((SheafOfModules.toSheaf O).map δ) U C' B W c b) d),
        hassocCP C' B D W c b d]
      rfl
    rw [hstep4, hαinv A C' (B ⊗ D) W a c
      (sliceContractedSection J _ _ ((SheafOfModules.toSheaf O).map δ) U B D W b d)]
  have hμScalarGen : ∀ (sc : O.obj.obj (op U))
      (x y : sliceQuotientObjects J _ _ ((SheafOfModules.toSheaf O).map δ) U) (W : Over U)
      (p : x.torsor.sheaf.obj.obj (op W)) (q : y.torsor.sheaf.obj.obj (op W)),
      ((Functor.LaxMonoidal.μ (moduleScalar δ U sc) x y).toIso.hom.hom.hom.app (op W)
        (sliceContractedSection J _ _ ((SheafOfModules.toSheaf O).map δ) U
          ((moduleScalar δ U sc).obj x) ((moduleScalar δ U sc).obj y) W
          (moduleScalarGen δ U sc x W p) (moduleScalarGen δ U sc y W q))) =
        moduleScalarGen δ U sc (x ⊗ y) W
          (sliceContractedSection J _ _ ((SheafOfModules.toSheaf O).map δ) U x y W p q) := by
    intro sc x y W p q
    have hδ := moduleScalarBraided_δ_gen δ U sc x y W p q
    have hcomp := Functor.Monoidal.δ_μ (F := moduleScalar δ U sc) x y
    have happ := congrArg (fun φ => φ.toIso.hom.hom.hom.app (op W)
      (moduleScalarGen δ U sc (x ⊗ y) W
        (sliceContractedSection J _ _ ((SheafOfModules.toSheaf O).map δ) U x y W p q))) hcomp
    change ((Functor.LaxMonoidal.μ (moduleScalar δ U sc) x y).toIso.hom.hom.hom.app (op W)
      ((Functor.OplaxMonoidal.δ (moduleScalar δ U sc) x y).toIso.hom.hom.hom.app (op W)
        (moduleScalarGen δ U sc (x ⊗ y) W
          (sliceContractedSection J _ _ ((SheafOfModules.toSheaf O).map δ) U x y W p q)))) =
        moduleScalarGen δ U sc (x ⊗ y) W
          (sliceContractedSection J _ _ ((SheafOfModules.toSheaf O).map δ) U x y W p q) at happ
    rw [hδ] at happ
    exact happ
  have hEpsScalar : ∀ (t : O.obj.obj (op U)) (W : Over U),
      ((Functor.LaxMonoidal.ε (moduleScalar δ U t)).toIso.hom.hom.hom.app (op W)
        (e.iso.hom.hom.hom.app (op W)
          (abelianSheafToGrpSheafObjEquiv (((SheafOfModules.toSheaf O).obj M).over U)
            (op W) (Multiplicative.ofAdd 0)))) =
        moduleScalarGen δ U t
          (𝟙_ (sliceQuotientObjects J _ _ ((SheafOfModules.toSheaf O).map δ) U)) W
          (e.iso.hom.hom.hom.app (op W)
            (abelianSheafToGrpSheafObjEquiv (((SheafOfModules.toSheaf O).obj M).over U)
              (op W) (Multiplicative.ofAdd 0))) := by
    intro t W
    let U0 := 𝟙_ (sliceQuotientObjects J _ _ ((SheafOfModules.toSheaf O).map δ) U)
    let e0 : U0.torsor.sheaf.obj.obj (op W) :=
      e.iso.hom.hom.hom.app (op W)
        (abelianSheafToGrpSheafObjEquiv (((SheafOfModules.toSheaf O).obj M).over U)
          (op W) (Multiplicative.ofAdd 0))
    let Fh := moduleScalar δ U t
    let b := moduleScalarGen δ U t U0 W e0
    have hη : (Functor.OplaxMonoidal.η Fh).toIso.hom.hom.hom.app (op W) b = e0 := by
      have hleft := Functor.OplaxMonoidal.left_unitality_hom Fh U0
      have hleftapp := congrArg (fun η => η.toIso.hom.hom.hom.app (op W)
        (moduleScalarGen δ U t (U0 ⊗ U0) W
          (sliceContractedSection J _ _ ((SheafOfModules.toSheaf O).map δ) U U0 U0 W e0 e0))) hleft
      have hδsrc := moduleScalarBraided_δ_gen δ U t U0 U0 W e0 e0
      have hηtensor : (Functor.OplaxMonoidal.η Fh ▷ Fh.obj U0).toIso.hom.hom.hom.app (op W)
          (sliceContractedSection J _ _ ((SheafOfModules.toSheaf O).map δ) U
            (Fh.obj U0) (Fh.obj U0) W b b) =
          sliceContractedSection J _ _ ((SheafOfModules.toSheaf O).map δ) U
            U0 (Fh.obj U0) W
            ((Functor.OplaxMonoidal.η Fh).toIso.hom.hom.hom.app (op W) b) b := by
        have h1 : (Functor.OplaxMonoidal.η Fh ▷ Fh.obj U0) =
            ((Functor.OplaxMonoidal.η Fh) ⊗ₘ 𝟙 (Fh.obj U0)) :=
          (CategoryTheory.MonoidalCategory.tensorHom_id _ _).symm
        rw [h1]
        rw [tensorMapCP (Functor.OplaxMonoidal.η Fh) (𝟙 (Fh.obj U0)) W b b]
        rfl
      have hRHSmap : (Fh.map ((λ_ U0).hom)).toIso.hom.hom.hom.app (op W)
          (moduleScalarGen δ U t (U0 ⊗ U0) W
            (sliceContractedSection J _ _ ((SheafOfModules.toSheaf O).map δ) U U0 U0 W e0 e0)) =
          b := by
        rw [moduleScalar_map_gen δ U t ((λ_ U0).hom) W
          (sliceContractedSection J _ _ ((SheafOfModules.toSheaf O).map δ) U U0 U0 W e0 e0)]
        have hlam : ((λ_ U0).hom).toIso.hom.hom.hom.app (op W)
            (sliceContractedSection J _ _ ((SheafOfModules.toSheaf O).map δ) U U0 U0 W e0 e0) = e0 :=
          hunit' U0 W e0
        rw [hlam]
      have happ : (λ_ (Fh.obj U0)).hom.toIso.hom.hom.hom.app (op W)
          (sliceContractedSection J _ _ ((SheafOfModules.toSheaf O).map δ) U
            U0 (Fh.obj U0) W ((Functor.OplaxMonoidal.η Fh).toIso.hom.hom.hom.app (op W) b) b) = b := by
        rw [← hηtensor, ← hδsrc, ← hRHSmap]
        exact hleftapp
      let G := ((abelianSheafToGrpSheaf (J.over U)).obj
        (((SheafOfModules.toSheaf O).obj M).over U)).obj.obj (op W)
      let a := (Functor.OplaxMonoidal.η Fh).toIso.hom.hom.hom.app (op W) b
      obtain ⟨g, hg⟩ := MulAction.exists_smul_eq G e0 a
      obtain ⟨α, hα⟩ := (abelianSheafToGrpSheafObjEquiv
        (((SheafOfModules.toSheaf O).obj M).over U) (op W)).surjective g
      have hμa : sliceContractedSection J _ _ ((SheafOfModules.toSheaf O).map δ) U
          U0 (Fh.obj U0) W a b =
          g • sliceContractedSection J _ _ ((SheafOfModules.toSheaf O).map δ) U
            U0 (Fh.obj U0) W e0 b := by
        rw [show a = g • e0 from hg.symm]
        rw [← hα]
        exact hbalCP U0 (Fh.obj U0) W (Multiplicative.toAdd α) e0 b
      have hlamab : (λ_ (Fh.obj U0)).hom.toIso.hom.hom.hom.app (op W)
          (sliceContractedSection J _ _ ((SheafOfModules.toSheaf O).map δ) U
            U0 (Fh.obj U0) W a b) = g • b := by
        rw [hμa]
        rw [(λ_ (Fh.obj U0)).hom.toIso.hom.map_smul (op W) g
          (sliceContractedSection J _ _ ((SheafOfModules.toSheaf O).map δ) U
            U0 (Fh.obj U0) W e0 b)]
        rw [hunit' (Fh.obj U0) W b]
      have hgb : g • b = b := by
        rw [← hlamab]
        exact happ
      have hgb' : g • b = (1 : G) • b := by
        rw [hgb, one_smul]
      have hg1 : g = 1 := (Fh.obj U0).torsor.smul_left_injective b hgb'
      change a = e0
      rw [← hg, hg1, one_smul]
    have hcomp := Functor.Monoidal.η_ε (F := Fh)
    have hc := congrArg (fun φ => φ.toIso.hom.hom.hom.app (op W) b) hcomp
    change ((Functor.LaxMonoidal.ε Fh).toIso.hom.hom.hom.app (op W)
      ((Functor.OplaxMonoidal.η Fh).toIso.hom.hom.hom.app (op W) b)) = b at hc
    rw [hη] at hc
    exact hc
  have hLamInv : ∀ (W : Over U),
      (((λ_ (𝟙_ (sliceQuotientObjects J _ _ ((SheafOfModules.toSheaf O).map δ) U))).inv).toIso.hom.hom.hom.app
          (op W))
          (e.iso.hom.hom.hom.app (op W)
            (abelianSheafToGrpSheafObjEquiv (((SheafOfModules.toSheaf O).obj M).over U)
              (op W) (Multiplicative.ofAdd 0))) =
        sliceContractedSection J _ _ ((SheafOfModules.toSheaf O).map δ) U
          (𝟙_ (sliceQuotientObjects J _ _ ((SheafOfModules.toSheaf O).map δ) U))
          (𝟙_ (sliceQuotientObjects J _ _ ((SheafOfModules.toSheaf O).map δ) U)) W
          (e.iso.hom.hom.hom.app (op W)
            (abelianSheafToGrpSheafObjEquiv (((SheafOfModules.toSheaf O).obj M).over U)
              (op W) (Multiplicative.ofAdd 0)))
          (e.iso.hom.hom.hom.app (op W)
            (abelianSheafToGrpSheafObjEquiv (((SheafOfModules.toSheaf O).obj M).over U)
              (op W) (Multiplicative.ofAdd 0))) := by
    intro W
    exact hinvGen (λ_ (𝟙_ (sliceQuotientObjects J _ _ ((SheafOfModules.toSheaf O).map δ) U))) W
      _ _ (hunit' _ W _)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- (1) product comparison is monoidal
    intro s t
    refine { unit := ?_, tensor := ?_ }
    · rw [Functor.LaxMonoidal.comp_ε]
      apply QuotientIso.ext
      apply Iso.ext
      refine CategoryTheory.Sheaf.Torsor.hom_ext_of_coversTop
        (I := {W : Over U // Nonempty
          ((𝟙_ (sliceQuotientObjects J _ _ ((SheafOfModules.toSheaf O).map δ) U)).torsor.sheaf.obj.obj
            (op W))})
        (Y := fun i => i.val)
        ((𝟙_ (sliceQuotientObjects J _ _ ((SheafOfModules.toSheaf O).map δ) U)).torsor.coversTop)
        (fun i => e.iso.hom.hom.hom.app (op i.val)
          (abelianSheafToGrpSheafObjEquiv (((SheafOfModules.toSheaf O).obj M).over U)
            (op i.val) (Multiplicative.ofAdd 0)))
        ?_
      intro i
      let W := i.val
      show ((moduleScalarMul δ U s t).hom.app
            (𝟙_ (sliceQuotientObjects J _ _ ((SheafOfModules.toSheaf O).map δ) U))).toIso.hom.hom.hom.app
            (op W)
            (((Functor.LaxMonoidal.ε (moduleScalar δ U (s * t))).toIso.hom.hom.hom.app (op W))
              (e.iso.hom.hom.hom.app (op W)
                (abelianSheafToGrpSheafObjEquiv (((SheafOfModules.toSheaf O).obj M).over U)
                  (op W) (Multiplicative.ofAdd 0)))) =
          (((moduleScalar δ U s).map
              (Functor.LaxMonoidal.ε (moduleScalar δ U t))).toIso.hom.hom.hom.app (op W))
            (((Functor.LaxMonoidal.ε (moduleScalar δ U s)).toIso.hom.hom.hom.app (op W))
              (e.iso.hom.hom.hom.app (op W)
                (abelianSheafToGrpSheafObjEquiv (((SheafOfModules.toSheaf O).obj M).over U)
                  (op W) (Multiplicative.ofAdd 0))))
      rw [hEpsScalar (s * t) W, moduleScalarMul_hom_gen δ U s t _ W
        (e.iso.hom.hom.hom.app (op W)
          (abelianSheafToGrpSheafObjEquiv (((SheafOfModules.toSheaf O).obj M).over U)
            (op W) (Multiplicative.ofAdd 0))),
        hEpsScalar s W,
        moduleScalar_map_gen δ U s (Functor.LaxMonoidal.ε (moduleScalar δ U t)) W
          (e.iso.hom.hom.hom.app (op W)
            (abelianSheafToGrpSheafObjEquiv (((SheafOfModules.toSheaf O).obj M).over U)
              (op W) (Multiplicative.ofAdd 0))),
        hEpsScalar t W]
    · intro x y
      rw [Functor.LaxMonoidal.comp_μ]
      have hcovX := x.torsor.coversTop
      have hcovY := y.torsor.coversTop
      let cr := CategoryTheory.GrothendieckTopology.CoversTop.commonRefinement hcovX hcovY
      apply QuotientIso.ext
      apply Iso.ext
      refine CategoryTheory.Sheaf.Torsor.hom_ext_of_coversTop
        (I := cr.I) (Y := cr.X) cr.coversTop
        (fun i =>
          let W := cr.X i
          let p := x.torsor.sheaf.obj.map (cr.left i).op (Classical.choice (cr.leftIndex i).property)
          let q := y.torsor.sheaf.obj.map (cr.right i).op (Classical.choice (cr.rightIndex i).property)
          sliceContractedSection J _ _ ((SheafOfModules.toSheaf O).map δ) U
            ((moduleScalar δ U (s * t)).obj x) ((moduleScalar δ U (s * t)).obj y) W
            (moduleScalarGen δ U (s * t) x W p) (moduleScalarGen δ U (s * t) y W q))
        ?_
      intro i
      let W := cr.X i
      let p := x.torsor.sheaf.obj.map (cr.left i).op (Classical.choice (cr.leftIndex i).property)
      let q := y.torsor.sheaf.obj.map (cr.right i).op (Classical.choice (cr.rightIndex i).property)
      show ((moduleScalarMul δ U s t).hom.app (x ⊗ y)).toIso.hom.hom.hom.app (op W)
            (((Functor.LaxMonoidal.μ (moduleScalar δ U (s * t)) x y).toIso.hom.hom.hom.app (op W))
              (sliceContractedSection J _ _ ((SheafOfModules.toSheaf O).map δ) U
                ((moduleScalar δ U (s * t)).obj x) ((moduleScalar δ U (s * t)).obj y) W
                (moduleScalarGen δ U (s * t) x W p) (moduleScalarGen δ U (s * t) y W q))) =
          (((moduleScalar δ U s).map
              (Functor.LaxMonoidal.μ (moduleScalar δ U t) x y)).toIso.hom.hom.hom.app (op W))
            (((Functor.LaxMonoidal.μ (moduleScalar δ U s) ((moduleScalar δ U t).obj x)
                ((moduleScalar δ U t).obj y)).toIso.hom.hom.hom.app (op W))
              ((((moduleScalarMul δ U s t).hom.app x) ⊗ₘ
                  ((moduleScalarMul δ U s t).hom.app y)).toIso.hom.hom.hom.app (op W)
                (sliceContractedSection J _ _ ((SheafOfModules.toSheaf O).map δ) U
                  ((moduleScalar δ U (s * t)).obj x) ((moduleScalar δ U (s * t)).obj y) W
                  (moduleScalarGen δ U (s * t) x W p) (moduleScalarGen δ U (s * t) y W q))))
      rw [hμScalarGen (s * t) x y W p q,
        moduleScalarMul_hom_gen δ U s t (x ⊗ y) W
          (sliceContractedSection J _ _ ((SheafOfModules.toSheaf O).map δ) U x y W p q),
        tensorMapCP ((moduleScalarMul δ U s t).hom.app x) ((moduleScalarMul δ U s t).hom.app y) W
          (moduleScalarGen δ U (s * t) x W p) (moduleScalarGen δ U (s * t) y W q),
        moduleScalarMul_hom_gen δ U s t x W p, moduleScalarMul_hom_gen δ U s t y W q]
      show moduleScalarGen δ U s ((moduleScalar δ U t).obj (x ⊗ y)) W
            (moduleScalarGen δ U t (x ⊗ y) W
              (sliceContractedSection J _ _ ((SheafOfModules.toSheaf O).map δ) U x y W p q)) =
          (((moduleScalar δ U s).map
              (Functor.LaxMonoidal.μ (moduleScalar δ U t) x y)).toIso.hom.hom.hom.app (op W))
            (((Functor.LaxMonoidal.μ (moduleScalar δ U s) ((moduleScalar δ U t).obj x)
                ((moduleScalar δ U t).obj y)).toIso.hom.hom.hom.app (op W))
              (sliceContractedSection J _ _ ((SheafOfModules.toSheaf O).map δ) U
                ((moduleScalar δ U s).obj ((moduleScalar δ U t).obj x))
                ((moduleScalar δ U s).obj ((moduleScalar δ U t).obj y)) W
                (moduleScalarGen δ U s ((moduleScalar δ U t).obj x) W
                  (moduleScalarGen δ U t x W p))
                (moduleScalarGen δ U s ((moduleScalar δ U t).obj y) W
                  (moduleScalarGen δ U t y W q))))
      rw [hμScalarGen s ((moduleScalar δ U t).obj x) ((moduleScalar δ U t).obj y) W
          (moduleScalarGen δ U t x W p) (moduleScalarGen δ U t y W q),
        moduleScalar_map_gen δ U s (Functor.LaxMonoidal.μ (moduleScalar δ U t) x y) W
          (sliceContractedSection J _ _ ((SheafOfModules.toSheaf O).map δ) U
            ((moduleScalar δ U t).obj x) ((moduleScalar δ U t).obj y) W
            (moduleScalarGen δ U t x W p) (moduleScalarGen δ U t y W q)),
        hμScalarGen t x y W p q]
  · -- (2) unit comparison is monoidal
    refine { unit := ?_, tensor := ?_ }
    · apply QuotientIso.ext
      apply Iso.ext
      refine CategoryTheory.Sheaf.Torsor.hom_ext_of_coversTop
        (I := {W : Over U // Nonempty
          ((𝟙_ (sliceQuotientObjects J _ _ ((SheafOfModules.toSheaf O).map δ) U)).torsor.sheaf.obj.obj
            (op W))})
        (Y := fun i => i.val)
        ((𝟙_ (sliceQuotientObjects J _ _ ((SheafOfModules.toSheaf O).map δ) U)).torsor.coversTop)
        (fun i => e.iso.hom.hom.hom.app (op i.val)
          (abelianSheafToGrpSheafObjEquiv (((SheafOfModules.toSheaf O).obj M).over U)
            (op i.val) (Multiplicative.ofAdd 0)))
        ?_
      intro i
      let W := i.val
      show ((moduleScalarOne δ U).hom.app
            (𝟙_ (sliceQuotientObjects J _ _ ((SheafOfModules.toSheaf O).map δ) U))).toIso.hom.hom.hom.app
            (op W)
            (((Functor.LaxMonoidal.ε (moduleScalar δ U 1)).toIso.hom.hom.hom.app (op W))
              (e.iso.hom.hom.hom.app (op W)
                (abelianSheafToGrpSheafObjEquiv (((SheafOfModules.toSheaf O).obj M).over U)
                  (op W) (Multiplicative.ofAdd 0)))) =
          (e.iso.hom.hom.hom.app (op W)
            (abelianSheafToGrpSheafObjEquiv (((SheafOfModules.toSheaf O).obj M).over U)
              (op W) (Multiplicative.ofAdd 0)))
      rw [hEpsScalar 1 W, moduleScalarOne_hom_gen δ U _ W
        (e.iso.hom.hom.hom.app (op W)
          (abelianSheafToGrpSheafObjEquiv (((SheafOfModules.toSheaf O).obj M).over U)
            (op W) (Multiplicative.ofAdd 0)))]
    · intro x y
      have hcovX := x.torsor.coversTop
      have hcovY := y.torsor.coversTop
      let cr := CategoryTheory.GrothendieckTopology.CoversTop.commonRefinement hcovX hcovY
      apply QuotientIso.ext
      apply Iso.ext
      refine CategoryTheory.Sheaf.Torsor.hom_ext_of_coversTop
        (I := cr.I) (Y := cr.X) cr.coversTop
        (fun i =>
          let W := cr.X i
          let p := x.torsor.sheaf.obj.map (cr.left i).op (Classical.choice (cr.leftIndex i).property)
          let q := y.torsor.sheaf.obj.map (cr.right i).op (Classical.choice (cr.rightIndex i).property)
          sliceContractedSection J _ _ ((SheafOfModules.toSheaf O).map δ) U
            ((moduleScalar δ U 1).obj x) ((moduleScalar δ U 1).obj y) W
            (moduleScalarGen δ U 1 x W p) (moduleScalarGen δ U 1 y W q))
        ?_
      intro i
      let W := cr.X i
      let p := x.torsor.sheaf.obj.map (cr.left i).op (Classical.choice (cr.leftIndex i).property)
      let q := y.torsor.sheaf.obj.map (cr.right i).op (Classical.choice (cr.rightIndex i).property)
      show ((moduleScalarOne δ U).hom.app (x ⊗ y)).toIso.hom.hom.hom.app (op W)
            (((Functor.LaxMonoidal.μ (moduleScalar δ U 1) x y).toIso.hom.hom.hom.app (op W))
              (sliceContractedSection J _ _ ((SheafOfModules.toSheaf O).map δ) U
                ((moduleScalar δ U 1).obj x) ((moduleScalar δ U 1).obj y) W
                (moduleScalarGen δ U 1 x W p) (moduleScalarGen δ U 1 y W q))) =
          ((((moduleScalarOne δ U).hom.app x) ⊗ₘ
              ((moduleScalarOne δ U).hom.app y)).toIso.hom.hom.hom.app (op W)
            (sliceContractedSection J _ _ ((SheafOfModules.toSheaf O).map δ) U
              ((moduleScalar δ U 1).obj x) ((moduleScalar δ U 1).obj y) W
              (moduleScalarGen δ U 1 x W p) (moduleScalarGen δ U 1 y W q)))
      rw [hμScalarGen 1 x y W p q,
        moduleScalarOne_hom_gen δ U (x ⊗ y) W
          (sliceContractedSection J _ _ ((SheafOfModules.toSheaf O).map δ) U x y W p q),
        tensorMapCP ((moduleScalarOne δ U).hom.app x) ((moduleScalarOne δ U).hom.app y) W
          (moduleScalarGen δ U 1 x W p) (moduleScalarGen δ U 1 y W q),
        moduleScalarOne_hom_gen δ U x W p, moduleScalarOne_hom_gen δ U y W q]
      rfl
  · -- (3) sum comparison preserves units
    intro s t
    apply QuotientIso.ext
    apply Iso.ext
    refine CategoryTheory.Sheaf.Torsor.hom_ext_of_coversTop
      (I := {W : Over U // Nonempty
        ((𝟙_ (sliceQuotientObjects J _ _ ((SheafOfModules.toSheaf O).map δ) U)).torsor.sheaf.obj.obj
          (op W))})
      (Y := fun i => i.val)
      ((𝟙_ (sliceQuotientObjects J _ _ ((SheafOfModules.toSheaf O).map δ) U)).torsor.coversTop)
      (fun i => e.iso.hom.hom.hom.app (op i.val)
        (abelianSheafToGrpSheafObjEquiv (((SheafOfModules.toSheaf O).obj M).over U)
          (op i.val) (Multiplicative.ofAdd 0)))
      ?_
    intro i
    let W := i.val
    show ((moduleScalarAdd δ U s t).hom.app
          (𝟙_ (sliceQuotientObjects J _ _ ((SheafOfModules.toSheaf O).map δ) U))).toIso.hom.hom.hom.app
          (op W)
          (((Functor.LaxMonoidal.ε (moduleScalar δ U (s + t))).toIso.hom.hom.hom.app (op W))
            (e.iso.hom.hom.hom.app (op W)
              (abelianSheafToGrpSheafObjEquiv (((SheafOfModules.toSheaf O).obj M).over U)
                (op W) (Multiplicative.ofAdd 0)))) =
        (((Functor.LaxMonoidal.ε (moduleScalar δ U s)) ⊗ₘ
            (Functor.LaxMonoidal.ε (moduleScalar δ U t))).toIso.hom.hom.hom.app (op W))
          ((((λ_ (𝟙_ (sliceQuotientObjects J _ _ ((SheafOfModules.toSheaf O).map δ) U))).inv).toIso.hom.hom.hom.app
              (op W))
            (e.iso.hom.hom.hom.app (op W)
              (abelianSheafToGrpSheafObjEquiv (((SheafOfModules.toSheaf O).obj M).over U)
                (op W) (Multiplicative.ofAdd 0))))
    rw [hEpsScalar (s + t) W, moduleScalarAdd_hom_gen δ U s t _ W
      (e.iso.hom.hom.hom.app (op W)
        (abelianSheafToGrpSheafObjEquiv (((SheafOfModules.toSheaf O).obj M).over U)
          (op W) (Multiplicative.ofAdd 0))),
      hLamInv W,
      tensorMapCP (Functor.LaxMonoidal.ε (moduleScalar δ U s))
        (Functor.LaxMonoidal.ε (moduleScalar δ U t)) W
        (e.iso.hom.hom.hom.app (op W)
          (abelianSheafToGrpSheafObjEquiv (((SheafOfModules.toSheaf O).obj M).over U)
            (op W) (Multiplicative.ofAdd 0)))
        (e.iso.hom.hom.hom.app (op W)
          (abelianSheafToGrpSheafObjEquiv (((SheafOfModules.toSheaf O).obj M).over U)
            (op W) (Multiplicative.ofAdd 0))),
      hEpsScalar s W, hEpsScalar t W]
  · -- (4) sum comparison preserves tensors
    intro s t x y
    have hcovX := x.torsor.coversTop
    have hcovY := y.torsor.coversTop
    let cr := CategoryTheory.GrothendieckTopology.CoversTop.commonRefinement hcovX hcovY
    apply QuotientIso.ext
    apply Iso.ext
    refine CategoryTheory.Sheaf.Torsor.hom_ext_of_coversTop
      (I := cr.I) (Y := cr.X) cr.coversTop
      (fun i =>
        let W := cr.X i
        let p := x.torsor.sheaf.obj.map (cr.left i).op (Classical.choice (cr.leftIndex i).property)
        let q := y.torsor.sheaf.obj.map (cr.right i).op (Classical.choice (cr.rightIndex i).property)
        sliceContractedSection J _ _ ((SheafOfModules.toSheaf O).map δ) U
          ((moduleScalar δ U (s + t)).obj x) ((moduleScalar δ U (s + t)).obj y) W
          (moduleScalarGen δ U (s + t) x W p) (moduleScalarGen δ U (s + t) y W q))
      ?_
    intro i
    let W := cr.X i
    let p := x.torsor.sheaf.obj.map (cr.left i).op (Classical.choice (cr.leftIndex i).property)
    let q := y.torsor.sheaf.obj.map (cr.right i).op (Classical.choice (cr.rightIndex i).property)
    show ((moduleScalarAdd δ U s t).hom.app (x ⊗ y)).toIso.hom.hom.hom.app (op W)
          (((Functor.LaxMonoidal.μ (moduleScalar δ U (s + t)) x y).toIso.hom.hom.hom.app (op W))
            (sliceContractedSection J _ _ ((SheafOfModules.toSheaf O).map δ) U
              ((moduleScalar δ U (s + t)).obj x) ((moduleScalar δ U (s + t)).obj y) W
              (moduleScalarGen δ U (s + t) x W p) (moduleScalarGen δ U (s + t) y W q))) =
        ((((Functor.LaxMonoidal.μ (moduleScalar δ U s) x y) ⊗ₘ
            (Functor.LaxMonoidal.μ (moduleScalar δ U t) x y)).toIso.hom.hom.hom.app (op W))
          (((tensorμ ((moduleScalar δ U s).obj x) ((moduleScalar δ U t).obj x)
              ((moduleScalar δ U s).obj y) ((moduleScalar δ U t).obj y)).toIso.hom.hom.hom.app
              (op W))
            ((((moduleScalarAdd δ U s t).hom.app x) ⊗ₘ
                ((moduleScalarAdd δ U s t).hom.app y)).toIso.hom.hom.hom.app (op W)
              (sliceContractedSection J _ _ ((SheafOfModules.toSheaf O).map δ) U
                ((moduleScalar δ U (s + t)).obj x) ((moduleScalar δ U (s + t)).obj y) W
                (moduleScalarGen δ U (s + t) x W p) (moduleScalarGen δ U (s + t) y W q)))))
    rw [hμScalarGen (s + t) x y W p q,
      moduleScalarAdd_hom_gen δ U s t (x ⊗ y) W
        (sliceContractedSection J _ _ ((SheafOfModules.toSheaf O).map δ) U x y W p q),
      tensorMapCP ((moduleScalarAdd δ U s t).hom.app x) ((moduleScalarAdd δ U s t).hom.app y) W
        (moduleScalarGen δ U (s + t) x W p) (moduleScalarGen δ U (s + t) y W q),
      moduleScalarAdd_hom_gen δ U s t x W p, moduleScalarAdd_hom_gen δ U s t y W q]
    show sliceContractedSection J _ _ ((SheafOfModules.toSheaf O).map δ) U
          ((moduleScalar δ U s).obj (x ⊗ y)) ((moduleScalar δ U t).obj (x ⊗ y)) W
          (moduleScalarGen δ U s (x ⊗ y) W
            (sliceContractedSection J _ _ ((SheafOfModules.toSheaf O).map δ) U x y W p q))
          (moduleScalarGen δ U t (x ⊗ y) W
            (sliceContractedSection J _ _ ((SheafOfModules.toSheaf O).map δ) U x y W p q)) =
        ((((Functor.LaxMonoidal.μ (moduleScalar δ U s) x y) ⊗ₘ
            (Functor.LaxMonoidal.μ (moduleScalar δ U t) x y)).toIso.hom.hom.hom.app (op W))
          (((tensorμ ((moduleScalar δ U s).obj x) ((moduleScalar δ U t).obj x)
              ((moduleScalar δ U s).obj y) ((moduleScalar δ U t).obj y)).toIso.hom.hom.hom.app
              (op W))
            (sliceContractedSection J _ _ ((SheafOfModules.toSheaf O).map δ) U
              ((moduleScalar δ U s).obj x ⊗ (moduleScalar δ U t).obj x)
              ((moduleScalar δ U s).obj y ⊗ (moduleScalar δ U t).obj y) W
              (sliceContractedSection J _ _ ((SheafOfModules.toSheaf O).map δ) U
                ((moduleScalar δ U s).obj x) ((moduleScalar δ U t).obj x) W
                (moduleScalarGen δ U s x W p) (moduleScalarGen δ U t x W p))
              (sliceContractedSection J _ _ ((SheafOfModules.toSheaf O).map δ) U
                ((moduleScalar δ U s).obj y) ((moduleScalar δ U t).obj y) W
                (moduleScalarGen δ U s y W q) (moduleScalarGen δ U t y W q)))))
    rw [htensorμGen ((moduleScalar δ U s).obj x) ((moduleScalar δ U t).obj x)
        ((moduleScalar δ U s).obj y) ((moduleScalar δ U t).obj y) W
        (moduleScalarGen δ U s x W p) (moduleScalarGen δ U t x W p)
        (moduleScalarGen δ U s y W q) (moduleScalarGen δ U t y W q),
      tensorMapCP (Functor.LaxMonoidal.μ (moduleScalar δ U s) x y)
        (Functor.LaxMonoidal.μ (moduleScalar δ U t) x y) W
        (sliceContractedSection J _ _ ((SheafOfModules.toSheaf O).map δ) U
          ((moduleScalar δ U s).obj x) ((moduleScalar δ U s).obj y) W
          (moduleScalarGen δ U s x W p) (moduleScalarGen δ U s y W q))
        (sliceContractedSection J _ _ ((SheafOfModules.toSheaf O).map δ) U
          ((moduleScalar δ U t).obj x) ((moduleScalar δ U t).obj y) W
          (moduleScalarGen δ U t x W p) (moduleScalarGen δ U t y W q)),
      hμScalarGen s x y W p q, hμScalarGen t x y W p q]
  · -- (5) zero comparison preserves units
    apply QuotientIso.ext
    apply Iso.ext
    refine CategoryTheory.Sheaf.Torsor.hom_ext_of_coversTop
      (I := {W : Over U // Nonempty
        ((𝟙_ (sliceQuotientObjects J _ _ ((SheafOfModules.toSheaf O).map δ) U)).torsor.sheaf.obj.obj
          (op W))})
      (Y := fun i => i.val)
      ((𝟙_ (sliceQuotientObjects J _ _ ((SheafOfModules.toSheaf O).map δ) U)).torsor.coversTop)
      (fun i => e.iso.hom.hom.hom.app (op i.val)
        (abelianSheafToGrpSheafObjEquiv (((SheafOfModules.toSheaf O).obj M).over U)
          (op i.val) (Multiplicative.ofAdd 0)))
      ?_
    intro i
    let W := i.val
    show ((moduleScalarZero δ U μ e hbal hunit).hom.app
          (𝟙_ (sliceQuotientObjects J _ _ ((SheafOfModules.toSheaf O).map δ) U))).toIso.hom.hom.hom.app
          (op W)
          (((Functor.LaxMonoidal.ε (moduleScalar δ U (0 : O.obj.obj (op U)))).toIso.hom.hom.hom.app
              (op W))
            (e.iso.hom.hom.hom.app (op W)
              (abelianSheafToGrpSheafObjEquiv (((SheafOfModules.toSheaf O).obj M).over U)
                (op W) (Multiplicative.ofAdd 0)))) =
        (e.iso.hom.hom.hom.app (op W)
          (abelianSheafToGrpSheafObjEquiv (((SheafOfModules.toSheaf O).obj M).over U)
            (op W) (Multiplicative.ofAdd 0)))
    rw [hEpsScalar (0 : O.obj.obj (op U)) W,
      moduleScalarZero_hom_gen δ U μ e hbal hunit _ W
        (e.iso.hom.hom.hom.app (op W)
          (abelianSheafToGrpSheafObjEquiv (((SheafOfModules.toSheaf O).obj M).over U)
            (op W) (Multiplicative.ofAdd 0)))]
  · -- (6) zero comparison preserves tensors
    intro x y
    have hcovX := x.torsor.coversTop
    have hcovY := y.torsor.coversTop
    let cr := CategoryTheory.GrothendieckTopology.CoversTop.commonRefinement hcovX hcovY
    apply QuotientIso.ext
    apply Iso.ext
    refine CategoryTheory.Sheaf.Torsor.hom_ext_of_coversTop
      (I := cr.I) (Y := cr.X) cr.coversTop
      (fun i =>
        let W := cr.X i
        let p := x.torsor.sheaf.obj.map (cr.left i).op (Classical.choice (cr.leftIndex i).property)
        let q := y.torsor.sheaf.obj.map (cr.right i).op (Classical.choice (cr.rightIndex i).property)
        sliceContractedSection J _ _ ((SheafOfModules.toSheaf O).map δ) U
          ((moduleScalar δ U (0 : O.obj.obj (op U))).obj x)
          ((moduleScalar δ U (0 : O.obj.obj (op U))).obj y) W
          (moduleScalarGen δ U (0 : O.obj.obj (op U)) x W p)
          (moduleScalarGen δ U (0 : O.obj.obj (op U)) y W q))
      ?_
    intro i
    let W := cr.X i
    let p := x.torsor.sheaf.obj.map (cr.left i).op (Classical.choice (cr.leftIndex i).property)
    let q := y.torsor.sheaf.obj.map (cr.right i).op (Classical.choice (cr.rightIndex i).property)
    show ((moduleScalarZero δ U μ e hbal hunit).hom.app (x ⊗ y)).toIso.hom.hom.hom.app (op W)
          (((Functor.LaxMonoidal.μ (moduleScalar δ U (0 : O.obj.obj (op U))) x y).toIso.hom.hom.hom.app
              (op W))
            (sliceContractedSection J _ _ ((SheafOfModules.toSheaf O).map δ) U
              ((moduleScalar δ U (0 : O.obj.obj (op U))).obj x)
              ((moduleScalar δ U (0 : O.obj.obj (op U))).obj y) W
              (moduleScalarGen δ U (0 : O.obj.obj (op U)) x W p)
              (moduleScalarGen δ U (0 : O.obj.obj (op U)) y W q))) =
        (((λ_ (𝟙_ (sliceQuotientObjects J _ _ ((SheafOfModules.toSheaf O).map δ) U))).hom).toIso.hom.hom.hom.app
            (op W))
          ((((moduleScalarZero δ U μ e hbal hunit).hom.app x) ⊗ₘ
              ((moduleScalarZero δ U μ e hbal hunit).hom.app y)).toIso.hom.hom.hom.app (op W)
            (sliceContractedSection J _ _ ((SheafOfModules.toSheaf O).map δ) U
              ((moduleScalar δ U (0 : O.obj.obj (op U))).obj x)
              ((moduleScalar δ U (0 : O.obj.obj (op U))).obj y) W
              (moduleScalarGen δ U (0 : O.obj.obj (op U)) x W p)
              (moduleScalarGen δ U (0 : O.obj.obj (op U)) y W q)))
    rw [hμScalarGen (0 : O.obj.obj (op U)) x y W p q,
      moduleScalarZero_hom_gen δ U μ e hbal hunit (x ⊗ y) W
        (sliceContractedSection J _ _ ((SheafOfModules.toSheaf O).map δ) U x y W p q),
      tensorMapCP ((moduleScalarZero δ U μ e hbal hunit).hom.app x)
        ((moduleScalarZero δ U μ e hbal hunit).hom.app y) W
        (moduleScalarGen δ U (0 : O.obj.obj (op U)) x W p)
        (moduleScalarGen δ U (0 : O.obj.obj (op U)) y W q),
      moduleScalarZero_hom_gen δ U μ e hbal hunit x W p,
      moduleScalarZero_hom_gen δ U μ e hbal hunit y W q]
    show (e.iso.hom.hom.hom.app (op W)
          (abelianSheafToGrpSheafObjEquiv (((SheafOfModules.toSheaf O).obj M).over U)
            (op W) (Multiplicative.ofAdd 0))) =
        (((λ_ (𝟙_ (sliceQuotientObjects J _ _ ((SheafOfModules.toSheaf O).map δ) U))).hom).toIso.hom.hom.hom.app
            (op W))
          (sliceContractedSection J _ _ ((SheafOfModules.toSheaf O).map δ) U
            (𝟙_ (sliceQuotientObjects J _ _ ((SheafOfModules.toSheaf O).map δ) U))
            (𝟙_ (sliceQuotientObjects J _ _ ((SheafOfModules.toSheaf O).map δ) U)) W
            (e.iso.hom.hom.hom.app (op W)
              (abelianSheafToGrpSheafObjEquiv (((SheafOfModules.toSheaf O).obj M).over U)
                (op W) (Multiplicative.ofAdd 0)))
            (e.iso.hom.hom.hom.app (op W)
              (abelianSheafToGrpSheafObjEquiv (((SheafOfModules.toSheaf O).obj M).over U)
                (op W) (Multiplicative.ofAdd 0))))
    rw [hunit' (𝟙_ (sliceQuotientObjects J _ _ ((SheafOfModules.toSheaf O).map δ) U)) W
        (e.iso.hom.hom.hom.app (op W)
          (abelianSheafToGrpSheafObjEquiv (((SheafOfModules.toSheaf O).obj M).over U)
            (op W) (Multiplicative.ofAdd 0)))]

end HodgeAtoms.Stack
