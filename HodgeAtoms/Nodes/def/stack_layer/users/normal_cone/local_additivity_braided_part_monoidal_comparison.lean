module

public meta import HodgeAtoms.Blueprint.Attr

public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.pushforward_functor
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.pushforward_toB.api
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.abelian_quotient_stack_picard
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.abelian_quotient_stack_picard_public.abelianQuotientStack_picardStructure

public section

universe w v u

open CategoryTheory Opposite MonoidalCategory

namespace HodgeAtoms.Stack

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  {A B A' B' : Sheaf J AddCommGrpCat.{w}}

private lemma hunitAux {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
    {A B A' B' : Sheaf J AddCommGrpCat.{w}}
    [∀ V : C, HasWeakSheafify (J.over V) (Type w)]
    [∀ V : C, (J.over V).WEqualsLocallyBijective (Type w)]
    {d : A ⟶ B} {d' : A' ⟶ B'} (U : C)
    [MonoidalCategory (sliceQuotientObjects J A B d U)]
    [MonoidalCategory (sliceQuotientObjects J A' B' d' U)]
    (φ₀ : A.over U ⟶ A'.over U) (φ₁ : B.over U ⟶ B'.over U)
    (comm : ((J.overPullback AddCommGrpCat U).map d) ≫ φ₁ =
      φ₀ ≫ ((J.overPullback AddCommGrpCat U).map d'))
    (eU : QuotientObject.Trivialization J A B d U (𝟙_ (sliceQuotientObjects J A B d U)) 0)
    (eT : QuotientObject.Trivialization J A' B' d' U (𝟙_ (sliceQuotientObjects J A' B' d' U)) 0) :
    ∃ e : (𝟙_ (sliceQuotientObjects J A' B' d' U)) ≅
        (QuotientObject.pushforward φ₀ φ₁ comm).obj (𝟙_ (sliceQuotientObjects J A B d U)),
      ∀ (W : Over U),
        e.hom.toIso.hom.hom.hom.app (op W)
          (eT.iso.hom.hom.hom.app (op W)
            (abelianSheafToGrpSheafObjEquiv (A'.over U) (op W) (Multiplicative.ofAdd 0))) =
        ((𝟙_ (sliceQuotientObjects J A B d U)).torsor.toMap
            ((abelianSheafToGrpSheaf (J.over U)).map φ₀)).hom.app (op W)
          (eU.iso.hom.hom.hom.app (op W)
            (abelianSheafToGrpSheafObjEquiv (A.over U) (op W) (Multiplicative.ofAdd 0))) := by
  classical
  let G := QuotientObject.pushforward φ₀ φ₁ comm
  let φG := (abelianSheafToGrpSheaf (J.over U)).map φ₀
  let I : sliceQuotientObjects J A B d U := 𝟙_ _
  let I' : sliceQuotientObjects J A' B' d' U := 𝟙_ _
  let u (W : Over U) := eU.iso.hom.hom.hom.app (op W)
    (abelianSheafToGrpSheafObjEquiv (A.over U) (op W) (Multiplicative.ofAdd 0))
  let w (W : Over U) := (I.torsor.toMap φG).hom.app (op W) (u W)
  let uT (W : Over U) := eT.iso.hom.hom.hom.app (op W)
    (abelianSheafToGrpSheafObjEquiv (A'.over U) (op W) (Multiplicative.ofAdd 0))
  let sec : (G.obj I).torsor.sheaf.obj.sections :=
    ⟨fun W => w W.unop, by
      intro W Z f
      have h := (eU.iso.hom.hom.hom.naturality_apply f.unop.op
        (abelianSheafToGrpSheafObjEquiv (A.over U) (op W.unop)
          (Multiplicative.ofAdd 0))).symm
      change (G.obj I).torsor.sheaf.obj.map f (w W.unop) = w Z.unop
      change (((I.torsor).map φG).sheaf.obj.map f.unop.op
        (((I.torsor).toMap φG).hom.app (op (W.unop)) (u W.unop))) =
          (((I.torsor).toMap φG).hom.app (op (Z.unop)) (u Z.unop))
      rw [← NatTrans.naturality_apply ((I.torsor).toMap φG).hom f.unop.op (u W.unop)]
      congr 1
      change (I.torsor).sheaf.obj.map f.unop.op
        (eU.iso.hom.hom.hom.app (op W.unop)
          (abelianSheafToGrpSheafObjEquiv (A.over U) (op W.unop)
            (Multiplicative.ofAdd 0))) =
        eU.iso.hom.hom.hom.app (op Z.unop)
          (abelianSheafToGrpSheafObjEquiv (A.over U) (op Z.unop)
            (Multiplicative.ofAdd 0))
      have hn := eU.iso.hom.hom.hom.naturality_apply f.unop.op
        (abelianSheafToGrpSheafObjEquiv (A.over U) (op W.unop)
          (Multiplicative.ofAdd 0))
      erw [abelianSheafToGrpSheaf_map_abelianSheafToGrpSheafObjEquiv] at hn
      simpa using hn.symm⟩
  let lift := (Sheaf.Torsor.trivialHomEquiv (G.obj I).torsor).symm sec
  let unitHom : (I').torsor ⟶ (G.obj I).torsor := eT.iso.inv ≫ lift

  have unitHom_formula (W : Over U) :
      unitHom.hom.hom.app (op W) (uT W) = w W := by
    let a := abelianSheafToGrpSheafObjEquiv (A'.over U) (op W) (Multiplicative.ofAdd 0)
    have hi := congrArg
      (fun k : Sheaf.Torsor.trivial ((abelianSheafToGrpSheaf (J.over U)).obj (A'.over U)) ⟶
        Sheaf.Torsor.trivial ((abelianSheafToGrpSheaf (J.over U)).obj (A'.over U)) =>
        k.hom.hom.app (op W) a) eT.iso.hom_inv_id
    change eT.iso.inv.hom.hom.app (op W) (uT W) = a at hi
    change lift.hom.hom.app (op W) (eT.iso.inv.hom.hom.app (op W) (uT W)) = _
    have ha : a = 1 := by simp only [a, ofAdd_zero, map_one]
    rw [hi, ha, Sheaf.Torsor.trivialHomEquiv_symm_apply_hom_app, one_smul]
  have hw : ∀ (W : Over U), (G.obj I).toB W (w W) = 0 := by
    intro W
    have htoB0 : I.toB W (u W) = 0 := by
      show I.toB W (eU.iso.hom.hom.hom.app (op W)
        (abelianSheafToGrpSheafObjEquiv (A.over U) (op W)
          (Multiplicative.ofAdd 0))) = 0
      change (𝟙_ (sliceQuotientObjects J A B d U)).toB W (eU.iso.hom.hom.hom.app (op W)
        (abelianSheafToGrpSheafObjEquiv (A.over U) (op W)
          (Multiplicative.ofAdd 0))) = 0
      rw [eU.toB_eq]
      simp only [map_zero, add_zero]
    have hs := (Classical.choose_spec (I.exists_unique_pushforward_toB φ₀ φ₁ comm W
      (w W))).1 (𝟙 W) (u W) 0 (by simp; rfl)
    simp only [op_id, Functor.map_id, Functor.map_id_apply, htoB0, map_zero, add_zero] at hs
    change I.pushforwardToB φ₀ φ₁ comm W (w W) = 0
    rw [QuotientObject.pushforwardToB_def]
    exact hs
  have unit_compatible (W : Over U) (p : (I').torsor.sheaf.obj.obj (op W)) :
      (G.obj I).toB W (unitHom.hom.hom.app (op W) p) = (I').toB W p := by
    obtain ⟨a, ha⟩ := MulAction.exists_smul_eq
      (((abelianSheafToGrpSheaf (J.over U)).obj (A'.over U)).obj.obj (op W)) (uT W) p
    obtain ⟨c, rfl⟩ := (abelianSheafToGrpSheafObjEquiv (A'.over U) (op W)).surjective a
    rw [← ha, unitHom.map_smul, unitHom_formula]
    calc
      _ = ((J.overPullback AddCommGrpCat U).map d').hom.app (op W) c.toAdd +
          (G.obj I).toB W (w W) := (G.obj I).equivariant W c.toAdd _
      _ = ((J.overPullback AddCommGrpCat U).map d').hom.app (op W) c.toAdd + (I').toB W (uT W) := by
        congr 1
        rw [hw, eT.toB_eq]
        simp only [map_zero, add_zero]
      _ = _ := (I'.equivariant W c.toAdd (uT W)).symm
  let ε : I' ≅ G.obj I := asIso (show I' ⟶ G.obj I from ⟨asIso unitHom, unit_compatible⟩)
  exact ⟨ε, unitHom_formula⟩

private lemma hcompAux {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
    {A B A' B' : Sheaf J AddCommGrpCat.{w}}
    [∀ V : C, HasWeakSheafify (J.over V) (Type w)]
    [∀ V : C, (J.over V).WEqualsLocallyBijective (Type w)]
    {d : A ⟶ B} {d' : A' ⟶ B'} (U : C)
    [MonoidalCategory (sliceQuotientObjects J A B d U)]
    [MonoidalCategory (sliceQuotientObjects J A' B' d' U)]
    (φ₀ : A.over U ⟶ A'.over U) (φ₁ : B.over U ⟶ B'.over U)
    (comm : ((J.overPullback AddCommGrpCat U).map d) ≫ φ₁ =
      φ₀ ≫ ((J.overPullback AddCommGrpCat U).map d'))
    (μ' : ∀ (x y : sliceQuotientObjects J A' B' d' U) (W : Over U),
      x.torsor.sheaf.obj.obj (op W) → y.torsor.sheaf.obj.obj (op W) →
        (x ⊗ y).torsor.sheaf.obj.obj (op W))
    (hμ'bal : ∀ (x y : sliceQuotientObjects J A' B' d' U) (W : Over U) (a : (A'.over U).obj.obj (op W))
        (p : x.torsor.sheaf.obj.obj (op W)) (q : y.torsor.sheaf.obj.obj (op W)),
      μ' x y W (abelianSheafToGrpSheafObjEquiv (A'.over U) (op W) (Multiplicative.ofAdd a) • p) q =
          abelianSheafToGrpSheafObjEquiv (A'.over U) (op W) (Multiplicative.ofAdd a) •
            μ' x y W p q ∧
        μ' x y W p (abelianSheafToGrpSheafObjEquiv (A'.over U) (op W) (Multiplicative.ofAdd a) • q) =
          abelianSheafToGrpSheafObjEquiv (A'.over U) (op W) (Multiplicative.ofAdd a) •
            μ' x y W p q)
    (hμ'toB : ∀ (x y : sliceQuotientObjects J A' B' d' U) (W : Over U)
        (p : x.torsor.sheaf.obj.obj (op W)) (q : y.torsor.sheaf.obj.obj (op W)),
      (x ⊗ y).toB W (μ' x y W p q) =
        (x.toB W p : ((B'.over U).obj.obj (op W) : Type w)) + y.toB W q)
    (huniv : ∀ (x y : sliceQuotientObjects J A' B' d' U) (T : Sheaf (J.over U) (Type w))
        (ν : ∀ W : Over U,
          x.torsor.sheaf.obj.obj (op W) → y.torsor.sheaf.obj.obj (op W) → T.obj.obj (op W)),
        (∀ {W W' : Over U} (hW : W' ⟶ W)
            (p : x.torsor.sheaf.obj.obj (op W)) (q : y.torsor.sheaf.obj.obj (op W)),
          T.obj.map hW.op (ν W p q) =
            ν W' (x.torsor.sheaf.obj.map hW.op p) (y.torsor.sheaf.obj.map hW.op q)) →
        (∀ (W : Over U) (a : (A'.over U).obj.obj (op W))
            (p : x.torsor.sheaf.obj.obj (op W)) (q : y.torsor.sheaf.obj.obj (op W)),
          ν W (abelianSheafToGrpSheafObjEquiv (A'.over U) (op W) (Multiplicative.ofAdd a) • p) q =
            ν W p (abelianSheafToGrpSheafObjEquiv (A'.over U) (op W) (Multiplicative.ofAdd a) • q)) →
        ∃! φ : (x ⊗ y).torsor.sheaf ⟶ T,
          ∀ (W : Over U) (p : x.torsor.sheaf.obj.obj (op W)) (q : y.torsor.sheaf.obj.obj (op W)),
            φ.hom.app (op W) (μ' x y W p q) = ν W p q)
    (μ : ∀ (x y : sliceQuotientObjects J A B d U) (W : Over U),
      x.torsor.sheaf.obj.obj (op W) → y.torsor.sheaf.obj.obj (op W) →
        (x ⊗ y).torsor.sheaf.obj.obj (op W))
    (hμnat : ∀ (x y : sliceQuotientObjects J A B d U) {W W' : Over U} (h : W' ⟶ W)
        (p : x.torsor.sheaf.obj.obj (op W)) (q : y.torsor.sheaf.obj.obj (op W)),
      (x ⊗ y).torsor.sheaf.obj.map h.op (μ x y W p q) =
        μ x y W' (x.torsor.sheaf.obj.map h.op p) (y.torsor.sheaf.obj.map h.op q))
    (hμbal : ∀ (x y : sliceQuotientObjects J A B d U) (W : Over U) (a : (A.over U).obj.obj (op W))
        (p : x.torsor.sheaf.obj.obj (op W)) (q : y.torsor.sheaf.obj.obj (op W)),
      μ x y W (abelianSheafToGrpSheafObjEquiv (A.over U) (op W) (Multiplicative.ofAdd a) • p) q =
          abelianSheafToGrpSheafObjEquiv (A.over U) (op W) (Multiplicative.ofAdd a) •
            μ x y W p q ∧
        μ x y W p (abelianSheafToGrpSheafObjEquiv (A.over U) (op W) (Multiplicative.ofAdd a) • q) =
          abelianSheafToGrpSheafObjEquiv (A.over U) (op W) (Multiplicative.ofAdd a) •
            μ x y W p q)
    (hμtoB : ∀ (x y : sliceQuotientObjects J A B d U) (W : Over U)
        (p : x.torsor.sheaf.obj.obj (op W)) (q : y.torsor.sheaf.obj.obj (op W)),
      (x ⊗ y).toB W (μ x y W p q) =
        (x.toB W p : ((B.over U).obj.obj (op W) : Type w)) + y.toB W q) :
    ∀ (x y : sliceQuotientObjects J A B d U),
      ∃ e : (QuotientObject.pushforward φ₀ φ₁ comm).obj x ⊗ (QuotientObject.pushforward φ₀ φ₁ comm).obj y ≅
        (QuotientObject.pushforward φ₀ φ₁ comm).obj (x ⊗ y), ∀ (W : Over U)
        (p : x.torsor.sheaf.obj.obj (op W)) (q : y.torsor.sheaf.obj.obj (op W)),
        e.hom.toIso.hom.hom.hom.app (op W)
          (μ' ((QuotientObject.pushforward φ₀ φ₁ comm).obj x)
            ((QuotientObject.pushforward φ₀ φ₁ comm).obj y) W
            (((x.torsor).toMap ((abelianSheafToGrpSheaf (J.over U)).map φ₀)).hom.app (op W) p)
            (((y.torsor).toMap ((abelianSheafToGrpSheaf (J.over U)).map φ₀)).hom.app (op W) q)) =
        (((x ⊗ y).torsor).toMap ((abelianSheafToGrpSheaf (J.over U)).map φ₀)).hom.app (op W)
          (μ x y W p q) := by
  classical
  let G := QuotientObject.pushforward φ₀ φ₁ comm
  let φG := (abelianSheafToGrpSheaf (J.over U)).map φ₀
  intro x y
  let v : ∀ (Z : Over U), x.torsor.sheaf.obj.obj (op Z) → y.torsor.sheaf.obj.obj (op Z) →
      (A'.over U).obj.obj (op Z) → (A'.over U).obj.obj (op Z) →
        ((x ⊗ y).torsor.map φG).sheaf.obj.obj (op Z) :=
    fun Z p0 q0 ν1 ν2 =>
      abelianSheafToGrpSheafObjEquiv (A'.over U) (op Z) (Multiplicative.ofAdd (ν1 + ν2)) •
        ((x ⊗ y).torsor.toMap φG).hom.app (op Z) (μ x y Z p0 q0)
  have hvi : ∀ (Z : Over U) (p0 : x.torsor.sheaf.obj.obj (op Z)) (q0 : y.torsor.sheaf.obj.obj (op Z))
      (ν1 ν2 : (A'.over U).obj.obj (op Z))
      (p0' : x.torsor.sheaf.obj.obj (op Z)) (q0' : y.torsor.sheaf.obj.obj (op Z))
      (ν1' ν2' : (A'.over U).obj.obj (op Z)),
      abelianSheafToGrpSheafObjEquiv (A'.over U) (op Z) (Multiplicative.ofAdd ν1) •
        (x.torsor.toMap φG).hom.app (op Z) p0 =
      abelianSheafToGrpSheafObjEquiv (A'.over U) (op Z) (Multiplicative.ofAdd ν1') •
        (x.torsor.toMap φG).hom.app (op Z) p0' →
      abelianSheafToGrpSheafObjEquiv (A'.over U) (op Z) (Multiplicative.ofAdd ν2) •
        (y.torsor.toMap φG).hom.app (op Z) q0 =
      abelianSheafToGrpSheafObjEquiv (A'.over U) (op Z) (Multiplicative.ofAdd ν2') •
        (y.torsor.toMap φG).hom.app (op Z) q0' →
      v Z p0 q0 ν1 ν2 = v Z p0' q0' ν1' ν2' := by
    intro Z p0 q0 ν1 ν2 p0' q0' ν1' ν2' hP hQ
    obtain ⟨g, hg⟩ := MulAction.exists_smul_eq
      (((abelianSheafToGrpSheaf (J.over U)).obj (A.over U)).obj.obj (op Z)) p0 p0'
    obtain ⟨α, rfl⟩ := (abelianSheafToGrpSheafObjEquiv (A.over U) (op Z)).surjective g
    obtain ⟨k, hk⟩ := MulAction.exists_smul_eq
      (((abelianSheafToGrpSheaf (J.over U)).obj (A.over U)).obj.obj (op Z)) q0 q0'
    obtain ⟨β, rfl⟩ := (abelianSheafToGrpSheafObjEquiv (A.over U) (op Z)).surjective k
    rw [← hg] at hP
    rw [← hk] at hQ
    rw [Sheaf.Torsor.toMap_smul,
      abelianSheafToGrpSheaf_map_hom_app_abelianSheafToGrpSheafObjEquiv, smul_smul,
      ← map_mul] at hP
    rw [Sheaf.Torsor.toMap_smul,
      abelianSheafToGrpSheaf_map_hom_app_abelianSheafToGrpSheafObjEquiv, smul_smul,
      ← map_mul] at hQ
    have h3 : ν1 = ν1' + φ₀.hom.app (op Z) α.toAdd := by
      have h2 := (x.torsor.map φG).smul_left_injective _ hP
      rw [← ofAdd_add] at h2
      exact Multiplicative.ofAdd.injective
        ((abelianSheafToGrpSheafObjEquiv (A'.over U) (op Z)).injective h2)
    have h4 : ν2 = ν2' + φ₀.hom.app (op Z) β.toAdd := by
      have h2 := (y.torsor.map φG).smul_left_injective _ hQ
      rw [← ofAdd_add] at h2
      exact Multiplicative.ofAdd.injective
        ((abelianSheafToGrpSheafObjEquiv (A'.over U) (op Z)).injective h2)
    have hμ' : μ x y Z p0' q0' =
        abelianSheafToGrpSheafObjEquiv (A.over U) (op Z)
          (Multiplicative.ofAdd (α.toAdd + β.toAdd)) •
          μ x y Z p0 q0 := by
      have hbal := hμbal
      have e1 : μ x y Z (abelianSheafToGrpSheafObjEquiv (A.over U) (op Z) α • p0)
          (abelianSheafToGrpSheafObjEquiv (A.over U) (op Z) β • q0) =
        abelianSheafToGrpSheafObjEquiv (A.over U) (op Z) α •
          μ x y Z p0 (abelianSheafToGrpSheafObjEquiv (A.over U) (op Z) β • q0) :=
        (hbal x y Z α.toAdd p0
          (abelianSheafToGrpSheafObjEquiv (A.over U) (op Z) β • q0)).1
      have e2 : μ x y Z p0 (abelianSheafToGrpSheafObjEquiv (A.over U) (op Z) β • q0) =
          abelianSheafToGrpSheafObjEquiv (A.over U) (op Z) β • μ x y Z p0 q0 :=
        (hbal x y Z β.toAdd p0 q0).2
      have key : α * β = Multiplicative.ofAdd (α.toAdd + β.toAdd) := by
        rw [ofAdd_add, ofAdd_toAdd, ofAdd_toAdd]
      rw [← hg, ← hk, e1, e2, smul_smul, ← map_mul, key]
    have ht : ((x ⊗ y).torsor.toMap φG).hom.app (op Z) (μ x y Z p0' q0') =
        abelianSheafToGrpSheafObjEquiv (A'.over U) (op Z)
          (Multiplicative.ofAdd (φ₀.hom.app (op Z) (α.toAdd + β.toAdd))) •
          ((x ⊗ y).torsor.toMap φG).hom.app (op Z) (μ x y Z p0 q0) := by
      rw [hμ', Sheaf.Torsor.toMap_smul,
        abelianSheafToGrpSheaf_map_hom_app_abelianSheafToGrpSheafObjEquiv]
      simp only [toAdd_ofAdd]
    show abelianSheafToGrpSheafObjEquiv (A'.over U) (op Z)
        (Multiplicative.ofAdd (ν1 + ν2)) •
        ((x ⊗ y).torsor.toMap φG).hom.app (op Z) (μ x y Z p0 q0) =
      abelianSheafToGrpSheafObjEquiv (A'.over U) (op Z)
        (Multiplicative.ofAdd (ν1' + ν2')) •
        ((x ⊗ y).torsor.toMap φG).hom.app (op Z) (μ x y Z p0' q0')
    rw [ht, smul_smul, ← map_mul, ← ofAdd_add]
    have hcoeff : ν1 + ν2 =
        ν1' + ν2' + φ₀.hom.app (op Z) (α.toAdd + β.toAdd) := by
      rw [h3, h4, map_add]
      abel
    rw [hcoeff]
  have hrnP : ∀ {P : Sheaf.Torsor ((abelianSheafToGrpSheaf (J.over U)).obj (A.over U))}
      (Y Z : Over U) (f : Z ⟶ Y) (p : P.sheaf.obj.obj (op Y))
      (ν : (A'.over U).obj.obj (op Y)),
      (P.map φG).sheaf.obj.map f.op
        (abelianSheafToGrpSheafObjEquiv (A'.over U) (op Y) (Multiplicative.ofAdd ν) •
          (P.toMap φG).hom.app (op Y) p) =
      abelianSheafToGrpSheafObjEquiv (A'.over U) (op Z)
        (Multiplicative.ofAdd ((A'.over U).obj.map f.op ν)) •
        (P.toMap φG).hom.app (op Z) (P.sheaf.obj.map f.op p) := by
    intro P Y Z f p ν
    rw [(P.map φG).map_smul,
      abelianSheafToGrpSheaf_map_abelianSheafToGrpSheafObjEquiv]
    congr 1
    exact (NatTrans.naturality_apply (P.toMap φG).hom f.op p).symm
  have hrn : ∀ (Y Z : Over U) (f : Z ⟶ Y)
      (p0 : x.torsor.sheaf.obj.obj (op Y)) (q0 : y.torsor.sheaf.obj.obj (op Y))
      (ν1 ν2 : (A'.over U).obj.obj (op Y)),
      ((x ⊗ y).torsor.map φG).sheaf.obj.map f.op (v Y p0 q0 ν1 ν2) =
      v Z (x.torsor.sheaf.obj.map f.op p0) (y.torsor.sheaf.obj.map f.op q0)
        ((A'.over U).obj.map f.op ν1) ((A'.over U).obj.map f.op ν2) := by
    intro Y Z f p0 q0 ν1 ν2
    show ((x ⊗ y).torsor.map φG).sheaf.obj.map f.op
        (abelianSheafToGrpSheafObjEquiv (A'.over U) (op Y)
          (Multiplicative.ofAdd (ν1 + ν2)) •
          ((x ⊗ y).torsor.toMap φG).hom.app (op Y) (μ x y Y p0 q0)) =
      abelianSheafToGrpSheafObjEquiv (A'.over U) (op Z)
        (Multiplicative.ofAdd ((A'.over U).obj.map f.op ν1 + (A'.over U).obj.map f.op ν2)) •
        ((x ⊗ y).torsor.toMap φG).hom.app (op Z)
          (μ x y Z (x.torsor.sheaf.obj.map f.op p0) (y.torsor.sheaf.obj.map f.op q0))
    have hμnat : (x ⊗ y).torsor.sheaf.obj.map f.op (μ x y Y p0 q0) =
        μ x y Z (x.torsor.sheaf.obj.map f.op p0) (y.torsor.sheaf.obj.map f.op q0) :=
      hμnat x y f p0 q0
    rw [((x ⊗ y).torsor.map φG).map_smul,
      abelianSheafToGrpSheaf_map_abelianSheafToGrpSheafObjEquiv,
      ← NatTrans.naturality_apply ((x ⊗ y).torsor.toMap φG).hom f.op (μ x y Y p0 q0),
      hμnat]
    simp only [toAdd_ofAdd, map_add]
  let S : ∀ (W : Over U), Sieve W := fun W =>
    Sieve.ofObjects (fun V : {V : Over U // Nonempty (x.torsor.sheaf.obj.obj (op V))} =>
      V.val) W ⊓
    Sieve.ofObjects (fun V : {V : Over U // Nonempty (y.torsor.sheaf.obj.obj (op V))} =>
      V.val) W
  have hS : ∀ (W : Over U), S W ∈ (J.over U) W := fun W =>
    (J.over U).intersection_covering (x.torsor.coversTop W) (y.torsor.coversTop W)
  have hex : ∀ (W : Over U) (p' : (x.torsor.map φG).sheaf.obj.obj (op W))
      (q' : (y.torsor.map φG).sheaf.obj.obj (op W)) (Z : Over U) (f : Z ⟶ W),
      S W f →
      ∃ (p0 : x.torsor.sheaf.obj.obj (op Z)) (q0 : y.torsor.sheaf.obj.obj (op Z))
        (ν1 ν2 : (A'.over U).obj.obj (op Z)),
        (x.torsor.map φG).sheaf.obj.map f.op p' =
          abelianSheafToGrpSheafObjEquiv (A'.over U) (op Z)
            (Multiplicative.ofAdd ν1) • (x.torsor.toMap φG).hom.app (op Z) p0 ∧
        (y.torsor.map φG).sheaf.obj.map f.op q' =
          abelianSheafToGrpSheafObjEquiv (A'.over U) (op Z)
            (Multiplicative.ofAdd ν2) • (y.torsor.toMap φG).hom.app (op Z) q0 := by
    intro W p' q' Z f hf
    obtain ⟨⟨⟨X, ⟨px⟩⟩, ⟨i⟩⟩, ⟨⟨Y, ⟨qy⟩⟩, ⟨j⟩⟩⟩ := hf
    let p0 := x.torsor.sheaf.obj.map i.op px
    let q0 := y.torsor.sheaf.obj.map j.op qy
    obtain ⟨g1, hg1⟩ := MulAction.exists_smul_eq
      (((abelianSheafToGrpSheaf (J.over U)).obj (A'.over U)).obj.obj (op Z))
      ((x.torsor.toMap φG).hom.app (op Z) p0)
      ((x.torsor.map φG).sheaf.obj.map f.op p')
    obtain ⟨ν1, hν1⟩ := (abelianSheafToGrpSheafObjEquiv (A'.over U) (op Z)).surjective g1
    obtain ⟨g2, hg2⟩ := MulAction.exists_smul_eq
      (((abelianSheafToGrpSheaf (J.over U)).obj (A'.over U)).obj.obj (op Z))
      ((y.torsor.toMap φG).hom.app (op Z) q0)
      ((y.torsor.map φG).sheaf.obj.map f.op q')
    obtain ⟨ν2, hν2⟩ := (abelianSheafToGrpSheafObjEquiv (A'.over U) (op Z)).surjective g2
    rw [← hν1] at hg1
    rw [← hν2] at hg2
    exact ⟨p0, q0, ν1, ν2, hg1.symm, hg2.symm⟩
  let p0of : ∀ (W : Over U) (p' : (x.torsor.map φG).sheaf.obj.obj (op W))
      (q' : (y.torsor.map φG).sheaf.obj.obj (op W)) (Z : Over U) (f : Z ⟶ W),
      S W f → x.torsor.sheaf.obj.obj (op Z) :=
    fun W p' q' Z f hf => Classical.choose (hex W p' q' Z f hf)
  let q0of : ∀ (W : Over U) (p' : (x.torsor.map φG).sheaf.obj.obj (op W))
      (q' : (y.torsor.map φG).sheaf.obj.obj (op W)) (Z : Over U) (f : Z ⟶ W),
      S W f → y.torsor.sheaf.obj.obj (op Z) :=
    fun W p' q' Z f hf =>
      Classical.choose (Classical.choose_spec (hex W p' q' Z f hf))
  let ν1of : ∀ (W : Over U) (p' : (x.torsor.map φG).sheaf.obj.obj (op W))
      (q' : (y.torsor.map φG).sheaf.obj.obj (op W)) (Z : Over U) (f : Z ⟶ W),
      S W f → (A'.over U).obj.obj (op Z) :=
    fun W p' q' Z f hf =>
      Classical.choose (Classical.choose_spec
        (Classical.choose_spec (hex W p' q' Z f hf)))
  let ν2of : ∀ (W : Over U) (p' : (x.torsor.map φG).sheaf.obj.obj (op W))
      (q' : (y.torsor.map φG).sheaf.obj.obj (op W)) (Z : Over U) (f : Z ⟶ W),
      S W f → (A'.over U).obj.obj (op Z) :=
    fun W p' q' Z f hf =>
      Classical.choose (Classical.choose_spec (Classical.choose_spec
        (Classical.choose_spec (hex W p' q' Z f hf))))
  let hrep : ∀ (W : Over U) (p' : (x.torsor.map φG).sheaf.obj.obj (op W))
      (q' : (y.torsor.map φG).sheaf.obj.obj (op W)) (Z : Over U) (f : Z ⟶ W)
      (hf : S W f),
      (x.torsor.map φG).sheaf.obj.map f.op p' =
        abelianSheafToGrpSheafObjEquiv (A'.over U) (op Z)
          (Multiplicative.ofAdd (ν1of W p' q' Z f hf)) •
          (x.torsor.toMap φG).hom.app (op Z) (p0of W p' q' Z f hf) ∧
      (y.torsor.map φG).sheaf.obj.map f.op q' =
        abelianSheafToGrpSheafObjEquiv (A'.over U) (op Z)
          (Multiplicative.ofAdd (ν2of W p' q' Z f hf)) •
          (y.torsor.toMap φG).hom.app (op Z) (q0of W p' q' Z f hf) :=
    fun W p' q' Z f hf =>
      Classical.choose_spec (Classical.choose_spec (Classical.choose_spec
        (Classical.choose_spec (hex W p' q' Z f hf))))
  let fam : ∀ (W : Over U) (p' : (x.torsor.map φG).sheaf.obj.obj (op W))
      (q' : (y.torsor.map φG).sheaf.obj.obj (op W)),
      Presieve.FamilyOfElements ((x ⊗ y).torsor.map φG).sheaf.obj (S W).arrows :=
    fun W p' q' Z f hf => v Z (p0of W p' q' Z f hf) (q0of W p' q' Z f hf)
      (ν1of W p' q' Z f hf) (ν2of W p' q' Z f hf)
  have hcompat : ∀ (W : Over U) (p' : (x.torsor.map φG).sheaf.obj.obj (op W))
      (q' : (y.torsor.map φG).sheaf.obj.obj (op W)), (fam W p' q').Compatible := by
    intro W p' q'
    refine (Presieve.compatible_iff_sieveCompatible (fam W p' q')).mpr ?_
    intro Y Z f g hf
    change v Z (p0of W p' q' Z (g ≫ f) ((S W).downward_closed hf g))
        (q0of W p' q' Z (g ≫ f) ((S W).downward_closed hf g))
        (ν1of W p' q' Z (g ≫ f) ((S W).downward_closed hf g))
        (ν2of W p' q' Z (g ≫ f) ((S W).downward_closed hf g)) =
      ((x ⊗ y).torsor.map φG).sheaf.obj.map g.op
        (v Y (p0of W p' q' Y f hf) (q0of W p' q' Y f hf)
          (ν1of W p' q' Y f hf) (ν2of W p' q' Y f hf))
    rw [hrn Y Z g (p0of W p' q' Y f hf) (q0of W p' q' Y f hf)
      (ν1of W p' q' Y f hf) (ν2of W p' q' Y f hf)]
    have B'1 : (x.torsor.map φG).sheaf.obj.map (g ≫ f).op p' =
        abelianSheafToGrpSheafObjEquiv (A'.over U) (op Z)
          (Multiplicative.ofAdd ((A'.over U).obj.map g.op (ν1of W p' q' Y f hf))) •
          (x.torsor.toMap φG).hom.app (op Z)
            (x.torsor.sheaf.obj.map g.op (p0of W p' q' Y f hf)) := by
      rw [op_comp, Functor.map_comp, types_comp_apply, (hrep W p' q' Y f hf).1,
        hrnP (P := x.torsor) Y Z g (p0of W p' q' Y f hf) (ν1of W p' q' Y f hf)]
    have B'2 : (y.torsor.map φG).sheaf.obj.map (g ≫ f).op q' =
        abelianSheafToGrpSheafObjEquiv (A'.over U) (op Z)
          (Multiplicative.ofAdd ((A'.over U).obj.map g.op (ν2of W p' q' Y f hf))) •
          (y.torsor.toMap φG).hom.app (op Z)
            (y.torsor.sheaf.obj.map g.op (q0of W p' q' Y f hf)) := by
      rw [op_comp, Functor.map_comp, types_comp_apply, (hrep W p' q' Y f hf).2,
        hrnP (P := y.torsor) Y Z g (q0of W p' q' Y f hf) (ν2of W p' q' Y f hf)]
    apply hvi Z (p0of W p' q' Z (g ≫ f) ((S W).downward_closed hf g))
      (q0of W p' q' Z (g ≫ f) ((S W).downward_closed hf g))
      (ν1of W p' q' Z (g ≫ f) ((S W).downward_closed hf g))
      (ν2of W p' q' Z (g ≫ f) ((S W).downward_closed hf g))
      (x.torsor.sheaf.obj.map g.op (p0of W p' q' Y f hf))
      (y.torsor.sheaf.obj.map g.op (q0of W p' q' Y f hf))
      ((A'.over U).obj.map g.op (ν1of W p' q' Y f hf))
      ((A'.over U).obj.map g.op (ν2of W p' q' Y f hf))
    · exact (hrep W p' q' Z (g ≫ f) ((S W).downward_closed hf g)).1.symm.trans B'1
    · exact (hrep W p' q' Z (g ≫ f) ((S W).downward_closed hf g)).2.symm.trans B'2
  let ν : ∀ (W : Over U), (x.torsor.map φG).sheaf.obj.obj (op W) →
      (y.torsor.map φG).sheaf.obj.obj (op W) →
        ((x ⊗ y).torsor.map φG).sheaf.obj.obj (op W) :=
    fun W p' q' => ((x ⊗ y).torsor.map φG).sheaf.property.isSheafFor (S W)
      (hS W) |>.amalgamate (fam W p' q') (hcompat W p' q')
  have hνmap : ∀ (W : Over U) (p' : (x.torsor.map φG).sheaf.obj.obj (op W))
      (q' : (y.torsor.map φG).sheaf.obj.obj (op W)) (Z : Over U) (f : Z ⟶ W)
      (hf : S W f),
      ((x ⊗ y).torsor.map φG).sheaf.obj.map f.op (ν W p' q') =
      fam W p' q' f hf := by
    intro W p' q' Z f hf
    exact Presieve.IsSheafFor.valid_glue
      (((x ⊗ y).torsor.map φG).sheaf.property.isSheafFor (S W) (hS W))
      (hcompat W p' q') f hf
  have hνrep : ∀ (W : Over U) (p : x.torsor.sheaf.obj.obj (op W))
      (q : y.torsor.sheaf.obj.obj (op W)) (ν1 ν2 : (A'.over U).obj.obj (op W)),
      ν W (abelianSheafToGrpSheafObjEquiv (A'.over U) (op W)
          (Multiplicative.ofAdd ν1) • (x.torsor.toMap φG).hom.app (op W) p)
        (abelianSheafToGrpSheafObjEquiv (A'.over U) (op W)
          (Multiplicative.ofAdd ν2) • (y.torsor.toMap φG).hom.app (op W) q) =
      v W p q ν1 ν2 := by
    intro W p q ν1 ν2
    apply (((x ⊗ y).torsor.map φG).sheaf.property.isSheafFor (S W)
      (hS W)).isSeparatedFor.ext
    intro Z f hf
    rw [hνmap W _ _ Z f hf, hrn W Z f p q ν1 ν2]
    show v Z (p0of W (abelianSheafToGrpSheafObjEquiv (A'.over U) (op W)
            (Multiplicative.ofAdd ν1) • (x.torsor.toMap φG).hom.app (op W) p)
          (abelianSheafToGrpSheafObjEquiv (A'.over U) (op W)
            (Multiplicative.ofAdd ν2) • (y.torsor.toMap φG).hom.app (op W) q)
          Z f hf)
        (q0of W (abelianSheafToGrpSheafObjEquiv (A'.over U) (op W)
            (Multiplicative.ofAdd ν1) • (x.torsor.toMap φG).hom.app (op W) p)
          (abelianSheafToGrpSheafObjEquiv (A'.over U) (op W)
            (Multiplicative.ofAdd ν2) • (y.torsor.toMap φG).hom.app (op W) q)
          Z f hf)
        (ν1of W (abelianSheafToGrpSheafObjEquiv (A'.over U) (op W)
            (Multiplicative.ofAdd ν1) • (x.torsor.toMap φG).hom.app (op W) p)
          (abelianSheafToGrpSheafObjEquiv (A'.over U) (op W)
            (Multiplicative.ofAdd ν2) • (y.torsor.toMap φG).hom.app (op W) q)
          Z f hf)
        (ν2of W (abelianSheafToGrpSheafObjEquiv (A'.over U) (op W)
            (Multiplicative.ofAdd ν1) • (x.torsor.toMap φG).hom.app (op W) p)
          (abelianSheafToGrpSheafObjEquiv (A'.over U) (op W)
            (Multiplicative.ofAdd ν2) • (y.torsor.toMap φG).hom.app (op W) q)
          Z f hf) =
      v Z (x.torsor.sheaf.obj.map f.op p) (y.torsor.sheaf.obj.map f.op q)
        ((A'.over U).obj.map f.op ν1) ((A'.over U).obj.map f.op ν2)
    apply hvi Z
    · exact (hrep W _ _ Z f hf).1.symm.trans
        (hrnP (P := x.torsor) W Z f p ν1)
    · exact (hrep W _ _ Z f hf).2.symm.trans
        (hrnP (P := y.torsor) W Z f q ν2)
  have hνnat : ∀ {W W' : Over U} (hh : W' ⟶ W)
      (p' : (x.torsor.map φG).sheaf.obj.obj (op W))
      (q' : (y.torsor.map φG).sheaf.obj.obj (op W)),
      ((x ⊗ y).torsor.map φG).sheaf.obj.map hh.op (ν W p' q') =
      ν W' ((x.torsor.map φG).sheaf.obj.map hh.op p')
        ((y.torsor.map φG).sheaf.obj.map hh.op q') := by
    intro W W' hh p' q'
    apply (((x ⊗ y).torsor.map φG).sheaf.property.isSheafFor ((S W).pullback hh)
      ((J.over U).pullback_stable hh (hS W))).isSeparatedFor.ext
    intro Z g hg
    rw [← Functor.map_comp_apply, ← op_comp, hνmap W p' q' Z (g ≫ hh) hg,
      hνmap W' _ _ Z g hg]
    have B'1 : (x.torsor.map φG).sheaf.obj.map (g ≫ hh).op p' =
        abelianSheafToGrpSheafObjEquiv (A'.over U) (op Z)
          (Multiplicative.ofAdd (ν1of W' ((x.torsor.map φG).sheaf.obj.map hh.op p')
            ((y.torsor.map φG).sheaf.obj.map hh.op q') Z g hg)) •
          (x.torsor.toMap φG).hom.app (op Z)
            (p0of W' ((x.torsor.map φG).sheaf.obj.map hh.op p')
              ((y.torsor.map φG).sheaf.obj.map hh.op q') Z g hg) := by
      rw [op_comp, Functor.map_comp, types_comp_apply]
      exact (hrep W' _ _ Z g hg).1
    have B'2 : (y.torsor.map φG).sheaf.obj.map (g ≫ hh).op q' =
        abelianSheafToGrpSheafObjEquiv (A'.over U) (op Z)
          (Multiplicative.ofAdd (ν2of W' ((x.torsor.map φG).sheaf.obj.map hh.op p')
            ((y.torsor.map φG).sheaf.obj.map hh.op q') Z g hg)) •
          (y.torsor.toMap φG).hom.app (op Z)
            (q0of W' ((x.torsor.map φG).sheaf.obj.map hh.op p')
              ((y.torsor.map φG).sheaf.obj.map hh.op q') Z g hg) := by
      rw [op_comp, Functor.map_comp, types_comp_apply]
      exact (hrep W' _ _ Z g hg).2
    show v Z (p0of W p' q' Z (g ≫ hh) hg) (q0of W p' q' Z (g ≫ hh) hg)
        (ν1of W p' q' Z (g ≫ hh) hg) (ν2of W p' q' Z (g ≫ hh) hg) =
      v Z (p0of W' ((x.torsor.map φG).sheaf.obj.map hh.op p')
          ((y.torsor.map φG).sheaf.obj.map hh.op q') Z g hg)
        (q0of W' ((x.torsor.map φG).sheaf.obj.map hh.op p')
          ((y.torsor.map φG).sheaf.obj.map hh.op q') Z g hg)
        (ν1of W' ((x.torsor.map φG).sheaf.obj.map hh.op p')
          ((y.torsor.map φG).sheaf.obj.map hh.op q') Z g hg)
        (ν2of W' ((x.torsor.map φG).sheaf.obj.map hh.op p')
          ((y.torsor.map φG).sheaf.obj.map hh.op q') Z g hg)
    apply hvi Z
    · exact (hrep W p' q' Z (g ≫ hh) hg).1.symm.trans B'1
    · exact (hrep W p' q' Z (g ≫ hh) hg).2.symm.trans B'2
  have hνbal : ∀ (W : Over U) (a : (A'.over U).obj.obj (op W))
      (p' : (x.torsor.map φG).sheaf.obj.obj (op W))
      (q' : (y.torsor.map φG).sheaf.obj.obj (op W)),
      ν W (abelianSheafToGrpSheafObjEquiv (A'.over U) (op W)
          (Multiplicative.ofAdd a) • p') q' =
      ν W p' (abelianSheafToGrpSheafObjEquiv (A'.over U) (op W)
          (Multiplicative.ofAdd a) • q') := by
    intro W a p' q'
    apply (((x ⊗ y).torsor.map φG).sheaf.property.isSheafFor (S W)
      (hS W)).isSeparatedFor.ext
    intro Z f hf
    rw [hνmap W _ _ Z f hf, hνmap W _ _ Z f hf]
    have B1 : (x.torsor.map φG).sheaf.obj.map f.op
          (abelianSheafToGrpSheafObjEquiv (A'.over U) (op W)
            (Multiplicative.ofAdd a) • p') =
        abelianSheafToGrpSheafObjEquiv (A'.over U) (op Z)
          (Multiplicative.ofAdd
            ((A'.over U).obj.map f.op a + (ν1of W p' q' Z f hf))) •
          (x.torsor.toMap φG).hom.app (op Z) (p0of W p' q' Z f hf) := by
      rw [(x.torsor.map φG).map_smul,
        abelianSheafToGrpSheaf_map_abelianSheafToGrpSheafObjEquiv,
        (hrep W p' q' Z f hf).1, smul_smul, ← map_mul, ← ofAdd_add]
      simp only [toAdd_ofAdd]
    have B2 : (y.torsor.map φG).sheaf.obj.map f.op
          (abelianSheafToGrpSheafObjEquiv (A'.over U) (op W)
            (Multiplicative.ofAdd a) • q') =
        abelianSheafToGrpSheafObjEquiv (A'.over U) (op Z)
          (Multiplicative.ofAdd
            ((A'.over U).obj.map f.op a + (ν2of W p' q' Z f hf))) •
          (y.torsor.toMap φG).hom.app (op Z) (q0of W p' q' Z f hf) := by
      rw [(y.torsor.map φG).map_smul,
        abelianSheafToGrpSheaf_map_abelianSheafToGrpSheafObjEquiv,
        (hrep W p' q' Z f hf).2, smul_smul, ← map_mul, ← ofAdd_add]
      simp only [toAdd_ofAdd]
    have C1 : fam W (abelianSheafToGrpSheafObjEquiv (A'.over U) (op W)
          (Multiplicative.ofAdd a) • p') q' f hf =
        v Z (p0of W p' q' Z f hf) (q0of W p' q' Z f hf)
          ((A'.over U).obj.map f.op a + (ν1of W p' q' Z f hf))
          (ν2of W p' q' Z f hf) := by
      apply hvi Z
      · exact (hrep W _ _ Z f hf).1.symm.trans B1
      · exact (hrep W _ _ Z f hf).2.symm.trans (hrep W p' q' Z f hf).2
    have C2 : fam W p' (abelianSheafToGrpSheafObjEquiv (A'.over U) (op W)
          (Multiplicative.ofAdd a) • q') f hf =
        v Z (p0of W p' q' Z f hf) (q0of W p' q' Z f hf)
          (ν1of W p' q' Z f hf)
          ((A'.over U).obj.map f.op a + (ν2of W p' q' Z f hf)) := by
      apply hvi Z
      · exact (hrep W _ _ Z f hf).1.symm.trans (hrep W p' q' Z f hf).1
      · exact (hrep W _ _ Z f hf).2.symm.trans B2
    rw [C1, C2]
    show abelianSheafToGrpSheafObjEquiv (A'.over U) (op Z)
        (Multiplicative.ofAdd
          ((A'.over U).obj.map f.op a + (ν1of W p' q' Z f hf) +
            (ν2of W p' q' Z f hf))) •
        ((x ⊗ y).torsor.toMap φG).hom.app (op Z)
          (μ x y Z (p0of W p' q' Z f hf) (q0of W p' q' Z f hf)) =
      abelianSheafToGrpSheafObjEquiv (A'.over U) (op Z)
        (Multiplicative.ofAdd
          ((ν1of W p' q' Z f hf) +
            ((A'.over U).obj.map f.op a + (ν2of W p' q' Z f hf)))) •
        ((x ⊗ y).torsor.toMap φG).hom.app (op Z)
          (μ x y Z (p0of W p' q' Z f hf) (q0of W p' q' Z f hf))
    congr 1
    congr 1
    abel
  have hνshift : ∀ (W : Over U) (a : (A'.over U).obj.obj (op W))
      (p' : (x.torsor.map φG).sheaf.obj.obj (op W))
      (q' : (y.torsor.map φG).sheaf.obj.obj (op W)),
      ν W (abelianSheafToGrpSheafObjEquiv (A'.over U) (op W)
          (Multiplicative.ofAdd a) • p') q' =
      abelianSheafToGrpSheafObjEquiv (A'.over U) (op W)
        (Multiplicative.ofAdd a) • ν W p' q' := by
    intro W a p' q'
    apply (((x ⊗ y).torsor.map φG).sheaf.property.isSheafFor (S W)
      (hS W)).isSeparatedFor.ext
    intro Z f hf
    have B1 : (x.torsor.map φG).sheaf.obj.map f.op
          (abelianSheafToGrpSheafObjEquiv (A'.over U) (op W)
            (Multiplicative.ofAdd a) • p') =
        abelianSheafToGrpSheafObjEquiv (A'.over U) (op Z)
          (Multiplicative.ofAdd
            ((A'.over U).obj.map f.op a + (ν1of W p' q' Z f hf))) •
          (x.torsor.toMap φG).hom.app (op Z) (p0of W p' q' Z f hf) := by
      rw [(x.torsor.map φG).map_smul,
        abelianSheafToGrpSheaf_map_abelianSheafToGrpSheafObjEquiv,
        (hrep W p' q' Z f hf).1, smul_smul, ← map_mul, ← ofAdd_add]
      simp only [toAdd_ofAdd]
    have C1 : fam W (abelianSheafToGrpSheafObjEquiv (A'.over U) (op W)
          (Multiplicative.ofAdd a) • p') q' f hf =
        v Z (p0of W p' q' Z f hf) (q0of W p' q' Z f hf)
          ((A'.over U).obj.map f.op a + (ν1of W p' q' Z f hf))
          (ν2of W p' q' Z f hf) := by
      apply hvi Z
      · exact (hrep W _ _ Z f hf).1.symm.trans B1
      · exact (hrep W _ _ Z f hf).2.symm.trans (hrep W p' q' Z f hf).2
    rw [hνmap W _ _ Z f hf, C1]
    rw [((x ⊗ y).torsor.map φG).map_smul,
      abelianSheafToGrpSheaf_map_abelianSheafToGrpSheafObjEquiv,
      hνmap W p' q' Z f hf]
    show abelianSheafToGrpSheafObjEquiv (A'.over U) (op Z)
        (Multiplicative.ofAdd
          ((A'.over U).obj.map f.op a + (ν1of W p' q' Z f hf) +
            (ν2of W p' q' Z f hf))) •
        ((x ⊗ y).torsor.toMap φG).hom.app (op Z)
          (μ x y Z (p0of W p' q' Z f hf) (q0of W p' q' Z f hf)) =
      abelianSheafToGrpSheafObjEquiv (A'.over U) (op Z)
        (Multiplicative.ofAdd ((A'.over U).obj.map f.op a)) •
        (abelianSheafToGrpSheafObjEquiv (A'.over U) (op Z)
          (Multiplicative.ofAdd
            ((ν1of W p' q' Z f hf) + (ν2of W p' q' Z f hf))) •
          ((x ⊗ y).torsor.toMap φG).hom.app (op Z)
            (μ x y Z (p0of W p' q' Z f hf) (q0of W p' q' Z f hf)))
    rw [smul_smul, ← map_mul, ← ofAdd_add]
    congr 1
    congr 1
    abel
  obtain ⟨φ, hφ, -⟩ := huniv (G.obj x) (G.obj y) ((G.obj (x ⊗ y)).torsor.sheaf) ν hνnat hνbal
  have hφ' : ∀ (W₀ : Over U)
      (p' : (G.obj x).torsor.sheaf.obj.obj (op W₀))
      (q' : (G.obj y).torsor.sheaf.obj.obj (op W₀)),
      φ.hom.app (op W₀) (μ' (G.obj x) (G.obj y) W₀ p' q') =
      ν W₀ p' q' := hφ
  have local_ext (T : Sheaf (J.over U) (Type w)) (W : Over U) (r : (G.obj x ⊗ G.obj y).torsor.sheaf.obj.obj (op W))
      (a b : T.obj.obj (op W))
      (hh : ∀ (Z : Over U) (f : Z ⟶ W)
        (p' : (G.obj x).torsor.sheaf.obj.obj (op Z))
        (q' : (G.obj y).torsor.sheaf.obj.obj (op Z)),
        (G.obj x ⊗ G.obj y).torsor.sheaf.obj.map f.op r = μ' (G.obj x) (G.obj y) Z p' q' →
        T.obj.map f.op a = T.obj.map f.op b) : a = b := by
    have hbal' : ∀ (y₁ y₂ : sliceQuotientObjects J A' B' d' U) (W₀ : Over U)
        (a₀ : (A'.over U).obj.obj (op W₀))
        (p₀ : y₁.torsor.sheaf.obj.obj (op W₀)) (q₀ : y₂.torsor.sheaf.obj.obj (op W₀)),
        μ' y₁ y₂ W₀ (abelianSheafToGrpSheafObjEquiv (A'.over U) (op W₀)
          (Multiplicative.ofAdd a₀) • p₀) q₀ =
        abelianSheafToGrpSheafObjEquiv (A'.over U) (op W₀)
          (Multiplicative.ofAdd a₀) • μ' y₁ y₂ W₀ p₀ q₀ ∧
        μ' y₁ y₂ W₀ p₀ (abelianSheafToGrpSheafObjEquiv (A'.over U) (op W₀)
          (Multiplicative.ofAdd a₀) • q₀) =
        abelianSheafToGrpSheafObjEquiv (A'.over U) (op W₀)
          (Multiplicative.ofAdd a₀) • μ' y₁ y₂ W₀ p₀ q₀ :=
      hμ'bal
    have hS := (J.over U).intersection_covering
      ((G.obj x).torsor.coversTop W) ((G.obj y).torsor.coversTop W)
    apply (T.property.isSheafFor _ hS).isSeparatedFor.ext
    rintro Z f ⟨⟨⟨X, ⟨p'⟩⟩, ⟨i⟩⟩, ⟨⟨Y, ⟨q'⟩⟩, ⟨j⟩⟩⟩
    let p'Z := (G.obj x).torsor.sheaf.obj.map i.op p'
    let q'Z := (G.obj y).torsor.sheaf.obj.map j.op q'
    obtain ⟨k, hk⟩ := MulAction.exists_smul_eq
      (((abelianSheafToGrpSheaf (J.over U)).obj (A'.over U)).obj.obj (op Z))
      (μ' (G.obj x) (G.obj y) Z p'Z q'Z)
      ((G.obj x ⊗ G.obj y).torsor.sheaf.obj.map f.op r)
    obtain ⟨c, rfl⟩ := (abelianSheafToGrpSheafObjEquiv (A'.over U) (op Z)).surjective k
    exact hh Z f (_ • p'Z) q'Z (hk.symm.trans (hbal' (G.obj x) (G.obj y) Z c.toAdd p'Z q'Z).1.symm)
  have equivariant (W : (Over U)ᵒᵖ)
      (a : ((abelianSheafToGrpSheaf (J.over U)).obj (A'.over U)).obj.obj W)
      (r : (G.obj x ⊗ G.obj y).torsor.sheaf.obj.obj W) :
      φ.hom.app W (a • r) = a • φ.hom.app W r := by
    have hφ' : ∀ (W₀ : Over U)
        (p' : (G.obj x).torsor.sheaf.obj.obj (op W₀))
        (q' : (G.obj y).torsor.sheaf.obj.obj (op W₀)),
        φ.hom.app (op W₀) (μ' (G.obj x) (G.obj y) W₀ p' q') =
        ν W₀ p' q' := hφ
    have hbal' : ∀ (y₁ y₂ : sliceQuotientObjects J A' B' d' U) (W₀ : Over U)
        (a₀ : (A'.over U).obj.obj (op W₀))
        (p₀ : y₁.torsor.sheaf.obj.obj (op W₀)) (q₀ : y₂.torsor.sheaf.obj.obj (op W₀)),
        μ' y₁ y₂ W₀ (abelianSheafToGrpSheafObjEquiv (A'.over U) (op W₀)
          (Multiplicative.ofAdd a₀) • p₀) q₀ =
        abelianSheafToGrpSheafObjEquiv (A'.over U) (op W₀)
          (Multiplicative.ofAdd a₀) • μ' y₁ y₂ W₀ p₀ q₀ ∧
        μ' y₁ y₂ W₀ p₀ (abelianSheafToGrpSheafObjEquiv (A'.over U) (op W₀)
          (Multiplicative.ofAdd a₀) • q₀) =
        abelianSheafToGrpSheafObjEquiv (A'.over U) (op W₀)
          (Multiplicative.ofAdd a₀) • μ' y₁ y₂ W₀ p₀ q₀ :=
      hμ'bal
    apply local_ext ((G.obj (x ⊗ y)).torsor.sheaf) W.unop r
    intro Z f p' q' hpq
    rw [← φ.hom.naturality_apply, (G.obj x ⊗ G.obj y).torsor.map_smul, hpq,
      (G.obj (x ⊗ y)).torsor.map_smul, ← φ.hom.naturality_apply, hpq]
    obtain ⟨c, hc⟩ := (abelianSheafToGrpSheafObjEquiv (A'.over U) (op Z)).surjective
      (((abelianSheafToGrpSheaf (J.over U)).obj (A'.over U)).obj.map f.op a)
    have he := (hbal' (G.obj x) (G.obj y) Z c.toAdd p' q').1
    change μ' (G.obj x) (G.obj y) Z
      (abelianSheafToGrpSheafObjEquiv (A'.over U) (op Z) c • p') q' =
      abelianSheafToGrpSheafObjEquiv (A'.over U) (op Z) c •
        μ' (G.obj x) (G.obj y) Z p' q' at he
    rw [← hc, ← he, hφ', hφ']
    exact hνshift Z c.toAdd p' q'
  have compatible (W : Over U) (r : (G.obj x ⊗ G.obj y).torsor.sheaf.obj.obj (op W)) :
      (G.obj (x ⊗ y)).toB W (φ.hom.app (op W) r) =
      (G.obj x ⊗ G.obj y).toB W r := by
    have hφ' : ∀ (W₀ : Over U)
        (p' : (G.obj x).torsor.sheaf.obj.obj (op W₀))
        (q' : (G.obj y).torsor.sheaf.obj.obj (op W₀)),
        φ.hom.app (op W₀) (μ' (G.obj x) (G.obj y) W₀ p' q') =
        ν W₀ p' q' := hφ
    have htoB : ∀ (y₁ y₂ : sliceQuotientObjects J A' B' d' U) (W₀ : Over U)
        (p₀ : y₁.torsor.sheaf.obj.obj (op W₀)) (q₀ : y₂.torsor.sheaf.obj.obj (op W₀)),
        (y₁ ⊗ y₂).toB W₀ (μ' y₁ y₂ W₀ p₀ q₀) =
        (y₁.toB W₀ p₀ : ((B'.over U).obj.obj (op W₀) : Type w)) + y₂.toB W₀ q₀ :=
      hμ'toB
    apply local_ext ((sheafCompose (J.over U) (forget AddCommGrpCat.{w})).obj (B'.over U)) W r
    intro Z f p' q' hpq
    have hL : (B'.over U).obj.map f.op ((G.obj (x ⊗ y)).toB W (φ.hom.app (op W) r)) =
        (G.obj (x ⊗ y)).toB Z (ν Z p' q') := by
      rw [(G.obj (x ⊗ y)).toB_natural, ← φ.hom.naturality_apply, hpq, hφ']
    have hR : (B'.over U).obj.map f.op ((G.obj x ⊗ G.obj y).toB W r) =
        ((G.obj x).toB Z p' : ((B'.over U).obj.obj (op Z) : Type w)) + (G.obj y).toB Z q' := by
      rw [(G.obj x ⊗ G.obj y).toB_natural, hpq, htoB]
    change (B'.over U).obj.map f.op _ = (B'.over U).obj.map f.op _
    rw [hL, hR]
    apply (((sheafCompose (J.over U) (forget AddCommGrpCat.{w})).obj (B'.over U)).property.isSheafFor _ (hS Z)).isSeparatedFor.ext
    rintro V g ⟨⟨⟨X, ⟨px⟩⟩, ⟨i⟩⟩, ⟨⟨Y, ⟨qy⟩⟩, ⟨j⟩⟩⟩
    let pV := x.torsor.sheaf.obj.map i.op px
    let qV := y.torsor.sheaf.obj.map j.op qy
    obtain ⟨g1', hg1'⟩ := MulAction.exists_smul_eq
      (((abelianSheafToGrpSheaf (J.over U)).obj (A'.over U)).obj.obj (op V))
      ((x.torsor.toMap φG).hom.app (op V) pV)
      ((x.torsor.map φG).sheaf.obj.map g.op p')
    obtain ⟨g2', hg2'⟩ := MulAction.exists_smul_eq
      (((abelianSheafToGrpSheaf (J.over U)).obj (A'.over U)).obj.obj (op V))
      ((y.torsor.toMap φG).hom.app (op V) qV)
      ((y.torsor.map φG).sheaf.obj.map g.op q')
    obtain ⟨vm1, hvm1⟩ := (abelianSheafToGrpSheafObjEquiv (A'.over U) (op V)).surjective g1'
    obtain ⟨vm2, hvm2⟩ := (abelianSheafToGrpSheafObjEquiv (A'.over U) (op V)).surjective g2'
    obtain ⟨ν1, hν1⟩ : ∃ ν : (A'.over U).obj.obj (op V),
        abelianSheafToGrpSheafObjEquiv (A'.over U) (op V) (Multiplicative.ofAdd ν) = g1' := ⟨vm1.toAdd, by simpa using hvm1⟩
    obtain ⟨ν2, hν2⟩ : ∃ ν : (A'.over U).obj.obj (op V),
        abelianSheafToGrpSheafObjEquiv (A'.over U) (op V) (Multiplicative.ofAdd ν) = g2' := ⟨vm2.toAdd, by simpa using hvm2⟩
    have hp : (x.torsor.map φG).sheaf.obj.map g.op p' =
        abelianSheafToGrpSheafObjEquiv (A'.over U) (op V) (Multiplicative.ofAdd ν1) •
          (x.torsor.toMap φG).hom.app (op V) pV := by
      rw [← hν1] at hg1'; exact hg1'.symm
    have hq : (y.torsor.map φG).sheaf.obj.map g.op q' =
        abelianSheafToGrpSheafObjEquiv (A'.over U) (op V) (Multiplicative.ofAdd ν2) •
          (y.torsor.toMap φG).hom.app (op V) qV := by
      rw [← hν2] at hg2'; exact hg2'.symm
    have hνnatG : (G.obj (x ⊗ y)).torsor.sheaf.obj.map g.op (ν Z p' q') =
        ν V ((G.obj x).torsor.sheaf.obj.map g.op p')
          ((G.obj y).torsor.sheaf.obj.map g.op q') :=
      hνnat g p' q'
    have htoB : ∀ (y₁ y₂ : sliceQuotientObjects J A B d U) (W₀ : Over U)
        (p₀ : y₁.torsor.sheaf.obj.obj (op W₀)) (q₀ : y₂.torsor.sheaf.obj.obj (op W₀)),
        (y₁ ⊗ y₂).toB W₀ (μ y₁ y₂ W₀ p₀ q₀) =
        (y₁.toB W₀ p₀ : ((B.over U).obj.obj (op W₀) : Type w)) + y₂.toB W₀ q₀ :=
      hμtoB
    change (B'.over U).obj.map g.op _ = (B'.over U).obj.map g.op _
    have hpG : (G.obj x).torsor.sheaf.obj.map g.op p' =
        abelianSheafToGrpSheafObjEquiv (A'.over U) (op V) ν1 •
          (x.torsor.toMap φG).hom.app (op V) pV := hp
    have hqG : (G.obj y).torsor.sheaf.obj.map g.op q' =
        abelianSheafToGrpSheafObjEquiv (A'.over U) (op V) ν2 •
          (y.torsor.toMap φG).hom.app (op V) qV := hq
    have cN1 : (B'.over U).obj.map g.op ((G.obj (x ⊗ y)).toB Z (ν Z p' q')) =
        (G.obj (x ⊗ y)).toB V ((G.obj (x ⊗ y)).torsor.sheaf.obj.map g.op (ν Z p' q')) :=
      (G.obj (x ⊗ y)).toB_natural g (ν Z p' q')
    have cN2 : (B'.over U).obj.map g.op ((G.obj x).toB Z p') =
        (G.obj x).toB V ((G.obj x).torsor.sheaf.obj.map g.op p') :=
      (G.obj x).toB_natural g p'
    have cN3 : (B'.over U).obj.map g.op ((G.obj y).toB Z q') =
        (G.obj y).toB V ((G.obj y).torsor.sheaf.obj.map g.op q') :=
      (G.obj y).toB_natural g q'
    rw [((B'.over U).obj.map g.op).hom.map_add, cN1, cN2, cN3, hνnatG, hpG, hqG]
    erw [hνrep]
    have toBx : (G.obj x).toB V ((abelianSheafToGrpSheafObjEquiv (A'.over U) (op V) (Multiplicative.ofAdd ν1)) •
          (x.torsor.toMap φG).hom.app (op V) pV) =
        φ₁.hom.app (op V) (x.toB V pV) +
          ((J.overPullback AddCommGrpCat U).map d').hom.app (op V) ν1 := by
      have hs := (Classical.choose_spec (x.exists_unique_pushforward_toB φ₀ φ₁ comm V
        ((abelianSheafToGrpSheafObjEquiv (A'.over U) (op V) (Multiplicative.ofAdd ν1)) •
          (x.torsor.toMap φG).hom.app (op V) pV))).1 (𝟙 V) pV ν1
        (by rw [op_id, Functor.map_id_apply])
      rw [op_id, Functor.map_id_apply] at hs
      change x.pushforwardToB φ₀ φ₁ comm V _ = _
      rw [QuotientObject.pushforwardToB_def]
      exact hs
    have toBy : (G.obj y).toB V ((abelianSheafToGrpSheafObjEquiv (A'.over U) (op V) (Multiplicative.ofAdd ν2)) •
          (y.torsor.toMap φG).hom.app (op V) qV) =
        φ₁.hom.app (op V) (y.toB V qV) +
          ((J.overPullback AddCommGrpCat U).map d').hom.app (op V) ν2 := by
      have hs := (Classical.choose_spec (y.exists_unique_pushforward_toB φ₀ φ₁ comm V
        ((abelianSheafToGrpSheafObjEquiv (A'.over U) (op V) (Multiplicative.ofAdd ν2)) •
          (y.torsor.toMap φG).hom.app (op V) qV))).1 (𝟙 V) qV ν2
        (by rw [op_id, Functor.map_id_apply])
      rw [op_id, Functor.map_id_apply] at hs
      change y.pushforwardToB φ₀ φ₁ comm V _ = _
      rw [QuotientObject.pushforwardToB_def]
      exact hs
    have toBxy : (G.obj (x ⊗ y)).toB V ((abelianSheafToGrpSheafObjEquiv (A'.over U) (op V)
          (Multiplicative.ofAdd (ν1 + ν2))) •
          ((x ⊗ y).torsor.toMap φG).hom.app (op V) (μ x y V pV qV)) =
        φ₁.hom.app (op V) ((x ⊗ y).toB V (μ x y V pV qV)) +
          ((J.overPullback AddCommGrpCat U).map d').hom.app (op V) (ν1 + ν2) := by
      have hs := (Classical.choose_spec ((x ⊗ y).exists_unique_pushforward_toB φ₀ φ₁ comm V
        ((abelianSheafToGrpSheafObjEquiv (A'.over U) (op V)
          (Multiplicative.ofAdd (ν1 + ν2))) •
          ((x ⊗ y).torsor.toMap φG).hom.app (op V) (μ x y V pV qV)))).1
        (𝟙 V) (μ x y V pV qV) (ν1 + ν2) (by rw [op_id, Functor.map_id_apply])
      rw [op_id, Functor.map_id_apply] at hs
      change (x ⊗ y).pushforwardToB φ₀ φ₁ comm V _ = _
      rw [QuotientObject.pushforwardToB_def]
      exact hs
    show (G.obj (x ⊗ y)).toB V ((abelianSheafToGrpSheafObjEquiv (A'.over U) (op V)
          (Multiplicative.ofAdd (ν1 + ν2))) •
          ((x ⊗ y).torsor.toMap φG).hom.app (op V) (μ x y V pV qV)) =
        (G.obj x).toB V ((abelianSheafToGrpSheafObjEquiv (A'.over U) (op V)
          (Multiplicative.ofAdd ν1)) • (x.torsor.toMap φG).hom.app (op V) pV) +
        (G.obj y).toB V ((abelianSheafToGrpSheafObjEquiv (A'.over U) (op V)
          (Multiplicative.ofAdd ν2)) • (y.torsor.toMap φG).hom.app (op V) qV)
    rw [toBxy, toBx, toBy, htoB]
    simp only [map_add]
    abel
  let f : G.obj x ⊗ G.obj y ⟶ G.obj (x ⊗ y) :=
    ⟨asIso ⟨φ, equivariant⟩, compatible⟩
  have hν0 : ∀ (W : Over U) (p : x.torsor.sheaf.obj.obj (op W))
      (q : y.torsor.sheaf.obj.obj (op W)),
      ν W ((x.torsor.toMap φG).hom.app (op W) p) ((y.torsor.toMap φG).hom.app (op W) q) =
      ((x ⊗ y).torsor.toMap φG).hom.app (op W) (μ x y W p q) := by
    intro W p q
    have hv0 : v W p q 0 0 =
        ((x ⊗ y).torsor.toMap φG).hom.app (op W) (μ x y W p q) := by
      show (abelianSheafToGrpSheafObjEquiv (A'.over U) (op W)
            (Multiplicative.ofAdd (0 + 0))) •
          ((x ⊗ y).torsor.toMap φG).hom.app (op W) (μ x y W p q) =
        ((x ⊗ y).torsor.toMap φG).hom.app (op W) (μ x y W p q)
      simp only [add_zero, ofAdd_zero, map_one, one_smul]
    have hνrep0 : ν W ((x.torsor.toMap φG).hom.app (op W) p)
        ((y.torsor.toMap φG).hom.app (op W) q) = v W p q 0 0 := by
      have h := hνrep W p q 0 0
      simpa only [ofAdd_zero, map_one, one_smul] using h
    rw [hνrep0, hv0]
  exact ⟨asIso f, fun W p q => (hφ' W _ _).trans (hν0 W p q)⟩

/-- Construct the monoidal comparison from the section laws on a single fibre
and the universal property of the target contracted product. -/
theorem QuotientObject.pushforward_monoidal_of_section_laws
    [∀ V : C, HasWeakSheafify (J.over V) (Type w)]
    [∀ V : C, (J.over V).WEqualsLocallyBijective (Type w)]
    {d : A ⟶ B} {d' : A' ⟶ B'} (U : C)
    (φ₀ : A.over U ⟶ A'.over U) (φ₁ : B.over U ⟶ B'.over U)
    (comm : ((J.overPullback AddCommGrpCat U).map d) ≫ φ₁ =
      φ₀ ≫ ((J.overPullback AddCommGrpCat U).map d'))
    [MonoidalCategory (sliceQuotientObjects J A B d U)]
    [MonoidalCategory (sliceQuotientObjects J A' B' d' U)]
    (μ : ∀ (x y : sliceQuotientObjects J A B d U) (W : Over U),
      x.torsor.sheaf.obj.obj (op W) → y.torsor.sheaf.obj.obj (op W) →
        (x ⊗ y).torsor.sheaf.obj.obj (op W))
    (hμnat : ∀ (x y : sliceQuotientObjects J A B d U) {W W' : Over U} (h : W' ⟶ W)
        (p : x.torsor.sheaf.obj.obj (op W)) (q : y.torsor.sheaf.obj.obj (op W)),
      (x ⊗ y).torsor.sheaf.obj.map h.op (μ x y W p q) =
        μ x y W' (x.torsor.sheaf.obj.map h.op p) (y.torsor.sheaf.obj.map h.op q))
    (hμbal : ∀ (x y : sliceQuotientObjects J A B d U) (W : Over U) (a : (A.over U).obj.obj (op W))
        (p : x.torsor.sheaf.obj.obj (op W)) (q : y.torsor.sheaf.obj.obj (op W)),
      μ x y W (abelianSheafToGrpSheafObjEquiv (A.over U) (op W) (Multiplicative.ofAdd a) • p) q =
          abelianSheafToGrpSheafObjEquiv (A.over U) (op W) (Multiplicative.ofAdd a) •
            μ x y W p q ∧
        μ x y W p (abelianSheafToGrpSheafObjEquiv (A.over U) (op W) (Multiplicative.ofAdd a) • q) =
          abelianSheafToGrpSheafObjEquiv (A.over U) (op W) (Multiplicative.ofAdd a) •
            μ x y W p q)
    (hμtoB : ∀ (x y : sliceQuotientObjects J A B d U) (W : Over U)
        (p : x.torsor.sheaf.obj.obj (op W)) (q : y.torsor.sheaf.obj.obj (op W)),
      (x ⊗ y).toB W (μ x y W p q) =
        (x.toB W p : ((B.over U).obj.obj (op W) : Type w)) + y.toB W q)
    (unitLaw : ∃ e : QuotientObject.Trivialization J A B d U (𝟙_ (sliceQuotientObjects J A B d U)) 0,
        ∀ (x : sliceQuotientObjects J A B d U) (W : Over U) (p : x.torsor.sheaf.obj.obj (op W)),
          (λ_ x).hom.toIso.hom.hom.hom.app (op W)
              (μ _ x W (e.iso.hom.hom.hom.app (op W)
                (abelianSheafToGrpSheafObjEquiv (A.over U) (op W) (Multiplicative.ofAdd 0))) p) = p ∧
            (ρ_ x).hom.toIso.hom.hom.hom.app (op W)
              (μ x _ W p (e.iso.hom.hom.hom.app (op W)
                (abelianSheafToGrpSheafObjEquiv (A.over U) (op W) (Multiplicative.ofAdd 0)))) = p)
    (assocLaw : ∀ (x y z : sliceQuotientObjects J A B d U) (W : Over U)
          (p : x.torsor.sheaf.obj.obj (op W)) (q : y.torsor.sheaf.obj.obj (op W))
          (r : z.torsor.sheaf.obj.obj (op W)),
        (α_ x y z).hom.toIso.hom.hom.hom.app (op W) (μ (x ⊗ y) z W (μ x y W p q) r) =
          μ x (y ⊗ z) W p (μ y z W q r))
    (tensorLaw : ∀ {x x' y y' : sliceQuotientObjects J A B d U} (f : x ⟶ x') (g : y ⟶ y')
          (W : Over U) (p : x.torsor.sheaf.obj.obj (op W))
          (q : y.torsor.sheaf.obj.obj (op W)),
        (f ⊗ₘ g).toIso.hom.hom.hom.app (op W) (μ x y W p q) =
          μ x' y' W (f.toIso.hom.hom.hom.app (op W) p)
            (g.toIso.hom.hom.hom.app (op W) q))
    (μ' : ∀ (x y : sliceQuotientObjects J A' B' d' U) (W : Over U),
      x.torsor.sheaf.obj.obj (op W) → y.torsor.sheaf.obj.obj (op W) →
        (x ⊗ y).torsor.sheaf.obj.obj (op W))
    (hμ'bal : ∀ (x y : sliceQuotientObjects J A' B' d' U) (W : Over U) (a : (A'.over U).obj.obj (op W))
        (p : x.torsor.sheaf.obj.obj (op W)) (q : y.torsor.sheaf.obj.obj (op W)),
      μ' x y W (abelianSheafToGrpSheafObjEquiv (A'.over U) (op W) (Multiplicative.ofAdd a) • p) q =
          abelianSheafToGrpSheafObjEquiv (A'.over U) (op W) (Multiplicative.ofAdd a) •
            μ' x y W p q ∧
        μ' x y W p (abelianSheafToGrpSheafObjEquiv (A'.over U) (op W) (Multiplicative.ofAdd a) • q) =
          abelianSheafToGrpSheafObjEquiv (A'.over U) (op W) (Multiplicative.ofAdd a) •
            μ' x y W p q)
    (hμ'toB : ∀ (x y : sliceQuotientObjects J A' B' d' U) (W : Over U)
        (p : x.torsor.sheaf.obj.obj (op W)) (q : y.torsor.sheaf.obj.obj (op W)),
      (x ⊗ y).toB W (μ' x y W p q) =
        (x.toB W p : ((B'.over U).obj.obj (op W) : Type w)) + y.toB W q)
    (huniv : ∀ (x y : sliceQuotientObjects J A' B' d' U) (T : Sheaf (J.over U) (Type w))
        (ν : ∀ W : Over U,
          x.torsor.sheaf.obj.obj (op W) → y.torsor.sheaf.obj.obj (op W) → T.obj.obj (op W)),
        (∀ {W W' : Over U} (hW : W' ⟶ W)
            (p : x.torsor.sheaf.obj.obj (op W)) (q : y.torsor.sheaf.obj.obj (op W)),
          T.obj.map hW.op (ν W p q) =
            ν W' (x.torsor.sheaf.obj.map hW.op p) (y.torsor.sheaf.obj.map hW.op q)) →
        (∀ (W : Over U) (a : (A'.over U).obj.obj (op W))
            (p : x.torsor.sheaf.obj.obj (op W)) (q : y.torsor.sheaf.obj.obj (op W)),
          ν W (abelianSheafToGrpSheafObjEquiv (A'.over U) (op W) (Multiplicative.ofAdd a) • p) q =
            ν W p (abelianSheafToGrpSheafObjEquiv (A'.over U) (op W) (Multiplicative.ofAdd a) • q)) →
        ∃! φ : (x ⊗ y).torsor.sheaf ⟶ T,
          ∀ (W : Over U) (p : x.torsor.sheaf.obj.obj (op W)) (q : y.torsor.sheaf.obj.obj (op W)),
            φ.hom.app (op W) (μ' x y W p q) = ν W p q)
    (unitLaw' : ∃ e : QuotientObject.Trivialization J A' B' d' U (𝟙_ (sliceQuotientObjects J A' B' d' U)) 0,
        ∀ (x : sliceQuotientObjects J A' B' d' U) (W : Over U) (p : x.torsor.sheaf.obj.obj (op W)),
          (λ_ x).hom.toIso.hom.hom.hom.app (op W)
              (μ' _ x W (e.iso.hom.hom.hom.app (op W)
                (abelianSheafToGrpSheafObjEquiv (A'.over U) (op W) (Multiplicative.ofAdd 0))) p) = p ∧
            (ρ_ x).hom.toIso.hom.hom.hom.app (op W)
              (μ' x _ W p (e.iso.hom.hom.hom.app (op W)
                (abelianSheafToGrpSheafObjEquiv (A'.over U) (op W) (Multiplicative.ofAdd 0)))) = p)
    (assocLaw' : ∀ (x y z : sliceQuotientObjects J A' B' d' U) (W : Over U)
          (p : x.torsor.sheaf.obj.obj (op W)) (q : y.torsor.sheaf.obj.obj (op W))
          (r : z.torsor.sheaf.obj.obj (op W)),
        (α_ x y z).hom.toIso.hom.hom.hom.app (op W) (μ' (x ⊗ y) z W (μ' x y W p q) r) =
          μ' x (y ⊗ z) W p (μ' y z W q r))
    (tensorLaw' : ∀ {x x' y y' : sliceQuotientObjects J A' B' d' U} (f : x ⟶ x') (g : y ⟶ y')
          (W : Over U) (p : x.torsor.sheaf.obj.obj (op W))
          (q : y.torsor.sheaf.obj.obj (op W)),
        (f ⊗ₘ g).toIso.hom.hom.hom.app (op W) (μ' x y W p q) =
          μ' x' y' W (f.toIso.hom.hom.hom.app (op W) p)
            (g.toIso.hom.hom.hom.app (op W) q)) :
    ∃ F : (QuotientObject.pushforward φ₀ φ₁ comm).Monoidal,
      letI := F
      ∀ (x y : sliceQuotientObjects J A B d U) (W : Over U)
        (p : x.torsor.sheaf.obj.obj (op W)) (q : y.torsor.sheaf.obj.obj (op W))
        (ν ν' : (A'.over U).obj.obj (op W)),
        (Functor.LaxMonoidal.μ (QuotientObject.pushforward φ₀ φ₁ comm) x y).toIso.hom.hom.hom.app
            (op W)
            (μ' _ _ W
              (abelianSheafToGrpSheafObjEquiv (A'.over U) (op W) (Multiplicative.ofAdd ν) •
                (x.torsor.toMap ((abelianSheafToGrpSheaf (J.over U)).map φ₀)).hom.app (op W) p)
              (abelianSheafToGrpSheafObjEquiv (A'.over U) (op W) (Multiplicative.ofAdd ν') •
                (y.torsor.toMap ((abelianSheafToGrpSheaf (J.over U)).map φ₀)).hom.app (op W) q)) =
          abelianSheafToGrpSheafObjEquiv (A'.over U) (op W) (Multiplicative.ofAdd (ν + ν')) •
            ((x ⊗ y).torsor.toMap ((abelianSheafToGrpSheaf (J.over U)).map φ₀)).hom.app (op W)
              (μ x y W p q) := by
  classical
  let G := QuotientObject.pushforward φ₀ φ₁ comm
  let φG := (abelianSheafToGrpSheaf (J.over U)).map φ₀
  let ev {A₀ B₀ : Sheaf (J.over U) AddCommGrpCat.{w}} {d₀ : A₀ ⟶ B₀}
      {x y : QuotientObject (J.over U) A₀ B₀ d₀} (f : x ⟶ y) (W : Over U)
      (p : x.torsor.sheaf.obj.obj (op W)) := f.toIso.hom.hom.hom.app (op W) p
  obtain ⟨eU, unitalU⟩ := unitLaw
  obtain ⟨eT, unitalT⟩ := unitLaw'
  let I : sliceQuotientObjects J A B d U := 𝟙_ _
  let I' : sliceQuotientObjects J A' B' d' U := 𝟙_ _
  let u (W : Over U) := eU.iso.hom.hom.hom.app (op W)
    (abelianSheafToGrpSheafObjEquiv (A.over U) (op W) (Multiplicative.ofAdd 0))
  let w (W : Over U) := (I.torsor.toMap φG).hom.app (op W) (u W)
  let uT (W : Over U) := eT.iso.hom.hom.hom.app (op W)
    (abelianSheafToGrpSheafObjEquiv (A'.over U) (op W) (Multiplicative.ofAdd 0))
  have hcomp : ∀ (x y : sliceQuotientObjects J A B d U),
      ∃ e : G.obj x ⊗ G.obj y ≅ G.obj (x ⊗ y), ∀ (W : Over U)
        (p : x.torsor.sheaf.obj.obj (op W)) (q : y.torsor.sheaf.obj.obj (op W)),
        e.hom.toIso.hom.hom.hom.app (op W) (μ' (G.obj x) (G.obj y) W
          ((x.torsor.toMap φG).hom.app (op W) p) ((y.torsor.toMap φG).hom.app (op W) q)) =
        ((x ⊗ y).torsor.toMap φG).hom.app (op W) (μ x y W p q) :=
    hcompAux U φ₀ φ₁ comm μ' hμ'bal hμ'toB huniv μ hμnat hμbal hμtoB
  have hunit : ∃ e : I' ≅ G.obj I, ∀ (W : Over U), ev e.hom W (uT W) = w W :=
    hunitAux U φ₀ φ₁ comm eU eT
  have ev_comp {A₀ B₀ : Sheaf (J.over U) AddCommGrpCat.{w}} {d₀ : A₀ ⟶ B₀}
      {x y z : QuotientObject (J.over U) A₀ B₀ d₀} (f : x ⟶ y) (h : y ⟶ z)
      (W : Over U) (p : x.torsor.sheaf.obj.obj (op W)) :
      ev (f ≫ h) W p = ev h W (ev f W p) := rfl
  have ev_id {A₀ B₀ : Sheaf (J.over U) AddCommGrpCat.{w}} {d₀ : A₀ ⟶ B₀}
      (x : QuotientObject (J.over U) A₀ B₀ d₀) (W : Over U)
      (p : x.torsor.sheaf.obj.obj (op W)) : ev (𝟙 x) W p = p := rfl
  have carrier : ∀ {x y : sliceQuotientObjects J A B d U} (f : x ⟶ y)
      (W : Over U) (p : x.torsor.sheaf.obj.obj (op W)),
      (f.pushforwardCarrierMap φ₀).hom.hom.app (op W)
        ((x.torsor.toMap φG).hom.app (op W) p) =
      ((y.torsor.toMap φG).hom.app (op W) (ev f W p)) := by
    intro x y f W p
    have key : ∀ {x' y' : sliceQuotientObjects J A B d U} (f' : x' ⟶ y') (W' : Over U)
        (p' : x'.torsor.sheaf.obj.obj (op W')),
        (f'.pushforwardCarrierMap φ₀).hom.hom.app (op W') ((x'.torsor.toMap φG).hom.app (op W') p') =
          ((y'.torsor).toMap φG).hom.app (op W') (f'.toIso.hom.hom.hom.app (op W') p') :=
      fun {x' y'} f' W' p' => congrArg (fun k => k.hom.app (op W') p')
        (Sheaf.Torsor.toMap_mapLift _ _ : x'.torsor.toMap φG ≫ (f'.pushforwardCarrierMap φ₀).hom = _)
    exact key f W p
  have carrierSmul : ∀ {x y : sliceQuotientObjects J A B d U} (f : x ⟶ y)
      (W : Over U) (a : (A'.over U).obj.obj (op W))
      (q : (x.torsor.map φG).sheaf.obj.obj (op W)),
      (f.pushforwardCarrierMap φ₀).hom.hom.app (op W)
        (abelianSheafToGrpSheafObjEquiv (A'.over U) (op W) (Multiplicative.ofAdd a) • q) =
      abelianSheafToGrpSheafObjEquiv (A'.over U) (op W) (Multiplicative.ofAdd a) •
        (f.pushforwardCarrierMap φ₀).hom.hom.app (op W) q :=
    fun f W a q => (f.pushforward_map_laws φ₀ φ₁ comm).1 W a q
  have evpush : ∀ {x y : sliceQuotientObjects J A B d U} (f : x ⟶ y)
      (W : Over U) (p : x.torsor.sheaf.obj.obj (op W)),
      ev (G.map f) W ((x.torsor.toMap φG).hom.app (op W) p) =
      ((y.torsor.toMap φG).hom.app (op W) (ev f W p)) := by
    intro x y f W p
    show (f.pushforwardCarrierMap φ₀).hom.hom.app (op W)
      ((x.torsor.toMap φG).hom.app (op W) p) = _
    exact carrier f W p
  have evpush' : ∀ {x y : sliceQuotientObjects J A B d U} (f : x ⟶ y)
      (W : Over U) (a : (A'.over U).obj.obj (op W)) (p : x.torsor.sheaf.obj.obj (op W)),
      ev (G.map f) W (abelianSheafToGrpSheafObjEquiv (A'.over U) (op W)
          (Multiplicative.ofAdd a) • ((x.torsor.toMap φG).hom.app (op W) p)) =
      abelianSheafToGrpSheafObjEquiv (A'.over U) (op W) (Multiplicative.ofAdd a) •
        ((y.torsor.toMap φG).hom.app (op W) (ev f W p)) := by
    intro x y f W a p
    show (f.pushforwardCarrierMap φ₀).hom.hom.app (op W)
      (abelianSheafToGrpSheafObjEquiv (A'.over U) (op W) (Multiplicative.ofAdd a) •
        ((x.torsor.toMap φG).hom.app (op W) p)) = _
    rw [carrierSmul f W a _, carrier f W p]
  have tensorS {x x' y y' : sliceQuotientObjects J A B d U}
      (f : x ⟶ x') (g : y ⟶ y') (W : Over U)
      (p : x.torsor.sheaf.obj.obj (op W)) (q : y.torsor.sheaf.obj.obj (op W)) :
      ev (f ⊗ₘ g) W (μ x y W p q) = μ x' y' W (ev f W p) (ev g W q) :=
    tensorLaw f g W p q
  have tensorT {x x' y y' : sliceQuotientObjects J A' B' d' U}
      (f : x ⟶ x') (g : y ⟶ y') (W : Over U)
      (p : x.torsor.sheaf.obj.obj (op W)) (q : y.torsor.sheaf.obj.obj (op W)) :
      ev (f ⊗ₘ g) W (μ' x y W p q) = μ' x' y' W (ev f W p) (ev g W q) :=
    tensorLaw' f g W p q
  have assocS (x y z : sliceQuotientObjects J A B d U) (W : Over U)
      (p : x.torsor.sheaf.obj.obj (op W)) (q : y.torsor.sheaf.obj.obj (op W))
      (r : z.torsor.sheaf.obj.obj (op W)) :
      ev (α_ x y z).hom W (μ (x ⊗ y) z W (μ x y W p q) r) =
      μ x (y ⊗ z) W p (μ y z W q r) :=
    assocLaw x y z W p q r
  have assocT (x y z : sliceQuotientObjects J A' B' d' U) (W : Over U)
      (p : x.torsor.sheaf.obj.obj (op W)) (q : y.torsor.sheaf.obj.obj (op W))
      (r : z.torsor.sheaf.obj.obj (op W)) :
      ev (α_ x y z).hom W (μ' (x ⊗ y) z W (μ' x y W p q) r) =
      μ' x (y ⊗ z) W p (μ' y z W q r) :=
    assocLaw' x y z W p q r
  have unitalS (x : sliceQuotientObjects J A B d U) (W : Over U)
      (p : x.torsor.sheaf.obj.obj (op W)) :
      ev (λ_ x).hom W (μ (𝟙_ (sliceQuotientObjects J A B d U)) x W
        (eU.iso.hom.hom.hom.app (op W) (abelianSheafToGrpSheafObjEquiv (A.over U) (op W)
          (Multiplicative.ofAdd 0))) p) = p ∧
      ev (ρ_ x).hom W (μ x (𝟙_ (sliceQuotientObjects J A B d U)) W p
        (eU.iso.hom.hom.hom.app (op W) (abelianSheafToGrpSheafObjEquiv (A.over U) (op W)
          (Multiplicative.ofAdd 0)))) = p :=
    unitalU x W p
  have unitalT (x : sliceQuotientObjects J A' B' d' U) (W : Over U)
      (p : x.torsor.sheaf.obj.obj (op W)) :
      ev (λ_ x).hom W (μ' (𝟙_ (sliceQuotientObjects J A' B' d' U)) x W
        (eT.iso.hom.hom.hom.app (op W) (abelianSheafToGrpSheafObjEquiv (A'.over U) (op W)
          (Multiplicative.ofAdd 0))) p) = p ∧
      ev (ρ_ x).hom W (μ' x (𝟙_ (sliceQuotientObjects J A' B' d' U)) W p
        (eT.iso.hom.hom.hom.app (op W) (abelianSheafToGrpSheafObjEquiv (A'.over U) (op W)
          (Multiplicative.ofAdd 0)))) = p :=
    unitalT x W p
  let Scov (x y : sliceQuotientObjects J A B d U) (W : Over U) : Sieve W :=
    Sieve.ofObjects (fun V : {V : Over U // Nonempty (x.torsor.sheaf.obj.obj (op V))} =>
      V.val) W ⊓
    Sieve.ofObjects (fun V : {V : Over U // Nonempty (y.torsor.sheaf.obj.obj (op V))} =>
      V.val) W
  have hScov (x y : sliceQuotientObjects J A B d U) (W : Over U) : Scov x y W ∈ (J.over U) W :=
    (J.over U).intersection_covering (x.torsor.coversTop W) (y.torsor.coversTop W)
  have local_hom_ext {x y : sliceQuotientObjects J A' B' d' U} {f h : x ⟶ y}
      (S : ∀ W : Over U, Sieve W) (hS : ∀ W, S W ∈ (J.over U) W)
      (test : ∀ {W Z : Over U} (k : Z ⟶ W), S W k →
        ∃ p : x.torsor.sheaf.obj.obj (op Z), ev f Z p = ev h Z p) : f = h := by
    apply QuotientIso.ext (Iso.ext (Sheaf.Torsor.hom_ext ?_))
    ext X p
    apply (y.torsor.sheaf.property.isSheafFor _ (hS X.unop)).isSeparatedFor.ext
    intro Z k hk
    change y.torsor.sheaf.obj.map k.op (f.toIso.hom.hom.hom.app X p) =
      y.torsor.sheaf.obj.map k.op (h.toIso.hom.hom.hom.app X p)
    rw [← f.toIso.hom.hom.hom.naturality_apply, ← h.toIso.hom.hom.hom.naturality_apply]
    obtain ⟨q, hq⟩ := test k hk
    obtain ⟨a, ha⟩ := MulAction.exists_smul_eq
      (((abelianSheafToGrpSheaf (J.over U)).obj (A'.over U)).obj.obj (op Z))
      q (x.torsor.sheaf.obj.map k.op p)
    change f.toIso.hom.hom.hom.app (op Z) q = h.toIso.hom.hom.hom.app (op Z) q at hq
    rw [← ha, f.toIso.hom.map_smul, h.toIso.hom.map_smul, hq]
  have tensor_hom_ext (x y : sliceQuotientObjects J A B d U)
      {z : sliceQuotientObjects J A' B' d' U} {f h : G.obj x ⊗ G.obj y ⟶ z}
      (test : ∀ (W : Over U) (p : x.torsor.sheaf.obj.obj (op W))
        (q : y.torsor.sheaf.obj.obj (op W)),
        ev f W (μ' (G.obj x) (G.obj y) W ((x.torsor.toMap φG).hom.app (op W) p)
          ((y.torsor.toMap φG).hom.app (op W) q)) =
        ev h W (μ' (G.obj x) (G.obj y) W ((x.torsor.toMap φG).hom.app (op W) p)
          ((y.torsor.toMap φG).hom.app (op W) q))) : f = h := by
    apply local_hom_ext (Scov x y) (hScov x y)
    rintro W Z k hk
    obtain ⟨⟨⟨X, ⟨px⟩⟩, ⟨i⟩⟩, ⟨⟨Y, ⟨qy⟩⟩, ⟨j⟩⟩⟩ := hk
    exact ⟨μ' (G.obj x) (G.obj y) Z
      ((x.torsor.toMap φG).hom.app (op Z) (x.torsor.sheaf.obj.map i.op px))
      ((y.torsor.toMap φG).hom.app (op Z) (y.torsor.sheaf.obj.map j.op qy)), test Z _ _⟩
  let m (x y : sliceQuotientObjects J A B d U) := Classical.choose (hcomp x y)
  let ε0 := Classical.choose hunit
  have ε_eval : ∀ (W : Over U), ev ε0.hom W (uT W) = w W :=
    Classical.choose_spec hunit
  have m_eval (x y : sliceQuotientObjects J A B d U) (W : Over U)
      (p : x.torsor.sheaf.obj.obj (op W)) (q : y.torsor.sheaf.obj.obj (op W)) :
      ev (m x y).hom W (μ' (G.obj x) (G.obj y) W ((x.torsor.toMap φG).hom.app (op W) p)
        ((y.torsor.toMap φG).hom.app (op W) q)) =
      ((x ⊗ y).torsor.toMap φG).hom.app (op W) (μ x y W p q) :=
    Classical.choose_spec (hcomp x y) W p q
  let core : G.CoreMonoidal :=
    { εIso := Classical.choose hunit
      μIso := m
      μIso_hom_natural_left := by
        intro x y f z
        apply tensor_hom_ext
        intro W p q
        have htensorL : ev (G.map f ▷ G.obj z) W
            (μ' (G.obj x) (G.obj z) W ((x.torsor.toMap φG).hom.app (op W) p)
              ((z.torsor.toMap φG).hom.app (op W) q)) =
            μ' (G.obj y) (G.obj z) W
              (ev (G.map f) W ((x.torsor.toMap φG).hom.app (op W) p))
              (ev (𝟙 (G.obj z)) W ((z.torsor.toMap φG).hom.app (op W) q)) := by
          have e1 : ev (G.map f ▷ G.obj z) W
              (μ' (G.obj x) (G.obj z) W ((x.torsor.toMap φG).hom.app (op W) p)
                ((z.torsor.toMap φG).hom.app (op W) q)) =
              ev ((G.map f) ⊗ₘ 𝟙 (G.obj z)) W
              (μ' (G.obj x) (G.obj z) W ((x.torsor.toMap φG).hom.app (op W) p)
                ((z.torsor.toMap φG).hom.app (op W) q)) :=
            congrArg (fun k => ev k W (μ' (G.obj x) (G.obj z) W
              ((x.torsor.toMap φG).hom.app (op W) p)
              ((z.torsor.toMap φG).hom.app (op W) q)))
              (tensorHom_id (G.map f) (G.obj z)).symm
          have e2 := tensorT (G.map f) (𝟙 (G.obj z)) W
            ((x.torsor.toMap φG).hom.app (op W) p)
            ((z.torsor.toMap φG).hom.app (op W) q)
          exact e1.trans e2
        have hL : ev (G.map f ▷ G.obj z ≫ (m y z).hom) W
            (μ' (G.obj x) (G.obj z) W ((x.torsor.toMap φG).hom.app (op W) p)
              ((z.torsor.toMap φG).hom.app (op W) q)) =
            ((y ⊗ z).torsor.toMap φG).hom.app (op W) (μ y z W (ev f W p) q) := by
          have step1 : ev (G.map f ▷ G.obj z ≫ (m y z).hom) W
              (μ' (G.obj x) (G.obj z) W ((x.torsor.toMap φG).hom.app (op W) p)
                ((z.torsor.toMap φG).hom.app (op W) q)) =
              ev (m y z).hom W (ev (G.map f ▷ G.obj z) W
                (μ' (G.obj x) (G.obj z) W ((x.torsor.toMap φG).hom.app (op W) p)
                  ((z.torsor.toMap φG).hom.app (op W) q))) := rfl
          have step2 : ev (m y z).hom W (ev (G.map f ▷ G.obj z) W
              (μ' (G.obj x) (G.obj z) W ((x.torsor.toMap φG).hom.app (op W) p)
                ((z.torsor.toMap φG).hom.app (op W) q))) =
              ev (m y z).hom W (μ' (G.obj y) (G.obj z) W
                (ev (G.map f) W ((x.torsor.toMap φG).hom.app (op W) p))
                (ev (𝟙 (G.obj z)) W ((z.torsor.toMap φG).hom.app (op W) q))) :=
            congrArg (fun t => ev (m y z).hom W t) htensorL
          have step3 : ev (m y z).hom W (μ' (G.obj y) (G.obj z) W
              (ev (G.map f) W ((x.torsor.toMap φG).hom.app (op W) p))
              (ev (𝟙 (G.obj z)) W ((z.torsor.toMap φG).hom.app (op W) q))) =
              ev (m y z).hom W (μ' (G.obj y) (G.obj z) W
                ((y.torsor.toMap φG).hom.app (op W) (ev f W p))
                ((z.torsor.toMap φG).hom.app (op W) q)) := by
            have e1 := congrArg (fun a => ev (m y z).hom W
              (μ' (G.obj y) (G.obj z) W a
                (ev (𝟙 (G.obj z)) W ((z.torsor.toMap φG).hom.app (op W) q))))
              (evpush f W p)
            have e2 : ev (m y z).hom W (μ' (G.obj y) (G.obj z) W
                ((y.torsor.toMap φG).hom.app (op W) (ev f W p))
                (ev (𝟙 (G.obj z)) W ((z.torsor.toMap φG).hom.app (op W) q))) =
                ev (m y z).hom W (μ' (G.obj y) (G.obj z) W
                ((y.torsor.toMap φG).hom.app (op W) (ev f W p))
                ((z.torsor.toMap φG).hom.app (op W) q)) :=
              congrArg (fun b => ev (m y z).hom W
                (μ' (G.obj y) (G.obj z) W
                  ((y.torsor.toMap φG).hom.app (op W) (ev f W p)) b))
                (ev_id (G.obj z) W ((z.torsor.toMap φG).hom.app (op W) q))
            exact e1.trans e2
          have step4 : ev (m y z).hom W (μ' (G.obj y) (G.obj z) W
              ((y.torsor.toMap φG).hom.app (op W) (ev f W p))
              ((z.torsor.toMap φG).hom.app (op W) q)) =
              ((y ⊗ z).torsor.toMap φG).hom.app (op W) (μ y z W (ev f W p) q) :=
            m_eval y z W (ev f W p) q
          exact step1.trans (step2.trans (step3.trans step4))
        have htensorR : ev (f ▷ z) W (μ x z W p q) =
            μ y z W (ev f W p) (ev (𝟙 z) W q) := by
          have e1 : ev (f ▷ z) W (μ x z W p q) =
              ev (f ⊗ₘ 𝟙 z) W (μ x z W p q) :=
            congrArg (fun k => ev k W (μ x z W p q)) (tensorHom_id f z).symm
          have e2 := tensorS f (𝟙 z) W p q
          exact e1.trans e2
        have hR : ev ((m x z).hom ≫ G.map (f ▷ z)) W
            (μ' (G.obj x) (G.obj z) W ((x.torsor.toMap φG).hom.app (op W) p)
              ((z.torsor.toMap φG).hom.app (op W) q)) =
            ((y ⊗ z).torsor.toMap φG).hom.app (op W) (μ y z W (ev f W p) q) := by
          have step1 : ev ((m x z).hom ≫ G.map (f ▷ z)) W
              (μ' (G.obj x) (G.obj z) W ((x.torsor.toMap φG).hom.app (op W) p)
                ((z.torsor.toMap φG).hom.app (op W) q)) =
              ev (G.map (f ▷ z)) W (ev (m x z).hom W
                (μ' (G.obj x) (G.obj z) W ((x.torsor.toMap φG).hom.app (op W) p)
                  ((z.torsor.toMap φG).hom.app (op W) q))) := rfl
          have step2 : ev (G.map (f ▷ z)) W (ev (m x z).hom W
              (μ' (G.obj x) (G.obj z) W ((x.torsor.toMap φG).hom.app (op W) p)
                ((z.torsor.toMap φG).hom.app (op W) q))) =
              ev (G.map (f ▷ z)) W (((x ⊗ z).torsor.toMap φG).hom.app (op W)
                (μ x z W p q)) :=
            congrArg (fun t => ev (G.map (f ▷ z)) W t) (m_eval x z W p q)
          have step3 : ev (G.map (f ▷ z)) W (((x ⊗ z).torsor.toMap φG).hom.app (op W)
              (μ x z W p q)) =
              ((y ⊗ z).torsor.toMap φG).hom.app (op W) (ev (f ▷ z) W (μ x z W p q)) :=
            evpush (f ▷ z) W (μ x z W p q)
          have step4 : ((y ⊗ z).torsor.toMap φG).hom.app (op W)
              (ev (f ▷ z) W (μ x z W p q)) =
              ((y ⊗ z).torsor.toMap φG).hom.app (op W)
                (μ y z W (ev f W p) (ev (𝟙 z) W q)) :=
            congrArg (fun t => ((y ⊗ z).torsor.toMap φG).hom.app (op W) t) htensorR
          have step5 : ((y ⊗ z).torsor.toMap φG).hom.app (op W)
              (μ y z W (ev f W p) (ev (𝟙 z) W q)) =
              ((y ⊗ z).torsor.toMap φG).hom.app (op W) (μ y z W (ev f W p) q) :=
            congrArg (fun t => ((y ⊗ z).torsor.toMap φG).hom.app (op W) t)
              (congrArg (fun b => μ y z W (ev f W p) b) (ev_id z W q))
          exact step1.trans (step2.trans (step3.trans (step4.trans step5)))
        exact hL.trans hR.symm
      μIso_hom_natural_right := by
        intro x y z f
        apply tensor_hom_ext
        intro W p q
        have htensorL : ev (G.obj z ◁ G.map f) W
            (μ' (G.obj z) (G.obj x) W ((z.torsor.toMap φG).hom.app (op W) p)
              ((x.torsor.toMap φG).hom.app (op W) q)) =
            μ' (G.obj z) (G.obj y) W
              (ev (𝟙 (G.obj z)) W ((z.torsor.toMap φG).hom.app (op W) p))
              (ev (G.map f) W ((x.torsor.toMap φG).hom.app (op W) q)) := by
          have e1 : ev (G.obj z ◁ G.map f) W
              (μ' (G.obj z) (G.obj x) W ((z.torsor.toMap φG).hom.app (op W) p)
                ((x.torsor.toMap φG).hom.app (op W) q)) =
              ev (𝟙 (G.obj z) ⊗ₘ G.map f) W
              (μ' (G.obj z) (G.obj x) W ((z.torsor.toMap φG).hom.app (op W) p)
                ((x.torsor.toMap φG).hom.app (op W) q)) :=
            congrArg (fun k => ev k W (μ' (G.obj z) (G.obj x) W
              ((z.torsor.toMap φG).hom.app (op W) p)
              ((x.torsor.toMap φG).hom.app (op W) q)))
              (id_tensorHom (G.obj z) (G.map f)).symm
          have e2 := tensorT (𝟙 (G.obj z)) (G.map f) W
            ((z.torsor.toMap φG).hom.app (op W) p)
            ((x.torsor.toMap φG).hom.app (op W) q)
          exact e1.trans e2
        have hL : ev (G.obj z ◁ G.map f ≫ (m z y).hom) W
            (μ' (G.obj z) (G.obj x) W ((z.torsor.toMap φG).hom.app (op W) p)
              ((x.torsor.toMap φG).hom.app (op W) q)) =
            ((z ⊗ y).torsor.toMap φG).hom.app (op W) (μ z y W p (ev f W q)) := by
          have step1 : ev (G.obj z ◁ G.map f ≫ (m z y).hom) W
              (μ' (G.obj z) (G.obj x) W ((z.torsor.toMap φG).hom.app (op W) p)
                ((x.torsor.toMap φG).hom.app (op W) q)) =
              ev (m z y).hom W (ev (G.obj z ◁ G.map f) W
                (μ' (G.obj z) (G.obj x) W ((z.torsor.toMap φG).hom.app (op W) p)
                  ((x.torsor.toMap φG).hom.app (op W) q))) := rfl
          have step2 : ev (m z y).hom W (ev (G.obj z ◁ G.map f) W
              (μ' (G.obj z) (G.obj x) W ((z.torsor.toMap φG).hom.app (op W) p)
                ((x.torsor.toMap φG).hom.app (op W) q))) =
              ev (m z y).hom W (μ' (G.obj z) (G.obj y) W
                (ev (𝟙 (G.obj z)) W ((z.torsor.toMap φG).hom.app (op W) p))
                (ev (G.map f) W ((x.torsor.toMap φG).hom.app (op W) q))) :=
            congrArg (fun t => ev (m z y).hom W t) htensorL
          have step3 : ev (m z y).hom W (μ' (G.obj z) (G.obj y) W
              (ev (𝟙 (G.obj z)) W ((z.torsor.toMap φG).hom.app (op W) p))
              (ev (G.map f) W ((x.torsor.toMap φG).hom.app (op W) q))) =
              ev (m z y).hom W (μ' (G.obj z) (G.obj y) W
                ((z.torsor.toMap φG).hom.app (op W) p)
                ((y.torsor.toMap φG).hom.app (op W) (ev f W q))) := by
            have e1 := congrArg (fun a => ev (m z y).hom W
              (μ' (G.obj z) (G.obj y) W a
                (ev (G.map f) W ((x.torsor.toMap φG).hom.app (op W) q))))
              (ev_id (G.obj z) W ((z.torsor.toMap φG).hom.app (op W) p))
            have e2 : ev (m z y).hom W (μ' (G.obj z) (G.obj y) W
                ((z.torsor.toMap φG).hom.app (op W) p)
                (ev (G.map f) W ((x.torsor.toMap φG).hom.app (op W) q))) =
                ev (m z y).hom W (μ' (G.obj z) (G.obj y) W
                ((z.torsor.toMap φG).hom.app (op W) p)
                ((y.torsor.toMap φG).hom.app (op W) (ev f W q))) :=
              congrArg (fun b => ev (m z y).hom W
                (μ' (G.obj z) (G.obj y) W
                  ((z.torsor.toMap φG).hom.app (op W) p) b))
                (evpush f W q)
            exact e1.trans e2
          have step4 : ev (m z y).hom W (μ' (G.obj z) (G.obj y) W
              ((z.torsor.toMap φG).hom.app (op W) p)
              ((y.torsor.toMap φG).hom.app (op W) (ev f W q))) =
              ((z ⊗ y).torsor.toMap φG).hom.app (op W) (μ z y W p (ev f W q)) :=
            m_eval z y W p (ev f W q)
          exact step1.trans (step2.trans (step3.trans step4))
        have htensorR : ev (z ◁ f) W (μ z x W p q) =
            μ z y W (ev (𝟙 z) W p) (ev f W q) := by
          have e1 : ev (z ◁ f) W (μ z x W p q) =
              ev (𝟙 z ⊗ₘ f) W (μ z x W p q) :=
            congrArg (fun k => ev k W (μ z x W p q)) (id_tensorHom z f).symm
          have e2 := tensorS (𝟙 z) f W p q
          exact e1.trans e2
        have hR : ev ((m z x).hom ≫ G.map (z ◁ f)) W
            (μ' (G.obj z) (G.obj x) W ((z.torsor.toMap φG).hom.app (op W) p)
              ((x.torsor.toMap φG).hom.app (op W) q)) =
            ((z ⊗ y).torsor.toMap φG).hom.app (op W) (μ z y W p (ev f W q)) := by
          have step1 : ev ((m z x).hom ≫ G.map (z ◁ f)) W
              (μ' (G.obj z) (G.obj x) W ((z.torsor.toMap φG).hom.app (op W) p)
                ((x.torsor.toMap φG).hom.app (op W) q)) =
              ev (G.map (z ◁ f)) W (ev (m z x).hom W
                (μ' (G.obj z) (G.obj x) W ((z.torsor.toMap φG).hom.app (op W) p)
                  ((x.torsor.toMap φG).hom.app (op W) q))) := rfl
          have step2 : ev (G.map (z ◁ f)) W (ev (m z x).hom W
              (μ' (G.obj z) (G.obj x) W ((z.torsor.toMap φG).hom.app (op W) p)
                ((x.torsor.toMap φG).hom.app (op W) q))) =
              ev (G.map (z ◁ f)) W (((z ⊗ x).torsor.toMap φG).hom.app (op W)
                (μ z x W p q)) :=
            congrArg (fun t => ev (G.map (z ◁ f)) W t) (m_eval z x W p q)
          have step3 : ev (G.map (z ◁ f)) W (((z ⊗ x).torsor.toMap φG).hom.app (op W)
              (μ z x W p q)) =
              ((z ⊗ y).torsor.toMap φG).hom.app (op W) (ev (z ◁ f) W (μ z x W p q)) :=
            evpush (z ◁ f) W (μ z x W p q)
          have step4 : ((z ⊗ y).torsor.toMap φG).hom.app (op W)
              (ev (z ◁ f) W (μ z x W p q)) =
              ((z ⊗ y).torsor.toMap φG).hom.app (op W)
                (μ z y W (ev (𝟙 z) W p) (ev f W q)) :=
            congrArg (fun t => ((z ⊗ y).torsor.toMap φG).hom.app (op W) t) htensorR
          have step5 : ((z ⊗ y).torsor.toMap φG).hom.app (op W)
              (μ z y W (ev (𝟙 z) W p) (ev f W q)) =
              ((z ⊗ y).torsor.toMap φG).hom.app (op W) (μ z y W p (ev f W q)) :=
            congrArg (fun t => ((z ⊗ y).torsor.toMap φG).hom.app (op W) t)
              (congrArg (fun a => μ z y W a (ev f W q)) (ev_id z W p))
          exact step1.trans (step2.trans (step3.trans (step4.trans step5)))
        exact hL.trans hR.symm
      associativity := by
        intro x y z
        apply local_hom_ext
          (fun W => Scov x y W ⊓ Sieve.ofObjects
            (fun V : {V : Over U // Nonempty (z.torsor.sheaf.obj.obj (op V))} => V.val) W)
          (fun W => (J.over U).intersection_covering (hScov x y W) (z.torsor.coversTop W))
        rintro W Z k hk
        obtain ⟨hkxy, hkz⟩ := hk
        obtain ⟨⟨⟨X, ⟨pX⟩⟩, ⟨i⟩⟩, ⟨⟨Y, ⟨qY⟩⟩, ⟨j⟩⟩⟩ := hkxy
        obtain ⟨⟨T, ⟨r⟩⟩, ⟨l⟩⟩ := hkz
        let pZ := x.torsor.sheaf.obj.map i.op pX
        let qZ := y.torsor.sheaf.obj.map j.op qY
        let rZ := z.torsor.sheaf.obj.map l.op r
        refine ⟨μ' (G.obj x ⊗ G.obj y) (G.obj z) Z
          (μ' (G.obj x) (G.obj y) Z ((x.torsor.toMap φG).hom.app (op Z) pZ)
            ((y.torsor.toMap φG).hom.app (op Z) qZ))
          ((z.torsor.toMap φG).hom.app (op Z) rZ), ?_⟩
        have hL : ev ((m x y).hom ▷ G.obj z ≫ (m (x ⊗ y) z).hom ≫ G.map (α_ x y z).hom) Z
            (μ' (G.obj x ⊗ G.obj y) (G.obj z) Z
              (μ' (G.obj x) (G.obj y) Z ((x.torsor.toMap φG).hom.app (op Z) pZ)
                ((y.torsor.toMap φG).hom.app (op Z) qZ))
              ((z.torsor.toMap φG).hom.app (op Z) rZ)) =
            ((x ⊗ (y ⊗ z)).torsor.toMap φG).hom.app (op Z)
              (μ x (y ⊗ z) Z pZ (μ y z Z qZ rZ)) := by
          have hwhisker : ev ((m x y).hom ▷ G.obj z) Z
              (μ' (G.obj x ⊗ G.obj y) (G.obj z) Z
                (μ' (G.obj x) (G.obj y) Z ((x.torsor.toMap φG).hom.app (op Z) pZ)
                  ((y.torsor.toMap φG).hom.app (op Z) qZ))
                ((z.torsor.toMap φG).hom.app (op Z) rZ)) =
              μ' (G.obj (x ⊗ y)) (G.obj z) Z
                (ev (m x y).hom Z (μ' (G.obj x) (G.obj y) Z
                  ((x.torsor.toMap φG).hom.app (op Z) pZ)
                  ((y.torsor.toMap φG).hom.app (op Z) qZ)))
                (ev (𝟙 (G.obj z)) Z ((z.torsor.toMap φG).hom.app (op Z) rZ)) := by
            have e1 : ev ((m x y).hom ▷ G.obj z) Z
                (μ' (G.obj x ⊗ G.obj y) (G.obj z) Z
                  (μ' (G.obj x) (G.obj y) Z ((x.torsor.toMap φG).hom.app (op Z) pZ)
                    ((y.torsor.toMap φG).hom.app (op Z) qZ))
                  ((z.torsor.toMap φG).hom.app (op Z) rZ)) =
                ev ((m x y).hom ⊗ₘ 𝟙 (G.obj z)) Z
                (μ' (G.obj x ⊗ G.obj y) (G.obj z) Z
                  (μ' (G.obj x) (G.obj y) Z ((x.torsor.toMap φG).hom.app (op Z) pZ)
                    ((y.torsor.toMap φG).hom.app (op Z) qZ))
                  ((z.torsor.toMap φG).hom.app (op Z) rZ)) :=
              congrArg (fun k => ev k Z (μ' (G.obj x ⊗ G.obj y) (G.obj z) Z
                (μ' (G.obj x) (G.obj y) Z ((x.torsor.toMap φG).hom.app (op Z) pZ)
                  ((y.torsor.toMap φG).hom.app (op Z) qZ))
                ((z.torsor.toMap φG).hom.app (op Z) rZ)))
                (tensorHom_id (m x y).hom (G.obj z)).symm
            have e2 := tensorT (m x y).hom (𝟙 (G.obj z)) Z
              (μ' (G.obj x) (G.obj y) Z ((x.torsor.toMap φG).hom.app (op Z) pZ)
                ((y.torsor.toMap φG).hom.app (op Z) qZ))
              ((z.torsor.toMap φG).hom.app (op Z) rZ)
            exact e1.trans e2
          have hstep1 : ev (((m x y).hom ▷ G.obj z ≫ (m (x ⊗ y) z).hom) ≫ G.map (α_ x y z).hom) Z
              (μ' (G.obj x ⊗ G.obj y) (G.obj z) Z
                (μ' (G.obj x) (G.obj y) Z ((x.torsor.toMap φG).hom.app (op Z) pZ)
                  ((y.torsor.toMap φG).hom.app (op Z) qZ))
                ((z.torsor.toMap φG).hom.app (op Z) rZ)) =
              ev (G.map (α_ x y z).hom) Z
                (ev ((m x y).hom ▷ G.obj z ≫ (m (x ⊗ y) z).hom) Z
                (μ' (G.obj x ⊗ G.obj y) (G.obj z) Z
                  (μ' (G.obj x) (G.obj y) Z ((x.torsor.toMap φG).hom.app (op Z) pZ)
                    ((y.torsor.toMap φG).hom.app (op Z) qZ))
                  ((z.torsor.toMap φG).hom.app (op Z) rZ))) := rfl
          have hstep2 : ev ((m x y).hom ▷ G.obj z ≫ (m (x ⊗ y) z).hom) Z
              (μ' (G.obj x ⊗ G.obj y) (G.obj z) Z
                (μ' (G.obj x) (G.obj y) Z ((x.torsor.toMap φG).hom.app (op Z) pZ)
                  ((y.torsor.toMap φG).hom.app (op Z) qZ))
                ((z.torsor.toMap φG).hom.app (op Z) rZ)) =
              ev (m (x ⊗ y) z).hom Z (ev ((m x y).hom ▷ G.obj z) Z
                (μ' (G.obj x ⊗ G.obj y) (G.obj z) Z
                  (μ' (G.obj x) (G.obj y) Z ((x.torsor.toMap φG).hom.app (op Z) pZ)
                    ((y.torsor.toMap φG).hom.app (op Z) qZ))
                  ((z.torsor.toMap φG).hom.app (op Z) rZ))) := rfl
          have hwhisker2 : ev ((m x y).hom ▷ G.obj z) Z
              (μ' (G.obj x ⊗ G.obj y) (G.obj z) Z
                (μ' (G.obj x) (G.obj y) Z ((x.torsor.toMap φG).hom.app (op Z) pZ)
                  ((y.torsor.toMap φG).hom.app (op Z) qZ))
                ((z.torsor.toMap φG).hom.app (op Z) rZ)) =
              μ' (G.obj (x ⊗ y)) (G.obj z) Z
                (((x ⊗ y).torsor.toMap φG).hom.app (op Z) (μ x y Z pZ qZ))
                (((z.torsor.toMap φG).hom.app (op Z) rZ)) := by
            have e1 : ev (m x y).hom Z (μ' (G.obj x) (G.obj y) Z
                ((x.torsor.toMap φG).hom.app (op Z) pZ)
                ((y.torsor.toMap φG).hom.app (op Z) qZ)) =
                ((x ⊗ y).torsor.toMap φG).hom.app (op Z) (μ x y Z pZ qZ) :=
              m_eval x y Z pZ qZ
            have e2 : ev (𝟙 (G.obj z)) Z ((z.torsor.toMap φG).hom.app (op Z) rZ) =
                ((z.torsor.toMap φG).hom.app (op Z) rZ) :=
              ev_id (G.obj z) Z ((z.torsor.toMap φG).hom.app (op Z) rZ)
            exact hwhisker.trans ((congrArg (fun a => μ' (G.obj (x ⊗ y)) (G.obj z) Z a
              (ev (𝟙 (G.obj z)) Z ((z.torsor.toMap φG).hom.app (op Z) rZ))) e1).trans
              (congrArg (fun b => μ' (G.obj (x ⊗ y)) (G.obj z) Z
                (((x ⊗ y).torsor.toMap φG).hom.app (op Z) (μ x y Z pZ qZ)) b) e2))
          have hmid : ev (m (x ⊗ y) z).hom Z (μ' (G.obj (x ⊗ y)) (G.obj z) Z
              (((x ⊗ y).torsor.toMap φG).hom.app (op Z) (μ x y Z pZ qZ))
              (((z.torsor.toMap φG).hom.app (op Z) rZ))) =
              (((x ⊗ y) ⊗ z).torsor.toMap φG).hom.app (op Z)
                (μ (x ⊗ y) z Z (μ x y Z pZ qZ) rZ) :=
            m_eval (x ⊗ y) z Z (μ x y Z pZ qZ) rZ
          have hpush : ev (G.map (α_ x y z).hom) Z
              ((((x ⊗ y) ⊗ z).torsor.toMap φG).hom.app (op Z)
                (μ (x ⊗ y) z Z (μ x y Z pZ qZ) rZ)) =
              (((x ⊗ (y ⊗ z))).torsor.toMap φG).hom.app (op Z)
                (ev (α_ x y z).hom Z (μ (x ⊗ y) z Z (μ x y Z pZ qZ) rZ)) :=
            evpush (α_ x y z).hom Z (μ (x ⊗ y) z Z (μ x y Z pZ qZ) rZ)
          have hassoc : ev (α_ x y z).hom Z (μ (x ⊗ y) z Z (μ x y Z pZ qZ) rZ) =
              μ x (y ⊗ z) Z pZ (μ y z Z qZ rZ) :=
            assocS x y z Z pZ qZ rZ
          have stepA : ev (((m x y).hom ▷ G.obj z ≫ (m (x ⊗ y) z).hom) ≫ G.map (α_ x y z).hom) Z
              (μ' (G.obj x ⊗ G.obj y) (G.obj z) Z
                (μ' (G.obj x) (G.obj y) Z ((x.torsor.toMap φG).hom.app (op Z) pZ)
                  ((y.torsor.toMap φG).hom.app (op Z) qZ))
                ((z.torsor.toMap φG).hom.app (op Z) rZ)) =
              ev (G.map (α_ x y z).hom) Z
                (ev ((m x y).hom ▷ G.obj z ≫ (m (x ⊗ y) z).hom) Z
                (μ' (G.obj x ⊗ G.obj y) (G.obj z) Z
                  (μ' (G.obj x) (G.obj y) Z ((x.torsor.toMap φG).hom.app (op Z) pZ)
                    ((y.torsor.toMap φG).hom.app (op Z) qZ))
                  ((z.torsor.toMap φG).hom.app (op Z) rZ))) := hstep1
          have stepB : ev (G.map (α_ x y z).hom) Z
              (ev ((m x y).hom ▷ G.obj z ≫ (m (x ⊗ y) z).hom) Z
              (μ' (G.obj x ⊗ G.obj y) (G.obj z) Z
                (μ' (G.obj x) (G.obj y) Z ((x.torsor.toMap φG).hom.app (op Z) pZ)
                  ((y.torsor.toMap φG).hom.app (op Z) qZ))
                ((z.torsor.toMap φG).hom.app (op Z) rZ))) =
              ev (G.map (α_ x y z).hom) Z
                (ev (m (x ⊗ y) z).hom Z (ev ((m x y).hom ▷ G.obj z) Z
                (μ' (G.obj x ⊗ G.obj y) (G.obj z) Z
                  (μ' (G.obj x) (G.obj y) Z ((x.torsor.toMap φG).hom.app (op Z) pZ)
                    ((y.torsor.toMap φG).hom.app (op Z) qZ))
                  ((z.torsor.toMap φG).hom.app (op Z) rZ)))) :=
            congrArg (fun t => ev (G.map (α_ x y z).hom) Z t) hstep2
          have stepC : ev (G.map (α_ x y z).hom) Z
              (ev (m (x ⊗ y) z).hom Z (ev ((m x y).hom ▷ G.obj z) Z
              (μ' (G.obj x ⊗ G.obj y) (G.obj z) Z
                (μ' (G.obj x) (G.obj y) Z ((x.torsor.toMap φG).hom.app (op Z) pZ)
                  ((y.torsor.toMap φG).hom.app (op Z) qZ))
                ((z.torsor.toMap φG).hom.app (op Z) rZ)))) =
              ev (G.map (α_ x y z).hom) Z
                (ev (m (x ⊗ y) z).hom Z (μ' (G.obj (x ⊗ y)) (G.obj z) Z
                  (((x ⊗ y).torsor.toMap φG).hom.app (op Z) (μ x y Z pZ qZ))
                  (((z.torsor.toMap φG).hom.app (op Z) rZ)))) :=
            congrArg (fun t => ev (G.map (α_ x y z).hom) Z t)
              (congrArg (fun t => ev (m (x ⊗ y) z).hom Z t) hwhisker2)
          have stepD : ev (G.map (α_ x y z).hom) Z
              (ev (m (x ⊗ y) z).hom Z (μ' (G.obj (x ⊗ y)) (G.obj z) Z
                (((x ⊗ y).torsor.toMap φG).hom.app (op Z) (μ x y Z pZ qZ))
                (((z.torsor.toMap φG).hom.app (op Z) rZ)))) =
              ev (G.map (α_ x y z).hom) Z
                ((((x ⊗ y) ⊗ z).torsor.toMap φG).hom.app (op Z)
                  (μ (x ⊗ y) z Z (μ x y Z pZ qZ) rZ)) :=
            congrArg (fun t => ev (G.map (α_ x y z).hom) Z t) hmid
          have stepE : ev (G.map (α_ x y z).hom) Z
              ((((x ⊗ y) ⊗ z).torsor.toMap φG).hom.app (op Z)
                (μ (x ⊗ y) z Z (μ x y Z pZ qZ) rZ)) =
              (((x ⊗ (y ⊗ z))).torsor.toMap φG).hom.app (op Z)
                (ev (α_ x y z).hom Z (μ (x ⊗ y) z Z (μ x y Z pZ qZ) rZ)) :=
            hpush
          have stepF : (((x ⊗ (y ⊗ z))).torsor.toMap φG).hom.app (op Z)
              (ev (α_ x y z).hom Z (μ (x ⊗ y) z Z (μ x y Z pZ qZ) rZ)) =
              ((x ⊗ (y ⊗ z)).torsor.toMap φG).hom.app (op Z)
                (μ x (y ⊗ z) Z pZ (μ y z Z qZ rZ)) :=
            congrArg (fun t => ((x ⊗ (y ⊗ z)).torsor.toMap φG).hom.app (op Z) t) hassoc
          exact stepA.trans (stepB.trans (stepC.trans (stepD.trans (stepE.trans stepF))))
        have hR : ev ((α_ (G.obj x) (G.obj y) (G.obj z)).hom ≫ G.obj x ◁ (m y z).hom
              ≫ (m x (y ⊗ z)).hom) Z
            (μ' (G.obj x ⊗ G.obj y) (G.obj z) Z
              (μ' (G.obj x) (G.obj y) Z ((x.torsor.toMap φG).hom.app (op Z) pZ)
                ((y.torsor.toMap φG).hom.app (op Z) qZ))
              ((z.torsor.toMap φG).hom.app (op Z) rZ)) =
            ((x ⊗ (y ⊗ z)).torsor.toMap φG).hom.app (op Z)
              (μ x (y ⊗ z) Z pZ (μ y z Z qZ rZ)) := by
          have hassocT : ev (α_ (G.obj x) (G.obj y) (G.obj z)).hom Z
              (μ' (G.obj x ⊗ G.obj y) (G.obj z) Z
                (μ' (G.obj x) (G.obj y) Z ((x.torsor.toMap φG).hom.app (op Z) pZ)
                  ((y.torsor.toMap φG).hom.app (op Z) qZ))
                ((z.torsor.toMap φG).hom.app (op Z) rZ)) =
              μ' (G.obj x) (G.obj y ⊗ G.obj z) Z
                ((x.torsor.toMap φG).hom.app (op Z) pZ)
                (μ' (G.obj y) (G.obj z) Z ((y.torsor.toMap φG).hom.app (op Z) qZ)
                  ((z.torsor.toMap φG).hom.app (op Z) rZ)) :=
            assocT (G.obj x) (G.obj y) (G.obj z) Z
              ((x.torsor.toMap φG).hom.app (op Z) pZ)
              ((y.torsor.toMap φG).hom.app (op Z) qZ)
              ((z.torsor.toMap φG).hom.app (op Z) rZ)
          have hwhisker : ev (G.obj x ◁ (m y z).hom) Z
              (μ' (G.obj x) (G.obj y ⊗ G.obj z) Z
                ((x.torsor.toMap φG).hom.app (op Z) pZ)
                (μ' (G.obj y) (G.obj z) Z ((y.torsor.toMap φG).hom.app (op Z) qZ)
                  ((z.torsor.toMap φG).hom.app (op Z) rZ))) =
              μ' (G.obj x) (G.obj (y ⊗ z)) Z
                (ev (𝟙 (G.obj x)) Z ((x.torsor.toMap φG).hom.app (op Z) pZ))
                (ev (m y z).hom Z (μ' (G.obj y) (G.obj z) Z
                  ((y.torsor.toMap φG).hom.app (op Z) qZ)
                  ((z.torsor.toMap φG).hom.app (op Z) rZ))) := by
            have e1 : ev (G.obj x ◁ (m y z).hom) Z
                (μ' (G.obj x) (G.obj y ⊗ G.obj z) Z
                  ((x.torsor.toMap φG).hom.app (op Z) pZ)
                  (μ' (G.obj y) (G.obj z) Z ((y.torsor.toMap φG).hom.app (op Z) qZ)
                    ((z.torsor.toMap φG).hom.app (op Z) rZ))) =
                ev (𝟙 (G.obj x) ⊗ₘ (m y z).hom) Z
                (μ' (G.obj x) (G.obj y ⊗ G.obj z) Z
                  ((x.torsor.toMap φG).hom.app (op Z) pZ)
                  (μ' (G.obj y) (G.obj z) Z ((y.torsor.toMap φG).hom.app (op Z) qZ)
                    ((z.torsor.toMap φG).hom.app (op Z) rZ))) :=
              congrArg (fun k => ev k Z (μ' (G.obj x) (G.obj y ⊗ G.obj z) Z
                ((x.torsor.toMap φG).hom.app (op Z) pZ)
                (μ' (G.obj y) (G.obj z) Z ((y.torsor.toMap φG).hom.app (op Z) qZ)
                  ((z.torsor.toMap φG).hom.app (op Z) rZ))))
                (id_tensorHom (G.obj x) (m y z).hom).symm
            have e2 := tensorT (𝟙 (G.obj x)) (m y z).hom Z
              ((x.torsor.toMap φG).hom.app (op Z) pZ)
              (μ' (G.obj y) (G.obj z) Z ((y.torsor.toMap φG).hom.app (op Z) qZ)
                ((z.torsor.toMap φG).hom.app (op Z) rZ))
            exact e1.trans e2
          have hmid : ev (G.obj x ◁ (m y z).hom) Z
              (μ' (G.obj x) (G.obj y ⊗ G.obj z) Z
                ((x.torsor.toMap φG).hom.app (op Z) pZ)
                (μ' (G.obj y) (G.obj z) Z ((y.torsor.toMap φG).hom.app (op Z) qZ)
                  ((z.torsor.toMap φG).hom.app (op Z) rZ))) =
              μ' (G.obj x) (G.obj (y ⊗ z)) Z
                (((x.torsor.toMap φG).hom.app (op Z) pZ))
                (((y ⊗ z).torsor.toMap φG).hom.app (op Z) (μ y z Z qZ rZ)) := by
            have e1 : ev (𝟙 (G.obj x)) Z ((x.torsor.toMap φG).hom.app (op Z) pZ) =
                ((x.torsor.toMap φG).hom.app (op Z) pZ) :=
              ev_id (G.obj x) Z ((x.torsor.toMap φG).hom.app (op Z) pZ)
            have e2 : ev (m y z).hom Z (μ' (G.obj y) (G.obj z) Z
                ((y.torsor.toMap φG).hom.app (op Z) qZ)
                ((z.torsor.toMap φG).hom.app (op Z) rZ)) =
                ((y ⊗ z).torsor.toMap φG).hom.app (op Z) (μ y z Z qZ rZ) :=
              m_eval y z Z qZ rZ
            have h1 := congrArg (fun a => μ' (G.obj x) (G.obj (y ⊗ z)) Z a
              (ev (m y z).hom Z (μ' (G.obj y) (G.obj z) Z
                ((y.torsor.toMap φG).hom.app (op Z) qZ)
                ((z.torsor.toMap φG).hom.app (op Z) rZ)))) e1
            have h2 := congrArg (fun b => μ' (G.obj x) (G.obj (y ⊗ z)) Z
              ((x.torsor.toMap φG).hom.app (op Z) pZ) b) e2
            exact hwhisker.trans (h1.trans h2)
          have hfinal : ev (m x (y ⊗ z)).hom Z (μ' (G.obj x) (G.obj (y ⊗ z)) Z
              ((x.torsor.toMap φG).hom.app (op Z) pZ)
              (((y ⊗ z).torsor.toMap φG).hom.app (op Z) (μ y z Z qZ rZ))) =
              ((x ⊗ (y ⊗ z)).torsor.toMap φG).hom.app (op Z)
                (μ x (y ⊗ z) Z pZ (μ y z Z qZ rZ)) :=
            m_eval x (y ⊗ z) Z pZ (μ y z Z qZ rZ)
          have stepA : ev ((α_ (G.obj x) (G.obj y) (G.obj z)).hom ≫ G.obj x ◁ (m y z).hom
              ≫ (m x (y ⊗ z)).hom) Z
            (μ' (G.obj x ⊗ G.obj y) (G.obj z) Z
              (μ' (G.obj x) (G.obj y) Z ((x.torsor.toMap φG).hom.app (op Z) pZ)
                ((y.torsor.toMap φG).hom.app (op Z) qZ))
              ((z.torsor.toMap φG).hom.app (op Z) rZ)) =
            ev (G.obj x ◁ (m y z).hom ≫ (m x (y ⊗ z)).hom) Z
              (ev (α_ (G.obj x) (G.obj y) (G.obj z)).hom Z
              (μ' (G.obj x ⊗ G.obj y) (G.obj z) Z
                (μ' (G.obj x) (G.obj y) Z ((x.torsor.toMap φG).hom.app (op Z) pZ)
                  ((y.torsor.toMap φG).hom.app (op Z) qZ))
                ((z.torsor.toMap φG).hom.app (op Z) rZ))) := rfl
          have stepB : ev (G.obj x ◁ (m y z).hom ≫ (m x (y ⊗ z)).hom) Z
              (ev (α_ (G.obj x) (G.obj y) (G.obj z)).hom Z
              (μ' (G.obj x ⊗ G.obj y) (G.obj z) Z
                (μ' (G.obj x) (G.obj y) Z ((x.torsor.toMap φG).hom.app (op Z) pZ)
                  ((y.torsor.toMap φG).hom.app (op Z) qZ))
                ((z.torsor.toMap φG).hom.app (op Z) rZ))) =
            ev (m x (y ⊗ z)).hom Z (ev (G.obj x ◁ (m y z).hom) Z
              (ev (α_ (G.obj x) (G.obj y) (G.obj z)).hom Z
              (μ' (G.obj x ⊗ G.obj y) (G.obj z) Z
                (μ' (G.obj x) (G.obj y) Z ((x.torsor.toMap φG).hom.app (op Z) pZ)
                  ((y.torsor.toMap φG).hom.app (op Z) qZ))
                ((z.torsor.toMap φG).hom.app (op Z) rZ)))) := rfl
          have stepC : ev (m x (y ⊗ z)).hom Z (ev (G.obj x ◁ (m y z).hom) Z
              (ev (α_ (G.obj x) (G.obj y) (G.obj z)).hom Z
              (μ' (G.obj x ⊗ G.obj y) (G.obj z) Z
                (μ' (G.obj x) (G.obj y) Z ((x.torsor.toMap φG).hom.app (op Z) pZ)
                  ((y.torsor.toMap φG).hom.app (op Z) qZ))
                ((z.torsor.toMap φG).hom.app (op Z) rZ)))) =
            ev (m x (y ⊗ z)).hom Z (ev (G.obj x ◁ (m y z).hom) Z
              (μ' (G.obj x) (G.obj y ⊗ G.obj z) Z
                ((x.torsor.toMap φG).hom.app (op Z) pZ)
                (μ' (G.obj y) (G.obj z) Z ((y.torsor.toMap φG).hom.app (op Z) qZ)
                  ((z.torsor.toMap φG).hom.app (op Z) rZ)))) :=
            congrArg (fun t => ev (m x (y ⊗ z)).hom Z t)
              (congrArg (fun t => ev (G.obj x ◁ (m y z).hom) Z t) hassocT)
          have stepD : ev (m x (y ⊗ z)).hom Z (ev (G.obj x ◁ (m y z).hom) Z
              (μ' (G.obj x) (G.obj y ⊗ G.obj z) Z
                ((x.torsor.toMap φG).hom.app (op Z) pZ)
                (μ' (G.obj y) (G.obj z) Z ((y.torsor.toMap φG).hom.app (op Z) qZ)
                  ((z.torsor.toMap φG).hom.app (op Z) rZ)))) =
            ev (m x (y ⊗ z)).hom Z (μ' (G.obj x) (G.obj (y ⊗ z)) Z
                ((x.torsor.toMap φG).hom.app (op Z) pZ)
                (((y ⊗ z).torsor.toMap φG).hom.app (op Z) (μ y z Z qZ rZ))) :=
            congrArg (fun t => ev (m x (y ⊗ z)).hom Z t) hmid
          have stepE : ev (m x (y ⊗ z)).hom Z (μ' (G.obj x) (G.obj (y ⊗ z)) Z
              ((x.torsor.toMap φG).hom.app (op Z) pZ)
              (((y ⊗ z).torsor.toMap φG).hom.app (op Z) (μ y z Z qZ rZ))) =
            ((x ⊗ (y ⊗ z)).torsor.toMap φG).hom.app (op Z)
              (μ x (y ⊗ z) Z pZ (μ y z Z qZ rZ)) := hfinal
          exact stepA.trans (stepB.trans (stepC.trans (stepD.trans stepE)))
        exact hL.trans hR.symm
      left_unitality := by
        intro x
        apply local_hom_ext (Scov I x) (hScov I x)
        rintro W Z k ⟨⟨⟨X, ⟨pX⟩⟩, ⟨i⟩⟩, ⟨⟨Y, ⟨qY⟩⟩, ⟨j⟩⟩⟩
        let p0 := x.torsor.sheaf.obj.map j.op qY
        refine ⟨μ' I' (G.obj x) Z (uT Z) ((x.torsor.toMap φG).hom.app (op Z) p0), ?_⟩
        have hv : ev (λ_ (G.obj x)).hom Z (μ' I' (G.obj x) Z (uT Z)
            ((x.torsor.toMap φG).hom.app (op Z) p0)) =
            ((x.torsor.toMap φG).hom.app (op Z) p0) :=
          (unitalT (G.obj x) Z ((x.torsor.toMap φG).hom.app (op Z) p0)).1
        have hu : ev (λ_ x).hom Z (μ I x Z (u Z) p0) = p0 := (unitalS x Z p0).1
        have heps : ev ε0.hom Z (uT Z) = ((I.torsor.toMap φG).hom.app (op Z) (u Z)) :=
          ε_eval Z
        have hwhisker : ev (ε0.hom ▷ G.obj x) Z
            (μ' I' (G.obj x) Z (uT Z) ((x.torsor.toMap φG).hom.app (op Z) p0)) =
            μ' (G.obj I) (G.obj x) Z
              (ev ε0.hom Z (uT Z))
              (ev (𝟙 (G.obj x)) Z ((x.torsor.toMap φG).hom.app (op Z) p0)) := by
          have e1 : ev (ε0.hom ▷ G.obj x) Z
              (μ' I' (G.obj x) Z (uT Z) ((x.torsor.toMap φG).hom.app (op Z) p0)) =
              ev (ε0.hom ⊗ₘ 𝟙 (G.obj x)) Z
              (μ' I' (G.obj x) Z (uT Z) ((x.torsor.toMap φG).hom.app (op Z) p0)) :=
            congrArg (fun k => ev k Z (μ' I' (G.obj x) Z (uT Z)
              ((x.torsor.toMap φG).hom.app (op Z) p0)))
              (tensorHom_id ε0.hom (G.obj x)).symm
          have e2 := tensorT ε0.hom (𝟙 (G.obj x)) Z (uT Z)
            ((x.torsor.toMap φG).hom.app (op Z) p0)
          exact e1.trans e2
        have hmid : ev (ε0.hom ▷ G.obj x) Z
            (μ' I' (G.obj x) Z (uT Z) ((x.torsor.toMap φG).hom.app (op Z) p0)) =
            μ' (G.obj I) (G.obj x) Z
              (((I.torsor.toMap φG).hom.app (op Z) (u Z)))
              (((x.torsor.toMap φG).hom.app (op Z) p0)) := by
          have e1 : ev ε0.hom Z (uT Z) = ((I.torsor.toMap φG).hom.app (op Z) (u Z)) :=
            heps
          have e2 : ev (𝟙 (G.obj x)) Z ((x.torsor.toMap φG).hom.app (op Z) p0) =
              ((x.torsor.toMap φG).hom.app (op Z) p0) :=
            ev_id (G.obj x) Z ((x.torsor.toMap φG).hom.app (op Z) p0)
          exact hwhisker.trans ((congrArg (fun a => μ' (G.obj I) (G.obj x) Z a
            (ev (𝟙 (G.obj x)) Z ((x.torsor.toMap φG).hom.app (op Z) p0))) e1).trans
            (congrArg (fun b => μ' (G.obj I) (G.obj x) Z
              (((I.torsor.toMap φG).hom.app (op Z) (u Z))) b) e2))
        have hR : ev (ε0.hom ▷ G.obj x ≫ (m I x).hom ≫ G.map (λ_ x).hom) Z
            (μ' I' (G.obj x) Z (uT Z) ((x.torsor.toMap φG).hom.app (op Z) p0)) =
            ((x.torsor.toMap φG).hom.app (op Z) p0) := by
          have stepA : ev (ε0.hom ▷ G.obj x ≫ (m I x).hom ≫ G.map (λ_ x).hom) Z
              (μ' I' (G.obj x) Z (uT Z) ((x.torsor.toMap φG).hom.app (op Z) p0)) =
              ev ((m I x).hom ≫ G.map (λ_ x).hom) Z
              (ev (ε0.hom ▷ G.obj x) Z
              (μ' I' (G.obj x) Z (uT Z) ((x.torsor.toMap φG).hom.app (op Z) p0))) := rfl
          have stepB1 : ev ((m I x).hom ≫ G.map (λ_ x).hom) Z
              (ev (ε0.hom ▷ G.obj x) Z
              (μ' I' (G.obj x) Z (uT Z) ((x.torsor.toMap φG).hom.app (op Z) p0))) =
              ev (G.map (λ_ x).hom) Z (ev (m I x).hom Z
              (ev (ε0.hom ▷ G.obj x) Z
              (μ' I' (G.obj x) Z (uT Z) ((x.torsor.toMap φG).hom.app (op Z) p0)))) := rfl
          have stepB : ev (G.map (λ_ x).hom) Z (ev (m I x).hom Z
              (ev (ε0.hom ▷ G.obj x) Z
              (μ' I' (G.obj x) Z (uT Z) ((x.torsor.toMap φG).hom.app (op Z) p0)))) =
              ev (G.map (λ_ x).hom) Z (ev (m I x).hom Z
              (μ' (G.obj I) (G.obj x) Z ((I.torsor.toMap φG).hom.app (op Z) (u Z))
              ((x.torsor.toMap φG).hom.app (op Z) p0))) :=
            congrArg (fun t => ev (G.map (λ_ x).hom) Z t)
              (congrArg (fun t => ev (m I x).hom Z t) hmid)
          have stepC : ev (G.map (λ_ x).hom) Z (ev (m I x).hom Z
              (μ' (G.obj I) (G.obj x) Z ((I.torsor.toMap φG).hom.app (op Z) (u Z))
              ((x.torsor.toMap φG).hom.app (op Z) p0))) =
              ev (G.map (λ_ x).hom) Z (((I ⊗ x).torsor.toMap φG).hom.app (op Z)
                (μ I x Z (u Z) p0)) :=
            congrArg (fun t => ev (G.map (λ_ x).hom) Z t)
              (m_eval I x Z (u Z) p0)
          have stepD : ev (G.map (λ_ x).hom) Z (((I ⊗ x).torsor.toMap φG).hom.app (op Z)
              (μ I x Z (u Z) p0)) =
              ((x.torsor.toMap φG).hom.app (op Z) (ev (λ_ x).hom Z (μ I x Z (u Z) p0))) :=
            evpush (λ_ x).hom Z (μ I x Z (u Z) p0)
          have stepE : ((x.torsor.toMap φG).hom.app (op Z)
              (ev (λ_ x).hom Z (μ I x Z (u Z) p0))) =
              ((x.torsor.toMap φG).hom.app (op Z) p0) :=
            congrArg (fun t => ((x.torsor.toMap φG).hom.app (op Z) t)) hu
          exact stepA.trans (stepB1.trans (stepB.trans (stepC.trans (stepD.trans stepE))))
        exact hv.trans hR.symm
      right_unitality := by
        intro x
        apply local_hom_ext (Scov I x) (hScov I x)
        rintro W Z k ⟨⟨⟨X, ⟨pX⟩⟩, ⟨i⟩⟩, ⟨⟨Y, ⟨qY⟩⟩, ⟨j⟩⟩⟩
        let p0 := x.torsor.sheaf.obj.map j.op qY
        refine ⟨μ' (G.obj x) I' Z ((x.torsor.toMap φG).hom.app (op Z) p0) (uT Z), ?_⟩
        have hv : ev (ρ_ (G.obj x)).hom Z (μ' (G.obj x) I' Z
            ((x.torsor.toMap φG).hom.app (op Z) p0) (uT Z)) =
            ((x.torsor.toMap φG).hom.app (op Z) p0) :=
          (unitalT (G.obj x) Z ((x.torsor.toMap φG).hom.app (op Z) p0)).2
        have hu : ev (ρ_ x).hom Z (μ x I Z p0 (u Z)) = p0 := (unitalS x Z p0).2
        have heps : ev ε0.hom Z (uT Z) = ((I.torsor.toMap φG).hom.app (op Z) (u Z)) :=
          ε_eval Z
        have hwhisker : ev (G.obj x ◁ ε0.hom) Z
            (μ' (G.obj x) I' Z ((x.torsor.toMap φG).hom.app (op Z) p0) (uT Z)) =
            μ' (G.obj x) (G.obj I) Z
              (ev (𝟙 (G.obj x)) Z ((x.torsor.toMap φG).hom.app (op Z) p0))
              (ev ε0.hom Z (uT Z)) := by
          have e1 : ev (G.obj x ◁ ε0.hom) Z
              (μ' (G.obj x) I' Z ((x.torsor.toMap φG).hom.app (op Z) p0) (uT Z)) =
              ev (𝟙 (G.obj x) ⊗ₘ ε0.hom) Z
              (μ' (G.obj x) I' Z ((x.torsor.toMap φG).hom.app (op Z) p0) (uT Z)) :=
            congrArg (fun k => ev k Z (μ' (G.obj x) I' Z
              ((x.torsor.toMap φG).hom.app (op Z) p0) (uT Z)))
              (id_tensorHom (G.obj x) ε0.hom).symm
          have e2 := tensorT (𝟙 (G.obj x)) ε0.hom Z
            ((x.torsor.toMap φG).hom.app (op Z) p0) (uT Z)
          exact e1.trans e2
        have hmid : ev (G.obj x ◁ ε0.hom) Z
            (μ' (G.obj x) I' Z ((x.torsor.toMap φG).hom.app (op Z) p0) (uT Z)) =
            μ' (G.obj x) (G.obj I) Z
              (((x.torsor.toMap φG).hom.app (op Z) p0))
              (((I.torsor.toMap φG).hom.app (op Z) (u Z))) := by
          have e1 : ev (𝟙 (G.obj x)) Z ((x.torsor.toMap φG).hom.app (op Z) p0) =
              ((x.torsor.toMap φG).hom.app (op Z) p0) :=
            ev_id (G.obj x) Z ((x.torsor.toMap φG).hom.app (op Z) p0)
          have e2 : ev ε0.hom Z (uT Z) = ((I.torsor.toMap φG).hom.app (op Z) (u Z)) :=
            heps
          have h1 := congrArg (fun a => μ' (G.obj x) (G.obj I) Z a
            (ev ε0.hom Z (uT Z))) e1
          have h2 := congrArg (fun b => μ' (G.obj x) (G.obj I) Z
            ((x.torsor.toMap φG).hom.app (op Z) p0) b) e2
          exact hwhisker.trans (h1.trans h2)
        have hR : ev (G.obj x ◁ ε0.hom ≫ (m x I).hom ≫ G.map (ρ_ x).hom) Z
            (μ' (G.obj x) I' Z ((x.torsor.toMap φG).hom.app (op Z) p0) (uT Z)) =
            ((x.torsor.toMap φG).hom.app (op Z) p0) := by
          have stepA : ev (G.obj x ◁ ε0.hom ≫ (m x I).hom ≫ G.map (ρ_ x).hom) Z
              (μ' (G.obj x) I' Z ((x.torsor.toMap φG).hom.app (op Z) p0) (uT Z)) =
              ev ((m x I).hom ≫ G.map (ρ_ x).hom) Z
              (ev (G.obj x ◁ ε0.hom) Z
              (μ' (G.obj x) I' Z ((x.torsor.toMap φG).hom.app (op Z) p0) (uT Z))) := rfl
          have stepB1 : ev ((m x I).hom ≫ G.map (ρ_ x).hom) Z
              (ev (G.obj x ◁ ε0.hom) Z
              (μ' (G.obj x) I' Z ((x.torsor.toMap φG).hom.app (op Z) p0) (uT Z))) =
              ev (G.map (ρ_ x).hom) Z (ev (m x I).hom Z
              (ev (G.obj x ◁ ε0.hom) Z
              (μ' (G.obj x) I' Z ((x.torsor.toMap φG).hom.app (op Z) p0) (uT Z)))) := rfl
          have stepB : ev (G.map (ρ_ x).hom) Z (ev (m x I).hom Z
              (ev (G.obj x ◁ ε0.hom) Z
              (μ' (G.obj x) I' Z ((x.torsor.toMap φG).hom.app (op Z) p0) (uT Z)))) =
              ev (G.map (ρ_ x).hom) Z (ev (m x I).hom Z
              (μ' (G.obj x) (G.obj I) Z ((x.torsor.toMap φG).hom.app (op Z) p0)
              ((I.torsor.toMap φG).hom.app (op Z) (u Z)))) :=
            congrArg (fun t => ev (G.map (ρ_ x).hom) Z t)
              (congrArg (fun t => ev (m x I).hom Z t) hmid)
          have stepC : ev (G.map (ρ_ x).hom) Z (ev (m x I).hom Z
              (μ' (G.obj x) (G.obj I) Z ((x.torsor.toMap φG).hom.app (op Z) p0)
              ((I.torsor.toMap φG).hom.app (op Z) (u Z)))) =
              ev (G.map (ρ_ x).hom) Z (((x ⊗ I).torsor.toMap φG).hom.app (op Z)
                (μ x I Z p0 (u Z))) :=
            congrArg (fun t => ev (G.map (ρ_ x).hom) Z t)
              (m_eval x I Z p0 (u Z))
          have stepD : ev (G.map (ρ_ x).hom) Z (((x ⊗ I).torsor.toMap φG).hom.app (op Z)
              (μ x I Z p0 (u Z))) =
              ((x.torsor.toMap φG).hom.app (op Z) (ev (ρ_ x).hom Z (μ x I Z p0 (u Z)))) :=
            evpush (ρ_ x).hom Z (μ x I Z p0 (u Z))
          have stepE : ((x.torsor.toMap φG).hom.app (op Z)
              (ev (ρ_ x).hom Z (μ x I Z p0 (u Z)))) =
              ((x.torsor.toMap φG).hom.app (op Z) p0) :=
            congrArg (fun t => ((x.torsor.toMap φG).hom.app (op Z) t)) hu
          exact stepA.trans (stepB1.trans (stepB.trans (stepC.trans (stepD.trans stepE))))
        exact hv.trans hR.symm }
  have μtwist : ∀ (x y : sliceQuotientObjects J A B d U) (W : Over U)
      (p : x.torsor.sheaf.obj.obj (op W)) (q : y.torsor.sheaf.obj.obj (op W))
      (ν1 ν2 : (A'.over U).obj.obj (op W)),
      μ' (G.obj x) (G.obj y) W (abelianSheafToGrpSheafObjEquiv (A'.over U) (op W)
          (Multiplicative.ofAdd ν1) • ((x.torsor.toMap φG).hom.app (op W) p))
        (abelianSheafToGrpSheafObjEquiv (A'.over U) (op W) (Multiplicative.ofAdd ν2) •
          ((y.torsor.toMap φG).hom.app (op W) q)) =
      abelianSheafToGrpSheafObjEquiv (A'.over U) (op W) (Multiplicative.ofAdd (ν1 + ν2)) •
        μ' (G.obj x) (G.obj y) W ((x.torsor.toMap φG).hom.app (op W) p)
          ((y.torsor.toMap φG).hom.app (op W) q) := by
    intro x y W p q ν1 ν2
    have hbal : ∀ (W₀ : Over U) (a₀ : (A'.over U).obj.obj (op W₀))
        (p₀ : (G.obj x).torsor.sheaf.obj.obj (op W₀))
        (q₀ : (G.obj y).torsor.sheaf.obj.obj (op W₀)),
        μ' (G.obj x) (G.obj y) W₀ (abelianSheafToGrpSheafObjEquiv (A'.over U) (op W₀)
            (Multiplicative.ofAdd a₀) • p₀) q₀ =
          abelianSheafToGrpSheafObjEquiv (A'.over U) (op W₀) (Multiplicative.ofAdd a₀) •
            μ' (G.obj x) (G.obj y) W₀ p₀ q₀ ∧
        μ' (G.obj x) (G.obj y) W₀ p₀ (abelianSheafToGrpSheafObjEquiv (A'.over U) (op W₀)
            (Multiplicative.ofAdd a₀) • q₀) =
          abelianSheafToGrpSheafObjEquiv (A'.over U) (op W₀) (Multiplicative.ofAdd a₀) •
            μ' (G.obj x) (G.obj y) W₀ p₀ q₀ :=
      fun W₀ a₀ p₀ q₀ => ⟨(hμ'bal (G.obj x) (G.obj y) W₀ a₀ p₀ q₀).1,
        (hμ'bal (G.obj x) (G.obj y) W₀ a₀ p₀ q₀).2⟩
    exact Eq.trans
      ((hbal W ν1 ((x.torsor.toMap φG).hom.app (op W) p) ((abelianSheafToGrpSheafObjEquiv (A'.over U) (op W) (Multiplicative.ofAdd ν2)) • ((y.torsor.toMap φG).hom.app (op W) q))).1)
      (Eq.trans
        (congrArg (fun t => (abelianSheafToGrpSheafObjEquiv (A'.over U) (op W) (Multiplicative.ofAdd ν1)) • t) ((hbal W ν2 ((x.torsor.toMap φG).hom.app (op W) p) ((y.torsor.toMap φG).hom.app (op W) q)).2))
        (by rw [smul_smul, ← map_mul, ← ofAdd_add]))
  refine ⟨core.toMonoidal, ?_⟩
  letI hLax : G.LaxMonoidal := core.toMonoidal.toLaxMonoidal
  intro x y W p q ν1 ν2
  have hbalS : ((x ⊗ y).torsor.toMap φG).hom.app (op W) (μ x y W p q) =
      ((x ⊗ y).torsor.toMap φG).hom.app (op W) (μ x y W p q) := rfl
  have htwist : ev ((m x y).hom) W (μ' (G.obj x) (G.obj y) W
        (abelianSheafToGrpSheafObjEquiv (A'.over U) (op W) (Multiplicative.ofAdd ν1) •
          ((x.torsor.toMap φG).hom.app (op W) p))
        (abelianSheafToGrpSheafObjEquiv (A'.over U) (op W) (Multiplicative.ofAdd ν2) •
          ((y.torsor.toMap φG).hom.app (op W) q))) =
      abelianSheafToGrpSheafObjEquiv (A'.over U) (op W) (Multiplicative.ofAdd (ν1 + ν2)) •
        ((x ⊗ y).torsor.toMap φG).hom.app (op W) (μ x y W p q) := by
    have step1 : ev ((m x y).hom) W (μ' (G.obj x) (G.obj y) W
        (abelianSheafToGrpSheafObjEquiv (A'.over U) (op W) (Multiplicative.ofAdd ν1) •
          ((x.torsor.toMap φG).hom.app (op W) p))
        (abelianSheafToGrpSheafObjEquiv (A'.over U) (op W) (Multiplicative.ofAdd ν2) •
          ((y.torsor.toMap φG).hom.app (op W) q))) =
        ev ((m x y).hom) W (abelianSheafToGrpSheafObjEquiv (A'.over U) (op W)
          (Multiplicative.ofAdd (ν1 + ν2)) •
          μ' (G.obj x) (G.obj y) W ((x.torsor.toMap φG).hom.app (op W) p)
            ((y.torsor.toMap φG).hom.app (op W) q)) :=
      congrArg (fun t => ev ((m x y).hom) W t) (μtwist x y W p q ν1 ν2)
    have hsmul : ev ((m x y).hom) W
        (abelianSheafToGrpSheafObjEquiv (A'.over U) (op W) (Multiplicative.ofAdd (ν1 + ν2)) •
          μ' (G.obj x) (G.obj y) W ((x.torsor.toMap φG).hom.app (op W) p)
            ((y.torsor.toMap φG).hom.app (op W) q)) =
        abelianSheafToGrpSheafObjEquiv (A'.over U) (op W) (Multiplicative.ofAdd (ν1 + ν2)) •
          ev ((m x y).hom) W (μ' (G.obj x) (G.obj y) W
            ((x.torsor.toMap φG).hom.app (op W) p) ((y.torsor.toMap φG).hom.app (op W) q)) :=
      (m x y).hom.toIso.hom.map_smul (op W) _ _
    have step2 : ev ((m x y).hom) W (abelianSheafToGrpSheafObjEquiv (A'.over U) (op W)
        (Multiplicative.ofAdd (ν1 + ν2)) •
        μ' (G.obj x) (G.obj y) W ((x.torsor.toMap φG).hom.app (op W) p)
          ((y.torsor.toMap φG).hom.app (op W) q)) =
        abelianSheafToGrpSheafObjEquiv (A'.over U) (op W) (Multiplicative.ofAdd (ν1 + ν2)) •
          ((x ⊗ y).torsor.toMap φG).hom.app (op W) (μ x y W p q) :=
      hsmul.trans (congrArg (fun t => abelianSheafToGrpSheafObjEquiv (A'.over U) (op W)
        (Multiplicative.ofAdd (ν1 + ν2)) • t) (m_eval x y W p q))
    exact step1.trans step2
  exact htwist

/-- For every pair of quotient objects, slice object, torsor sections, and target coefficients,
  the tensor comparison evaluates on the two coefficient-twisted pushforward sections as the
  sum-coefficient twist of the canonical pushforward of the source contracted-product section. -/
@[blueprint "def.stack_layer.users.normal_cone.local_additivity.braided_part.monoidal_comparison"]
theorem QuotientObject.pushforward_local_additive_monoidal_comparison
    [∀ V : C, HasWeakSheafify (J.over V) (Type w)]
    [∀ V : C, (J.over V).WEqualsLocallyBijective (Type w)]
    {d : A ⟶ B} {d' : A' ⟶ B'} (U : C)
    (φ₀ : A.over U ⟶ A'.over U) (φ₁ : B.over U ⟶ B'.over U)
    (comm : ((J.overPullback AddCommGrpCat U).map d) ≫ φ₁ =
      φ₀ ≫ ((J.overPullback AddCommGrpCat U).map d')) :
    let M := Classical.choose (abelianQuotientStack_picardStructure J A B d)
    let S := Classical.choose (Classical.choose_spec (abelianQuotientStack_picardStructure J A B d))
    let μ := Classical.choose (Classical.choose_spec (Classical.choose_spec
      (abelianQuotientStack_picardStructure J A B d)))
    let M' := Classical.choose (abelianQuotientStack_picardStructure J A' B' d')
    let S' := Classical.choose (Classical.choose_spec
      (abelianQuotientStack_picardStructure J A' B' d'))
    let μ' := Classical.choose (Classical.choose_spec (Classical.choose_spec
      (abelianQuotientStack_picardStructure J A' B' d')))
    letI := M U; letI := M' U; letI := S U; letI := S' U
    ∃ F : (QuotientObject.pushforward φ₀ φ₁ comm).Monoidal,
      letI := F
      ∀ (x y : sliceQuotientObjects J A B d U) (W : Over U)
        (p : x.torsor.sheaf.obj.obj (op W)) (q : y.torsor.sheaf.obj.obj (op W))
        (ν ν' : (A'.over U).obj.obj (op W)),
        (Functor.LaxMonoidal.μ (QuotientObject.pushforward φ₀ φ₁ comm) x y).toIso.hom.hom.hom.app
            (op W)
            (μ' U _ _ W
              (abelianSheafToGrpSheafObjEquiv (A'.over U) (op W) (Multiplicative.ofAdd ν) •
                (x.torsor.toMap ((abelianSheafToGrpSheaf (J.over U)).map φ₀)).hom.app (op W) p)
              (abelianSheafToGrpSheafObjEquiv (A'.over U) (op W) (Multiplicative.ofAdd ν') •
                (y.torsor.toMap ((abelianSheafToGrpSheaf (J.over U)).map φ₀)).hom.app (op W) q)) =
          abelianSheafToGrpSheafObjEquiv (A'.over U) (op W) (Multiplicative.ofAdd (ν + ν')) •
            ((x ⊗ y).torsor.toMap ((abelianSheafToGrpSheaf (J.over U)).map φ₀)).hom.app (op W)
              (μ U x y W p q) := by
  classical
  let pic := abelianQuotientStack_picardStructure J A B d
  let pic' := abelianQuotientStack_picardStructure J A' B' d'
  let M := Classical.choose pic
  let S := Classical.choose (Classical.choose_spec pic)
  let μ := Classical.choose (Classical.choose_spec (Classical.choose_spec pic))
  let M' := Classical.choose pic'
  let S' := Classical.choose (Classical.choose_spec pic')
  let μ' := Classical.choose (Classical.choose_spec (Classical.choose_spec pic'))
  letI := M U
  letI := M' U
  letI := S U
  letI := S' U
  let h := Classical.choose_spec (Classical.choose_spec (Classical.choose_spec pic))
  let h' := Classical.choose_spec (Classical.choose_spec (Classical.choose_spec pic'))
  have huniv := abelianQuotientStack_contractedProduct J A' B' d' M' S' μ'
    ⟨fun V => ⟨(h'.1 V).1, (h'.1 V).2.1, (h'.1 V).2.2.1,
      (h'.1 V).2.2.2.1, (h'.1 V).2.2.2.2.1, (h'.1 V).2.2.2.2.2.1,
      (h'.1 V).2.2.2.2.2.2.1, (h'.1 V).2.2.2.2.2.2.2.1⟩, h'.2⟩ U
  have hs := h.1 U
  have ht := h'.1 U
  exact QuotientObject.pushforward_monoidal_of_section_laws U φ₀ φ₁ comm
    (μ U) hs.1 hs.2.1 hs.2.2.1 hs.2.2.2.1 hs.2.2.2.2.1 hs.2.2.2.2.2.2.2.2
    (μ' U) ht.2.1 ht.2.2.1 huniv ht.2.2.2.1 ht.2.2.2.2.1 ht.2.2.2.2.2.2.2.2

end HodgeAtoms.Stack
