module

public meta import HodgeAtoms.Blueprint.Attr

public import Mathlib.CategoryTheory.Sites.Descent.IsStack
public import Mathlib.CategoryTheory.Bicategory.NaturalTransformation.Pseudo
public import HodgeAtoms.Nodes.def.stack_layer.users.normal_cone.trivialization
public import Mathlib.CategoryTheory.Monoidal.Braided.Basic
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.abelian_quotient_stack_picard_public.abelianQuotientStack_isStack
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.abelian_quotient_stack_picard_public.abelianQuotientStack_picardStructure
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.abelian_quotient_stack_picard_public.fwdFunctor
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.abelian_quotient_stack_pseudofunctor_public.abelianQuotientStack
public import Mathlib.CategoryTheory.Monoidal.Cartesian.FunctorCategory
public import Mathlib.CategoryTheory.Monoidal.Subcategory

/-!
# `[B/A]` is a strictly commutative Picard stack

For a site `(C, J)` and a morphism `d : A ⟶ B` of sheaves of abelian groups, the quotient stack
`abelianQuotientStack J A B d` (objects: TauCeti torsors `P` under `A` with an equivariant map
`f : P → B`) is a stack for `J`; its fibres are strictly commutative Picard groupoids whose tensor
product is the contracted product of torsors (the sheaf quotient of `P × P'` by the antidiagonal
`A`-action), and the restriction functors are monoidal; its restriction to a slice site is the
quotient stack of the restricted sheaves; and the trivial objects `τ_b` satisfy
`τ_b ≅ τ_{b'} ↔ b - b' ∈ d(A(U))`, `Aut τ_b ≅ ker d`, and every object is locally trivial.

This restates, on TauCeti's `Sheaf.Torsor` and for sheaves of abelian groups in any universe `w`,
the project's old `abelian_quotient_stack_picard` (there on the project's own `SheafTorsor`, with
sheaves in universe `max u v`).
-/

@[expose] public section

universe w v u

open CategoryTheory Opposite MonoidalCategory

namespace HodgeAtoms.Stack

variable {C : Type u} [Category.{v} C]
    (J : GrothendieckTopology C) (A B : Sheaf J AddCommGrpCat.{w}) (d : A ⟶ B)






/-- Part (b), the contracted product. For a symmetric monoidal structure on the fibres whose
tensor is witnessed by a natural `A`-balanced section map `μ` (with the properties of
`abelianQuotientStack_picardStructure`), `μ` is the quotient map of the sheaf quotient of `P × P'`
by the antidiagonal action `(a • p, q) ~ (p, a • q)`: every natural balanced map from `P × P'` into
a sheaf of sets factors uniquely through `μ`. -/
@[blueprint "def.stack_layer.users.normal_cone.abelian_quotient_stack_picard.contracted_product"]
theorem abelianQuotientStack_contractedProduct
    (M : ∀ U : C, MonoidalCategory (sliceQuotientObjects J A B d U))
    (S : ∀ U : C, letI := M U; SymmetricCategory (sliceQuotientObjects J A B d U))
    (μ : ∀ U : C, letI := M U; ∀ (x y : sliceQuotientObjects J A B d U) (W : Over U),
      x.torsor.sheaf.obj.obj (op W) → y.torsor.sheaf.obj.obj (op W) →
        (x ⊗ y).torsor.sheaf.obj.obj (op W))
    (h :
      (∀ U : C, letI := M U; letI := S U;
        (∀ (x y : sliceQuotientObjects J A B d U) {W W' : Over U} (h : W' ⟶ W)
            (p : x.torsor.sheaf.obj.obj (op W)) (q : y.torsor.sheaf.obj.obj (op W)),
          (x ⊗ y).torsor.sheaf.obj.map h.op (μ U x y W p q) =
            μ U x y W' (x.torsor.sheaf.obj.map h.op p) (y.torsor.sheaf.obj.map h.op q)) ∧
        (∀ (x y : sliceQuotientObjects J A B d U) (W : Over U) (a : (A.over U).obj.obj (op W))
            (p : x.torsor.sheaf.obj.obj (op W)) (q : y.torsor.sheaf.obj.obj (op W)),
          μ U x y W (abelianSheafToGrpSheafObjEquiv (A.over U) (op W) (Multiplicative.ofAdd a) • p) q =
              abelianSheafToGrpSheafObjEquiv (A.over U) (op W) (Multiplicative.ofAdd a) •
                μ U x y W p q ∧
            μ U x y W p (abelianSheafToGrpSheafObjEquiv (A.over U) (op W) (Multiplicative.ofAdd a) • q) =
              abelianSheafToGrpSheafObjEquiv (A.over U) (op W) (Multiplicative.ofAdd a) •
                μ U x y W p q) ∧
        (∀ (x y : sliceQuotientObjects J A B d U) (W : Over U)
            (p : x.torsor.sheaf.obj.obj (op W)) (q : y.torsor.sheaf.obj.obj (op W)),
          (x ⊗ y).toB W (μ U x y W p q) =
            (x.toB W p : ((B.over U).obj.obj (op W) : Type w)) + y.toB W q) ∧
        (∃ e : QuotientObject.Trivialization J A B d U (𝟙_ (sliceQuotientObjects J A B d U)) 0,
          ∀ (x : sliceQuotientObjects J A B d U) (W : Over U) (p : x.torsor.sheaf.obj.obj (op W)),
            (λ_ x).hom.toIso.hom.hom.hom.app (op W)
                (μ U _ x W (e.iso.hom.hom.hom.app (op W)
                  (abelianSheafToGrpSheafObjEquiv (A.over U) (op W) (Multiplicative.ofAdd 0))) p) = p ∧
              (ρ_ x).hom.toIso.hom.hom.hom.app (op W)
                (μ U x _ W p (e.iso.hom.hom.hom.app (op W)
                  (abelianSheafToGrpSheafObjEquiv (A.over U) (op W) (Multiplicative.ofAdd 0)))) = p) ∧
        (∀ (x y z : sliceQuotientObjects J A B d U) (W : Over U)
            (p : x.torsor.sheaf.obj.obj (op W)) (q : y.torsor.sheaf.obj.obj (op W))
            (r : z.torsor.sheaf.obj.obj (op W)),
          (α_ x y z).hom.toIso.hom.hom.hom.app (op W) (μ U (x ⊗ y) z W (μ U x y W p q) r) =
            μ U x (y ⊗ z) W p (μ U y z W q r)) ∧
        (∀ (x y : sliceQuotientObjects J A B d U) (W : Over U)
            (p : x.torsor.sheaf.obj.obj (op W)) (q : y.torsor.sheaf.obj.obj (op W)),
          (β_ x y).hom.toIso.hom.hom.hom.app (op W) (μ U x y W p q) = μ U y x W q p) ∧
        (∀ x : sliceQuotientObjects J A B d U, ∃ (y : sliceQuotientObjects J A B d U)
            (e : x.torsor.sheaf ≅ y.torsor.sheaf),
          (∀ (W : Over U) (a : (A.over U).obj.obj (op W)) (p : x.torsor.sheaf.obj.obj (op W)),
            e.hom.hom.app (op W)
                (abelianSheafToGrpSheafObjEquiv (A.over U) (op W) (Multiplicative.ofAdd a) • p) =
              abelianSheafToGrpSheafObjEquiv (A.over U) (op W) (Multiplicative.ofAdd (-a)) •
                e.hom.hom.app (op W) p) ∧
          (∀ (W : Over U) (p : x.torsor.sheaf.obj.obj (op W)),
            y.toB W (e.hom.hom.app (op W) p) = -(x.toB W p : ((B.over U).obj.obj (op W) : Type w))) ∧
          Nonempty (x ⊗ y ≅ 𝟙_ (sliceQuotientObjects J A B d U))) ∧
        (∀ x : sliceQuotientObjects J A B d U, (β_ x x).hom = 𝟙 (x ⊗ x))) ∧
      (∀ {U V : C} (g : V ⟶ U), letI := M U; letI := M V;
        ∃ F : (QuotientObject.pullbackFunctor J A B d g).Monoidal, letI := F;
          ∀ (x y : sliceQuotientObjects J A B d U) (W : Over V)
            (p : x.torsor.sheaf.obj.obj (op ((Over.map g).obj W)))
            (q : y.torsor.sheaf.obj.obj (op ((Over.map g).obj W))),
            (Functor.LaxMonoidal.μ (QuotientObject.pullbackFunctor J A B d g) x y).toIso.hom.hom.hom.app
                (op W) (μ V _ _ W p q) =
              μ U x y ((Over.map g).obj W) p q)) :
    ∀ (U : C), letI := M U;
      ∀ (x y : sliceQuotientObjects J A B d U) (T : Sheaf (J.over U) (Type w))
        (ν : ∀ W : Over U,
          x.torsor.sheaf.obj.obj (op W) → y.torsor.sheaf.obj.obj (op W) → T.obj.obj (op W)),
        (∀ {W W' : Over U} (hW : W' ⟶ W)
            (p : x.torsor.sheaf.obj.obj (op W)) (q : y.torsor.sheaf.obj.obj (op W)),
          T.obj.map hW.op (ν W p q) =
            ν W' (x.torsor.sheaf.obj.map hW.op p) (y.torsor.sheaf.obj.map hW.op q)) →
        (∀ (W : Over U) (a : (A.over U).obj.obj (op W))
            (p : x.torsor.sheaf.obj.obj (op W)) (q : y.torsor.sheaf.obj.obj (op W)),
          ν W (abelianSheafToGrpSheafObjEquiv (A.over U) (op W) (Multiplicative.ofAdd a) • p) q =
            ν W p (abelianSheafToGrpSheafObjEquiv (A.over U) (op W) (Multiplicative.ofAdd a) • q)) →
        ∃! φ : (x ⊗ y).torsor.sheaf ⟶ T,
          ∀ (W : Over U) (p : x.torsor.sheaf.obj.obj (op W)) (q : y.torsor.sheaf.obj.obj (op W)),
            φ.hom.app (op W) (μ U x y W p q) = ν W p q := by
  classical
  intro U
  let _ := M U
  intro x y T ν hν hbal
  have hn := (h.1 U).1
  have hb := (h.1 U).2.1
  have hgrp : ∀ (W : Over U)
      (g : ((abelianSheafToGrpSheaf (J.over U)).obj (A.over U)).obj.obj (op W)),
      ∃ a : (A.over U).obj.obj (op W),
        abelianSheafToGrpSheafObjEquiv (A.over U) (op W) (Multiplicative.ofAdd a) = g := by
    intro W g
    obtain ⟨a, rfl⟩ := (abelianSheafToGrpSheafObjEquiv (A.over U) (op W)).surjective g
    exact ⟨a.toAdd, rfl⟩
  let P := (x.torsor.sheaf.obj.prod' y.torsor.sheaf.obj) ⋙
    (Functor.uncurry.obj Limits.Types.binaryProductFunctor)
  let m : P ⟶ (x ⊗ y).torsor.sheaf.obj :=
    { app := fun W => ↾fun pq => μ U x y W.unop pq.1 pq.2
      naturality := by
        intro W W' f
        ext pq
        exact (hn x y f.unop pq.1 pq.2).symm }
  have cover (W : Over U) (r : (x ⊗ y).torsor.sheaf.obj.obj (op W)) :
      Presheaf.imageSieve m r ∈ (J.over U) W := by
    refine (J.over U).transitive (x.torsor.coversTop W) _ ?_
    rintro V f ⟨⟨V', ⟨p'⟩⟩, ⟨k⟩⟩
    refine (J.over U).superset_covering ?_ (y.torsor.coversTop V)
    rintro Z g ⟨⟨Z', ⟨q'⟩⟩, ⟨l⟩⟩
    let pZ := x.torsor.sheaf.obj.map (g ≫ k).op p'
    let q := y.torsor.sheaf.obj.map l.op q'
    obtain ⟨c, hc⟩ := MulAction.exists_smul_eq
      (((abelianSheafToGrpSheaf (J.over U)).obj (A.over U)).obj.obj (op Z))
      (μ U x y Z pZ q) ((x ⊗ y).torsor.sheaf.obj.map (g ≫ f).op r)
    obtain ⟨a, rfl⟩ := hgrp Z c
    refine ⟨(abelianSheafToGrpSheafObjEquiv (A.over U) (op Z) (Multiplicative.ofAdd a) • pZ, q),
      ?_⟩
    change μ U x y Z _ _ = _
    rw [(hb x y Z a pZ q).1]
    exact hc
  have fiber (W : Over U) (p p' : x.torsor.sheaf.obj.obj (op W))
      (q q' : y.torsor.sheaf.obj.obj (op W))
      (he : μ U x y W p q = μ U x y W p' q') : ν W p q = ν W p' q' := by
    obtain ⟨g1, rfl⟩ := MulAction.exists_smul_eq
      (((abelianSheafToGrpSheaf (J.over U)).obj (A.over U)).obj.obj (op W)) p p'
    obtain ⟨g2, rfl⟩ := MulAction.exists_smul_eq
      (((abelianSheafToGrpSheaf (J.over U)).obj (A.over U)).obj.obj (op W)) q q'
    obtain ⟨a, rfl⟩ := hgrp W g1
    obtain ⟨b, rfl⟩ := hgrp W g2
    rw [(hb x y W a p _).1, (hb x y W b p q).2, ← mul_smul] at he
    have hab := (x ⊗ y).torsor.smul_left_injective (μ U x y W p q)
      (he.symm.trans (one_smul _ _).symm)
    rw [hbal, ← mul_smul]
    change _ = ν W p (_ • q)
    rw [hab, one_smul]
  let family (W : Over U) (r : (x ⊗ y).torsor.sheaf.obj.obj (op W)) :
      Presieve.FamilyOfElements T.obj (Presheaf.imageSieve m r).arrows :=
    fun V f hf => ν V (Presheaf.localPreimage m r f hf).1
      (Presheaf.localPreimage m r f hf).2
  have compat (W : Over U) (r : (x ⊗ y).torsor.sheaf.obj.obj (op W)) :
      (family W r).Compatible := by
    intro V₁ V₂ Z g₁ g₂ f₁ f₂ hf₁ hf₂ he
    let pq₁ := Presheaf.localPreimage m r f₁ hf₁
    let pq₂ := Presheaf.localPreimage m r f₂ hf₂
    change T.obj.map g₁.op (ν V₁ pq₁.1 pq₁.2) =
      T.obj.map g₂.op (ν V₂ pq₂.1 pq₂.2)
    rw [hν, hν]
    apply fiber
    rw [← hn, ← hn]
    have h₁ : μ U x y V₁ pq₁.1 pq₁.2 = (x ⊗ y).torsor.sheaf.obj.map f₁.op r :=
      Presheaf.app_localPreimage m r f₁ hf₁
    have h₂ : μ U x y V₂ pq₂.1 pq₂.2 = (x ⊗ y).torsor.sheaf.obj.map f₂.op r :=
      Presheaf.app_localPreimage m r f₂ hf₂
    rw [h₁, h₂, ← Functor.map_comp_apply, ← Functor.map_comp_apply, ← op_comp, ← op_comp, he]
  let value (W : Over U) (r : (x ⊗ y).torsor.sheaf.obj.obj (op W)) :=
    (T.property.isSheafFor (Presheaf.imageSieve m r) (cover W r)).amalgamate
      (family W r) (compat W r)
  have value_map (W : Over U) (r : (x ⊗ y).torsor.sheaf.obj.obj (op W))
      {V : Over U} (f : V ⟶ W) (hf : Presheaf.imageSieve m r f) :
      T.obj.map f.op (value W r) = family W r f hf :=
    Presieve.IsSheafFor.valid_glue _ (compat W r) f hf
  have value_rep (W : Over U) (p : x.torsor.sheaf.obj.obj (op W))
      (q : y.torsor.sheaf.obj.obj (op W)) : value W (μ U x y W p q) = ν W p q := by
    apply (T.property.isSheafFor _ (cover W (μ U x y W p q))).isSeparatedFor.ext
    intro V f hf
    rw [value_map W _ f hf, hν]
    apply fiber
    exact (Presheaf.app_localPreimage m (μ U x y W p q) f hf).trans (hn x y f p q)
  have value_nat {W V : Over U} (f : V ⟶ W)
      (r : (x ⊗ y).torsor.sheaf.obj.obj (op W)) :
      T.obj.map f.op (value W r) = value V ((x ⊗ y).torsor.sheaf.obj.map f.op r) := by
    let R := Presheaf.imageSieve m r
    apply (T.property.isSheafFor (R.pullback f)
      ((J.over U).pullback_stable f (cover W r))).isSeparatedFor.ext
    intro Z g hg
    change Presheaf.imageSieve m r (g ≫ f) at hg
    rw [← Functor.map_comp_apply, ← op_comp, value_map W r (g ≫ f) hg]
    let pq := Presheaf.localPreimage m r (g ≫ f) hg
    have hh : μ U x y Z pq.1 pq.2 =
        (x ⊗ y).torsor.sheaf.obj.map g.op ((x ⊗ y).torsor.sheaf.obj.map f.op r) := by
      calc
        μ U x y Z pq.1 pq.2 =
            (x ⊗ y).torsor.sheaf.obj.map (g ≫ f).op r :=
          Presheaf.app_localPreimage m r (g ≫ f) hg
        _ = _ := by simp only [op_comp, Functor.map_comp, types_comp_apply]
    have hg' : Presheaf.imageSieve m ((x ⊗ y).torsor.sheaf.obj.map f.op r) g := ⟨pq, hh⟩
    rw [value_map V _ g hg']
    apply fiber
    exact hh.trans (Presheaf.app_localPreimage m _ g hg').symm
  let φ : (x ⊗ y).torsor.sheaf ⟶ T := Sheaf.homEquiv.symm
    { app := fun W => ↾fun r => value W.unop r
      naturality := by
        intro W V f
        ext r
        exact (value_nat f.unop r).symm }
  refine ⟨φ, value_rep, ?_⟩
  intro ψ hψ
  ext W r
  apply (T.property.isSheafFor _ (cover W.unop r)).isSeparatedFor.ext
  intro V f hf
  let pq := Presheaf.localPreimage m r f hf
  have hh : μ U x y V pq.1 pq.2 = (x ⊗ y).torsor.sheaf.obj.map f.op r :=
    Presheaf.app_localPreimage m r f hf
  change T.obj.map f.op (ψ.hom.app W r) = T.obj.map f.op (φ.hom.app W r)
  calc
    T.obj.map f.op (ψ.hom.app W r) =
        ψ.hom.app (op V) ((x ⊗ y).torsor.sheaf.obj.map f.op r) :=
      (ψ.hom.naturality_apply f.op r).symm
    _ = ν V pq.1 pq.2 := by rw [← hh]; exact hψ V pq.1 pq.2
    _ = φ.hom.app (op V) ((x ⊗ y).torsor.sheaf.obj.map f.op r) := by
      rw [← hh]
      exact (value_rep V pq.1 pq.2).symm
    _ = T.obj.map f.op (φ.hom.app W r) := φ.hom.naturality_apply f.op r

section SliceRestriction

variable {D : Type*} [Category D] {D' : Type*} [Category D']
  {K : GrothendieckTopology D} {K' : GrothendieckTopology D'}





variable {C : Type u} [Category.{v} C]
    (J : GrothendieckTopology C) (A B : Sheaf J AddCommGrpCat.{w}) (d : A ⟶ B)












end SliceRestriction


/-- Part (d): `τ_b ≅ τ_{b'}` iff `b - b' ∈ d(A(U))`, `Aut τ_b ≅ ker d`, and every object of
`[B/A](U)` is locally isomorphic to some `τ_b`. -/
@[blueprint "def.stack_layer.users.normal_cone.abelian_quotient_stack_picard.trivial_objects"]
theorem abelianQuotientStack_trivialObjects (U : C) :
    (∀ (b b' : (B.over U).obj.obj (op (Over.mk (𝟙 U))))
        (x y : sliceQuotientObjects J A B d U),
      QuotientObject.Trivialization J A B d U x b →
        QuotientObject.Trivialization J A B d U y b' →
          (Nonempty (x ≅ y) ↔ ∃ c : (A.over U).obj.obj (op (Over.mk (𝟙 U))),
            (b : ((B.over U).obj.obj (op (Over.mk (𝟙 U))) : Type w)) - b' =
              ((J.overPullback AddCommGrpCat U).map d).hom.app (op (Over.mk (𝟙 U))) c)) ∧
    (∀ (b : (B.over U).obj.obj (op (Over.mk (𝟙 U)))) (x : sliceQuotientObjects J A B d U),
      QuotientObject.Trivialization J A B d U x b →
        Nonempty (Aut x ≃* Multiplicative
          (((J.overPullback AddCommGrpCat U).map d).hom.app (op (Over.mk (𝟙 U)))).hom.ker)) ∧
    (∀ x : sliceQuotientObjects J A B d U, ∃ S : Sieve U, S ∈ J U ∧
      ∀ ⦃V : C⦄ (g : V ⟶ U), S g →
        ∃ b : (B.over V).obj.obj (op (Over.mk (𝟙 V))),
          Nonempty (QuotientObject.Trivialization J A B d V
            ((QuotientObject.pullbackFunctor J A B d g).obj x) b)) := by
  classical
  let top : Over U := Over.mk (𝟙 U)
  let G := (abelianSheafToGrpSheaf (J.over U)).obj (A.over U)
  let E (W : Over U) := abelianSheafToGrpSheafObjEquiv (A.over U) (op W)
  let dU := (J.overPullback AddCommGrpCat U).map d
  let toTop (W : Over U) : W ⟶ top := Over.homMk W.hom (by simp [top])
  let rA (W : Over U) (c : (A.over U).obj.obj (op top)) := (A.over U).obj.map (toTop W).op c
  let rB (W : Over U) (c : (B.over U).obj.obj (op top)) := (B.over U).obj.map (toTop W).op c
  have toTop_comp {W W' : Over U} (h : W' ⟶ W) : h ≫ toTop W = toTop W' := by
    ext; exact Over.w h
  have toTop_top : toTop top = 𝟙 top := by ext; simp [toTop, top]
  have rAtop (c : (A.over U).obj.obj (op top)) : rA top c = c := by
    simp only [rA, toTop_top, op_id, (A.over U).obj.map_id]; rfl
  have rBtop (c : (B.over U).obj.obj (op top)) : rB top c = c := by
    simp only [rB, toTop_top, op_id, (B.over U).obj.map_id]; rfl
  have dr (W : Over U) (c : (A.over U).obj.obj (op top)) :
      dU.hom.app (op W) (rA W c) = rB W (dU.hom.app (op top) c) :=
    dU.hom.naturality_apply (toTop W).op c
  -- the value at the unit section, as an element of `A(U)`
  let ofHom (f : Sheaf.Torsor.trivial G ⟶ Sheaf.Torsor.trivial G) : (A.over U).obj.obj (op top) :=
    Multiplicative.toAdd ((E top).symm (f.hom.hom.app (op top) (1 : G.obj.obj (op top))))
  have formula (f : Sheaf.Torsor.trivial G ⟶ Sheaf.Torsor.trivial G) (W : Over U)
      (a : (A.over U).obj.obj (op W)) :
      f.hom.hom.app (op W) (E W (Multiplicative.ofAdd a)) =
        E W (Multiplicative.ofAdd (a + rA W (ofHom f))) := by
    have h1 : f.hom.hom.app (op W) (E W (Multiplicative.ofAdd a)) =
        @HMul.hMul (G.obj.obj (op W)) (G.obj.obj (op W)) _ _ (E W (Multiplicative.ofAdd a))
          (f.hom.hom.app (op W) (1 : G.obj.obj (op W))) := by
      have := f.map_smul (op W) (E W (Multiplicative.ofAdd a)) (1 : G.obj.obj (op W))
      rw [Sheaf.Torsor.trivial_smul] at this
      refine Eq.trans ?_ this
      congr 1
      exact (mul_one (E W (Multiplicative.ofAdd a))).symm
    have h2 : f.hom.hom.app (op W) (1 : G.obj.obj (op W)) =
        G.obj.map (toTop W).op (f.hom.hom.app (op top) (1 : G.obj.obj (op top))) := by
      have := NatTrans.naturality_apply f.hom.hom (toTop W).op (1 : G.obj.obj (op top))
      refine Eq.trans ?_ this
      congr 1
      exact (map_one (G.obj.map (toTop W).op).hom).symm
    have h3 : f.hom.hom.app (op top) (1 : G.obj.obj (op top)) =
        E top (Multiplicative.ofAdd (ofHom f)) := by
      exact ((E top).apply_symm_apply _).symm
    rw [h1, h2, h3, abelianSheafToGrpSheaf_map_abelianSheafToGrpSheafObjEquiv, ← map_mul]
    rfl
  have ofHom_comp (f g : Sheaf.Torsor.trivial G ⟶ Sheaf.Torsor.trivial G) :
      ofHom (f ≫ g) = ofHom f + ofHom g := by
    have hf := formula f top 0
    rw [ofAdd_zero, map_one] at hf
    have hg := formula g top (0 + rA top (ofHom f))
    change Multiplicative.toAdd ((E top).symm
      (g.hom.hom.app (op top) (f.hom.hom.app (op top) (1 : G.obj.obj (op top))))) = _
    rw [hf, hg, MulEquiv.symm_apply_apply, toAdd_ofAdd, zero_add, rAtop, rAtop]
  have ofHom_inj (f g : Sheaf.Torsor.trivial G ⟶ Sheaf.Torsor.trivial G)
      (h : ofHom f = ofHom g) : f = g := by
    apply Sheaf.Torsor.hom_ext
    ext W p
    obtain ⟨a, ha⟩ := (E W.unop).surjective p
    rw [← ha]
    change f.hom.hom.app (op W.unop) (E W.unop (Multiplicative.ofAdd (Multiplicative.toAdd a))) =
      g.hom.hom.app (op W.unop) (E W.unop (Multiplicative.ofAdd (Multiplicative.toAdd a)))
    rw [formula, formula, h]
  have ofHom_surj (c : (A.over U).obj.obj (op top)) :
      ∃ f : Sheaf.Torsor.trivial G ⟶ Sheaf.Torsor.trivial G, ofHom f = c := by
    let s : (Sheaf.Torsor.trivial G).sheaf.obj.sections :=
      ⟨fun X => E X.unop (Multiplicative.ofAdd (rA X.unop c)), fun {X Y} φ => by
        change G.obj.map φ (E X.unop (Multiplicative.ofAdd (rA X.unop c))) = _
        rw [abelianSheafToGrpSheaf_map_abelianSheafToGrpSheafObjEquiv]
        congr 2
        change ((A.over U).obj.map (toTop X.unop).op ≫ (A.over U).obj.map φ) c = _
        rw [← Functor.map_comp]
        change (A.over U).obj.map (φ.unop ≫ toTop X.unop).op c = _
        rw [toTop_comp]⟩
    refine ⟨(Sheaf.Torsor.trivialHomEquiv _).symm s, ?_⟩
    change Multiplicative.toAdd ((E top).symm
      (((Sheaf.Torsor.trivialHomEquiv _).symm s).hom.hom.app (op top)
        (1 : G.obj.obj (op top)))) = c
    rw [Sheaf.Torsor.trivialHomEquiv_symm_apply_hom_app, one_smul]
    change Multiplicative.toAdd ((E top).symm (E top (Multiplicative.ofAdd (rA top c)))) = c
    rw [MulEquiv.symm_apply_apply, toAdd_ofAdd, rAtop]
  have hR {P Q : Sheaf.Torsor G} (e : P ≅ Q) (W : Over U) (q : Q.sheaf.obj.obj (op W)) :
      e.hom.hom.hom.app (op W) (e.inv.hom.hom.app (op W) q) = q :=
    congrArg (fun k : Q ⟶ Q => k.hom.hom.app (op W) q) e.inv_hom_id
  have hL {P Q : Sheaf.Torsor G} (e : P ≅ Q) (W : Over U) (p : P.sheaf.obj.obj (op W)) :
      e.inv.hom.hom.app (op W) (e.hom.hom.hom.app (op W) p) = p :=
    congrArg (fun k : P ⟶ P => k.hom.hom.app (op W) p) e.hom_inv_id
  -- every section of a trivialized object is the image of a section of `A`
  have hsurj {z : sliceQuotientObjects J A B d U} {b : (B.over U).obj.obj (op top)}
      (ez : QuotientObject.Trivialization J A B d U z b) (W : Over U)
      (p : z.torsor.sheaf.obj.obj (op W)) :
      ∃ a : (A.over U).obj.obj (op W),
        ez.iso.hom.hom.hom.app (op W) (E W (Multiplicative.ofAdd a)) = p := by
    obtain ⟨a, ha⟩ := (E W).surjective (ez.iso.inv.hom.hom.app (op W) p)
    refine ⟨Multiplicative.toAdd a, ?_⟩
    change ez.iso.hom.hom.hom.app (op W) (E W a) = p
    rw [ha]
    exact hR ez.iso W p
  -- the torsor endomorphism of the trivial torsor attached to a morphism of trivialized objects
  let H {x y : sliceQuotientObjects J A B d U} {b b' : (B.over U).obj.obj (op top)}
      (ex : QuotientObject.Trivialization J A B d U x b)
      (ey : QuotientObject.Trivialization J A B d U y b') (f : x ⟶ y) :
      Sheaf.Torsor.trivial G ⟶ Sheaf.Torsor.trivial G :=
    ex.iso.hom ≫ f.toIso.hom ≫ ey.iso.inv
  have fformula {x y : sliceQuotientObjects J A B d U} {b b' : (B.over U).obj.obj (op top)}
      (ex : QuotientObject.Trivialization J A B d U x b)
      (ey : QuotientObject.Trivialization J A B d U y b') (f : x ⟶ y) (W : Over U)
      (a : (A.over U).obj.obj (op W)) :
      f.toIso.hom.hom.hom.app (op W) (ex.iso.hom.hom.hom.app (op W) (E W (Multiplicative.ofAdd a))) =
        ey.iso.hom.hom.hom.app (op W)
          (E W (Multiplicative.ofAdd (a + rA W (ofHom (H ex ey f))))) := by
    rw [← formula]
    exact (hR ey.iso W _).symm
  have code {x y : sliceQuotientObjects J A B d U} {b b' : (B.over U).obj.obj (op top)}
      (ex : QuotientObject.Trivialization J A B d U x b)
      (ey : QuotientObject.Trivialization J A B d U y b') (f : x ⟶ y) :
      b - b' = dU.hom.app (op top) (ofHom (H ex ey f)) := by
    have h := f.compatible top (ex.iso.hom.hom.hom.app (op top) (E top (Multiplicative.ofAdd 0)))
    rw [fformula, ey.toB_eq, ex.toB_eq, zero_add, rAtop, map_zero, zero_add] at h
    change dU.hom.app (op top) _ + rB top b' = rB top b at h
    rw [rBtop, rBtop] at h
    exact sub_eq_of_eq_add h.symm
  have make {x y : sliceQuotientObjects J A B d U} {b b' : (B.over U).obj.obj (op top)}
      (ex : QuotientObject.Trivialization J A B d U x b)
      (ey : QuotientObject.Trivialization J A B d U y b') (c : (A.over U).obj.obj (op top))
      (hc : b - b' = dU.hom.app (op top) c) :
      ∃ f : x ⟶ y, ofHom (H ex ey f) = c := by
    obtain ⟨t, ht⟩ := ofHom_surj c
    have : IsIso t := IsGroupoid.all_isIso t
    let e := ex.iso.symm ≪≫ asIso t ≪≫ ey.iso
    have hH : ex.iso.hom ≫ e.hom ≫ ey.iso.inv = t := by
      simp [e]
    refine ⟨⟨e, fun X p => ?_⟩, ?_⟩
    · obtain ⟨a, rfl⟩ := hsurj ex X p
      have he : e.hom.hom.hom.app (op X) (ex.iso.hom.hom.hom.app (op X) (E X (Multiplicative.ofAdd a))) =
          ey.iso.hom.hom.hom.app (op X) (t.hom.hom.app (op X) (E X (Multiplicative.ofAdd a))) := by
        exact congrArg (fun q => ey.iso.hom.hom.hom.app (op X) (t.hom.hom.app (op X) q))
          (hL ex.iso X _)
      rw [he, formula, ht, ey.toB_eq, ex.toB_eq, map_add, add_assoc]
      congr 1
      change dU.hom.app (op X) (rA X c) + rB X b' = rB X b
      rw [dr, ← hc]
      change (B.over U).obj.map (toTop X).op (b - b') + _ = _
      rw [map_sub, sub_add_cancel]
    · change ofHom (ex.iso.hom ≫ e.hom ≫ ey.iso.inv) = c
      rw [hH, ht]
  have Hcomp {x y z : sliceQuotientObjects J A B d U} {b b' b'' : (B.over U).obj.obj (op top)}
      (ex : QuotientObject.Trivialization J A B d U x b)
      (ey : QuotientObject.Trivialization J A B d U y b')
      (ez : QuotientObject.Trivialization J A B d U z b'') (f : x ⟶ y) (g : y ⟶ z) :
      H ex ez (f ≫ g) = H ex ey f ≫ H ey ez g := by
    change ex.iso.hom ≫ (f.toIso.hom ≫ g.toIso.hom) ≫ ez.iso.inv =
      (ex.iso.hom ≫ f.toIso.hom ≫ ey.iso.inv) ≫ ey.iso.hom ≫ g.toIso.hom ≫ ez.iso.inv
    simp
  have Hinj {x y : sliceQuotientObjects J A B d U} {b b' : (B.over U).obj.obj (op top)}
      (ex : QuotientObject.Trivialization J A B d U x b)
      (ey : QuotientObject.Trivialization J A B d U y b') (f g : x ⟶ y)
      (h : ofHom (H ex ey f) = ofHom (H ex ey g)) : f = g := by
    have h' := ofHom_inj _ _ h
    apply QuotientIso.ext
    apply Iso.ext
    have hf : f.toIso.hom = ex.iso.inv ≫ H ex ey f ≫ ey.iso.hom := by simp [H]
    have hg : g.toIso.hom = ex.iso.inv ≫ H ex ey g ≫ ey.iso.hom := by simp [H]
    rw [hf, hg, h']
  refine ⟨?_, ?_, ?_⟩
  · intro b b' x y ex ey
    constructor
    · rintro ⟨f⟩
      exact ⟨_, code ex ey f.hom⟩
    · rintro ⟨c, hc⟩
      obtain ⟨f, _⟩ := make ex ey c hc
      exact ⟨asIso f⟩
  · intro b x ex
    let K := (dU.hom.app (op top)).hom.ker
    have hker (f : x ⟶ x) : ofHom (H ex ex f) ∈ K := by
      rw [AddMonoidHom.mem_ker, ← code ex ex f, sub_self]
    have hK (c : K) : b - b = dU.hom.app (op top) c.val :=
      (sub_self b).trans ((AddMonoidHom.mem_ker).1 c.property).symm
    let mk (c : K) : x ⟶ x := (make ex ex c.val (hK c)).choose
    have mkspec (c : K) : ofHom (H ex ex (mk c)) = c.val := (make ex ex c.val (hK c)).choose_spec
    refine ⟨{ toFun := fun f => Multiplicative.ofAdd (⟨ofHom (H ex ex f.asIso.hom), hker f.asIso.hom⟩ : K)
              invFun := fun c => Aut.of (asIso (mk (Multiplicative.toAdd c)))
              left_inv := ?_
              right_inv := ?_
              map_mul' := ?_ }⟩
    · intro f
      apply Aut.ext
      apply Iso.ext
      exact Hinj ex ex _ _ (mkspec _)
    · intro c
      have hc : (⟨ofHom (H ex ex (mk (Multiplicative.toAdd c))), hker _⟩ : K) =
          Multiplicative.toAdd c := Subtype.ext (mkspec _)
      exact congrArg Multiplicative.ofAdd hc
    · intro f g
      rw [← ofAdd_add]
      congr 1
      apply Subtype.ext
      change ofHom (H ex ex (g.asIso.hom ≫ f.asIso.hom)) =
        ofHom (H ex ex f.asIso.hom) + ofHom (H ex ex g.asIso.hom)
      rw [Hcomp ex ex ex, ofHom_comp, add_comm]
  · intro x
    have trivialize (V : C) (z : sliceQuotientObjects J A B d V)
        (p : z.torsor.sheaf.obj.obj (op (Over.mk (𝟙 V)))) :
        ∃ b : (B.over V).obj.obj (op (Over.mk (𝟙 V))),
          Nonempty (QuotientObject.Trivialization J A B d V z b) := by
      let t : Over V := Over.mk (𝟙 V)
      let toT (W : Over V) : W ⟶ t := Over.homMk W.hom (by simp [t])
      have toT_comp {W W' : Over V} (h : W' ⟶ W) : h ≫ toT W = toT W' := by
        ext; exact Over.w h
      let s : z.torsor.sheaf.obj.sections :=
        ⟨fun X => z.torsor.sheaf.obj.map (toT X.unop).op p, fun {X Y} φ => by
          change (z.torsor.sheaf.obj.map (toT X.unop).op ≫ z.torsor.sheaf.obj.map φ) p = _
          rw [← Functor.map_comp]
          change z.torsor.sheaf.obj.map (φ.unop ≫ toT X.unop).op p = _
          rw [toT_comp]⟩
      let φ := (Sheaf.Torsor.trivialHomEquiv z.torsor).symm s
      have : IsIso φ := IsGroupoid.all_isIso φ
      refine ⟨z.toB t p, ⟨{ iso := asIso φ, toB_eq := fun W c => ?_ }⟩⟩
      change z.toB W (φ.hom.hom.app (op W)
        (abelianSheafToGrpSheafObjEquiv (A.over V) (op W) (Multiplicative.ofAdd c))) = _
      rw [Sheaf.Torsor.trivialHomEquiv_symm_apply_hom_app, z.equivariant]
      congr 1
      exact (z.toB_natural (toT W) p).symm
    have hS := x.torsor.coversTop top
    refine ⟨Sieve.overEquiv top _, hS, ?_⟩
    intro V g hg
    have hh := (Sieve.overEquiv_iff (Y := top) _ (g : V ⟶ top.left)).1 hg
    obtain ⟨⟨W, ⟨p'⟩⟩, ⟨k⟩⟩ := hh
    let e : (Over.map g).obj (Over.mk (𝟙 V)) ⟶ Over.mk (g ≫ top.hom) :=
      Over.homMk (𝟙 V) (by simp [top])
    exact trivialize V ((QuotientObject.pullbackFunctor J A B d g).obj x)
      (x.torsor.sheaf.obj.map (e ≫ k).op p')

/-- `[B/A]` is a strictly commutative Picard stack: parts (a) to (d). -/
@[blueprint "def.stack_layer.users.normal_cone.abelian_quotient_stack_picard"]
theorem abelianQuotientStack_picard
    [∀ U : C, HasWeakSheafify (J.over U) (Type w)]
    [∀ U : C, (J.over U).WEqualsLocallyBijective (Type w)] :
    (abelianQuotientStack J A B d).IsStack J ∧
    (∃ (M : ∀ U : C, MonoidalCategory (sliceQuotientObjects J A B d U))
        (S : ∀ U : C, letI := M U; SymmetricCategory (sliceQuotientObjects J A B d U))
        (μ : ∀ U : C, letI := M U; ∀ (x y : sliceQuotientObjects J A B d U) (W : Over U),
          x.torsor.sheaf.obj.obj (op W) → y.torsor.sheaf.obj.obj (op W) →
            (x ⊗ y).torsor.sheaf.obj.obj (op W)),
      ((∀ U : C, letI := M U; letI := S U;
          (∀ (x y : sliceQuotientObjects J A B d U) {W W' : Over U} (h : W' ⟶ W)
              (p : x.torsor.sheaf.obj.obj (op W)) (q : y.torsor.sheaf.obj.obj (op W)),
            (x ⊗ y).torsor.sheaf.obj.map h.op (μ U x y W p q) =
              μ U x y W' (x.torsor.sheaf.obj.map h.op p) (y.torsor.sheaf.obj.map h.op q)) ∧
          (∀ (x y : sliceQuotientObjects J A B d U) (W : Over U) (a : (A.over U).obj.obj (op W))
              (p : x.torsor.sheaf.obj.obj (op W)) (q : y.torsor.sheaf.obj.obj (op W)),
            μ U x y W (abelianSheafToGrpSheafObjEquiv (A.over U) (op W) (Multiplicative.ofAdd a) • p) q =
                abelianSheafToGrpSheafObjEquiv (A.over U) (op W) (Multiplicative.ofAdd a) •
                  μ U x y W p q ∧
              μ U x y W p (abelianSheafToGrpSheafObjEquiv (A.over U) (op W) (Multiplicative.ofAdd a) • q) =
                abelianSheafToGrpSheafObjEquiv (A.over U) (op W) (Multiplicative.ofAdd a) •
                  μ U x y W p q) ∧
          (∀ (x y : sliceQuotientObjects J A B d U) (W : Over U)
              (p : x.torsor.sheaf.obj.obj (op W)) (q : y.torsor.sheaf.obj.obj (op W)),
            (x ⊗ y).toB W (μ U x y W p q) =
              (x.toB W p : ((B.over U).obj.obj (op W) : Type w)) + y.toB W q) ∧
          (∃ e : QuotientObject.Trivialization J A B d U (𝟙_ (sliceQuotientObjects J A B d U)) 0,
            ∀ (x : sliceQuotientObjects J A B d U) (W : Over U) (p : x.torsor.sheaf.obj.obj (op W)),
              (λ_ x).hom.toIso.hom.hom.hom.app (op W)
                  (μ U _ x W (e.iso.hom.hom.hom.app (op W)
                    (abelianSheafToGrpSheafObjEquiv (A.over U) (op W) (Multiplicative.ofAdd 0))) p) = p ∧
                (ρ_ x).hom.toIso.hom.hom.hom.app (op W)
                  (μ U x _ W p (e.iso.hom.hom.hom.app (op W)
                    (abelianSheafToGrpSheafObjEquiv (A.over U) (op W) (Multiplicative.ofAdd 0)))) = p) ∧
          (∀ (x y z : sliceQuotientObjects J A B d U) (W : Over U)
              (p : x.torsor.sheaf.obj.obj (op W)) (q : y.torsor.sheaf.obj.obj (op W))
              (r : z.torsor.sheaf.obj.obj (op W)),
            (α_ x y z).hom.toIso.hom.hom.hom.app (op W) (μ U (x ⊗ y) z W (μ U x y W p q) r) =
              μ U x (y ⊗ z) W p (μ U y z W q r)) ∧
          (∀ (x y : sliceQuotientObjects J A B d U) (W : Over U)
              (p : x.torsor.sheaf.obj.obj (op W)) (q : y.torsor.sheaf.obj.obj (op W)),
            (β_ x y).hom.toIso.hom.hom.hom.app (op W) (μ U x y W p q) = μ U y x W q p) ∧
          (∀ x : sliceQuotientObjects J A B d U, ∃ (y : sliceQuotientObjects J A B d U)
              (e : x.torsor.sheaf ≅ y.torsor.sheaf),
            (∀ (W : Over U) (a : (A.over U).obj.obj (op W)) (p : x.torsor.sheaf.obj.obj (op W)),
              e.hom.hom.app (op W)
                  (abelianSheafToGrpSheafObjEquiv (A.over U) (op W) (Multiplicative.ofAdd a) • p) =
                abelianSheafToGrpSheafObjEquiv (A.over U) (op W) (Multiplicative.ofAdd (-a)) •
                  e.hom.hom.app (op W) p) ∧
            (∀ (W : Over U) (p : x.torsor.sheaf.obj.obj (op W)),
              y.toB W (e.hom.hom.app (op W) p) = -(x.toB W p : ((B.over U).obj.obj (op W) : Type w))) ∧
            Nonempty (x ⊗ y ≅ 𝟙_ (sliceQuotientObjects J A B d U))) ∧
          (∀ x : sliceQuotientObjects J A B d U, (β_ x x).hom = 𝟙 (x ⊗ x))) ∧
        (∀ {U V : C} (g : V ⟶ U), letI := M U; letI := M V;
          ∃ F : (QuotientObject.pullbackFunctor J A B d g).Monoidal, letI := F;
            ∀ (x y : sliceQuotientObjects J A B d U) (W : Over V)
              (p : x.torsor.sheaf.obj.obj (op ((Over.map g).obj W)))
              (q : y.torsor.sheaf.obj.obj (op ((Over.map g).obj W))),
              (Functor.LaxMonoidal.μ (QuotientObject.pullbackFunctor J A B d g) x y).toIso.hom.hom.hom.app
                  (op W) (μ V _ _ W p q) =
                μ U x y ((Over.map g).obj W) p q)) ∧
        (∀ (U : C), letI := M U;
          ∀ (x y : sliceQuotientObjects J A B d U) (T : Sheaf (J.over U) (Type w))
            (ν : ∀ W : Over U,
              x.torsor.sheaf.obj.obj (op W) → y.torsor.sheaf.obj.obj (op W) → T.obj.obj (op W)),
            (∀ {W W' : Over U} (hW : W' ⟶ W)
                (p : x.torsor.sheaf.obj.obj (op W)) (q : y.torsor.sheaf.obj.obj (op W)),
              T.obj.map hW.op (ν W p q) =
                ν W' (x.torsor.sheaf.obj.map hW.op p) (y.torsor.sheaf.obj.map hW.op q)) →
            (∀ (W : Over U) (a : (A.over U).obj.obj (op W))
                (p : x.torsor.sheaf.obj.obj (op W)) (q : y.torsor.sheaf.obj.obj (op W)),
              ν W (abelianSheafToGrpSheafObjEquiv (A.over U) (op W) (Multiplicative.ofAdd a) • p) q =
                ν W p (abelianSheafToGrpSheafObjEquiv (A.over U) (op W) (Multiplicative.ofAdd a) • q)) →
            ∃! φ : (x ⊗ y).torsor.sheaf ⟶ T,
              ∀ (W : Over U) (p : x.torsor.sheaf.obj.obj (op W)) (q : y.torsor.sheaf.obj.obj (op W)),
                φ.hom.app (op W) (μ U x y W p q) = ν W p q)) ∧
    (∀ (M : ∀ U : C, MonoidalCategory (sliceQuotientObjects J A B d U))
        (S : ∀ U : C, letI := M U; SymmetricCategory (sliceQuotientObjects J A B d U))
        (μ : ∀ U : C, letI := M U; ∀ (x y : sliceQuotientObjects J A B d U) (W : Over U),
          x.torsor.sheaf.obj.obj (op W) → y.torsor.sheaf.obj.obj (op W) →
            (x ⊗ y).torsor.sheaf.obj.obj (op W))
        (_h :
      (∀ U : C, letI := M U; letI := S U;
        (∀ (x y : sliceQuotientObjects J A B d U) {W W' : Over U} (h : W' ⟶ W)
            (p : x.torsor.sheaf.obj.obj (op W)) (q : y.torsor.sheaf.obj.obj (op W)),
          (x ⊗ y).torsor.sheaf.obj.map h.op (μ U x y W p q) =
            μ U x y W' (x.torsor.sheaf.obj.map h.op p) (y.torsor.sheaf.obj.map h.op q)) ∧
        (∀ (x y : sliceQuotientObjects J A B d U) (W : Over U) (a : (A.over U).obj.obj (op W))
            (p : x.torsor.sheaf.obj.obj (op W)) (q : y.torsor.sheaf.obj.obj (op W)),
          μ U x y W (abelianSheafToGrpSheafObjEquiv (A.over U) (op W) (Multiplicative.ofAdd a) • p) q =
              abelianSheafToGrpSheafObjEquiv (A.over U) (op W) (Multiplicative.ofAdd a) •
                μ U x y W p q ∧
            μ U x y W p (abelianSheafToGrpSheafObjEquiv (A.over U) (op W) (Multiplicative.ofAdd a) • q) =
              abelianSheafToGrpSheafObjEquiv (A.over U) (op W) (Multiplicative.ofAdd a) •
                μ U x y W p q) ∧
        (∀ (x y : sliceQuotientObjects J A B d U) (W : Over U)
            (p : x.torsor.sheaf.obj.obj (op W)) (q : y.torsor.sheaf.obj.obj (op W)),
          (x ⊗ y).toB W (μ U x y W p q) =
            (x.toB W p : ((B.over U).obj.obj (op W) : Type w)) + y.toB W q) ∧
        (∃ e : QuotientObject.Trivialization J A B d U (𝟙_ (sliceQuotientObjects J A B d U)) 0,
          ∀ (x : sliceQuotientObjects J A B d U) (W : Over U) (p : x.torsor.sheaf.obj.obj (op W)),
            (λ_ x).hom.toIso.hom.hom.hom.app (op W)
                (μ U _ x W (e.iso.hom.hom.hom.app (op W)
                  (abelianSheafToGrpSheafObjEquiv (A.over U) (op W) (Multiplicative.ofAdd 0))) p) = p ∧
              (ρ_ x).hom.toIso.hom.hom.hom.app (op W)
                (μ U x _ W p (e.iso.hom.hom.hom.app (op W)
                  (abelianSheafToGrpSheafObjEquiv (A.over U) (op W) (Multiplicative.ofAdd 0)))) = p) ∧
        (∀ (x y z : sliceQuotientObjects J A B d U) (W : Over U)
            (p : x.torsor.sheaf.obj.obj (op W)) (q : y.torsor.sheaf.obj.obj (op W))
            (r : z.torsor.sheaf.obj.obj (op W)),
          (α_ x y z).hom.toIso.hom.hom.hom.app (op W) (μ U (x ⊗ y) z W (μ U x y W p q) r) =
            μ U x (y ⊗ z) W p (μ U y z W q r)) ∧
        (∀ (x y : sliceQuotientObjects J A B d U) (W : Over U)
            (p : x.torsor.sheaf.obj.obj (op W)) (q : y.torsor.sheaf.obj.obj (op W)),
          (β_ x y).hom.toIso.hom.hom.hom.app (op W) (μ U x y W p q) = μ U y x W q p) ∧
        (∀ x : sliceQuotientObjects J A B d U, ∃ (y : sliceQuotientObjects J A B d U)
            (e : x.torsor.sheaf ≅ y.torsor.sheaf),
          (∀ (W : Over U) (a : (A.over U).obj.obj (op W)) (p : x.torsor.sheaf.obj.obj (op W)),
            e.hom.hom.app (op W)
                (abelianSheafToGrpSheafObjEquiv (A.over U) (op W) (Multiplicative.ofAdd a) • p) =
              abelianSheafToGrpSheafObjEquiv (A.over U) (op W) (Multiplicative.ofAdd (-a)) •
                e.hom.hom.app (op W) p) ∧
          (∀ (W : Over U) (p : x.torsor.sheaf.obj.obj (op W)),
            y.toB W (e.hom.hom.app (op W) p) = -(x.toB W p : ((B.over U).obj.obj (op W) : Type w))) ∧
          Nonempty (x ⊗ y ≅ 𝟙_ (sliceQuotientObjects J A B d U))) ∧
        (∀ x : sliceQuotientObjects J A B d U, (β_ x x).hom = 𝟙 (x ⊗ x))) ∧
      (∀ {U V : C} (g : V ⟶ U), letI := M U; letI := M V;
        ∃ F : (QuotientObject.pullbackFunctor J A B d g).Monoidal, letI := F;
          ∀ (x y : sliceQuotientObjects J A B d U) (W : Over V)
            (p : x.torsor.sheaf.obj.obj (op ((Over.map g).obj W)))
            (q : y.torsor.sheaf.obj.obj (op ((Over.map g).obj W))),
            (Functor.LaxMonoidal.μ (QuotientObject.pullbackFunctor J A B d g) x y).toIso.hom.hom.hom.app
                (op W) (μ V _ _ W p q) =
              μ U x y ((Over.map g).obj W) p q)),
      (    ∀ (U : C), letI := M U;
      ∀ (x y : sliceQuotientObjects J A B d U) (T : Sheaf (J.over U) (Type w))
        (ν : ∀ W : Over U,
          x.torsor.sheaf.obj.obj (op W) → y.torsor.sheaf.obj.obj (op W) → T.obj.obj (op W)),
        (∀ {W W' : Over U} (hW : W' ⟶ W)
            (p : x.torsor.sheaf.obj.obj (op W)) (q : y.torsor.sheaf.obj.obj (op W)),
          T.obj.map hW.op (ν W p q) =
            ν W' (x.torsor.sheaf.obj.map hW.op p) (y.torsor.sheaf.obj.map hW.op q)) →
        (∀ (W : Over U) (a : (A.over U).obj.obj (op W))
            (p : x.torsor.sheaf.obj.obj (op W)) (q : y.torsor.sheaf.obj.obj (op W)),
          ν W (abelianSheafToGrpSheafObjEquiv (A.over U) (op W) (Multiplicative.ofAdd a) • p) q =
            ν W p (abelianSheafToGrpSheafObjEquiv (A.over U) (op W) (Multiplicative.ofAdd a) • q)) →
        ∃! φ : (x ⊗ y).torsor.sheaf ⟶ T,
          ∀ (W : Over U) (p : x.torsor.sheaf.obj.obj (op W)) (q : y.torsor.sheaf.obj.obj (op W)),
            φ.hom.app (op W) (μ U x y W p q) = ν W p q)) ∧
    (∀ U : C, ∃ η : Pseudofunctor.StrongTrans
          ((Over.forget U).op.toPseudofunctor.comp (abelianQuotientStack J A B d))
          (abelianQuotientStack (J.over U) (A.over U) (B.over U)
            ((J.overPullback AddCommGrpCat U).map d)),
        ∀ V, (η.app V).toFunctor.IsEquivalence) ∧
    (∀ U : C,
      (∀ (b b' : (B.over U).obj.obj (op (Over.mk (𝟙 U))))
          (x y : sliceQuotientObjects J A B d U),
        QuotientObject.Trivialization J A B d U x b →
          QuotientObject.Trivialization J A B d U y b' →
            (Nonempty (x ≅ y) ↔ ∃ c : (A.over U).obj.obj (op (Over.mk (𝟙 U))),
              (b : ((B.over U).obj.obj (op (Over.mk (𝟙 U))) : Type w)) - b' =
                ((J.overPullback AddCommGrpCat U).map d).hom.app (op (Over.mk (𝟙 U))) c)) ∧
      (∀ (b : (B.over U).obj.obj (op (Over.mk (𝟙 U)))) (x : sliceQuotientObjects J A B d U),
        QuotientObject.Trivialization J A B d U x b →
          Nonempty (Aut x ≃* Multiplicative
            (((J.overPullback AddCommGrpCat U).map d).hom.app (op (Over.mk (𝟙 U)))).hom.ker)) ∧
      (∀ x : sliceQuotientObjects J A B d U, ∃ S : Sieve U, S ∈ J U ∧
        ∀ ⦃V : C⦄ (g : V ⟶ U), S g →
          ∃ b : (B.over V).obj.obj (op (Over.mk (𝟙 V))),
            Nonempty (QuotientObject.Trivialization J A B d V
              ((QuotientObject.pullbackFunctor J A B d g).obj x) b))) :=
  ⟨abelianQuotientStack_isStack J A B d,
    (by
      obtain ⟨M, S, μ, h⟩ := abelianQuotientStack_picardStructure J A B d
      exact ⟨M, S, μ,
        ⟨fun U => by
          rcases h.1 U with ⟨h1, h2, h3, h4, h5, h6, h7, h8, _⟩
          exact ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩, h.2⟩,
        abelianQuotientStack_contractedProduct J A B d M S μ
          ⟨fun U => by
            rcases h.1 U with ⟨h1, h2, h3, h4, h5, h6, h7, h8, _⟩
            exact ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩, h.2⟩⟩),
    (by
      intro M S μ h
      exact abelianQuotientStack_contractedProduct J A B d M S μ h),
    abelianQuotientStack_sliceRestriction J A B d,
    abelianQuotientStack_trivialObjects J A B d⟩

end HodgeAtoms.Stack
