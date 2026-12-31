module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.abelian_quotient_stack_picard_public.fwdFunctor
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.picard_stack_diagram_public.ofArrow
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.picard_stack_diagram
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.abelian_quotient_stack_picard_public.abelianQuotientStack_picardStructure

public section

open CategoryTheory Opposite Presieve MonoidalCategory

namespace HodgeAtoms.Stack

universe u v w

noncomputable section Factor
variable {C : Type u} [Category.{v} C] (J : GrothendieckTopology C)
variable (A B : Sheaf J AddCommGrpCat.{w}) (d : A ⟶ B) (U : C)
variable [∀ V : C, HasWeakSheafify (J.over V) (Type w)]
variable [∀ V : C, (J.over V).WEqualsLocallyBijective (Type w)]

local instance :
    MonoidalCategory (sliceQuotientObjects J A B d U) :=
  quotientPicardMonoidal J (Arrow.mk d) (LocallyDiscrete.mk (op U))

/-- A natural balanced family into a sheaf factors uniquely through the chosen
contracted-product sections. -/
private theorem quotientPicardSection_factor
    (x y : sliceQuotientObjects J A B d U) (T : Sheaf (J.over U) (Type w))
    (ν : ∀ W : Over U, x.torsor.sheaf.obj.obj (op W) → y.torsor.sheaf.obj.obj (op W) →
      T.obj.obj (op W))
    (hn : ∀ {W W' : Over U} (hW : W' ⟶ W) (p : x.torsor.sheaf.obj.obj (op W))
      (q : y.torsor.sheaf.obj.obj (op W)),
      T.obj.map hW.op (ν W p q) =
        ν W' (x.torsor.sheaf.obj.map hW.op p) (y.torsor.sheaf.obj.map hW.op q))
    (hb : ∀ (W : Over U) (a : (A.over U).obj.obj (op W)) (p : x.torsor.sheaf.obj.obj (op W))
      (q : y.torsor.sheaf.obj.obj (op W)),
      ν W (abelianSheafToGrpSheafObjEquiv (A.over U) (op W) (Multiplicative.ofAdd a) • p) q =
        ν W p (abelianSheafToGrpSheafObjEquiv (A.over U) (op W)
          (Multiplicative.ofAdd a) • q)) :
    ExistsUnique
      (fun φ : (tensorObj x y).torsor.sheaf ⟶ T =>
        ∀ (W : Over U) (p : x.torsor.sheaf.obj.obj (op W))
          (q : y.torsor.sheaf.obj.obj (op W)),
          φ.hom.app (op W) (quotientPicardSection J A B d U x y W p q) = ν W p q) := by
  let μ := quotientPicardSection J A B d U
  have hpic := quotientPicardSection_spec J A B d
  have μ_nat := (hpic.1 U).1
  have μ_bal := (hpic.1 U).2.1
  have μ_smul_left (Z : Over U) (g : ((abelianSheafToGrpSheaf (J.over U)).obj (A.over U)).obj.obj
      (op Z)) (p : x.torsor.sheaf.obj.obj (op Z)) (q : y.torsor.sheaf.obj.obj (op Z)) :
      μ x y Z (g • p) q = g • μ x y Z p q := by
    obtain ⟨c, rfl⟩ := (abelianSheafToGrpSheafObjEquiv (A.over U) (op Z)).surjective g
    simpa [ofAdd_toAdd] using (μ_bal x y Z c.toAdd p q).1
  have μ_smul_right (Z : Over U) (g : ((abelianSheafToGrpSheaf (J.over U)).obj (A.over U)).obj.obj
      (op Z)) (p : x.torsor.sheaf.obj.obj (op Z)) (q : y.torsor.sheaf.obj.obj (op Z)) :
      μ x y Z p (g • q) = g • μ x y Z p q := by
    obtain ⟨c, rfl⟩ := (abelianSheafToGrpSheafObjEquiv (A.over U) (op Z)).surjective g
    simpa [ofAdd_toAdd] using (μ_bal x y Z c.toAdd p q).2
  have ν_swap (Z : Over U) (g : ((abelianSheafToGrpSheaf (J.over U)).obj (A.over U)).obj.obj
      (op Z)) (p : x.torsor.sheaf.obj.obj (op Z)) (q : y.torsor.sheaf.obj.obj (op Z)) :
      ν Z (g • p) q = ν Z p (g • q) := by
    obtain ⟨c, rfl⟩ := (abelianSheafToGrpSheafObjEquiv (A.over U) (op Z)).surjective g
    simpa [ofAdd_toAdd] using hb Z c.toAdd p q
  have repr_eq (Z : Over U)
      (p p' : x.torsor.sheaf.obj.obj (op Z))
      (q q' : y.torsor.sheaf.obj.obj (op Z))
      (hμ : μ x y Z p q = μ x y Z p' q') : ν Z p q = ν Z p' q' := by
    let G := ((abelianSheafToGrpSheaf (J.over U)).obj (A.over U)).obj.obj (op Z)
    let a : G := x.torsor.sdiv p p'
    let b : G := y.torsor.sdiv q q'
    have ha : a • p' = p := x.torsor.sdiv_smul p p'
    have hbq : b • q' = q := y.torsor.sdiv_smul q q'
    have hmul : (a * b) • μ x y Z p' q' = μ x y Z p' q' := by
      rw [mul_smul, ← μ_smul_right, ← μ_smul_left, ha, hbq, hμ]
    have hab : a * b = 1 :=
      (x ⊗ y).torsor.smul_left_injective (μ x y Z p' q')
        (hmul.trans (one_smul _ _).symm)
    calc ν Z p q = ν Z (a • p') (b • q') := by rw [ha, hbq]
      _ = ν Z p' (a • (b • q')) := ν_swap Z a p' (b • q')
      _ = ν Z p' ((a * b) • q') := by rw [← mul_smul]
      _ = ν Z p' q' := by rw [hab, one_smul]
  -- Every tensor section is locally a pure pair, so a sheaf map is fixed by its
  -- values on those pairs. Build the map by gluing the balanced family.
  let t := tensorObj x y
  let S (W : Over U) : Sieve W :=
    Sieve.ofObjects (fun i : {V : Over U // Nonempty (x.torsor.sheaf.obj.obj (op V))} ↦ i.val) W ⊓
      Sieve.ofObjects (fun i : {V : Over U // Nonempty (y.torsor.sheaf.obj.obj (op V))} ↦ i.val) W
  have hS (W : Over U) : S W ∈ (J.over U) W :=
    (J.over U).intersection_covering (x.torsor.coversTop W) (y.torsor.coversTop W)
  have local_ext (W : Over U) (r : t.torsor.sheaf.obj.obj (op W)) (a b : T.obj.obj (op W))
      (h : ∀ (Z : Over U) (f : Z ⟶ W) (p : x.torsor.sheaf.obj.obj (op Z))
        (q : y.torsor.sheaf.obj.obj (op Z)),
        t.torsor.sheaf.obj.map f.op r = μ x y Z p q →
          T.obj.map f.op a = T.obj.map f.op b) : a = b := by
    apply (T.property.isSheafFor _ (hS W)).isSeparatedFor.ext
    rintro Z f ⟨⟨⟨X, ⟨p⟩⟩, ⟨i⟩⟩, ⟨⟨Y, ⟨q⟩⟩, ⟨j⟩⟩⟩
    let p' := x.torsor.sheaf.obj.map i.op p
    let q' := y.torsor.sheaf.obj.map j.op q
    obtain ⟨k, hk⟩ := MulAction.exists_smul_eq
      (((abelianSheafToGrpSheaf (J.over U)).obj (A.over U)).obj.obj (op Z))
      (μ x y Z p' q') (t.torsor.sheaf.obj.map f.op r)
    exact h Z f (k • p') q' (hk.symm.trans (μ_smul_left Z k p' q').symm)
  have pure_exists (W : Over U) (r : t.torsor.sheaf.obj.obj (op W)) {Z : Over U} (f : Z ⟶ W)
      (hx : Nonempty (x.torsor.sheaf.obj.obj (op Z)))
      (hy : Nonempty (y.torsor.sheaf.obj.obj (op Z))) :
      ∃ (p : x.torsor.sheaf.obj.obj (op Z)) (q : y.torsor.sheaf.obj.obj (op Z)),
        t.torsor.sheaf.obj.map f.op r = μ x y Z p q := by
    let g := t.torsor.sdiv (t.torsor.sheaf.obj.map f.op r) (μ x y Z hx.some hy.some)
    refine ⟨g • hx.some, hy.some, ?_⟩
    rw [μ_smul_left]
    exact (t.torsor.sdiv_smul _ _).symm
  let hxOf {W Z : Over U} {f : Z ⟶ W} (hf : (S W).arrows f) :
      Nonempty (x.torsor.sheaf.obj.obj (op Z)) :=
    ⟨x.torsor.sheaf.obj.map hf.1.choose_spec.some.op hf.1.choose.2.some⟩
  let hyOf {W Z : Over U} {f : Z ⟶ W} (hf : (S W).arrows f) :
      Nonempty (y.torsor.sheaf.obj.obj (op Z)) :=
    ⟨y.torsor.sheaf.obj.map hf.2.choose_spec.some.op hf.2.choose.2.some⟩
  let rep (W : Over U) (r : t.torsor.sheaf.obj.obj (op W)) {Z : Over U} (f : Z ⟶ W)
      (hf : (S W).arrows f) :
      x.torsor.sheaf.obj.obj (op Z) × y.torsor.sheaf.obj.obj (op Z) :=
    let e := pure_exists W r f (hxOf hf) (hyOf hf)
    (e.choose, e.choose_spec.choose)
  have rep_μ (W : Over U) (r : t.torsor.sheaf.obj.obj (op W)) {Z : Over U} (f : Z ⟶ W)
      (hf : (S W).arrows f) :
      t.torsor.sheaf.obj.map f.op r = μ x y Z (rep W r f hf).1 (rep W r f hf).2 := by
    dsimp [rep]
    exact (pure_exists W r f (hxOf hf) (hyOf hf)).choose_spec.choose_spec
  let family (W : Over U) (r : t.torsor.sheaf.obj.obj (op W)) :
      FamilyOfElements T.obj (S W).arrows :=
    fun _ f hf => ν _ (rep W r f hf).1 (rep W r f hf).2
  have compat (W : Over U) (r : t.torsor.sheaf.obj.obj (op W)) : (family W r).Compatible := by
    intro Y1 Y2 Z g1 g2 f1 f2 hf1 hf2 hcomm
    dsimp only [family]
    let p1 := (rep W r f1 hf1).1
    let q1 := (rep W r f1 hf1).2
    let p2 := (rep W r f2 hf2).1
    let q2 := (rep W r f2 hf2).2
    have h1 : t.torsor.sheaf.obj.map f1.op r = μ x y Y1 p1 q1 := rep_μ W r f1 hf1
    have h2 : t.torsor.sheaf.obj.map f2.op r = μ x y Y2 p2 q2 := rep_μ W r f2 hf2
    have hpull1 :
        μ x y Z (x.torsor.sheaf.obj.map g1.op p1) (y.torsor.sheaf.obj.map g1.op q1) =
        t.torsor.sheaf.obj.map (g1 ≫ f1).op r := by
      have hnat := (μ_nat x y g1 p1 q1).symm
      dsimp [μ] at hnat h1 ⊢
      rw [hnat, ← h1]
      simp [Functor.map_comp]
      rfl
    have hpull2 :
        μ x y Z (x.torsor.sheaf.obj.map g2.op p2) (y.torsor.sheaf.obj.map g2.op q2) =
        t.torsor.sheaf.obj.map (g2 ≫ f2).op r := by
      have hnat := (μ_nat x y g2 p2 q2).symm
      dsimp [μ] at hnat h2 ⊢
      rw [hnat, ← h2]
      simp [Functor.map_comp]
      rfl
    refine (hn g1 p1 q1).trans ((repr_eq Z
      (x.torsor.sheaf.obj.map g1.op p1) (x.torsor.sheaf.obj.map g2.op p2)
      (y.torsor.sheaf.obj.map g1.op q1) (y.torsor.sheaf.obj.map g2.op q2) ?_).trans
        (hn g2 p2 q2).symm)
    rw [hpull1, hpull2, hcomm]
  let app (W : Over U) (r : t.torsor.sheaf.obj.obj (op W)) : T.obj.obj (op W) :=
    (T.property.isSheafFor (S W) (hS W)).amalgamate (family W r) (compat W r)
  have glue (W : Over U) (r : t.torsor.sheaf.obj.obj (op W)) {Z : Over U} (f : Z ⟶ W)
      (hf : (S W).arrows f) :
      T.obj.map f.op (app W r) = ν Z (rep W r f hf).1 (rep W r f hf).2 := by
    simpa [app, family] using
      (T.property.isSheafFor (S W) (hS W)).valid_glue (compat W r) f hf
  have app_μ (W : Over U) (p : x.torsor.sheaf.obj.obj (op W))
      (q : y.torsor.sheaf.obj.obj (op W)) : app W (μ x y W p q) = ν W p q := by
    have hid : (S W).arrows (𝟙 W) := ⟨⟨⟨W, ⟨p⟩⟩, ⟨𝟙 W⟩⟩, ⟨⟨W, ⟨q⟩⟩, ⟨𝟙 W⟩⟩⟩
    have hglue := glue W (μ x y W p q) (𝟙 W) hid
    rw [op_id] at hglue
    rw [CategoryTheory.Functor.map_id T.obj (op W)] at hglue
    change app W (μ x y W p q) =
      ν W (rep W (μ x y W p q) (𝟙 W) hid).1 (rep W (μ x y W p q) (𝟙 W) hid).2 at hglue
    have hrep := rep_μ W (μ x y W p q) (𝟙 W) hid
    rw [op_id] at hrep
    rw [CategoryTheory.Functor.map_id t.torsor.sheaf.obj (op W)] at hrep
    change μ x y W p q =
      μ x y W (rep W (μ x y W p q) (𝟙 W) hid).1
        (rep W (μ x y W p q) (𝟙 W) hid).2 at hrep
    exact hglue.trans (repr_eq W _ p _ q hrep.symm)
  have app_nat {W Z : Over U} (f : Z ⟶ W) (r : t.torsor.sheaf.obj.obj (op W)) :
      T.obj.map f.op (app W r) = app Z (t.torsor.sheaf.obj.map f.op r) := by
    apply (T.property.isSheafFor (S Z) (hS Z)).isSeparatedFor.ext
    intro Z' g hg
    have hgW : (S W).arrows (g ≫ f) := ⟨hg.1, hg.2⟩
    calc
      T.obj.map g.op (T.obj.map f.op (app W r))
          = T.obj.map (g ≫ f).op (app W r) := by
            simp [op_comp, Functor.map_comp]
        _ = ν Z' (rep W r (g ≫ f) hgW).1 (rep W r (g ≫ f) hgW).2 := glue W r (g ≫ f) hgW
        _ = ν Z' (rep Z (t.torsor.sheaf.obj.map f.op r) g hg).1
              (rep Z (t.torsor.sheaf.obj.map f.op r) g hg).2 :=
            repr_eq Z' _ _ _ _ (by
              rw [← rep_μ W r (g ≫ f) hgW, ← rep_μ Z (t.torsor.sheaf.obj.map f.op r) g hg]
              simp [op_comp, Functor.map_comp])
        _ = T.obj.map g.op (app Z (t.torsor.sheaf.obj.map f.op r)) :=
            (glue Z (t.torsor.sheaf.obj.map f.op r) g hg).symm
  let η : t.torsor.sheaf.obj ⟶ T.obj :=
    { app := fun
        | Opposite.op W => TypeCat.ofHom (app W)
      naturality := by
        intro X Y f
        cases X with
        | op W =>
          cases Y with
          | op Z =>
            ext r
            simpa [TypeCat.ofHom_apply] using (app_nat f.unop r).symm }
  let φ : t.torsor.sheaf ⟶ T := ObjectProperty.homMk η
  refine ⟨φ, ?_, ?_⟩
  · intro W p q
    simpa [φ, η, ObjectProperty.homMk_hom] using app_μ W p q
  · intro ψ hψ
    apply Sheaf.hom_ext
    ext W r
    simpa using (local_ext W.unop r ((ConcreteCategory.hom (φ.hom.app W)) r)
      ((ConcreteCategory.hom (ψ.hom.app W)) r) (by
        intro Z f p q hr
        rw [← φ.hom.naturality_apply f.op r, ← ψ.hom.naturality_apply f.op r, hr, hψ Z p q]
        simpa [φ, η, ObjectProperty.homMk_hom] using app_μ Z p q)).symm

end Factor

noncomputable section SliceBraided

open CategoryTheory Opposite

variable {C : Type u} [Category.{v} C] (J : GrothendieckTopology C)
variable (A B : Sheaf J AddCommGrpCat.{w}) (δ : A ⟶ B) (U : C) (V0 : Over U)
variable [∀ V : C, HasWeakSheafify (J.over V) (Type w)]
variable [∀ V : C, (J.over V).WEqualsLocallyBijective (Type w)]
variable [∀ V : Over U, HasWeakSheafify ((J.over U).over V) (Type w)]
variable [∀ V : Over U, ((J.over U).over V).WEqualsLocallyBijective (Type w)]

private abbrev srcMonoidal : MonoidalCategory (sliceQuotientObjects J A B δ V0.left) :=
  quotientPicardMonoidal J (Arrow.mk δ) ⟨op V0.left⟩

private abbrev srcSymmetric :
    letI := srcMonoidal (J := J) (A := A) (B := B) (δ := δ) (U := U) (V0 := V0)
    SymmetricCategory (sliceQuotientObjects J A B δ V0.left) :=
  quotientPicardSymmetric J (Arrow.mk δ) ⟨op V0.left⟩

private abbrev tgtMonoidal :
    MonoidalCategory (sliceQuotientObjects (J.over U) (A.over U) (B.over U)
      ((J.overPullback AddCommGrpCat.{w} U).map δ) V0) :=
  quotientPicardMonoidal (J.over U)
    (Arrow.mk ((J.overPullback AddCommGrpCat.{w} U).map δ)) ⟨op V0⟩

private abbrev tgtSymmetric :
    letI := tgtMonoidal (J := J) (A := A) (B := B) (δ := δ) (U := U) (V0 := V0)
    SymmetricCategory (sliceQuotientObjects (J.over U) (A.over U) (B.over U)
      ((J.overPullback AddCommGrpCat.{w} U).map δ) V0) :=
  quotientPicardSymmetric (J.over U)
    (Arrow.mk ((J.overPullback AddCommGrpCat.{w} U).map δ)) ⟨op V0⟩

attribute [local instance] srcMonoidal srcSymmetric tgtMonoidal tgtSymmetric

private theorem sliceTensorComparison
    (x y : sliceQuotientObjects J A B δ V0.left) :
    ∃ e : (fwdFunctor J A B δ U V0).obj x ⊗ (fwdFunctor J A B δ U V0).obj y ≅
        (fwdFunctor J A B δ U V0).obj (x ⊗ y),
      ∀ (W : Over V0)
        (p : x.torsor.sheaf.obj.obj (op (V0.iteratedSliceForward.obj W)))
        (q : y.torsor.sheaf.obj.obj (op (V0.iteratedSliceForward.obj W))),
        e.hom.toIso.hom.hom.hom.app (op W)
            (quotientPicardSection (J.over U) (A.over U) (B.over U)
              ((J.overPullback AddCommGrpCat.{w} U).map δ) V0
              ((fwdFunctor J A B δ U V0).obj x) ((fwdFunctor J A B δ U V0).obj y) W
              (fwdOfSection J A B δ U V0 x W p)
              (fwdOfSection J A B δ U V0 y W q)) =
          fwdOfSection J A B δ U V0 (x ⊗ y) W
            (quotientPicardSection J A B δ V0.left x y
              (V0.iteratedSliceForward.obj W) p q) := by
  let F := fwdFunctor J A B δ U V0
  let δV := (J.overPullback AddCommGrpCat.{w} U).map δ
  let μU := quotientPicardSection J A B δ V0.left
  let μV := quotientPicardSection (J.over U) (A.over U) (B.over U)
    ((J.overPullback AddCommGrpCat.{w} U).map δ) V0
  let ν (W : Over V0) (p : (F.obj x).torsor.sheaf.obj.obj (op W))
      (q : (F.obj y).torsor.sheaf.obj.obj (op W)) :
      (F.obj (x ⊗ y)).torsor.sheaf.obj.obj (op W) :=
    fwdOfSection J A B δ U V0 (x ⊗ y) W
      (μU x y (V0.iteratedSliceForward.obj W) (fwdSection J A B δ U V0 x W p)
        (fwdSection J A B δ U V0 y W q))
  have hn : ∀ {W W' : Over V0} (hW : W' ⟶ W)
      (p : (F.obj x).torsor.sheaf.obj.obj (op W))
      (q : (F.obj y).torsor.sheaf.obj.obj (op W)),
      (F.obj (x ⊗ y)).torsor.sheaf.obj.map hW.op (ν W p q) =
        ν W' ((F.obj x).torsor.sheaf.obj.map hW.op p)
          ((F.obj y).torsor.sheaf.obj.map hW.op q) := by
    intro W W' hW p q
    dsimp [ν]
    rw [fwdOfSection_map J A B δ U V0 (x ⊗ y) hW]
    have μ_nat := ((quotientPicardSection_spec J A B δ).1 V0.left).1
    rw [μ_nat x y (V0.iteratedSliceForward.map hW) (fwdSection J A B δ U V0 x W p)
      (fwdSection J A B δ U V0 y W q)]
    rw [← fwdSection_map J A B δ U V0 x hW p, ← fwdSection_map J A B δ U V0 y hW q]
  have hb : ∀ (W : Over V0) (a : ((A.over U).over V0).obj.obj (op W))
      (p : (F.obj x).torsor.sheaf.obj.obj (op W))
      (q : (F.obj y).torsor.sheaf.obj.obj (op W)),
      ν W (abelianSheafToGrpSheafObjEquiv ((A.over U).over V0) (op W)
          (Multiplicative.ofAdd a) • p) q =
        ν W p (abelianSheafToGrpSheafObjEquiv ((A.over U).over V0) (op W)
          (Multiplicative.ofAdd a) • q) := by
    intro W a p q
    dsimp [ν]
    rw [fwdSection_smul J A B δ U V0 x W a p, fwdSection_smul J A B δ U V0 y W a q]
    have μ_bal := ((quotientPicardSection_spec J A B δ).1 V0.left).2.1
    exact congrArg (fwdOfSection J A B δ U V0 (x ⊗ y) W)
      (((μ_bal x y (V0.iteratedSliceForward.obj W) a
        (fwdSection J A B δ U V0 x W p) (fwdSection J A B δ U V0 y W q)).1).trans
        ((μ_bal x y (V0.iteratedSliceForward.obj W) a
          (fwdSection J A B δ U V0 x W p) (fwdSection J A B δ U V0 y W q)).2).symm)
  obtain ⟨φ, hφ, _⟩ := quotientPicardSection_factor (J.over U) (A.over U) (B.over U)
    ((J.overPullback AddCommGrpCat.{w} U).map δ) V0 (F.obj x) (F.obj y)
    (F.obj (x ⊗ y)).torsor.sheaf ν hn hb
  have local_ext (T : Sheaf ((J.over U).over V0) (Type w)) (W : Over V0)
      (r : (F.obj x ⊗ F.obj y).torsor.sheaf.obj.obj (op W)) (a b : T.obj.obj (op W))
      (h : ∀ (Z : Over V0) (f : Z ⟶ W) (p : (F.obj x).torsor.sheaf.obj.obj (op Z))
        (q : (F.obj y).torsor.sheaf.obj.obj (op Z)),
        (F.obj x ⊗ F.obj y).torsor.sheaf.obj.map f.op r =
            μV (F.obj x) (F.obj y) Z p q →
          T.obj.map f.op a = T.obj.map f.op b) : a = b := by
    have hS := ((J.over U).over V0).intersection_covering ((F.obj x).torsor.coversTop W)
      ((F.obj y).torsor.coversTop W)
    apply (T.property.isSheafFor _ hS).isSeparatedFor.ext
    rintro Z f ⟨⟨⟨X, ⟨p⟩⟩, ⟨i⟩⟩, ⟨⟨Y, ⟨q⟩⟩, ⟨j⟩⟩⟩
    let p' := (F.obj x).torsor.sheaf.obj.map i.op p
    let q' := (F.obj y).torsor.sheaf.obj.map j.op q
    obtain ⟨k, hk⟩ := MulAction.exists_smul_eq
      (((abelianSheafToGrpSheaf ((J.over U).over V0)).obj ((A.over U).over V0)).obj.obj (op Z))
      (μV (F.obj x) (F.obj y) Z p' q')
      ((F.obj x ⊗ F.obj y).torsor.sheaf.obj.map f.op r)
    obtain ⟨c, rfl⟩ :=
      (abelianSheafToGrpSheafObjEquiv ((A.over U).over V0) (op Z)).surjective k
    have μ_balV := ((quotientPicardSection_spec (J.over U) (A.over U) (B.over U) δV).1 V0).2.1
    exact h Z f (_ • p') q' (hk.symm.trans
      (μ_balV (F.obj x) (F.obj y) Z c.toAdd p' q').1.symm)
  have ν_smul_left (W : Over V0) (a : ((A.over U).over V0).obj.obj (op W))
      (p : (F.obj x).torsor.sheaf.obj.obj (op W))
      (q : (F.obj y).torsor.sheaf.obj.obj (op W)) :
      ν W (abelianSheafToGrpSheafObjEquiv ((A.over U).over V0) (op W) (Multiplicative.ofAdd a) • p)
          q =
        abelianSheafToGrpSheafObjEquiv ((A.over U).over V0) (op W) (Multiplicative.ofAdd a) •
          ν W p q := by
    dsimp [ν]
    rw [fwdSection_smul J A B δ U V0 x W a p]
    rw [fwdOfSection_smul J A B δ U V0 (x ⊗ y) W a]
    have μ_bal := ((quotientPicardSection_spec J A B δ).1 V0.left).2.1
    refine congrArg (fwdOfSection J A B δ U V0 (x ⊗ y) W) ?_
    dsimp [μU]
    exact (μ_bal x y (V0.iteratedSliceForward.obj W) a (fwdSection J A B δ U V0 x W p)
      (fwdSection J A B δ U V0 y W q)).1
  have equivariant (W : (Over V0)ᵒᵖ)
      (a : ((abelianSheafToGrpSheaf ((J.over U).over V0)).obj ((A.over U).over V0)).obj.obj W)
      (r : (F.obj x ⊗ F.obj y).torsor.sheaf.obj.obj W) :
      φ.hom.app W (a • r) = a • φ.hom.app W r := by
    apply local_ext (F.obj (x ⊗ y)).torsor.sheaf W.unop r
    intro Z f p q hpq
    rw [← φ.hom.naturality_apply, (F.obj x ⊗ F.obj y).torsor.map_smul, hpq,
      (F.obj (x ⊗ y)).torsor.map_smul, ← φ.hom.naturality_apply, hpq]
    obtain ⟨c, hc⟩ := (abelianSheafToGrpSheafObjEquiv ((A.over U).over V0) (op Z)).surjective
      (((abelianSheafToGrpSheaf ((J.over U).over V0)).obj ((A.over U).over V0)).obj.map f.op a)
    have μ_balV := ((quotientPicardSection_spec (J.over U) (A.over U) (B.over U) δV).1 V0).2.1
    have he := (μ_balV (F.obj x) (F.obj y) Z c.toAdd p q).1
    simp only [ofAdd_toAdd] at he
    rw [← hc, ← he, hφ, hφ]
    simpa [ofAdd_toAdd] using ν_smul_left Z c.toAdd p q
  have compatible (W : Over V0) (r : (F.obj x ⊗ F.obj y).torsor.sheaf.obj.obj (op W)) :
      (F.obj (x ⊗ y)).toB W (φ.hom.app (op W) r) = (F.obj x ⊗ F.obj y).toB W r := by
    apply local_ext ((sheafCompose ((J.over U).over V0) (forget AddCommGrpCat.{w})).obj
      ((B.over U).over V0)) W r
    intro Z f p q hpq
    change ((B.over U).over V0).obj.map f.op _ = ((B.over U).over V0).obj.map f.op _
    rw [(F.obj (x ⊗ y)).toB_natural, (F.obj x ⊗ F.obj y).toB_natural,
      ← φ.hom.naturality_apply, hpq, hφ]
    dsimp [ν]
    rw [fwdFunctor_toB J A B δ U V0 (x ⊗ y) Z]
    have toB_U := ((quotientPicardSection_spec J A B δ).1 V0.left).2.2.1
    have toB_V := ((quotientPicardSection_spec (J.over U) (A.over U) (B.over U) δV).1 V0).2.2.1
    rw [toB_U x y (V0.iteratedSliceForward.obj Z) (fwdSection J A B δ U V0 x Z p)
      (fwdSection J A B δ U V0 y Z q)]
    have hx := by
      simpa [fwdOfSection_fwdSection J A B δ U V0 x Z p] using
        (fwdFunctor_toB J A B δ U V0 x Z (fwdSection J A B δ U V0 x Z p)).symm
    have hy := by
      simpa [fwdOfSection_fwdSection J A B δ U V0 y Z q] using
        (fwdFunctor_toB J A B δ U V0 y Z (fwdSection J A B δ U V0 y Z q)).symm
    rw [hx, hy]
    exact (toB_V (F.obj x) (F.obj y) Z p q).symm
  let tHom : F.obj x ⊗ F.obj y ⟶ F.obj (x ⊗ y) := ⟨asIso ⟨φ, equivariant⟩, compatible⟩
  refine ⟨asIso tHom, ?_⟩
  intro W p q
  have hformula := hφ W (fwdOfSection J A B δ U V0 x W p) (fwdOfSection J A B δ U V0 y W q)
  dsimp [ν] at hformula
  rw [fwdSection_fwdOfSection J A B δ U V0 x W p,
    fwdSection_fwdOfSection J A B δ U V0 y W q] at hformula
  simpa [tHom] using hformula


private noncomputable def sliceTensorator
    (x y : sliceQuotientObjects J A B δ V0.left) :
    (fwdFunctor J A B δ U V0).obj x ⊗ (fwdFunctor J A B δ U V0).obj y ≅
      (fwdFunctor J A B δ U V0).obj (x ⊗ y) :=
  Classical.choose (sliceTensorComparison J A B δ U V0 x y)

private theorem sliceTensorator_spec
    (x y : sliceQuotientObjects J A B δ V0.left)
    (W : Over V0)
    (p : x.torsor.sheaf.obj.obj (op (V0.iteratedSliceForward.obj W)))
    (q : y.torsor.sheaf.obj.obj (op (V0.iteratedSliceForward.obj W))) :
    (sliceTensorator J A B δ U V0 x y).hom.toIso.hom.hom.hom.app (op W)
        (quotientPicardSection (J.over U) (A.over U) (B.over U)
          ((J.overPullback AddCommGrpCat.{w} U).map δ) V0
          ((fwdFunctor J A B δ U V0).obj x) ((fwdFunctor J A B δ U V0).obj y) W
          (fwdOfSection J A B δ U V0 x W p)
          (fwdOfSection J A B δ U V0 y W q)) =
      fwdOfSection J A B δ U V0 (x ⊗ y) W
        (quotientPicardSection J A B δ V0.left x y
          (V0.iteratedSliceForward.obj W) p q) :=
  Classical.choose_spec (sliceTensorComparison J A B δ U V0 x y) W p q

end SliceBraided

/-- At each object `V` over `U`, the fibre functor of the quotient stack slice
restriction is braided monoidal for the chosen quotient Picard structures: it
carries the contracted product of torsors over `V.left` to the contracted
product over `V`, with the braiding. -/
private theorem quotientPicard_sliceBraided_fwd
    {C : Type u} [Category.{v} C] (J : GrothendieckTopology C) (U : C)
    [∀ V : C, HasWeakSheafify (J.over V) (Type w)]
    [∀ V : C, (J.over V).WEqualsLocallyBijective (Type w)]
    [∀ V : Over U, HasWeakSheafify ((J.over U).over V) (Type w)]
    [∀ V : Over U, ((J.over U).over V).WEqualsLocallyBijective (Type w)]
    (d : Arrow (Sheaf J AddCommGrpCat.{w})) (V : Over U) :
    letI : MonoidalCategory
        (((Over.forget U).op.toPseudofunctor.comp
          (abelianQuotientStack J d.left d.right d.hom)).obj ⟨op V⟩) :=
      (PicardStackDiagram.ofArrow J d).monoidal
        ((Over.forget U).op.toPseudofunctor.obj ⟨op V⟩)
    letI : MonoidalCategory
        ((abelianQuotientStack (J.over U) (d.left.over U) (d.right.over U)
          ((J.overPullback AddCommGrpCat.{w} U).map d.hom)).obj ⟨op V⟩) :=
      (PicardStackDiagram.ofArrow (J.over U)
        ((J.overPullback AddCommGrpCat.{w} U).mapArrow.obj d)).monoidal ⟨op V⟩
    letI : SymmetricCategory
        (((Over.forget U).op.toPseudofunctor.comp
          (abelianQuotientStack J d.left d.right d.hom)).obj ⟨op V⟩) :=
      (PicardStackDiagram.ofArrow J d).symmetric
        ((Over.forget U).op.toPseudofunctor.obj ⟨op V⟩)
    letI : SymmetricCategory
        ((abelianQuotientStack (J.over U) (d.left.over U) (d.right.over U)
          ((J.overPullback AddCommGrpCat.{w} U).map d.hom)).obj ⟨op V⟩) :=
      (PicardStackDiagram.ofArrow (J.over U)
        ((J.overPullback AddCommGrpCat.{w} U).mapArrow.obj d)).symmetric ⟨op V⟩
    letI : MonoidalCategory (sliceQuotientObjects J d.left d.right d.hom V.left) :=
      (PicardStackDiagram.ofArrow J d).monoidal
        ((Over.forget U).op.toPseudofunctor.obj ⟨op V⟩)
    letI : MonoidalCategory
        (sliceQuotientObjects (J.over U) (d.left.over U) (d.right.over U)
          ((J.overPullback AddCommGrpCat.{w} U).map d.hom) V) :=
      (PicardStackDiagram.ofArrow (J.over U)
        ((J.overPullback AddCommGrpCat.{w} U).mapArrow.obj d)).monoidal ⟨op V⟩
    letI : SymmetricCategory (sliceQuotientObjects J d.left d.right d.hom V.left) :=
      (PicardStackDiagram.ofArrow J d).symmetric
        ((Over.forget U).op.toPseudofunctor.obj ⟨op V⟩)
    letI : SymmetricCategory
        (sliceQuotientObjects (J.over U) (d.left.over U) (d.right.over U)
          ((J.overPullback AddCommGrpCat.{w} U).map d.hom) V) :=
      (PicardStackDiagram.ofArrow (J.over U)
        ((J.overPullback AddCommGrpCat.{w} U).mapArrow.obj d)).symmetric ⟨op V⟩
    letI : BraidedCategory (sliceQuotientObjects J d.left d.right d.hom V.left) :=
      (inferInstance : SymmetricCategory
        (sliceQuotientObjects J d.left d.right d.hom V.left)).toBraidedCategory
    letI : BraidedCategory
        (sliceQuotientObjects (J.over U) (d.left.over U) (d.right.over U)
          ((J.overPullback AddCommGrpCat.{w} U).map d.hom) V) :=
      (inferInstance : SymmetricCategory
        (sliceQuotientObjects (J.over U) (d.left.over U) (d.right.over U)
          ((J.overPullback AddCommGrpCat.{w} U).map d.hom) V)).toBraidedCategory
    ∃ B : (fwdFunctor J d.left d.right d.hom U V).Braided,
      ∀ (x y : sliceQuotientObjects J d.left d.right d.hom V.left) (W : Over V)
          (p : x.torsor.sheaf.obj.obj (op (V.iteratedSliceForward.obj W)))
          (q : y.torsor.sheaf.obj.obj (op (V.iteratedSliceForward.obj W))),
        (@CategoryTheory.Functor.LaxMonoidal.μ _ _ _ _ _ _ _ B.toMonoidal.toLaxMonoidal
          x y).toIso.hom.hom.hom.app (op W)
            (quotientPicardSection (J.over U) (d.left.over U) (d.right.over U)
              ((J.overPullback AddCommGrpCat.{w} U).map d.hom) V
              ((fwdFunctor J d.left d.right d.hom U V).obj x)
              ((fwdFunctor J d.left d.right d.hom U V).obj y) W
              (fwdOfSection J d.left d.right d.hom U V x W p)
              (fwdOfSection J d.left d.right d.hom U V y W q)) =
          fwdOfSection J d.left d.right d.hom U V (x ⊗ y) W
            (quotientPicardSection J d.left d.right d.hom V.left x y
              (V.iteratedSliceForward.obj W) p q) := by
  let A := d.left
  let B := d.right
  let δ := d.hom
  let F := fwdFunctor J A B δ U V
  let δV := (J.overPullback AddCommGrpCat.{w} U).map δ
  letI : MonoidalCategory (sliceQuotientObjects J A B δ V.left) :=
    Classical.choose (abelianQuotientStack_picardStructure J A B δ) V.left
  letI : SymmetricCategory (sliceQuotientObjects J A B δ V.left) :=
    Classical.choose (Classical.choose_spec (abelianQuotientStack_picardStructure J A B δ)) V.left
  letI : MonoidalCategory (sliceQuotientObjects (J.over U) (A.over U) (B.over U) δV V) :=
    Classical.choose (abelianQuotientStack_picardStructure (J.over U) (A.over U) (B.over U) δV) V
  letI : SymmetricCategory (sliceQuotientObjects (J.over U) (A.over U) (B.over U) δV V) :=
    Classical.choose (Classical.choose_spec
      (abelianQuotientStack_picardStructure (J.over U) (A.over U) (B.over U) δV)) V
  let Src := sliceQuotientObjects J A B δ V.left
  let Tgt := sliceQuotientObjects (J.over U) (A.over U) (B.over U) δV V
  let μS := quotientPicardSection J A B δ V.left
  let μT := quotientPicardSection (J.over U) (A.over U) (B.over U) δV V
  let m (x y : Src) : F.obj x ⊗ F.obj y ≅ F.obj (x ⊗ y) :=
    sliceTensorator J A B δ U V x y
  let evS {x y : Src} (f : x ⟶ y) (W : Over V.left)
      (p : x.torsor.sheaf.obj.obj (op W)) := f.toIso.hom.hom.hom.app (op W) p
  let evT {x y : Tgt} (f : x ⟶ y) (W : Over V) (p : x.torsor.sheaf.obj.obj (op W)) :=
    f.toIso.hom.hom.hom.app (op W) p
  have m_app (x y : Src) (W : Over V) (p : (F.obj x).torsor.sheaf.obj.obj (op W))
      (q : (F.obj y).torsor.sheaf.obj.obj (op W)) :
      evT (m x y).hom W (μT (F.obj x) (F.obj y) W p q) =
        fwdOfSection J A B δ U V (x ⊗ y) W
          (μS x y (V.iteratedSliceForward.obj W) (fwdSection J A B δ U V x W p)
            (fwdSection J A B δ U V y W q)) := by
    have h := sliceTensorator_spec J A B δ U V x y W (fwdSection J A B δ U V x W p)
      (fwdSection J A B δ U V y W q)
    simpa [m, evT, fwdOfSection_fwdSection] using h
  have ev_comp {x y z : Tgt} (f : x ⟶ y) (h : y ⟶ z) (W : Over V)
      (p : x.torsor.sheaf.obj.obj (op W)) : evT (f ≫ h) W p = evT h W (evT f W p) := rfl
  have ev_id {x : Tgt} (W : Over V) (p : x.torsor.sheaf.obj.obj (op W)) : evT (𝟙 x) W p = p := rfl
  have tensorT {x x' y y' : Tgt} (f : x ⟶ x') (h : y ⟶ y') (W : Over V)
      (p : x.torsor.sheaf.obj.obj (op W)) (q : y.torsor.sheaf.obj.obj (op W)) :
      evT (f ⊗ₘ h) W (μT x y W p q) = μT x' y' W (evT f W p) (evT h W q) :=
    ((quotientPicardSection_spec (J.over U) (A.over U) (B.over U) δV).1 V).2.2.2.2.2.2.2.2 f h W p q
  have tensorS {x x' y y' : Src} (f : x ⟶ x') (h : y ⟶ y') (W : Over V.left)
      (p : x.torsor.sheaf.obj.obj (op W)) (q : y.torsor.sheaf.obj.obj (op W)) :
      evS (f ⊗ₘ h) W (μS x y W p q) = μS x' y' W (evS f W p) (evS h W q) :=
    ((quotientPicardSection_spec J A B δ).1 V.left).2.2.2.2.2.2.2.2 f h W p q
  have local_hom_ext {x y : Tgt} {f h : x ⟶ y}
      (S : ∀ W : Over V, Sieve W) (hS : ∀ W, S W ∈ ((J.over U).over V) W)
      (test : ∀ {W Z : Over V} (k : Z ⟶ W), S W k →
        ∃ p : x.torsor.sheaf.obj.obj (op Z), evT f Z p = evT h Z p) : f = h := by
    apply QuotientIso.ext (Iso.ext (Sheaf.Torsor.hom_ext ?_))
    ext X p
    apply (y.torsor.sheaf.property.isSheafFor _ (hS X.unop)).isSeparatedFor.ext
    intro Z k hk
    change y.torsor.sheaf.obj.map k.op (f.toIso.hom.hom.hom.app X p) =
      y.torsor.sheaf.obj.map k.op (h.toIso.hom.hom.hom.app X p)
    rw [← f.toIso.hom.hom.hom.naturality_apply, ← h.toIso.hom.hom.hom.naturality_apply]
    obtain ⟨q, hq⟩ := test k hk
    obtain ⟨a, ha⟩ := MulAction.exists_smul_eq
      (((abelianSheafToGrpSheaf ((J.over U).over V)).obj ((A.over U).over V)).obj.obj (op Z))
      q (x.torsor.sheaf.obj.map k.op p)
    change f.toIso.hom.hom.hom.app (op Z) q = h.toIso.hom.hom.hom.app (op Z) q at hq
    rw [← ha, f.toIso.hom.map_smul, h.toIso.hom.map_smul, hq]
  let locallyNonempty (x : Tgt) (W : Over V) : Sieve W :=
    Sieve.ofObjects (fun Z : {Z : Over V // Nonempty (x.torsor.sheaf.obj.obj (op Z))} => Z.val) W
  have tensor_hom_ext (x y : Tgt) {z : Tgt} {f h : x ⊗ y ⟶ z}
      (test : ∀ (W : Over V) (p : x.torsor.sheaf.obj.obj (op W))
        (q : y.torsor.sheaf.obj.obj (op W)),
        evT f W (μT x y W p q) = evT h W (μT x y W p q)) : f = h := by
    apply local_hom_ext (fun W => locallyNonempty x W ⊓ locallyNonempty y W)
      (fun W => ((J.over U).over V).intersection_covering (x.torsor.coversTop W)
        (y.torsor.coversTop W))
    rintro W Z k ⟨⟨⟨X, ⟨p⟩⟩, ⟨i⟩⟩, ⟨⟨Y, ⟨q⟩⟩, ⟨j⟩⟩⟩
    exact ⟨μT x y Z (x.torsor.sheaf.obj.map i.op p) (y.torsor.sheaf.obj.map j.op q), test Z _ _⟩
  have nat_left {x y : Src} (f : x ⟶ y) (z : Src) :
      F.map f ▷ F.obj z ≫ (m y z).hom = (m x z).hom ≫ F.map (f ▷ z) := by
    apply tensor_hom_ext (F.obj x) (F.obj z)
    intro W p q
    simp only [← tensorHom_id]
    rw [ev_comp, ev_comp]
    rw [tensorT (F.map f) (𝟙 (F.obj z)) W p q, ev_id]
    rw [m_app y z W ((F.map f).toIso.hom.hom.hom.app (op W) p) q]
    have hmap : fwdSection J A B δ U V y W ((F.map f).toIso.hom.hom.hom.app (op W) p) =
        evS f (V.iteratedSliceForward.obj W) (fwdSection J A B δ U V x W p) := by
      rw [← fwdOfSection_fwdSection J A B δ U V x W p]
      simpa [fwdSection_fwdOfSection, fwdOfSection_fwdSection] using
        congrArg (fwdSection J A B δ U V y W)
          (fwdFunctor_map_app J A B δ U V f W (fwdSection J A B δ U V x W p))
    rw [hmap]
    have hS := (tensorS f (𝟙 z) (V.iteratedSliceForward.obj W)
      (fwdSection J A B δ U V x W p) (fwdSection J A B δ U V z W q)).symm
    rw [show fwdOfSection J A B δ U V (y ⊗ z) W
        (μS y z (V.iteratedSliceForward.obj W)
          (evS f (V.iteratedSliceForward.obj W) (fwdSection J A B δ U V x W p))
          (fwdSection J A B δ U V z W q)) =
      fwdOfSection J A B δ U V (y ⊗ z) W
        (evS (f ⊗ₘ 𝟙 z) (V.iteratedSliceForward.obj W)
          (μS x z (V.iteratedSliceForward.obj W) (fwdSection J A B δ U V x W p)
            (fwdSection J A B δ U V z W q))) from congrArg _ hS]
    have hback := (fwdFunctor_map_app J A B δ U V (f ⊗ₘ 𝟙 z) W
      (μS x z (V.iteratedSliceForward.obj W) (fwdSection J A B δ U V x W p)
        (fwdSection J A B δ U V z W q))).symm
    rw [hback]
    rw [← m_app x z W p q]
  have hspecS := (quotientPicardSection_spec J A B δ).1 V.left
  have hspecT := (quotientPicardSection_spec (J.over U) (A.over U) (B.over U) δV).1 V
  obtain ⟨eS, hunitSraw⟩ := hspecS.2.2.2.1
  obtain ⟨eT, hunitTraw⟩ := hspecT.2.2.2.1

  have hassocS (x y z : Src) (W : Over V.left)
      (p : x.torsor.sheaf.obj.obj (op W)) (q : y.torsor.sheaf.obj.obj (op W))
      (r : z.torsor.sheaf.obj.obj (op W)) :
      evS (α_ x y z).hom W (μS (x ⊗ y) z W (μS x y W p q) r) =
        μS x (y ⊗ z) W p (μS y z W q r) := by
    simpa only [evS] using hspecS.2.2.2.2.1 x y z W p q r

  have hbraidS (x y : Src) (W : Over V.left)
      (p : x.torsor.sheaf.obj.obj (op W)) (q : y.torsor.sheaf.obj.obj (op W)) :
      evS (β_ x y).hom W (μS x y W p q) = μS y x W q p := by
    simpa only [evS] using hspecS.2.2.2.2.2.1 x y W p q

  have hassocT (x y z : Tgt) (W : Over V)
      (p : x.torsor.sheaf.obj.obj (op W)) (q : y.torsor.sheaf.obj.obj (op W))
      (r : z.torsor.sheaf.obj.obj (op W)) :
      evT (α_ x y z).hom W (μT (x ⊗ y) z W (μT x y W p q) r) =
        μT x (y ⊗ z) W p (μT y z W q r) := by
    simpa only [evT] using hspecT.2.2.2.2.1 x y z W p q r

  have hbraidT (x y : Tgt) (W : Over V)
      (p : x.torsor.sheaf.obj.obj (op W)) (q : y.torsor.sheaf.obj.obj (op W)) :
      evT (β_ x y).hom W (μT x y W p q) = μT y x W q p := by
    simpa only [evT] using hspecT.2.2.2.2.2.1 x y W p q

  let zT (W : Over V) : (𝟙_ Tgt).torsor.sheaf.obj.obj (op W) :=
    eT.iso.hom.hom.hom.app (op W)
      (abelianSheafToGrpSheafObjEquiv ((A.over U).over V) (op W)
        (Multiplicative.ofAdd 0))
  let zS (W : Over V.left) : (𝟙_ Src).torsor.sheaf.obj.obj (op W) :=
    eS.iso.hom.hom.hom.app (op W)
      (abelianSheafToGrpSheafObjEquiv (A.over V.left) (op W)
        (Multiplicative.ofAdd 0))

  have hunitS_left (x : Src) (W : Over V.left)
      (p : x.torsor.sheaf.obj.obj (op W)) :
      evS (λ_ x).hom W (μS (𝟙_ Src) x W (zS W) p) = p := by
    have h := (hunitSraw x W p).1
    simpa only [evS, zS] using h

  have hunitS_right (x : Src) (W : Over V.left)
      (p : x.torsor.sheaf.obj.obj (op W)) :
      evS (ρ_ x).hom W (μS x (𝟙_ Src) W p (zS W)) = p := by
    have h := (hunitSraw x W p).2
    simpa only [evS, zS] using h

  have hunitT_left (x : Tgt) (W : Over V)
      (p : x.torsor.sheaf.obj.obj (op W)) :
      evT (λ_ x).hom W (μT (𝟙_ Tgt) x W (zT W) p) = p := by
    have h := (hunitTraw x W p).1
    simpa only [evT, zT] using h

  have hunitT_right (x : Tgt) (W : Over V)
      (p : x.torsor.sheaf.obj.obj (op W)) :
      evT (ρ_ x).hom W (μT x (𝟙_ Tgt) W p (zT W)) = p := by
    have h := (hunitTraw x W p).2
    simpa only [evT, zT] using h

  let eFS := fwdTrivialization J A B δ U V (𝟙_ Src) eS

  have epsCompat : ∀ (W : Over V) (p : (𝟙_ Tgt).torsor.sheaf.obj.obj (op W)),
      (F.obj (𝟙_ Src)).toB W
          ((eT.iso.symm ≪≫ eFS.iso).hom.hom.hom.app (op W) p) =
        (𝟙_ Tgt).toB W p := by
    intro W p
    let q := eT.iso.inv.hom.hom.app (op W) p
    have hq : eT.iso.hom.hom.hom.app (op W) q = p := by
      have h := Iso.torsor_hom_inv_id_apply (e := eT.iso.symm) p
      simpa only [q, Iso.symm_hom, Iso.symm_inv] using h
    have hcomp : (eT.iso.symm ≪≫ eFS.iso).hom.hom.hom.app (op W) p =
        eFS.iso.hom.hom.hom.app (op W) q := by
      rw [← hq]
      change eFS.iso.hom.hom.hom.app (op W)
          (eT.iso.inv.hom.hom.app (op W) (eT.iso.hom.hom.hom.app (op W) q)) = _
      rw [Iso.torsor_hom_inv_id_apply]
    obtain ⟨c, hc⟩ :=
      (abelianSheafToGrpSheafObjEquiv ((A.over U).over V) (op W)).surjective q
    have hq' : q = abelianSheafToGrpSheafObjEquiv ((A.over U).over V) (op W)
        (Multiplicative.ofAdd c) := hc.symm
    rw [hcomp, hq']
    rw [eFS.toB_eq W c, ← hq, hq', eT.toB_eq W c]

  let epsHom : (𝟙_ Tgt) ⟶ F.obj (𝟙_ Src) :=
    { toIso := eT.iso.symm ≪≫ eFS.iso
      compatible := epsCompat }
  let epsIso : (𝟙_ Tgt) ≅ F.obj (𝟙_ Src) := asIso epsHom

  have eps_zero (W : Over V) :
      evT epsIso.hom W (zT W) =
        fwdOfSection J A B δ U V (𝟙_ Src) W
          (zS (V.iteratedSliceForward.obj W)) := by
    change eFS.iso.hom.hom.hom.app (op W)
        (eT.iso.inv.hom.hom.app (op W) (zT W)) = _
    have hz : eT.iso.inv.hom.hom.app (op W) (zT W) =
        abelianSheafToGrpSheafObjEquiv ((A.over U).over V) (op W)
          (Multiplicative.ofAdd 0) := by
      dsimp only [zT]
      exact Iso.torsor_hom_inv_id_apply (e := eT.iso) _ 
    rw [hz]
    exact fwdTrivialization_iso_hom_apply J A B δ U V (𝟙_ Src) eS W 0

  have fmap_app (x y : Src) (f : x ⟶ y) (W : Over V)
      (p : (F.obj x).torsor.sheaf.obj.obj (op W)) :
      evT (F.map f) W p =
        fwdOfSection J A B δ U V y W
          (evS f (V.iteratedSliceForward.obj W)
            (fwdSection J A B δ U V x W p)) := by
    calc
      evT (F.map f) W p
          = evT (F.map f) W
              (fwdOfSection J A B δ U V x W (fwdSection J A B δ U V x W p)) := by
              rw [fwdOfSection_fwdSection]
      _ = fwdOfSection J A B δ U V y W
            (evS f (V.iteratedSliceForward.obj W)
              (fwdSection J A B δ U V x W p)) :=
            fwdFunctor_map_app J A B δ U V f W (fwdSection J A B δ U V x W p)

  have fmap_section (x y : Src) (f : x ⟶ y) (W : Over V)
      (q : (F.obj x).torsor.sheaf.obj.obj (op W)) :
      fwdSection J A B δ U V y W (evT (F.map f) W q) =
        evS f (V.iteratedSliceForward.obj W)
          (fwdSection J A B δ U V x W q) := by
    rw [fmap_app x y f W q, fwdSection_fwdOfSection]

  have evS_id {x : Src} (W : Over V.left) (p : x.torsor.sheaf.obj.obj (op W)) :
      evS (𝟙 x) W p = p := rfl

  have evT_map_smul {x y : Tgt} (f : x ⟶ y) (W : Over V)
      (a : ((abelianSheafToGrpSheaf ((J.over U).over V)).obj
        ((A.over U).over V)).obj.obj (op W))
      (p : x.torsor.sheaf.obj.obj (op W)) :
      evT f W (a • p) = a • evT f W p :=
    f.toIso.hom.map_smul (op W) a p

  have nat_right {x y : Src} (z : Src) (f : x ⟶ y) :
      F.obj z ◁ F.map f ≫ (m z y).hom = (m z x).hom ≫ F.map (z ◁ f) := by
    apply tensor_hom_ext (F.obj z) (F.obj x)
    intro W p q
    rw [ev_comp, ev_comp]
    rw [show F.obj z ◁ F.map f = tensorHom (𝟙 (F.obj z)) (F.map f) from
      (id_tensorHom (F.obj z) (F.map f)).symm]
    rw [tensorT (𝟙 (F.obj z)) (F.map f) W p q, ev_id]
    rw [m_app z y W p ((F.map f).toIso.hom.hom.hom.app (op W) q)]
    rw [fmap_section x y f W q]
    rw [show fwdSection J A B δ U V z W p =
      evS (𝟙 z) (V.iteratedSliceForward.obj W)
        (fwdSection J A B δ U V z W p) from (evS_id _ _).symm]
    rw [← tensorS (𝟙 z) f (V.iteratedSliceForward.obj W)
      (fwdSection J A B δ U V z W p) (fwdSection J A B δ U V x W q)]
    have hback := fmap_app (z ⊗ x) (z ⊗ y) (𝟙 z ⊗ₘ f) W
      (fwdOfSection J A B δ U V (z ⊗ x) W
        (μS z x (V.iteratedSliceForward.obj W)
          (fwdSection J A B δ U V z W p)
          (fwdSection J A B δ U V x W q)))
    rw [fwdSection_fwdOfSection] at hback
    rw [← hback]
    rw [m_app z x W p q]
    rw [show (𝟙 z ⊗ₘ f) = (z ◁ f) from (id_tensorHom z f)]

  have tensor3_hom_ext (x y z : Tgt) {w : Tgt} {f h : (x ⊗ y) ⊗ z ⟶ w}
      (test : ∀ (W : Over V) (p : x.torsor.sheaf.obj.obj (op W))
        (q : y.torsor.sheaf.obj.obj (op W)) (r : z.torsor.sheaf.obj.obj (op W)),
        evT f W (μT (x ⊗ y) z W (μT x y W p q) r) =
        evT h W (μT (x ⊗ y) z W (μT x y W p q) r)) : f = h := by
    apply local_hom_ext
      (fun W => locallyNonempty x W ⊓ (locallyNonempty y W ⊓ locallyNonempty z W))
      (fun W => ((J.over U).over V).intersection_covering (x.torsor.coversTop W)
        (((J.over U).over V).intersection_covering (y.torsor.coversTop W)
          (z.torsor.coversTop W)))
    rintro W Z k ⟨⟨⟨X1, ⟨p⟩⟩, ⟨i⟩⟩, ⟨⟨⟨X2, ⟨q⟩⟩, ⟨j⟩⟩, ⟨⟨X3, ⟨r⟩⟩, ⟨l⟩⟩⟩⟩
    exact ⟨μT (x ⊗ y) z Z
      (μT x y Z (x.torsor.sheaf.obj.map i.op p) (y.torsor.sheaf.obj.map j.op q))
      (z.torsor.sheaf.obj.map l.op r), test Z _ _ _⟩

  have assoc (x y z : Src) :
      (m x y).hom ▷ F.obj z ≫ (m (x ⊗ y) z).hom ≫ F.map (α_ x y z).hom =
        (α_ (F.obj x) (F.obj y) (F.obj z)).hom ≫ F.obj x ◁ (m y z).hom ≫
          (m x (y ⊗ z)).hom := by
    apply tensor3_hom_ext (F.obj x) (F.obj y) (F.obj z)
    intro W p q r
    simp only [ev_comp]
    rw [show (m x y).hom ▷ F.obj z = tensorHom (m x y).hom (𝟙 (F.obj z)) from
      (tensorHom_id (m x y).hom (F.obj z)).symm]
    rw [tensorT (m x y).hom (𝟙 (F.obj z)) W (μT (F.obj x) (F.obj y) W p q) r, ev_id]
    rw [m_app x y W p q]
    rw [m_app (x ⊗ y) z W
      (fwdOfSection J A B δ U V (x ⊗ y) W
        (μS x y (V.iteratedSliceForward.obj W)
          (fwdSection J A B δ U V x W p) (fwdSection J A B δ U V y W q))) r]
    rw [fwdSection_fwdOfSection]
    rw [fmap_app ((x ⊗ y) ⊗ z) (x ⊗ (y ⊗ z)) (α_ x y z).hom W]
    rw [fwdSection_fwdOfSection]
    rw [hassocS x y z (V.iteratedSliceForward.obj W)
      (fwdSection J A B δ U V x W p)
      (fwdSection J A B δ U V y W q)
      (fwdSection J A B δ U V z W r)]
    rw [hassocT (F.obj x) (F.obj y) (F.obj z) W p q r]
    rw [show F.obj x ◁ (m y z).hom = tensorHom (𝟙 (F.obj x)) (m y z).hom from
      (id_tensorHom (F.obj x) (m y z).hom).symm]
    rw [tensorT (𝟙 (F.obj x)) (m y z).hom W p (μT (F.obj y) (F.obj z) W q r), ev_id]
    rw [m_app y z W q r]
    rw [m_app x (y ⊗ z) W p
      (fwdOfSection J A B δ U V (y ⊗ z) W
        (μS y z (V.iteratedSliceForward.obj W)
          (fwdSection J A B δ U V y W q) (fwdSection J A B δ U V z W r)))]
    rw [fwdSection_fwdOfSection]

  have unit_tensor_ext {x : Src} {y : Tgt} {f h : (𝟙_ Tgt) ⊗ F.obj x ⟶ y}
      (test : ∀ (W : Over V) (q : (F.obj x).torsor.sheaf.obj.obj (op W)),
        evT f W (μT (𝟙_ Tgt) (F.obj x) W (zT W) q) =
        evT h W (μT (𝟙_ Tgt) (F.obj x) W (zT W) q)) : f = h := by
    apply tensor_hom_ext (𝟙_ Tgt) (F.obj x)
    intro W p q
    obtain ⟨a, ha⟩ := MulAction.exists_smul_eq
      (((abelianSheafToGrpSheaf ((J.over U).over V)).obj
        ((A.over U).over V)).obj.obj (op W)) (zT W) p
    obtain ⟨c, rfl⟩ :=
      (abelianSheafToGrpSheafObjEquiv ((A.over U).over V) (op W)).surjective a
    let c0 := Multiplicative.toAdd c
    have hc0 : Multiplicative.ofAdd c0 = c := ofAdd_toAdd c
    have hμ : μT (𝟙_ Tgt) (F.obj x) W
          (abelianSheafToGrpSheafObjEquiv ((A.over U).over V) (op W) c • zT W) q =
        abelianSheafToGrpSheafObjEquiv ((A.over U).over V) (op W) c •
          μT (𝟙_ Tgt) (F.obj x) W (zT W) q := by
      have h := (hspecT.2.1 (𝟙_ Tgt) (F.obj x) W c0 (zT W) q).1
      simpa only [μT, hc0] using h
    rw [← ha, hμ, evT_map_smul, evT_map_smul, test W q]

  have left_unit (x : Src) :
      (λ_ (F.obj x)).hom = epsIso.hom ▷ F.obj x ≫ (m (𝟙_ Src) x).hom ≫
        F.map (λ_ x).hom := by
    apply unit_tensor_ext (x := x)
    intro W q
    simp only [ev_comp]
    rw [show epsIso.hom ▷ F.obj x = tensorHom epsIso.hom (𝟙 (F.obj x)) from
      (tensorHom_id epsIso.hom (F.obj x)).symm]
    rw [tensorT epsIso.hom (𝟙 (F.obj x)) W (zT W) q, ev_id]
    rw [eps_zero W]
    rw [m_app (𝟙_ Src) x W
      (fwdOfSection J A B δ U V (𝟙_ Src) W
        (zS (V.iteratedSliceForward.obj W))) q]
    rw [fwdSection_fwdOfSection]
    rw [fmap_app (𝟙_ Src ⊗ x) x (λ_ x).hom W]
    rw [fwdSection_fwdOfSection]
    rw [hunitS_left x (V.iteratedSliceForward.obj W)
      (fwdSection J A B δ U V x W q)]
    rw [fwdOfSection_fwdSection]
    exact hunitT_left (F.obj x) W q

  have unit_tensor_right_ext {x : Src} {y : Tgt} {f h : F.obj x ⊗ 𝟙_ Tgt ⟶ y}
      (test : ∀ (W : Over V) (q : (F.obj x).torsor.sheaf.obj.obj (op W)),
        evT f W (μT (F.obj x) (𝟙_ Tgt) W q (zT W)) =
        evT h W (μT (F.obj x) (𝟙_ Tgt) W q (zT W))) : f = h := by
    apply tensor_hom_ext (F.obj x) (𝟙_ Tgt)
    intro W q p
    obtain ⟨a, ha⟩ := MulAction.exists_smul_eq
      (((abelianSheafToGrpSheaf ((J.over U).over V)).obj
        ((A.over U).over V)).obj.obj (op W)) (zT W) p
    obtain ⟨c, rfl⟩ :=
      (abelianSheafToGrpSheafObjEquiv ((A.over U).over V) (op W)).surjective a
    let c0 := Multiplicative.toAdd c
    have hc0 : Multiplicative.ofAdd c0 = c := ofAdd_toAdd c
    have hμ : μT (F.obj x) (𝟙_ Tgt) W q
          (abelianSheafToGrpSheafObjEquiv ((A.over U).over V) (op W) c • zT W) =
        abelianSheafToGrpSheafObjEquiv ((A.over U).over V) (op W) c •
          μT (F.obj x) (𝟙_ Tgt) W q (zT W) := by
      have h := (hspecT.2.1 (F.obj x) (𝟙_ Tgt) W c0 q (zT W)).2
      simpa only [μT, hc0] using h
    rw [← ha, hμ, evT_map_smul, evT_map_smul, test W q]

  have right_unit (x : Src) :
      (ρ_ (F.obj x)).hom = F.obj x ◁ epsIso.hom ≫ (m x (𝟙_ Src)).hom ≫
        F.map (ρ_ x).hom := by
    apply unit_tensor_right_ext (x := x)
    intro W q
    simp only [ev_comp]
    rw [show F.obj x ◁ epsIso.hom = tensorHom (𝟙 (F.obj x)) epsIso.hom from
      (id_tensorHom (F.obj x) epsIso.hom).symm]
    rw [tensorT (𝟙 (F.obj x)) epsIso.hom W q (zT W), ev_id]
    rw [eps_zero W]
    rw [m_app x (𝟙_ Src) W q
      (fwdOfSection J A B δ U V (𝟙_ Src) W
        (zS (V.iteratedSliceForward.obj W)))]
    rw [fwdSection_fwdOfSection]
    rw [fmap_app (x ⊗ 𝟙_ Src) x (ρ_ x).hom W]
    rw [fwdSection_fwdOfSection]
    rw [hunitS_right x (V.iteratedSliceForward.obj W)
      (fwdSection J A B δ U V x W q)]
    rw [fwdOfSection_fwdSection]
    exact hunitT_right (F.obj x) W q

  have braided (x y : Src) :
      (m x y).hom ≫ F.map (β_ x y).hom =
        (β_ (F.obj x) (F.obj y)).hom ≫ (m y x).hom := by
    apply tensor_hom_ext (F.obj x) (F.obj y)
    intro W p q
    rw [ev_comp, ev_comp]
    rw [m_app x y W p q]
    rw [fmap_app (x ⊗ y) (y ⊗ x) (β_ x y).hom W]
    rw [fwdSection_fwdOfSection]
    rw [hbraidS x y (V.iteratedSliceForward.obj W)
      (fwdSection J A B δ U V x W p)
      (fwdSection J A B δ U V y W q)]
    rw [hbraidT (F.obj x) (F.obj y) W p q]
    rw [m_app y x W q p]

  let core : F.CoreMonoidal :=
    { εIso := epsIso
      μIso := m
      μIso_hom_natural_left := fun f z => nat_left f z
      μIso_hom_natural_right := fun z f => nat_right z f
      associativity := fun x y z => assoc x y z
      left_unitality := fun x => left_unit x
      right_unitality := fun x => right_unit x }
  letI : MonoidalCategory
      ↑(((Over.forget U).op.toPseudofunctor.comp
        (abelianQuotientStack J d.left d.right d.hom)).obj ⟨op V⟩) :=
    (PicardStackDiagram.ofArrow J d).monoidal
      ((Over.forget U).op.toPseudofunctor.obj ⟨op V⟩)
  letI : MonoidalCategory
      ↑((abelianQuotientStack (J.over U) (d.left.over U) (d.right.over U)
        ((J.overPullback AddCommGrpCat.{w} U).map d.hom)).obj ⟨op V⟩) :=
    (PicardStackDiagram.ofArrow (J.over U)
      ((J.overPullback AddCommGrpCat.{w} U).mapArrow.obj d)).monoidal ⟨op V⟩
  letI : SymmetricCategory
      ↑(((Over.forget U).op.toPseudofunctor.comp
        (abelianQuotientStack J d.left d.right d.hom)).obj ⟨op V⟩) :=
    (PicardStackDiagram.ofArrow J d).symmetric
      ((Over.forget U).op.toPseudofunctor.obj ⟨op V⟩)
  letI : SymmetricCategory
      ↑((abelianQuotientStack (J.over U) (d.left.over U) (d.right.over U)
        ((J.overPullback AddCommGrpCat.{w} U).map d.hom)).obj ⟨op V⟩) :=
    (PicardStackDiagram.ofArrow (J.over U)
      ((J.overPullback AddCommGrpCat.{w} U).mapArrow.obj d)).symmetric ⟨op V⟩
  letI : BraidedCategory
      ↑(((Over.forget U).op.toPseudofunctor.comp
        (abelianQuotientStack J d.left d.right d.hom)).obj ⟨op V⟩) :=
    (inferInstance : SymmetricCategory
      ↑(((Over.forget U).op.toPseudofunctor.comp
        (abelianQuotientStack J d.left d.right d.hom)).obj ⟨op V⟩)).toBraidedCategory
  letI : BraidedCategory
      ↑((abelianQuotientStack (J.over U) (d.left.over U) (d.right.over U)
        ((J.overPullback AddCommGrpCat.{w} U).map d.hom)).obj ⟨op V⟩) :=
    (inferInstance : SymmetricCategory
      ↑((abelianQuotientStack (J.over U) (d.left.over U) (d.right.over U)
        ((J.overPullback AddCommGrpCat.{w} U).map d.hom)).obj ⟨op V⟩)).toBraidedCategory
  letI : MonoidalCategory (sliceQuotientObjects J d.left d.right d.hom V.left) :=
    (PicardStackDiagram.ofArrow J d).monoidal
      ((Over.forget U).op.toPseudofunctor.obj ⟨op V⟩)
  letI : MonoidalCategory
      (sliceQuotientObjects (J.over U) (d.left.over U) (d.right.over U)
        ((J.overPullback AddCommGrpCat.{w} U).map d.hom) V) :=
    (PicardStackDiagram.ofArrow (J.over U)
      ((J.overPullback AddCommGrpCat.{w} U).mapArrow.obj d)).monoidal ⟨op V⟩
  letI : SymmetricCategory (sliceQuotientObjects J d.left d.right d.hom V.left) :=
    (PicardStackDiagram.ofArrow J d).symmetric
      ((Over.forget U).op.toPseudofunctor.obj ⟨op V⟩)
  letI : SymmetricCategory
      (sliceQuotientObjects (J.over U) (d.left.over U) (d.right.over U)
        ((J.overPullback AddCommGrpCat.{w} U).map d.hom) V) :=
    (PicardStackDiagram.ofArrow (J.over U)
      ((J.overPullback AddCommGrpCat.{w} U).mapArrow.obj d)).symmetric ⟨op V⟩
  letI : BraidedCategory (sliceQuotientObjects J d.left d.right d.hom V.left) :=
    (inferInstance : SymmetricCategory
      (sliceQuotientObjects J d.left d.right d.hom V.left)).toBraidedCategory
  letI : BraidedCategory
      (sliceQuotientObjects (J.over U) (d.left.over U) (d.right.over U)
        ((J.overPullback AddCommGrpCat.{w} U).map d.hom) V) :=
    (inferInstance : SymmetricCategory
      (sliceQuotientObjects (J.over U) (d.left.over U) (d.right.over U)
        ((J.overPullback AddCommGrpCat.{w} U).map d.hom) V)).toBraidedCategory
  refine ⟨{ toMonoidal := core.toMonoidal, braided := fun x y => braided x y }, ?_⟩
  intro x y W p q
  exact sliceTensorator_spec J A B δ U V x y W p q

/-- At each object `V` over `U`, the fibre functor of the quotient stack slice
restriction is braided monoidal for the chosen quotient Picard structures: it
carries the contracted product of torsors over `V.left` to the contracted
product over `V`, with the braiding. The chosen braided structure is on the
fibre functor of the slice restriction transformation itself, and every
braided structure on `fwdFunctor` at `V` heterogeneously equal to it
satisfies the tensorator generator formula of
`quotientPicard_sliceBraided_fwd`. -/
@[blueprint "quotient_picard_slice_braided"]
theorem quotientPicard_sliceBraided
    {C : Type u} [Category.{v} C] (J : GrothendieckTopology C) (U : C)
    [∀ V : C, HasWeakSheafify (J.over V) (Type w)]
    [∀ V : C, (J.over V).WEqualsLocallyBijective (Type w)]
    [∀ V : Over U, HasWeakSheafify ((J.over U).over V) (Type w)]
    [∀ V : Over U, ((J.over U).over V).WEqualsLocallyBijective (Type w)]
    (d : Arrow (Sheaf J AddCommGrpCat.{w})) (V : Over U) :
    letI : MonoidalCategory
        (((Over.forget U).op.toPseudofunctor.comp
          (abelianQuotientStack J d.left d.right d.hom)).obj ⟨op V⟩) :=
      (PicardStackDiagram.ofArrow J d).monoidal
        ((Over.forget U).op.toPseudofunctor.obj ⟨op V⟩)
    letI : MonoidalCategory
        ((abelianQuotientStack (J.over U) (d.left.over U) (d.right.over U)
          ((J.overPullback AddCommGrpCat.{w} U).map d.hom)).obj ⟨op V⟩) :=
      (PicardStackDiagram.ofArrow (J.over U)
        ((J.overPullback AddCommGrpCat.{w} U).mapArrow.obj d)).monoidal ⟨op V⟩
    letI : SymmetricCategory
        (((Over.forget U).op.toPseudofunctor.comp
          (abelianQuotientStack J d.left d.right d.hom)).obj ⟨op V⟩) :=
      (PicardStackDiagram.ofArrow J d).symmetric
        ((Over.forget U).op.toPseudofunctor.obj ⟨op V⟩)
    letI : SymmetricCategory
        ((abelianQuotientStack (J.over U) (d.left.over U) (d.right.over U)
          ((J.overPullback AddCommGrpCat.{w} U).map d.hom)).obj ⟨op V⟩) :=
      (PicardStackDiagram.ofArrow (J.over U)
        ((J.overPullback AddCommGrpCat.{w} U).mapArrow.obj d)).symmetric ⟨op V⟩
    letI : MonoidalCategory (sliceQuotientObjects J d.left d.right d.hom V.left) :=
      (PicardStackDiagram.ofArrow J d).monoidal
        ((Over.forget U).op.toPseudofunctor.obj ⟨op V⟩)
    letI : MonoidalCategory
        (sliceQuotientObjects (J.over U) (d.left.over U) (d.right.over U)
          ((J.overPullback AddCommGrpCat.{w} U).map d.hom) V) :=
      (PicardStackDiagram.ofArrow (J.over U)
        ((J.overPullback AddCommGrpCat.{w} U).mapArrow.obj d)).monoidal ⟨op V⟩
    letI : SymmetricCategory (sliceQuotientObjects J d.left d.right d.hom V.left) :=
      (PicardStackDiagram.ofArrow J d).symmetric
        ((Over.forget U).op.toPseudofunctor.obj ⟨op V⟩)
    letI : SymmetricCategory
        (sliceQuotientObjects (J.over U) (d.left.over U) (d.right.over U)
          ((J.overPullback AddCommGrpCat.{w} U).map d.hom) V) :=
      (PicardStackDiagram.ofArrow (J.over U)
        ((J.overPullback AddCommGrpCat.{w} U).mapArrow.obj d)).symmetric ⟨op V⟩
    letI : BraidedCategory (sliceQuotientObjects J d.left d.right d.hom V.left) :=
      (inferInstance : SymmetricCategory
        (sliceQuotientObjects J d.left d.right d.hom V.left)).toBraidedCategory
    letI : BraidedCategory
        (sliceQuotientObjects (J.over U) (d.left.over U) (d.right.over U)
          ((J.overPullback AddCommGrpCat.{w} U).map d.hom) V) :=
      (inferInstance : SymmetricCategory
        (sliceQuotientObjects (J.over U) (d.left.over U) (d.right.over U)
          ((J.overPullback AddCommGrpCat.{w} U).map d.hom) V)).toBraidedCategory
    ∃ b : ((abelianQuotientStackSliceRestriction J d.left d.right d.hom U).app
        ⟨op V⟩).toFunctor.Braided,
      ∀ B : (fwdFunctor J d.left d.right d.hom U V).Braided, HEq b B →
      ∀ (x y : sliceQuotientObjects J d.left d.right d.hom V.left) (W : Over V)
          (p : x.torsor.sheaf.obj.obj (op (V.iteratedSliceForward.obj W)))
          (q : y.torsor.sheaf.obj.obj (op (V.iteratedSliceForward.obj W))),
        (@CategoryTheory.Functor.LaxMonoidal.μ _ _ _ _ _ _ _ B.toMonoidal.toLaxMonoidal
          x y).toIso.hom.hom.hom.app (op W)
            (quotientPicardSection (J.over U) (d.left.over U) (d.right.over U)
              ((J.overPullback AddCommGrpCat.{w} U).map d.hom) V
              ((fwdFunctor J d.left d.right d.hom U V).obj x)
              ((fwdFunctor J d.left d.right d.hom U V).obj y) W
              (fwdOfSection J d.left d.right d.hom U V x W p)
              (fwdOfSection J d.left d.right d.hom U V y W q)) =
          fwdOfSection J d.left d.right d.hom U V (x ⊗ y) W
            (quotientPicardSection J d.left d.right d.hom V.left x y
              (V.iteratedSliceForward.obj W) p q) := by
  rw [abelianQuotientStackSliceRestriction_app_toFunctor J d.left d.right d.hom U V]
  obtain ⟨b, hb⟩ := quotientPicard_sliceBraided_fwd J U d V
  refine ⟨b, ?_⟩
  intro B he
  obtain rfl := eq_of_heq he
  exact hb

/-- The braided structure on the fibre functor at `V` of the quotient stack slice
restriction selected by `quotientPicard_sliceBraided`. -/
noncomputable def quotientPicard_sliceBraidedSel
    {C : Type u} [Category.{v} C] (J : GrothendieckTopology C) (U : C)
    [∀ V : C, HasWeakSheafify (J.over V) (Type w)]
    [∀ V : C, (J.over V).WEqualsLocallyBijective (Type w)]
    [∀ V : Over U, HasWeakSheafify ((J.over U).over V) (Type w)]
    [∀ V : Over U, ((J.over U).over V).WEqualsLocallyBijective (Type w)]
    (d : Arrow (Sheaf J AddCommGrpCat.{w})) (V : Over U) :
    letI : MonoidalCategory
        (((Over.forget U).op.toPseudofunctor.comp
          (abelianQuotientStack J d.left d.right d.hom)).obj ⟨op V⟩) :=
      (PicardStackDiagram.ofArrow J d).monoidal
        ((Over.forget U).op.toPseudofunctor.obj ⟨op V⟩)
    letI : MonoidalCategory
        ((abelianQuotientStack (J.over U) (d.left.over U) (d.right.over U)
          ((J.overPullback AddCommGrpCat.{w} U).map d.hom)).obj ⟨op V⟩) :=
      (PicardStackDiagram.ofArrow (J.over U)
        ((J.overPullback AddCommGrpCat.{w} U).mapArrow.obj d)).monoidal ⟨op V⟩
    letI : SymmetricCategory
        (((Over.forget U).op.toPseudofunctor.comp
          (abelianQuotientStack J d.left d.right d.hom)).obj ⟨op V⟩) :=
      (PicardStackDiagram.ofArrow J d).symmetric
        ((Over.forget U).op.toPseudofunctor.obj ⟨op V⟩)
    letI : SymmetricCategory
        ((abelianQuotientStack (J.over U) (d.left.over U) (d.right.over U)
          ((J.overPullback AddCommGrpCat.{w} U).map d.hom)).obj ⟨op V⟩) :=
      (PicardStackDiagram.ofArrow (J.over U)
        ((J.overPullback AddCommGrpCat.{w} U).mapArrow.obj d)).symmetric ⟨op V⟩
    ((abelianQuotientStackSliceRestriction J d.left d.right d.hom U).app
        ⟨op V⟩).toFunctor.Braided :=
  Classical.choose (quotientPicard_sliceBraided J U d V)

/-- The selected slice braided structure is the one chosen from
`quotientPicard_sliceBraided`. -/
theorem quotientPicard_sliceBraidedSel_eq
    {C : Type u} [Category.{v} C] (J : GrothendieckTopology C) (U : C)
    [∀ V : C, HasWeakSheafify (J.over V) (Type w)]
    [∀ V : C, (J.over V).WEqualsLocallyBijective (Type w)]
    [∀ V : Over U, HasWeakSheafify ((J.over U).over V) (Type w)]
    [∀ V : Over U, ((J.over U).over V).WEqualsLocallyBijective (Type w)]
    (d : Arrow (Sheaf J AddCommGrpCat.{w})) (V : Over U) :
    quotientPicard_sliceBraidedSel J U d V =
      Classical.choose (quotientPicard_sliceBraided J U d V) := by
  rfl

/-- Every braided structure on `fwdFunctor` at `V` heterogeneously equal to the selected slice
braided structure satisfies the tensorator generator formula. -/
theorem quotientPicard_sliceBraidedSel_spec
    {C : Type u} [Category.{v} C] (J : GrothendieckTopology C) (U : C)
    [∀ V : C, HasWeakSheafify (J.over V) (Type w)]
    [∀ V : C, (J.over V).WEqualsLocallyBijective (Type w)]
    [∀ V : Over U, HasWeakSheafify ((J.over U).over V) (Type w)]
    [∀ V : Over U, ((J.over U).over V).WEqualsLocallyBijective (Type w)]
    (d : Arrow (Sheaf J AddCommGrpCat.{w})) (V : Over U) :
    letI : MonoidalCategory
        (((Over.forget U).op.toPseudofunctor.comp
          (abelianQuotientStack J d.left d.right d.hom)).obj ⟨op V⟩) :=
      (PicardStackDiagram.ofArrow J d).monoidal
        ((Over.forget U).op.toPseudofunctor.obj ⟨op V⟩)
    letI : MonoidalCategory
        ((abelianQuotientStack (J.over U) (d.left.over U) (d.right.over U)
          ((J.overPullback AddCommGrpCat.{w} U).map d.hom)).obj ⟨op V⟩) :=
      (PicardStackDiagram.ofArrow (J.over U)
        ((J.overPullback AddCommGrpCat.{w} U).mapArrow.obj d)).monoidal ⟨op V⟩
    letI : SymmetricCategory
        (((Over.forget U).op.toPseudofunctor.comp
          (abelianQuotientStack J d.left d.right d.hom)).obj ⟨op V⟩) :=
      (PicardStackDiagram.ofArrow J d).symmetric
        ((Over.forget U).op.toPseudofunctor.obj ⟨op V⟩)
    letI : SymmetricCategory
        ((abelianQuotientStack (J.over U) (d.left.over U) (d.right.over U)
          ((J.overPullback AddCommGrpCat.{w} U).map d.hom)).obj ⟨op V⟩) :=
      (PicardStackDiagram.ofArrow (J.over U)
        ((J.overPullback AddCommGrpCat.{w} U).mapArrow.obj d)).symmetric ⟨op V⟩
    letI : MonoidalCategory (sliceQuotientObjects J d.left d.right d.hom V.left) :=
      (PicardStackDiagram.ofArrow J d).monoidal
        ((Over.forget U).op.toPseudofunctor.obj ⟨op V⟩)
    letI : MonoidalCategory
        (sliceQuotientObjects (J.over U) (d.left.over U) (d.right.over U)
          ((J.overPullback AddCommGrpCat.{w} U).map d.hom) V) :=
      (PicardStackDiagram.ofArrow (J.over U)
        ((J.overPullback AddCommGrpCat.{w} U).mapArrow.obj d)).monoidal ⟨op V⟩
    letI : SymmetricCategory (sliceQuotientObjects J d.left d.right d.hom V.left) :=
      (PicardStackDiagram.ofArrow J d).symmetric
        ((Over.forget U).op.toPseudofunctor.obj ⟨op V⟩)
    letI : SymmetricCategory
        (sliceQuotientObjects (J.over U) (d.left.over U) (d.right.over U)
          ((J.overPullback AddCommGrpCat.{w} U).map d.hom) V) :=
      (PicardStackDiagram.ofArrow (J.over U)
        ((J.overPullback AddCommGrpCat.{w} U).mapArrow.obj d)).symmetric ⟨op V⟩
    letI : BraidedCategory (sliceQuotientObjects J d.left d.right d.hom V.left) :=
      (inferInstance : SymmetricCategory
        (sliceQuotientObjects J d.left d.right d.hom V.left)).toBraidedCategory
    letI : BraidedCategory
        (sliceQuotientObjects (J.over U) (d.left.over U) (d.right.over U)
          ((J.overPullback AddCommGrpCat.{w} U).map d.hom) V) :=
      (inferInstance : SymmetricCategory
        (sliceQuotientObjects (J.over U) (d.left.over U) (d.right.over U)
          ((J.overPullback AddCommGrpCat.{w} U).map d.hom) V)).toBraidedCategory
    ∀ B : (fwdFunctor J d.left d.right d.hom U V).Braided, HEq (quotientPicard_sliceBraidedSel J U d V) B →
    ∀ (x y : sliceQuotientObjects J d.left d.right d.hom V.left) (W : Over V)
        (p : x.torsor.sheaf.obj.obj (op (V.iteratedSliceForward.obj W)))
        (q : y.torsor.sheaf.obj.obj (op (V.iteratedSliceForward.obj W))),
      (@CategoryTheory.Functor.LaxMonoidal.μ _ _ _ _ _ _ _ B.toMonoidal.toLaxMonoidal
        x y).toIso.hom.hom.hom.app (op W)
          (quotientPicardSection (J.over U) (d.left.over U) (d.right.over U)
            ((J.overPullback AddCommGrpCat.{w} U).map d.hom) V
            ((fwdFunctor J d.left d.right d.hom U V).obj x)
            ((fwdFunctor J d.left d.right d.hom U V).obj y) W
            (fwdOfSection J d.left d.right d.hom U V x W p)
            (fwdOfSection J d.left d.right d.hom U V y W q)) =
        fwdOfSection J d.left d.right d.hom U V (x ⊗ y) W
          (quotientPicardSection J d.left d.right d.hom V.left x y
            (V.iteratedSliceForward.obj W) p q) := by
  exact Classical.choose_spec (quotientPicard_sliceBraided J U d V)

noncomputable section OverMapBraided

variable {C : Type u} [Category.{v} C] (J : GrothendieckTopology C) {U V : C} (f : V ⟶ U)
variable (A B : Sheaf (J.over U) AddCommGrpCat.{w}) (δ : A ⟶ B)
variable [∀ X : C, HasWeakSheafify (J.over X) (Type w)]
variable [∀ X : C, (J.over X).WEqualsLocallyBijective (Type w)]
variable [∀ (X : C) (Y : Over X), HasWeakSheafify ((J.over X).over Y) (Type w)]
variable [∀ (X : C) (Y : Over X), ((J.over X).over Y).WEqualsLocallyBijective (Type w)]

local instance (T : Over V) :
    MonoidalCategory (sliceQuotientObjects (J.over U) A B δ (Over.mk (T.hom ≫ f))) :=
  quotientPicardMonoidal (J.over U) (Arrow.mk δ) ⟨op (Over.mk (T.hom ≫ f))⟩

local instance (T : Over V) :
    SymmetricCategory (sliceQuotientObjects (J.over U) A B δ (Over.mk (T.hom ≫ f))) :=
  letI := quotientPicardMonoidal (J.over U) (Arrow.mk δ) ⟨op (Over.mk (T.hom ≫ f))⟩
  quotientPicardSymmetric (J.over U) (Arrow.mk δ) ⟨op (Over.mk (T.hom ≫ f))⟩

local instance (T : Over V) :
    MonoidalCategory (sliceQuotientObjects (J.over V)
      ((J.overMapPullback AddCommGrpCat.{w} f).obj A) ((J.overMapPullback AddCommGrpCat.{w} f).obj B)
      ((J.overMapPullback AddCommGrpCat.{w} f).map δ) T) :=
  quotientPicardMonoidal (J.over V) (Arrow.mk ((J.overMapPullback AddCommGrpCat.{w} f).map δ)) ⟨op T⟩

local instance (T : Over V) :
    SymmetricCategory (sliceQuotientObjects (J.over V)
      ((J.overMapPullback AddCommGrpCat.{w} f).obj A) ((J.overMapPullback AddCommGrpCat.{w} f).obj B)
      ((J.overMapPullback AddCommGrpCat.{w} f).map δ) T) :=
  letI := quotientPicardMonoidal (J.over V)
    (Arrow.mk ((J.overMapPullback AddCommGrpCat.{w} f).map δ)) ⟨op T⟩
  quotientPicardSymmetric (J.over V) (Arrow.mk ((J.overMapPullback AddCommGrpCat.{w} f).map δ)) ⟨op T⟩

private theorem overmapTensorComparison (T : Over V)
    (x y : sliceQuotientObjects (J.over U) A B δ (Over.mk (T.hom ≫ f))) :
    ∃ e : (overmapFunctor J f A B δ T).obj x ⊗ (overmapFunctor J f A B δ T).obj y ≅
        (overmapFunctor J f A B δ T).obj (x ⊗ y),
      ∀ (W : Over (Over.mk T.hom))
        (p : x.torsor.sheaf.obj.obj (op ((overMapSliceForward f T).obj W)))
        (q : y.torsor.sheaf.obj.obj (op ((overMapSliceForward f T).obj W))),
        e.hom.toIso.hom.hom.hom.app (op W)
            (quotientPicardSection (J.over V) ((J.overMapPullback AddCommGrpCat.{w} f).obj A)
              ((J.overMapPullback AddCommGrpCat.{w} f).obj B)
              ((J.overMapPullback AddCommGrpCat.{w} f).map δ) T
              ((overmapFunctor J f A B δ T).obj x) ((overmapFunctor J f A B δ T).obj y) W
              (overmapOfSection J f A B δ T x W p)
              (overmapOfSection J f A B δ T y W q)) =
          overmapOfSection J f A B δ T (x ⊗ y) W
            (quotientPicardSection (J.over U) A B δ (Over.mk (T.hom ≫ f)) x y
              ((overMapSliceForward f T).obj W) p q) := by
  let F := overmapFunctor J f A B δ T
  let δV := (J.overMapPullback AddCommGrpCat.{w} f).map δ
  let μU := quotientPicardSection (J.over U) A B δ (Over.mk (T.hom ≫ f))
  let μV := quotientPicardSection (J.over V) ((J.overMapPullback AddCommGrpCat.{w} f).obj A)
    ((J.overMapPullback AddCommGrpCat.{w} f).obj B)
    ((J.overMapPullback AddCommGrpCat.{w} f).map δ) T
  let ν (W : Over (Over.mk T.hom)) (p : (F.obj x).torsor.sheaf.obj.obj (op W))
      (q : (F.obj y).torsor.sheaf.obj.obj (op W)) :
      (F.obj (x ⊗ y)).torsor.sheaf.obj.obj (op W) :=
    overmapOfSection J f A B δ T (x ⊗ y) W
      (μU x y ((overMapSliceForward f T).obj W) (overmapSection J f A B δ T x W p)
        (overmapSection J f A B δ T y W q))
  have hn : ∀ {W W' : Over (Over.mk T.hom)} (hW : W' ⟶ W)
      (p : (F.obj x).torsor.sheaf.obj.obj (op W))
      (q : (F.obj y).torsor.sheaf.obj.obj (op W)),
      (F.obj (x ⊗ y)).torsor.sheaf.obj.map hW.op (ν W p q) =
        ν W' ((F.obj x).torsor.sheaf.obj.map hW.op p)
          ((F.obj y).torsor.sheaf.obj.map hW.op q) := by
    intro W W' hW p q
    dsimp [ν]
    rw [overmapOfSection_map J f A B δ T (x ⊗ y) hW]
    have μ_nat := ((quotientPicardSection_spec (J.over U) A B δ).1 (Over.mk (T.hom ≫ f))).1
    rw [μ_nat x y ((overMapSliceForward f T).map hW)
      (overmapSection J f A B δ T x W p) (overmapSection J f A B δ T y W q)]
    rw [← overmapSection_map J f A B δ T x hW p, ← overmapSection_map J f A B δ T y hW q]
  have hb : ∀ (W : Over (Over.mk T.hom))
      (a : (((J.overMapPullback AddCommGrpCat.{w} f).obj A).over T).obj.obj (op W))
      (p : (F.obj x).torsor.sheaf.obj.obj (op W))
      (q : (F.obj y).torsor.sheaf.obj.obj (op W)),
      ν W (abelianSheafToGrpSheafObjEquiv (((J.overMapPullback AddCommGrpCat.{w} f).obj A).over T)
          (op W) (Multiplicative.ofAdd a) • p) q =
        ν W p (abelianSheafToGrpSheafObjEquiv (((J.overMapPullback AddCommGrpCat.{w} f).obj A).over T)
          (op W) (Multiplicative.ofAdd a) • q) := by
    intro W a p q
    dsimp [ν]
    rw [overmapSection_smul J f A B δ T x W a p, overmapSection_smul J f A B δ T y W a q]
    have μ_bal := ((quotientPicardSection_spec (J.over U) A B δ).1 (Over.mk (T.hom ≫ f))).2.1
    exact congrArg (overmapOfSection J f A B δ T (x ⊗ y) W)
      (((μ_bal x y ((overMapSliceForward f T).obj W) a
        (overmapSection J f A B δ T x W p) (overmapSection J f A B δ T y W q)).1).trans
        ((μ_bal x y ((overMapSliceForward f T).obj W) a
          (overmapSection J f A B δ T x W p) (overmapSection J f A B δ T y W q)).2).symm)
  obtain ⟨φ, hφ, _⟩ := quotientPicardSection_factor (J.over V)
    ((J.overMapPullback AddCommGrpCat.{w} f).obj A) ((J.overMapPullback AddCommGrpCat.{w} f).obj B)
    ((J.overMapPullback AddCommGrpCat.{w} f).map δ) T (F.obj x) (F.obj y)
    (F.obj (x ⊗ y)).torsor.sheaf ν hn hb
  have local_ext (T' : Sheaf ((J.over V).over T) (Type w)) (W : Over (Over.mk T.hom))
      (r : (F.obj x ⊗ F.obj y).torsor.sheaf.obj.obj (op W)) (a b : T'.obj.obj (op W))
      (h : ∀ (Z : Over (Over.mk T.hom)) (φ : Z ⟶ W) (p : (F.obj x).torsor.sheaf.obj.obj (op Z))
        (q : (F.obj y).torsor.sheaf.obj.obj (op Z)),
        (F.obj x ⊗ F.obj y).torsor.sheaf.obj.map φ.op r =
            μV (F.obj x) (F.obj y) Z p q →
          T'.obj.map φ.op a = T'.obj.map φ.op b) : a = b := by
    have hS := ((J.over V).over T).intersection_covering ((F.obj x).torsor.coversTop W)
      ((F.obj y).torsor.coversTop W)
    apply (T'.property.isSheafFor _ hS).isSeparatedFor.ext
    rintro Z φ ⟨⟨⟨X, ⟨p⟩⟩, ⟨i⟩⟩, ⟨⟨Y, ⟨q⟩⟩, ⟨j⟩⟩⟩
    let p' := (F.obj x).torsor.sheaf.obj.map i.op p
    let q' := (F.obj y).torsor.sheaf.obj.map j.op q
    obtain ⟨k, hk⟩ := MulAction.exists_smul_eq
      (((abelianSheafToGrpSheaf ((J.over V).over T)).obj
        (((J.overMapPullback AddCommGrpCat.{w} f).obj A).over T)).obj.obj (op Z))
      (μV (F.obj x) (F.obj y) Z p' q')
      ((F.obj x ⊗ F.obj y).torsor.sheaf.obj.map φ.op r)
    obtain ⟨c, rfl⟩ :=
      (abelianSheafToGrpSheafObjEquiv (((J.overMapPullback AddCommGrpCat.{w} f).obj A).over T)
        (op Z)).surjective k
    have μ_balV := ((quotientPicardSection_spec (J.over V)
      ((J.overMapPullback AddCommGrpCat.{w} f).obj A)
      ((J.overMapPullback AddCommGrpCat.{w} f).obj B) δV).1 T).2.1
    exact h Z φ (_ • p') q' (hk.symm.trans
      (μ_balV (F.obj x) (F.obj y) Z c.toAdd p' q').1.symm)
  have ν_smul_left (W : Over (Over.mk T.hom))
      (a : (((J.overMapPullback AddCommGrpCat.{w} f).obj A).over T).obj.obj (op W))
      (p : (F.obj x).torsor.sheaf.obj.obj (op W))
      (q : (F.obj y).torsor.sheaf.obj.obj (op W)) :
      ν W (abelianSheafToGrpSheafObjEquiv (((J.overMapPullback AddCommGrpCat.{w} f).obj A).over T)
          (op W) (Multiplicative.ofAdd a) • p) q =
        abelianSheafToGrpSheafObjEquiv (((J.overMapPullback AddCommGrpCat.{w} f).obj A).over T)
          (op W) (Multiplicative.ofAdd a) • ν W p q := by
    dsimp [ν]
    rw [overmapSection_smul J f A B δ T x W a p]
    rw [overmapOfSection_smul J f A B δ T (x ⊗ y) W a]
    have μ_bal := ((quotientPicardSection_spec (J.over U) A B δ).1 (Over.mk (T.hom ≫ f))).2.1
    refine congrArg (overmapOfSection J f A B δ T (x ⊗ y) W) ?_
    dsimp [μU]
    exact (μ_bal x y ((overMapSliceForward f T).obj W) a
      (overmapSection J f A B δ T x W p) (overmapSection J f A B δ T y W q)).1
  have equivariant (W : (Over (Over.mk T.hom))ᵒᵖ)
      (a : ((abelianSheafToGrpSheaf ((J.over V).over T)).obj
        (((J.overMapPullback AddCommGrpCat.{w} f).obj A).over T)).obj.obj W)
      (r : (F.obj x ⊗ F.obj y).torsor.sheaf.obj.obj W) :
      φ.hom.app W (a • r) = a • φ.hom.app W r := by
    apply local_ext (F.obj (x ⊗ y)).torsor.sheaf W.unop r
    intro Z g p q hpq
    rw [← φ.hom.naturality_apply, (F.obj x ⊗ F.obj y).torsor.map_smul, hpq,
      (F.obj (x ⊗ y)).torsor.map_smul, ← φ.hom.naturality_apply, hpq]
    obtain ⟨c, hc⟩ := (abelianSheafToGrpSheafObjEquiv
      (((J.overMapPullback AddCommGrpCat.{w} f).obj A).over T) (op Z)).surjective
      (((abelianSheafToGrpSheaf ((J.over V).over T)).obj
        (((J.overMapPullback AddCommGrpCat.{w} f).obj A).over T)).obj.map g.op a)
    have μ_balV := ((quotientPicardSection_spec (J.over V)
      ((J.overMapPullback AddCommGrpCat.{w} f).obj A)
      ((J.overMapPullback AddCommGrpCat.{w} f).obj B) δV).1 T).2.1
    have he := (μ_balV (F.obj x) (F.obj y) Z c.toAdd p q).1
    simp only [ofAdd_toAdd] at he
    rw [← hc, ← he, hφ, hφ]
    simpa [ofAdd_toAdd] using ν_smul_left Z c.toAdd p q
  have compatible (W : Over (Over.mk T.hom))
      (r : (F.obj x ⊗ F.obj y).torsor.sheaf.obj.obj (op W)) :
      (F.obj (x ⊗ y)).toB W (φ.hom.app (op W) r) = (F.obj x ⊗ F.obj y).toB W r := by
    apply local_ext ((sheafCompose ((J.over V).over T) (forget AddCommGrpCat.{w})).obj
      (((J.overMapPullback AddCommGrpCat.{w} f).obj B).over T)) W r
    intro Z g p q hpq
    change (((J.overMapPullback AddCommGrpCat.{w} f).obj B).over T).obj.map g.op _ =
      (((J.overMapPullback AddCommGrpCat.{w} f).obj B).over T).obj.map g.op _
    rw [(F.obj (x ⊗ y)).toB_natural, (F.obj x ⊗ F.obj y).toB_natural,
      ← φ.hom.naturality_apply, hpq, hφ]
    dsimp [ν]
    rw [overmapFunctor_toB J f A B δ T (x ⊗ y) Z]
    have toB_U := ((quotientPicardSection_spec (J.over U) A B δ).1
      (Over.mk (T.hom ≫ f))).2.2.1
    have toB_V := ((quotientPicardSection_spec (J.over V)
      ((J.overMapPullback AddCommGrpCat.{w} f).obj A)
      ((J.overMapPullback AddCommGrpCat.{w} f).obj B) δV).1 T).2.2.1
    rw [toB_U x y ((overMapSliceForward f T).obj Z)
      (overmapSection J f A B δ T x Z p) (overmapSection J f A B δ T y Z q)]
    have hx : x.toB ((overMapSliceForward f T).obj Z) (overmapSection J f A B δ T x Z p) =
        (F.obj x).toB Z p := by
      rw [← overmapFunctor_toB J f A B δ T x Z (overmapSection J f A B δ T x Z p),
        overmapOfSection_overmapSection]
    have hy : y.toB ((overMapSliceForward f T).obj Z) (overmapSection J f A B δ T y Z q) =
        (F.obj y).toB Z q := by
      rw [← overmapFunctor_toB J f A B δ T y Z (overmapSection J f A B δ T y Z q),
        overmapOfSection_overmapSection]
    rw [hx, hy]
    exact (toB_V (F.obj x) (F.obj y) Z p q).symm
  let tHom : F.obj x ⊗ F.obj y ⟶ F.obj (x ⊗ y) := ⟨asIso ⟨φ, equivariant⟩, compatible⟩
  refine ⟨asIso tHom, ?_⟩
  intro W p q
  have hformula := hφ W (overmapOfSection J f A B δ T x W p) (overmapOfSection J f A B δ T y W q)
  dsimp [ν] at hformula
  rw [overmapSection_overmapOfSection J f A B δ T x W p,
    overmapSection_overmapOfSection J f A B δ T y W q] at hformula
  simpa [tHom] using hformula

private noncomputable def overmapTensorator (T : Over V)
    (x y : sliceQuotientObjects (J.over U) A B δ (Over.mk (T.hom ≫ f))) :
    (overmapFunctor J f A B δ T).obj x ⊗ (overmapFunctor J f A B δ T).obj y ≅
      (overmapFunctor J f A B δ T).obj (x ⊗ y) :=
  Classical.choose (overmapTensorComparison J f A B δ T x y)

private theorem overmapTensorator_spec (T : Over V)
    (x y : sliceQuotientObjects (J.over U) A B δ (Over.mk (T.hom ≫ f)))
    (W : Over (Over.mk T.hom))
    (p : x.torsor.sheaf.obj.obj (op ((overMapSliceForward f T).obj W)))
    (q : y.torsor.sheaf.obj.obj (op ((overMapSliceForward f T).obj W))) :
    (overmapTensorator J f A B δ T x y).hom.toIso.hom.hom.hom.app (op W)
        (quotientPicardSection (J.over V) ((J.overMapPullback AddCommGrpCat.{w} f).obj A)
          ((J.overMapPullback AddCommGrpCat.{w} f).obj B)
          ((J.overMapPullback AddCommGrpCat.{w} f).map δ) T
          ((overmapFunctor J f A B δ T).obj x) ((overmapFunctor J f A B δ T).obj y) W
          (overmapOfSection J f A B δ T x W p)
          (overmapOfSection J f A B δ T y W q)) =
      overmapOfSection J f A B δ T (x ⊗ y) W
        (quotientPicardSection (J.over U) A B δ (Over.mk (T.hom ≫ f)) x y
          ((overMapSliceForward f T).obj W) p q) :=
  Classical.choose_spec (overmapTensorComparison J f A B δ T x y) W p q

/-- At each object `T` over `V`, the fibre functor of the quotient stack
overmap restriction is braided monoidal for the chosen quotient Picard
structures. -/
private theorem quotientPicard_overmapBraided_fwd (T : Over V) :
    letI : MonoidalCategory
        (((Over.map f).op.toPseudofunctor.comp
          (abelianQuotientStack (J.over U) A B δ)).obj ⟨op T⟩) :=
      (PicardStackDiagram.ofArrow (J.over U) (Arrow.mk δ)).monoidal
        ((Over.map f).op.toPseudofunctor.obj ⟨op T⟩)
    letI : MonoidalCategory
        ((abelianQuotientStack (J.over V) ((J.overMapPullback AddCommGrpCat.{w} f).obj A)
          ((J.overMapPullback AddCommGrpCat.{w} f).obj B)
          ((J.overMapPullback AddCommGrpCat.{w} f).map δ)).obj ⟨op T⟩) :=
      (PicardStackDiagram.ofArrow (J.over V)
        ((J.overMapPullback AddCommGrpCat.{w} f).mapArrow.obj (Arrow.mk δ))).monoidal ⟨op T⟩
    letI : SymmetricCategory
        (((Over.map f).op.toPseudofunctor.comp
          (abelianQuotientStack (J.over U) A B δ)).obj ⟨op T⟩) :=
      (PicardStackDiagram.ofArrow (J.over U) (Arrow.mk δ)).symmetric
        ((Over.map f).op.toPseudofunctor.obj ⟨op T⟩)
    letI : SymmetricCategory
        ((abelianQuotientStack (J.over V) ((J.overMapPullback AddCommGrpCat.{w} f).obj A)
          ((J.overMapPullback AddCommGrpCat.{w} f).obj B)
          ((J.overMapPullback AddCommGrpCat.{w} f).map δ)).obj ⟨op T⟩) :=
      (PicardStackDiagram.ofArrow (J.over V)
        ((J.overMapPullback AddCommGrpCat.{w} f).mapArrow.obj (Arrow.mk δ))).symmetric ⟨op T⟩
    letI : MonoidalCategory (sliceQuotientObjects (J.over U) A B δ (Over.mk (T.hom ≫ f))) :=
      (PicardStackDiagram.ofArrow (J.over U) (Arrow.mk δ)).monoidal
        ((Over.map f).op.toPseudofunctor.obj ⟨op T⟩)
    letI : MonoidalCategory (sliceQuotientObjects (J.over V)
        ((J.overMapPullback AddCommGrpCat.{w} f).obj A)
        ((J.overMapPullback AddCommGrpCat.{w} f).obj B)
        ((J.overMapPullback AddCommGrpCat.{w} f).map δ) T) :=
      (PicardStackDiagram.ofArrow (J.over V)
        ((J.overMapPullback AddCommGrpCat.{w} f).mapArrow.obj (Arrow.mk δ))).monoidal ⟨op T⟩
    letI : SymmetricCategory (sliceQuotientObjects (J.over U) A B δ (Over.mk (T.hom ≫ f))) :=
      (PicardStackDiagram.ofArrow (J.over U) (Arrow.mk δ)).symmetric
        ((Over.map f).op.toPseudofunctor.obj ⟨op T⟩)
    letI : SymmetricCategory (sliceQuotientObjects (J.over V)
        ((J.overMapPullback AddCommGrpCat.{w} f).obj A)
        ((J.overMapPullback AddCommGrpCat.{w} f).obj B)
        ((J.overMapPullback AddCommGrpCat.{w} f).map δ) T) :=
      (PicardStackDiagram.ofArrow (J.over V)
        ((J.overMapPullback AddCommGrpCat.{w} f).mapArrow.obj (Arrow.mk δ))).symmetric ⟨op T⟩
    letI : BraidedCategory (sliceQuotientObjects (J.over U) A B δ (Over.mk (T.hom ≫ f))) :=
      (inferInstance : SymmetricCategory
        (sliceQuotientObjects (J.over U) A B δ (Over.mk (T.hom ≫ f)))).toBraidedCategory
    letI : BraidedCategory (sliceQuotientObjects (J.over V)
        ((J.overMapPullback AddCommGrpCat.{w} f).obj A)
        ((J.overMapPullback AddCommGrpCat.{w} f).obj B)
        ((J.overMapPullback AddCommGrpCat.{w} f).map δ) T) :=
      (inferInstance : SymmetricCategory
        (sliceQuotientObjects (J.over V)
          ((J.overMapPullback AddCommGrpCat.{w} f).obj A)
          ((J.overMapPullback AddCommGrpCat.{w} f).obj B)
          ((J.overMapPullback AddCommGrpCat.{w} f).map δ) T)).toBraidedCategory
    ∃ Bf : (overmapFunctor J f A B δ T).Braided,
      ∀ (x y : sliceQuotientObjects (J.over U) A B δ (Over.mk (T.hom ≫ f)))
          (W : Over (Over.mk T.hom))
          (p : x.torsor.sheaf.obj.obj (op ((overMapSliceForward f T).obj W)))
          (q : y.torsor.sheaf.obj.obj (op ((overMapSliceForward f T).obj W))),
        (@CategoryTheory.Functor.LaxMonoidal.μ _ _ _ _ _ _ _ Bf.toMonoidal.toLaxMonoidal
          x y).toIso.hom.hom.hom.app (op W)
            (quotientPicardSection (J.over V) ((J.overMapPullback AddCommGrpCat.{w} f).obj A)
              ((J.overMapPullback AddCommGrpCat.{w} f).obj B)
              ((J.overMapPullback AddCommGrpCat.{w} f).map δ) T
              ((overmapFunctor J f A B δ T).obj x)
              ((overmapFunctor J f A B δ T).obj y) W
              (overmapOfSection J f A B δ T x W p)
              (overmapOfSection J f A B δ T y W q)) =
          overmapOfSection J f A B δ T (x ⊗ y) W
            (quotientPicardSection (J.over U) A B δ (Over.mk (T.hom ≫ f)) x y
              ((overMapSliceForward f T).obj W) p q) := by
  let F := overmapFunctor J f A B δ T
  let δV := (J.overMapPullback AddCommGrpCat.{w} f).map δ
  letI : MonoidalCategory (sliceQuotientObjects (J.over U) A B δ (Over.mk (T.hom ≫ f))) :=
    Classical.choose (abelianQuotientStack_picardStructure (J.over U) A B δ)
      (Over.mk (T.hom ≫ f))
  letI : SymmetricCategory (sliceQuotientObjects (J.over U) A B δ (Over.mk (T.hom ≫ f))) :=
    Classical.choose (Classical.choose_spec
      (abelianQuotientStack_picardStructure (J.over U) A B δ)) (Over.mk (T.hom ≫ f))
  letI : MonoidalCategory (sliceQuotientObjects (J.over V)
      ((J.overMapPullback AddCommGrpCat.{w} f).obj A)
      ((J.overMapPullback AddCommGrpCat.{w} f).obj B) δV T) :=
    Classical.choose (abelianQuotientStack_picardStructure (J.over V)
      ((J.overMapPullback AddCommGrpCat.{w} f).obj A)
      ((J.overMapPullback AddCommGrpCat.{w} f).obj B) δV) T
  letI : SymmetricCategory (sliceQuotientObjects (J.over V)
      ((J.overMapPullback AddCommGrpCat.{w} f).obj A)
      ((J.overMapPullback AddCommGrpCat.{w} f).obj B) δV T) :=
    Classical.choose (Classical.choose_spec
      (abelianQuotientStack_picardStructure (J.over V)
        ((J.overMapPullback AddCommGrpCat.{w} f).obj A)
        ((J.overMapPullback AddCommGrpCat.{w} f).obj B) δV)) T
  let Src := sliceQuotientObjects (J.over U) A B δ (Over.mk (T.hom ≫ f))
  let Tgt := sliceQuotientObjects (J.over V) ((J.overMapPullback AddCommGrpCat.{w} f).obj A)
    ((J.overMapPullback AddCommGrpCat.{w} f).obj B) δV T
  let μS := quotientPicardSection (J.over U) A B δ (Over.mk (T.hom ≫ f))
  let μT := quotientPicardSection (J.over V) ((J.overMapPullback AddCommGrpCat.{w} f).obj A)
    ((J.overMapPullback AddCommGrpCat.{w} f).obj B) δV T
  let m (x y : Src) : F.obj x ⊗ F.obj y ≅ F.obj (x ⊗ y) :=
    overmapTensorator J f A B δ T x y
  let evS {x y : Src} (g : x ⟶ y) (W : Over (Over.mk (T.hom ≫ f)))
      (p : x.torsor.sheaf.obj.obj (op W)) := g.toIso.hom.hom.hom.app (op W) p
  let evT {x y : Tgt} (g : x ⟶ y) (W : Over (Over.mk T.hom)) (p : x.torsor.sheaf.obj.obj (op W)) :=
    g.toIso.hom.hom.hom.app (op W) p
  have m_app (x y : Src) (W : Over (Over.mk T.hom))
      (p : (F.obj x).torsor.sheaf.obj.obj (op W))
      (q : (F.obj y).torsor.sheaf.obj.obj (op W)) :
      evT (m x y).hom W (μT (F.obj x) (F.obj y) W p q) =
        overmapOfSection J f A B δ T (x ⊗ y) W
          (μS x y ((overMapSliceForward f T).obj W) (overmapSection J f A B δ T x W p)
            (overmapSection J f A B δ T y W q)) := by
    have h := overmapTensorator_spec J f A B δ T x y W (overmapSection J f A B δ T x W p)
      (overmapSection J f A B δ T y W q)
    simpa [m, evT, overmapSection_overmapOfSection, overmapOfSection_overmapSection] using h
  have ev_comp {x y z : Tgt} (g : x ⟶ y) (h : y ⟶ z) (W : Over (Over.mk T.hom))
      (p : x.torsor.sheaf.obj.obj (op W)) : evT (g ≫ h) W p = evT h W (evT g W p) := rfl
  have ev_id {x : Tgt} (W : Over (Over.mk T.hom)) (p : x.torsor.sheaf.obj.obj (op W)) :
      evT (𝟙 x) W p = p := rfl
  have tensorT {x x' y y' : Tgt} (g : x ⟶ x') (h : y ⟶ y') (W : Over (Over.mk T.hom))
      (p : x.torsor.sheaf.obj.obj (op W)) (q : y.torsor.sheaf.obj.obj (op W)) :
      evT (g ⊗ₘ h) W (μT x y W p q) = μT x' y' W (evT g W p) (evT h W q) :=
    ((quotientPicardSection_spec (J.over V) ((J.overMapPullback AddCommGrpCat.{w} f).obj A)
      ((J.overMapPullback AddCommGrpCat.{w} f).obj B) δV).1 T).2.2.2.2.2.2.2.2 g h W p q
  have tensorS {x x' y y' : Src} (g : x ⟶ x') (h : y ⟶ y') (W : Over (Over.mk (T.hom ≫ f)))
      (p : x.torsor.sheaf.obj.obj (op W)) (q : y.torsor.sheaf.obj.obj (op W)) :
      evS (g ⊗ₘ h) W (μS x y W p q) = μS x' y' W (evS g W p) (evS h W q) :=
    ((quotientPicardSection_spec (J.over U) A B δ).1 (Over.mk (T.hom ≫ f))).2.2.2.2.2.2.2.2
      g h W p q
  have local_hom_ext {x y : Tgt} {g h : x ⟶ y}
      (S : ∀ W : Over (Over.mk T.hom), Sieve W) (hS : ∀ W, S W ∈ ((J.over V).over T) W)
      (test : ∀ {W Z : Over (Over.mk T.hom)} (k : Z ⟶ W), S W k →
        ∃ p : x.torsor.sheaf.obj.obj (op Z), evT g Z p = evT h Z p) : g = h := by
    apply QuotientIso.ext (Iso.ext (Sheaf.Torsor.hom_ext ?_))
    ext X p
    apply (y.torsor.sheaf.property.isSheafFor _ (hS X.unop)).isSeparatedFor.ext
    intro Z k hk
    change y.torsor.sheaf.obj.map k.op (g.toIso.hom.hom.hom.app X p) =
      y.torsor.sheaf.obj.map k.op (h.toIso.hom.hom.hom.app X p)
    rw [← g.toIso.hom.hom.hom.naturality_apply, ← h.toIso.hom.hom.hom.naturality_apply]
    obtain ⟨q, hq⟩ := test k hk
    obtain ⟨a, ha⟩ := MulAction.exists_smul_eq
      (((abelianSheafToGrpSheaf ((J.over V).over T)).obj
        (((J.overMapPullback AddCommGrpCat.{w} f).obj A).over T)).obj.obj (op Z))
      q (x.torsor.sheaf.obj.map k.op p)
    change g.toIso.hom.hom.hom.app (op Z) q = h.toIso.hom.hom.hom.app (op Z) q at hq
    rw [← ha, g.toIso.hom.map_smul, h.toIso.hom.map_smul, hq]
  let locallyNonempty (x : Tgt) (W : Over (Over.mk T.hom)) : Sieve W :=
    Sieve.ofObjects (fun Z : {Z : Over (Over.mk T.hom) //
      Nonempty (x.torsor.sheaf.obj.obj (op Z))} => Z.val) W
  have tensor_hom_ext (x y : Tgt) {z : Tgt} {g h : x ⊗ y ⟶ z}
      (test : ∀ (W : Over (Over.mk T.hom)) (p : x.torsor.sheaf.obj.obj (op W))
        (q : y.torsor.sheaf.obj.obj (op W)),
        evT g W (μT x y W p q) = evT h W (μT x y W p q)) : g = h := by
    apply local_hom_ext (fun W => locallyNonempty x W ⊓ locallyNonempty y W)
      (fun W => ((J.over V).over T).intersection_covering (x.torsor.coversTop W)
        (y.torsor.coversTop W))
    rintro W Z k ⟨⟨⟨X, ⟨p⟩⟩, ⟨i⟩⟩, ⟨⟨Y, ⟨q⟩⟩, ⟨j⟩⟩⟩
    exact ⟨μT x y Z (x.torsor.sheaf.obj.map i.op p) (y.torsor.sheaf.obj.map j.op q), test Z _ _⟩
  have nat_left {x y : Src} (g : x ⟶ y) (z : Src) :
      F.map g ▷ F.obj z ≫ (m y z).hom = (m x z).hom ≫ F.map (g ▷ z) := by
    apply tensor_hom_ext (F.obj x) (F.obj z)
    intro W p q
    simp only [← tensorHom_id]
    rw [ev_comp, ev_comp]
    rw [tensorT (F.map g) (𝟙 (F.obj z)) W p q, ev_id]
    rw [m_app y z W ((F.map g).toIso.hom.hom.hom.app (op W) p) q]
    have hmap : overmapSection J f A B δ T y W ((F.map g).toIso.hom.hom.hom.app (op W) p) =
        evS g ((overMapSliceForward f T).obj W) (overmapSection J f A B δ T x W p) := by
      rw [← overmapOfSection_overmapSection J f A B δ T x W p]
      simpa [overmapSection_overmapOfSection, overmapOfSection_overmapSection] using
        congrArg (overmapSection J f A B δ T y W)
          (overmapFunctor_map_app J f A B δ T g W (overmapSection J f A B δ T x W p))
    rw [hmap]
    have hS := (tensorS g (𝟙 z) ((overMapSliceForward f T).obj W)
      (overmapSection J f A B δ T x W p) (overmapSection J f A B δ T z W q)).symm
    rw [show overmapOfSection J f A B δ T (y ⊗ z) W
        (μS y z ((overMapSliceForward f T).obj W)
          (evS g ((overMapSliceForward f T).obj W) (overmapSection J f A B δ T x W p))
          (overmapSection J f A B δ T z W q)) =
      overmapOfSection J f A B δ T (y ⊗ z) W
        (evS (g ⊗ₘ 𝟙 z) ((overMapSliceForward f T).obj W)
          (μS x z ((overMapSliceForward f T).obj W)
            (overmapSection J f A B δ T x W p)
            (overmapSection J f A B δ T z W q))) from congrArg _ hS]
    have hback := (overmapFunctor_map_app J f A B δ T (g ⊗ₘ 𝟙 z) W
      (μS x z ((overMapSliceForward f T).obj W) (overmapSection J f A B δ T x W p)
        (overmapSection J f A B δ T z W q))).symm
    rw [hback]
    rw [← m_app x z W p q]
  have hspecS := (quotientPicardSection_spec (J.over U) A B δ).1 (Over.mk (T.hom ≫ f))
  have hspecT := (quotientPicardSection_spec (J.over V)
    ((J.overMapPullback AddCommGrpCat.{w} f).obj A)
    ((J.overMapPullback AddCommGrpCat.{w} f).obj B) δV).1 T
  obtain ⟨eS, hunitSraw⟩ := hspecS.2.2.2.1
  obtain ⟨eT, hunitTraw⟩ := hspecT.2.2.2.1
  have hassocS (x y z : Src) (W : Over (Over.mk (T.hom ≫ f)))
      (p : x.torsor.sheaf.obj.obj (op W)) (q : y.torsor.sheaf.obj.obj (op W))
      (r : z.torsor.sheaf.obj.obj (op W)) :
      evS (α_ x y z).hom W (μS (x ⊗ y) z W (μS x y W p q) r) =
        μS x (y ⊗ z) W p (μS y z W q r) := by
    simpa only [evS] using hspecS.2.2.2.2.1 x y z W p q r
  have hbraidS (x y : Src) (W : Over (Over.mk (T.hom ≫ f)))
      (p : x.torsor.sheaf.obj.obj (op W)) (q : y.torsor.sheaf.obj.obj (op W)) :
      evS (β_ x y).hom W (μS x y W p q) = μS y x W q p := by
    simpa only [evS] using hspecS.2.2.2.2.2.1 x y W p q
  have hassocT (x y z : Tgt) (W : Over (Over.mk T.hom))
      (p : x.torsor.sheaf.obj.obj (op W)) (q : y.torsor.sheaf.obj.obj (op W))
      (r : z.torsor.sheaf.obj.obj (op W)) :
      evT (α_ x y z).hom W (μT (x ⊗ y) z W (μT x y W p q) r) =
        μT x (y ⊗ z) W p (μT y z W q r) := by
    simpa only [evT] using hspecT.2.2.2.2.1 x y z W p q r
  have hbraidT (x y : Tgt) (W : Over (Over.mk T.hom))
      (p : x.torsor.sheaf.obj.obj (op W)) (q : y.torsor.sheaf.obj.obj (op W)) :
      evT (β_ x y).hom W (μT x y W p q) = μT y x W q p := by
    simpa only [evT] using hspecT.2.2.2.2.2.1 x y W p q
  let zT (W : Over (Over.mk T.hom)) : (𝟙_ Tgt).torsor.sheaf.obj.obj (op W) :=
    eT.iso.hom.hom.hom.app (op W)
      (abelianSheafToGrpSheafObjEquiv (((J.overMapPullback AddCommGrpCat.{w} f).obj A).over T)
        (op W) (Multiplicative.ofAdd 0))
  let zS (W : Over (Over.mk (T.hom ≫ f))) : (𝟙_ Src).torsor.sheaf.obj.obj (op W) :=
    eS.iso.hom.hom.hom.app (op W)
      (abelianSheafToGrpSheafObjEquiv (A.over (Over.mk (T.hom ≫ f))) (op W)
        (Multiplicative.ofAdd 0))
  have hunitS_left (x : Src) (W : Over (Over.mk (T.hom ≫ f)))
      (p : x.torsor.sheaf.obj.obj (op W)) :
      evS (λ_ x).hom W (μS (𝟙_ Src) x W (zS W) p) = p := by
    have h := (hunitSraw x W p).1
    simpa only [evS, zS] using h
  have hunitS_right (x : Src) (W : Over (Over.mk (T.hom ≫ f)))
      (p : x.torsor.sheaf.obj.obj (op W)) :
      evS (ρ_ x).hom W (μS x (𝟙_ Src) W p (zS W)) = p := by
    have h := (hunitSraw x W p).2
    simpa only [evS, zS] using h
  have hunitT_left (x : Tgt) (W : Over (Over.mk T.hom))
      (p : x.torsor.sheaf.obj.obj (op W)) :
      evT (λ_ x).hom W (μT (𝟙_ Tgt) x W (zT W) p) = p := by
    have h := (hunitTraw x W p).1
    simpa only [evT, zT] using h
  have hunitT_right (x : Tgt) (W : Over (Over.mk T.hom))
      (p : x.torsor.sheaf.obj.obj (op W)) :
      evT (ρ_ x).hom W (μT x (𝟙_ Tgt) W p (zT W)) = p := by
    have h := (hunitTraw x W p).2
    simpa only [evT, zT] using h
  let eFS := overmapTrivialization J f A B δ T (𝟙_ Src) eS
  have epsCompat : ∀ (W : Over (Over.mk T.hom)) (p : (𝟙_ Tgt).torsor.sheaf.obj.obj (op W)),
      (F.obj (𝟙_ Src)).toB W
          ((eT.iso.symm ≪≫ eFS.iso).hom.hom.hom.app (op W) p) =
        (𝟙_ Tgt).toB W p := by
    intro W p
    let q := eT.iso.inv.hom.hom.app (op W) p
    have hq : eT.iso.hom.hom.hom.app (op W) q = p := by
      have h := Iso.torsor_hom_inv_id_apply (e := eT.iso.symm) p
      simpa only [q, Iso.symm_hom, Iso.symm_inv] using h
    have hcomp : (eT.iso.symm ≪≫ eFS.iso).hom.hom.hom.app (op W) p =
        eFS.iso.hom.hom.hom.app (op W) q := by
      rw [← hq]
      change eFS.iso.hom.hom.hom.app (op W)
          (eT.iso.inv.hom.hom.app (op W) (eT.iso.hom.hom.hom.app (op W) q)) = _
      rw [Iso.torsor_hom_inv_id_apply]
    obtain ⟨c, hc⟩ :=
      (abelianSheafToGrpSheafObjEquiv (((J.overMapPullback AddCommGrpCat.{w} f).obj A).over T)
        (op W)).surjective q
    have hq' : q = abelianSheafToGrpSheafObjEquiv
        (((J.overMapPullback AddCommGrpCat.{w} f).obj A).over T) (op W)
        (Multiplicative.ofAdd c) := hc.symm
    rw [hcomp, hq']
    rw [eFS.toB_eq W c, ← hq, hq', eT.toB_eq W c]
  let epsHom : (𝟙_ Tgt) ⟶ F.obj (𝟙_ Src) :=
    { toIso := eT.iso.symm ≪≫ eFS.iso
      compatible := epsCompat }
  let epsIso : (𝟙_ Tgt) ≅ F.obj (𝟙_ Src) := asIso epsHom
  have eps_zero (W : Over (Over.mk T.hom)) :
      evT epsIso.hom W (zT W) =
        overmapOfSection J f A B δ T (𝟙_ Src) W
          (zS ((overMapSliceForward f T).obj W)) := by
    change eFS.iso.hom.hom.hom.app (op W)
        (eT.iso.inv.hom.hom.app (op W) (zT W)) = _
    have hz : eT.iso.inv.hom.hom.app (op W) (zT W) =
        abelianSheafToGrpSheafObjEquiv (((J.overMapPullback AddCommGrpCat.{w} f).obj A).over T)
          (op W) (Multiplicative.ofAdd 0) := by
      dsimp only [zT]
      exact Iso.torsor_hom_inv_id_apply (e := eT.iso) _
    rw [hz]
    exact overmapTrivialization_iso_hom_apply J f A B δ T (𝟙_ Src) eS W 0
  have fmap_app (x y : Src) (g : x ⟶ y) (W : Over (Over.mk T.hom))
      (p : (F.obj x).torsor.sheaf.obj.obj (op W)) :
      evT (F.map g) W p =
        overmapOfSection J f A B δ T y W
          (evS g ((overMapSliceForward f T).obj W) (overmapSection J f A B δ T x W p)) := by
    calc evT (F.map g) W p
        = evT (F.map g) W
            (overmapOfSection J f A B δ T x W (overmapSection J f A B δ T x W p)) := by
            rw [overmapOfSection_overmapSection]
      _ = overmapOfSection J f A B δ T y W
            (evS g ((overMapSliceForward f T).obj W) (overmapSection J f A B δ T x W p)) :=
          overmapFunctor_map_app J f A B δ T g W (overmapSection J f A B δ T x W p)
  have fmap_section (x y : Src) (g : x ⟶ y) (W : Over (Over.mk T.hom))
      (q : (F.obj x).torsor.sheaf.obj.obj (op W)) :
      overmapSection J f A B δ T y W (evT (F.map g) W q) =
        evS g ((overMapSliceForward f T).obj W) (overmapSection J f A B δ T x W q) := by
    rw [fmap_app x y g W q, overmapSection_overmapOfSection]
  have evS_id {x : Src} (W : Over (Over.mk (T.hom ≫ f)))
      (p : x.torsor.sheaf.obj.obj (op W)) : evS (𝟙 x) W p = p := rfl
  have evT_map_smul {x y : Tgt} (g : x ⟶ y) (W : Over (Over.mk T.hom))
      (a : ((abelianSheafToGrpSheaf ((J.over V).over T)).obj
        (((J.overMapPullback AddCommGrpCat.{w} f).obj A).over T)).obj.obj (op W))
      (p : x.torsor.sheaf.obj.obj (op W)) :
      evT g W (a • p) = a • evT g W p :=
    g.toIso.hom.map_smul (op W) a p
  have nat_right {x y : Src} (z : Src) (g : x ⟶ y) :
      F.obj z ◁ F.map g ≫ (m z y).hom = (m z x).hom ≫ F.map (z ◁ g) := by
    apply tensor_hom_ext (F.obj z) (F.obj x)
    intro W p q
    rw [ev_comp, ev_comp]
    rw [show F.obj z ◁ F.map g = tensorHom (𝟙 (F.obj z)) (F.map g) from
      (id_tensorHom (F.obj z) (F.map g)).symm]
    rw [tensorT (𝟙 (F.obj z)) (F.map g) W p q, ev_id]
    rw [m_app z y W p ((F.map g).toIso.hom.hom.hom.app (op W) q)]
    rw [fmap_section x y g W q]
    rw [show overmapSection J f A B δ T z W p =
      evS (𝟙 z) ((overMapSliceForward f T).obj W)
        (overmapSection J f A B δ T z W p) from (evS_id _ _).symm]
    rw [← tensorS (𝟙 z) g ((overMapSliceForward f T).obj W)
      (overmapSection J f A B δ T z W p) (overmapSection J f A B δ T x W q)]
    have hback := fmap_app (z ⊗ x) (z ⊗ y) (𝟙 z ⊗ₘ g) W
      (overmapOfSection J f A B δ T (z ⊗ x) W
        (μS z x ((overMapSliceForward f T).obj W)
          (overmapSection J f A B δ T z W p)
          (overmapSection J f A B δ T x W q)))
    rw [overmapSection_overmapOfSection] at hback
    rw [← hback]
    rw [m_app z x W p q]
    rw [show (𝟙 z ⊗ₘ g) = (z ◁ g) from (id_tensorHom z g)]
  have tensor3_hom_ext (x y z : Tgt) {w : Tgt} {g h : (x ⊗ y) ⊗ z ⟶ w}
      (test : ∀ (W : Over (Over.mk T.hom)) (p : x.torsor.sheaf.obj.obj (op W))
        (q : y.torsor.sheaf.obj.obj (op W)) (r : z.torsor.sheaf.obj.obj (op W)),
        evT g W (μT (x ⊗ y) z W (μT x y W p q) r) =
        evT h W (μT (x ⊗ y) z W (μT x y W p q) r)) : g = h := by
    apply local_hom_ext
      (fun W => locallyNonempty x W ⊓ (locallyNonempty y W ⊓ locallyNonempty z W))
      (fun W => ((J.over V).over T).intersection_covering (x.torsor.coversTop W)
        (((J.over V).over T).intersection_covering (y.torsor.coversTop W)
          (z.torsor.coversTop W)))
    rintro W Z k ⟨⟨⟨X1, ⟨p⟩⟩, ⟨i⟩⟩, ⟨⟨⟨X2, ⟨q⟩⟩, ⟨j⟩⟩, ⟨⟨X3, ⟨r⟩⟩, ⟨l⟩⟩⟩⟩
    exact ⟨μT (x ⊗ y) z Z
      (μT x y Z (x.torsor.sheaf.obj.map i.op p) (y.torsor.sheaf.obj.map j.op q))
      (z.torsor.sheaf.obj.map l.op r), test Z _ _ _⟩
  have assoc (x y z : Src) :
      (m x y).hom ▷ F.obj z ≫ (m (x ⊗ y) z).hom ≫ F.map (α_ x y z).hom =
        (α_ (F.obj x) (F.obj y) (F.obj z)).hom ≫ F.obj x ◁ (m y z).hom ≫
          (m x (y ⊗ z)).hom := by
    apply tensor3_hom_ext (F.obj x) (F.obj y) (F.obj z)
    intro W p q r
    simp only [ev_comp]
    rw [show (m x y).hom ▷ F.obj z = tensorHom (m x y).hom (𝟙 (F.obj z)) from
      (tensorHom_id (m x y).hom (F.obj z)).symm]
    rw [tensorT (m x y).hom (𝟙 (F.obj z)) W (μT (F.obj x) (F.obj y) W p q) r, ev_id]
    rw [m_app x y W p q]
    rw [m_app (x ⊗ y) z W
      (overmapOfSection J f A B δ T (x ⊗ y) W
        (μS x y ((overMapSliceForward f T).obj W)
          (overmapSection J f A B δ T x W p) (overmapSection J f A B δ T y W q))) r]
    rw [overmapSection_overmapOfSection]
    rw [fmap_app ((x ⊗ y) ⊗ z) (x ⊗ (y ⊗ z)) (α_ x y z).hom W]
    rw [overmapSection_overmapOfSection]
    rw [hassocS x y z ((overMapSliceForward f T).obj W)
      (overmapSection J f A B δ T x W p)
      (overmapSection J f A B δ T y W q)
      (overmapSection J f A B δ T z W r)]
    rw [hassocT (F.obj x) (F.obj y) (F.obj z) W p q r]
    rw [show F.obj x ◁ (m y z).hom = tensorHom (𝟙 (F.obj x)) (m y z).hom from
      (id_tensorHom (F.obj x) (m y z).hom).symm]
    rw [tensorT (𝟙 (F.obj x)) (m y z).hom W p (μT (F.obj y) (F.obj z) W q r), ev_id]
    rw [m_app y z W q r]
    rw [m_app x (y ⊗ z) W p
      (overmapOfSection J f A B δ T (y ⊗ z) W
        (μS y z ((overMapSliceForward f T).obj W)
          (overmapSection J f A B δ T y W q) (overmapSection J f A B δ T z W r)))]
    rw [overmapSection_overmapOfSection]
  have unit_tensor_ext {x : Src} {y : Tgt} {g h : (𝟙_ Tgt) ⊗ F.obj x ⟶ y}
      (test : ∀ (W : Over (Over.mk T.hom)) (q : (F.obj x).torsor.sheaf.obj.obj (op W)),
        evT g W (μT (𝟙_ Tgt) (F.obj x) W (zT W) q) =
        evT h W (μT (𝟙_ Tgt) (F.obj x) W (zT W) q)) : g = h := by
    apply tensor_hom_ext (𝟙_ Tgt) (F.obj x)
    intro W p q
    obtain ⟨a, ha⟩ := MulAction.exists_smul_eq
      (((abelianSheafToGrpSheaf ((J.over V).over T)).obj
        (((J.overMapPullback AddCommGrpCat.{w} f).obj A).over T)).obj.obj (op W)) (zT W) p
    obtain ⟨c, rfl⟩ :=
      (abelianSheafToGrpSheafObjEquiv (((J.overMapPullback AddCommGrpCat.{w} f).obj A).over T)
        (op W)).surjective a
    let c0 := Multiplicative.toAdd c
    have hc0 : Multiplicative.ofAdd c0 = c := ofAdd_toAdd c
    have hμ : μT (𝟙_ Tgt) (F.obj x) W
          (abelianSheafToGrpSheafObjEquiv (((J.overMapPullback AddCommGrpCat.{w} f).obj A).over T)
            (op W) c • zT W) q =
        abelianSheafToGrpSheafObjEquiv (((J.overMapPullback AddCommGrpCat.{w} f).obj A).over T)
          (op W) c • μT (𝟙_ Tgt) (F.obj x) W (zT W) q := by
      have h := (hspecT.2.1 (𝟙_ Tgt) (F.obj x) W c0 (zT W) q).1
      simpa only [μT, hc0] using h
    rw [← ha, hμ, evT_map_smul, evT_map_smul, test W q]
  have left_unit (x : Src) :
      (λ_ (F.obj x)).hom = epsIso.hom ▷ F.obj x ≫ (m (𝟙_ Src) x).hom ≫
        F.map (λ_ x).hom := by
    apply unit_tensor_ext (x := x)
    intro W q
    simp only [ev_comp]
    rw [show epsIso.hom ▷ F.obj x = tensorHom epsIso.hom (𝟙 (F.obj x)) from
      (tensorHom_id epsIso.hom (F.obj x)).symm]
    rw [tensorT epsIso.hom (𝟙 (F.obj x)) W (zT W) q, ev_id]
    rw [eps_zero W]
    rw [m_app (𝟙_ Src) x W
      (overmapOfSection J f A B δ T (𝟙_ Src) W
        (zS ((overMapSliceForward f T).obj W))) q]
    rw [overmapSection_overmapOfSection]
    rw [fmap_app (𝟙_ Src ⊗ x) x (λ_ x).hom W]
    rw [overmapSection_overmapOfSection]
    rw [hunitS_left x ((overMapSliceForward f T).obj W)
      (overmapSection J f A B δ T x W q)]
    rw [overmapOfSection_overmapSection]
    exact hunitT_left (F.obj x) W q
  have unit_tensor_right_ext {x : Src} {y : Tgt} {g h : F.obj x ⊗ 𝟙_ Tgt ⟶ y}
      (test : ∀ (W : Over (Over.mk T.hom)) (q : (F.obj x).torsor.sheaf.obj.obj (op W)),
        evT g W (μT (F.obj x) (𝟙_ Tgt) W q (zT W)) =
        evT h W (μT (F.obj x) (𝟙_ Tgt) W q (zT W))) : g = h := by
    apply tensor_hom_ext (F.obj x) (𝟙_ Tgt)
    intro W q p
    obtain ⟨a, ha⟩ := MulAction.exists_smul_eq
      (((abelianSheafToGrpSheaf ((J.over V).over T)).obj
        (((J.overMapPullback AddCommGrpCat.{w} f).obj A).over T)).obj.obj (op W)) (zT W) p
    obtain ⟨c, rfl⟩ :=
      (abelianSheafToGrpSheafObjEquiv (((J.overMapPullback AddCommGrpCat.{w} f).obj A).over T)
        (op W)).surjective a
    let c0 := Multiplicative.toAdd c
    have hc0 : Multiplicative.ofAdd c0 = c := ofAdd_toAdd c
    have hμ : μT (F.obj x) (𝟙_ Tgt) W q
          (abelianSheafToGrpSheafObjEquiv (((J.overMapPullback AddCommGrpCat.{w} f).obj A).over T)
            (op W) c • zT W) =
        abelianSheafToGrpSheafObjEquiv (((J.overMapPullback AddCommGrpCat.{w} f).obj A).over T)
          (op W) c • μT (F.obj x) (𝟙_ Tgt) W q (zT W) := by
      have h := (hspecT.2.1 (F.obj x) (𝟙_ Tgt) W c0 q (zT W)).2
      simpa only [μT, hc0] using h
    rw [← ha, hμ, evT_map_smul, evT_map_smul, test W q]
  have right_unit (x : Src) :
      (ρ_ (F.obj x)).hom = F.obj x ◁ epsIso.hom ≫ (m x (𝟙_ Src)).hom ≫
        F.map (ρ_ x).hom := by
    apply unit_tensor_right_ext (x := x)
    intro W q
    simp only [ev_comp]
    rw [show F.obj x ◁ epsIso.hom = tensorHom (𝟙 (F.obj x)) epsIso.hom from
      (id_tensorHom (F.obj x) epsIso.hom).symm]
    rw [tensorT (𝟙 (F.obj x)) epsIso.hom W q (zT W), ev_id]
    rw [eps_zero W]
    rw [m_app x (𝟙_ Src) W q
      (overmapOfSection J f A B δ T (𝟙_ Src) W
        (zS ((overMapSliceForward f T).obj W)))]
    rw [overmapSection_overmapOfSection]
    rw [fmap_app (x ⊗ 𝟙_ Src) x (ρ_ x).hom W]
    rw [overmapSection_overmapOfSection]
    rw [hunitS_right x ((overMapSliceForward f T).obj W)
      (overmapSection J f A B δ T x W q)]
    rw [overmapOfSection_overmapSection]
    exact hunitT_right (F.obj x) W q
  have braided (x y : Src) :
      (m x y).hom ≫ F.map (β_ x y).hom =
        (β_ (F.obj x) (F.obj y)).hom ≫ (m y x).hom := by
    apply tensor_hom_ext (F.obj x) (F.obj y)
    intro W p q
    rw [ev_comp, ev_comp]
    rw [m_app x y W p q]
    rw [fmap_app (x ⊗ y) (y ⊗ x) (β_ x y).hom W]
    rw [overmapSection_overmapOfSection]
    rw [hbraidS x y ((overMapSliceForward f T).obj W)
      (overmapSection J f A B δ T x W p)
      (overmapSection J f A B δ T y W q)]
    rw [hbraidT (F.obj x) (F.obj y) W p q]
    rw [m_app y x W q p]
  let core : F.CoreMonoidal :=
    { εIso := epsIso
      μIso := m
      μIso_hom_natural_left := fun g z => nat_left g z
      μIso_hom_natural_right := fun z g => nat_right z g
      associativity := fun x y z => assoc x y z
      left_unitality := fun x => left_unit x
      right_unitality := fun x => right_unit x }
  letI : MonoidalCategory
      ↑(((Over.map f).op.toPseudofunctor.comp
        (abelianQuotientStack (J.over U) A B δ)).obj ⟨op T⟩) :=
    (PicardStackDiagram.ofArrow (J.over U) (Arrow.mk δ)).monoidal
      ((Over.map f).op.toPseudofunctor.obj ⟨op T⟩)
  letI : MonoidalCategory
      ↑((abelianQuotientStack (J.over V) ((J.overMapPullback AddCommGrpCat.{w} f).obj A)
        ((J.overMapPullback AddCommGrpCat.{w} f).obj B)
        ((J.overMapPullback AddCommGrpCat.{w} f).map δ)).obj ⟨op T⟩) :=
    (PicardStackDiagram.ofArrow (J.over V)
      ((J.overMapPullback AddCommGrpCat.{w} f).mapArrow.obj (Arrow.mk δ))).monoidal ⟨op T⟩
  letI : SymmetricCategory
      ↑(((Over.map f).op.toPseudofunctor.comp
        (abelianQuotientStack (J.over U) A B δ)).obj ⟨op T⟩) :=
    (PicardStackDiagram.ofArrow (J.over U) (Arrow.mk δ)).symmetric
      ((Over.map f).op.toPseudofunctor.obj ⟨op T⟩)
  letI : SymmetricCategory
      ↑((abelianQuotientStack (J.over V) ((J.overMapPullback AddCommGrpCat.{w} f).obj A)
        ((J.overMapPullback AddCommGrpCat.{w} f).obj B)
        ((J.overMapPullback AddCommGrpCat.{w} f).map δ)).obj ⟨op T⟩) :=
    (PicardStackDiagram.ofArrow (J.over V)
      ((J.overMapPullback AddCommGrpCat.{w} f).mapArrow.obj (Arrow.mk δ))).symmetric ⟨op T⟩
  letI : BraidedCategory
      ↑(((Over.map f).op.toPseudofunctor.comp
        (abelianQuotientStack (J.over U) A B δ)).obj ⟨op T⟩) :=
    (inferInstance : SymmetricCategory
      ↑(((Over.map f).op.toPseudofunctor.comp
        (abelianQuotientStack (J.over U) A B δ)).obj ⟨op T⟩)).toBraidedCategory
  letI : BraidedCategory
      ↑((abelianQuotientStack (J.over V) ((J.overMapPullback AddCommGrpCat.{w} f).obj A)
        ((J.overMapPullback AddCommGrpCat.{w} f).obj B)
        ((J.overMapPullback AddCommGrpCat.{w} f).map δ)).obj ⟨op T⟩) :=
    (inferInstance : SymmetricCategory
      ↑((abelianQuotientStack (J.over V) ((J.overMapPullback AddCommGrpCat.{w} f).obj A)
        ((J.overMapPullback AddCommGrpCat.{w} f).obj B)
        ((J.overMapPullback AddCommGrpCat.{w} f).map δ)).obj ⟨op T⟩)).toBraidedCategory
  letI : MonoidalCategory (sliceQuotientObjects (J.over U) A B δ (Over.mk (T.hom ≫ f))) :=
    (PicardStackDiagram.ofArrow (J.over U) (Arrow.mk δ)).monoidal
      ((Over.map f).op.toPseudofunctor.obj ⟨op T⟩)
  letI : MonoidalCategory (sliceQuotientObjects (J.over V)
      ((J.overMapPullback AddCommGrpCat.{w} f).obj A)
      ((J.overMapPullback AddCommGrpCat.{w} f).obj B)
      ((J.overMapPullback AddCommGrpCat.{w} f).map δ) T) :=
    (PicardStackDiagram.ofArrow (J.over V)
      ((J.overMapPullback AddCommGrpCat.{w} f).mapArrow.obj (Arrow.mk δ))).monoidal ⟨op T⟩
  letI : SymmetricCategory (sliceQuotientObjects (J.over U) A B δ (Over.mk (T.hom ≫ f))) :=
    (PicardStackDiagram.ofArrow (J.over U) (Arrow.mk δ)).symmetric
      ((Over.map f).op.toPseudofunctor.obj ⟨op T⟩)
  letI : SymmetricCategory (sliceQuotientObjects (J.over V)
      ((J.overMapPullback AddCommGrpCat.{w} f).obj A)
      ((J.overMapPullback AddCommGrpCat.{w} f).obj B)
      ((J.overMapPullback AddCommGrpCat.{w} f).map δ) T) :=
    (PicardStackDiagram.ofArrow (J.over V)
      ((J.overMapPullback AddCommGrpCat.{w} f).mapArrow.obj (Arrow.mk δ))).symmetric ⟨op T⟩
  letI : BraidedCategory (sliceQuotientObjects (J.over U) A B δ (Over.mk (T.hom ≫ f))) :=
    (inferInstance : SymmetricCategory
      (sliceQuotientObjects (J.over U) A B δ (Over.mk (T.hom ≫ f)))).toBraidedCategory
  letI : BraidedCategory (sliceQuotientObjects (J.over V)
      ((J.overMapPullback AddCommGrpCat.{w} f).obj A)
      ((J.overMapPullback AddCommGrpCat.{w} f).obj B)
      ((J.overMapPullback AddCommGrpCat.{w} f).map δ) T) :=
    (inferInstance : SymmetricCategory
      (sliceQuotientObjects (J.over V)
        ((J.overMapPullback AddCommGrpCat.{w} f).obj A)
        ((J.overMapPullback AddCommGrpCat.{w} f).obj B)
        ((J.overMapPullback AddCommGrpCat.{w} f).map δ) T)).toBraidedCategory
  refine ⟨{ toMonoidal := core.toMonoidal, braided := fun x y => braided x y }, ?_⟩
  intro x y W p q
  exact overmapTensorator_spec J f A B δ T x y W p q

/-- At each object `T` over `V`, the fibre functor of the quotient stack
overmap restriction is braided monoidal for the chosen quotient Picard
structures. The chosen braided structure is on the fibre functor of the
overmap restriction transformation itself, and every braided structure on
`overmapFunctor` at `T` heterogeneously equal to it satisfies the tensorator
generator formula of `quotientPicard_overmapBraided_fwd`. -/
theorem quotientPicard_overmapBraided (T : Over V) :
    letI : MonoidalCategory
        (((Over.map f).op.toPseudofunctor.comp
          (abelianQuotientStack (J.over U) A B δ)).obj ⟨op T⟩) :=
      (PicardStackDiagram.ofArrow (J.over U) (Arrow.mk δ)).monoidal
        ((Over.map f).op.toPseudofunctor.obj ⟨op T⟩)
    letI : MonoidalCategory
        ((abelianQuotientStack (J.over V) ((J.overMapPullback AddCommGrpCat.{w} f).obj A)
          ((J.overMapPullback AddCommGrpCat.{w} f).obj B)
          ((J.overMapPullback AddCommGrpCat.{w} f).map δ)).obj ⟨op T⟩) :=
      (PicardStackDiagram.ofArrow (J.over V)
        ((J.overMapPullback AddCommGrpCat.{w} f).mapArrow.obj (Arrow.mk δ))).monoidal ⟨op T⟩
    letI : SymmetricCategory
        (((Over.map f).op.toPseudofunctor.comp
          (abelianQuotientStack (J.over U) A B δ)).obj ⟨op T⟩) :=
      (PicardStackDiagram.ofArrow (J.over U) (Arrow.mk δ)).symmetric
        ((Over.map f).op.toPseudofunctor.obj ⟨op T⟩)
    letI : SymmetricCategory
        ((abelianQuotientStack (J.over V) ((J.overMapPullback AddCommGrpCat.{w} f).obj A)
          ((J.overMapPullback AddCommGrpCat.{w} f).obj B)
          ((J.overMapPullback AddCommGrpCat.{w} f).map δ)).obj ⟨op T⟩) :=
      (PicardStackDiagram.ofArrow (J.over V)
        ((J.overMapPullback AddCommGrpCat.{w} f).mapArrow.obj (Arrow.mk δ))).symmetric ⟨op T⟩
    letI : MonoidalCategory (sliceQuotientObjects (J.over U) A B δ (Over.mk (T.hom ≫ f))) :=
      (PicardStackDiagram.ofArrow (J.over U) (Arrow.mk δ)).monoidal
        ((Over.map f).op.toPseudofunctor.obj ⟨op T⟩)
    letI : MonoidalCategory (sliceQuotientObjects (J.over V)
        ((J.overMapPullback AddCommGrpCat.{w} f).obj A)
        ((J.overMapPullback AddCommGrpCat.{w} f).obj B)
        ((J.overMapPullback AddCommGrpCat.{w} f).map δ) T) :=
      (PicardStackDiagram.ofArrow (J.over V)
        ((J.overMapPullback AddCommGrpCat.{w} f).mapArrow.obj (Arrow.mk δ))).monoidal ⟨op T⟩
    letI : SymmetricCategory (sliceQuotientObjects (J.over U) A B δ (Over.mk (T.hom ≫ f))) :=
      (PicardStackDiagram.ofArrow (J.over U) (Arrow.mk δ)).symmetric
        ((Over.map f).op.toPseudofunctor.obj ⟨op T⟩)
    letI : SymmetricCategory (sliceQuotientObjects (J.over V)
        ((J.overMapPullback AddCommGrpCat.{w} f).obj A)
        ((J.overMapPullback AddCommGrpCat.{w} f).obj B)
        ((J.overMapPullback AddCommGrpCat.{w} f).map δ) T) :=
      (PicardStackDiagram.ofArrow (J.over V)
        ((J.overMapPullback AddCommGrpCat.{w} f).mapArrow.obj (Arrow.mk δ))).symmetric ⟨op T⟩
    letI : BraidedCategory (sliceQuotientObjects (J.over U) A B δ (Over.mk (T.hom ≫ f))) :=
      (inferInstance : SymmetricCategory
        (sliceQuotientObjects (J.over U) A B δ (Over.mk (T.hom ≫ f)))).toBraidedCategory
    letI : BraidedCategory (sliceQuotientObjects (J.over V)
        ((J.overMapPullback AddCommGrpCat.{w} f).obj A)
        ((J.overMapPullback AddCommGrpCat.{w} f).obj B)
        ((J.overMapPullback AddCommGrpCat.{w} f).map δ) T) :=
      (inferInstance : SymmetricCategory
        (sliceQuotientObjects (J.over V)
          ((J.overMapPullback AddCommGrpCat.{w} f).obj A)
          ((J.overMapPullback AddCommGrpCat.{w} f).obj B)
          ((J.overMapPullback AddCommGrpCat.{w} f).map δ) T)).toBraidedCategory
    ∃ b : ((abelianQuotientStackOverMapRestriction J f A B δ).app
        ⟨op T⟩).toFunctor.Braided,
      ∀ Bf : (overmapFunctor J f A B δ T).Braided, HEq b Bf →
      ∀ (x y : sliceQuotientObjects (J.over U) A B δ (Over.mk (T.hom ≫ f)))
          (W : Over (Over.mk T.hom))
          (p : x.torsor.sheaf.obj.obj (op ((overMapSliceForward f T).obj W)))
          (q : y.torsor.sheaf.obj.obj (op ((overMapSliceForward f T).obj W))),
        (@CategoryTheory.Functor.LaxMonoidal.μ _ _ _ _ _ _ _ Bf.toMonoidal.toLaxMonoidal
          x y).toIso.hom.hom.hom.app (op W)
            (quotientPicardSection (J.over V) ((J.overMapPullback AddCommGrpCat.{w} f).obj A)
              ((J.overMapPullback AddCommGrpCat.{w} f).obj B)
              ((J.overMapPullback AddCommGrpCat.{w} f).map δ) T
              ((overmapFunctor J f A B δ T).obj x)
              ((overmapFunctor J f A B δ T).obj y) W
              (overmapOfSection J f A B δ T x W p)
              (overmapOfSection J f A B δ T y W q)) =
          overmapOfSection J f A B δ T (x ⊗ y) W
            (quotientPicardSection (J.over U) A B δ (Over.mk (T.hom ≫ f)) x y
              ((overMapSliceForward f T).obj W) p q) := by
  rw [abelianQuotientStackOverMapRestriction_app_toFunctor J f A B δ T]
  obtain ⟨b, hb⟩ := quotientPicard_overmapBraided_fwd J f A B δ T
  refine ⟨b, ?_⟩
  intro Bf he
  obtain rfl := eq_of_heq he
  exact hb

/-- The braided structure on the fibre functor at `T` of the quotient stack
overmap restriction selected by `quotientPicard_overmapBraided`. -/
noncomputable def quotientPicard_overmapBraidedSel (T : Over V) :
    letI : MonoidalCategory
        (((Over.map f).op.toPseudofunctor.comp
          (abelianQuotientStack (J.over U) A B δ)).obj ⟨op T⟩) :=
      (PicardStackDiagram.ofArrow (J.over U) (Arrow.mk δ)).monoidal
        ((Over.map f).op.toPseudofunctor.obj ⟨op T⟩)
    letI : MonoidalCategory
        ((abelianQuotientStack (J.over V) ((J.overMapPullback AddCommGrpCat.{w} f).obj A)
          ((J.overMapPullback AddCommGrpCat.{w} f).obj B)
          ((J.overMapPullback AddCommGrpCat.{w} f).map δ)).obj ⟨op T⟩) :=
      (PicardStackDiagram.ofArrow (J.over V)
        ((J.overMapPullback AddCommGrpCat.{w} f).mapArrow.obj (Arrow.mk δ))).monoidal ⟨op T⟩
    letI : SymmetricCategory
        (((Over.map f).op.toPseudofunctor.comp
          (abelianQuotientStack (J.over U) A B δ)).obj ⟨op T⟩) :=
      (PicardStackDiagram.ofArrow (J.over U) (Arrow.mk δ)).symmetric
        ((Over.map f).op.toPseudofunctor.obj ⟨op T⟩)
    letI : SymmetricCategory
        ((abelianQuotientStack (J.over V) ((J.overMapPullback AddCommGrpCat.{w} f).obj A)
          ((J.overMapPullback AddCommGrpCat.{w} f).obj B)
          ((J.overMapPullback AddCommGrpCat.{w} f).map δ)).obj ⟨op T⟩) :=
      (PicardStackDiagram.ofArrow (J.over V)
        ((J.overMapPullback AddCommGrpCat.{w} f).mapArrow.obj (Arrow.mk δ))).symmetric ⟨op T⟩
    ((abelianQuotientStackOverMapRestriction J f A B δ).app
        ⟨op T⟩).toFunctor.Braided :=
  Classical.choose (quotientPicard_overmapBraided J f A B δ T)

/-- The selected overmap braided structure is the one chosen from
`quotientPicard_overmapBraided`. -/
theorem quotientPicard_overmapBraidedSel_eq (T : Over V) :
    quotientPicard_overmapBraidedSel J f A B δ T =
      Classical.choose (quotientPicard_overmapBraided J f A B δ T) := by
  rfl

/-- Every braided structure on `overmapFunctor` at `T` heterogeneously equal
to the selected overmap braided structure satisfies the tensorator generator
formula. -/
theorem quotientPicard_overmapBraidedSel_spec (T : Over V) :
    letI : MonoidalCategory
        (((Over.map f).op.toPseudofunctor.comp
          (abelianQuotientStack (J.over U) A B δ)).obj ⟨op T⟩) :=
      (PicardStackDiagram.ofArrow (J.over U) (Arrow.mk δ)).monoidal
        ((Over.map f).op.toPseudofunctor.obj ⟨op T⟩)
    letI : MonoidalCategory
        ((abelianQuotientStack (J.over V) ((J.overMapPullback AddCommGrpCat.{w} f).obj A)
          ((J.overMapPullback AddCommGrpCat.{w} f).obj B)
          ((J.overMapPullback AddCommGrpCat.{w} f).map δ)).obj ⟨op T⟩) :=
      (PicardStackDiagram.ofArrow (J.over V)
        ((J.overMapPullback AddCommGrpCat.{w} f).mapArrow.obj (Arrow.mk δ))).monoidal ⟨op T⟩
    letI : SymmetricCategory
        (((Over.map f).op.toPseudofunctor.comp
          (abelianQuotientStack (J.over U) A B δ)).obj ⟨op T⟩) :=
      (PicardStackDiagram.ofArrow (J.over U) (Arrow.mk δ)).symmetric
        ((Over.map f).op.toPseudofunctor.obj ⟨op T⟩)
    letI : SymmetricCategory
        ((abelianQuotientStack (J.over V) ((J.overMapPullback AddCommGrpCat.{w} f).obj A)
          ((J.overMapPullback AddCommGrpCat.{w} f).obj B)
          ((J.overMapPullback AddCommGrpCat.{w} f).map δ)).obj ⟨op T⟩) :=
      (PicardStackDiagram.ofArrow (J.over V)
        ((J.overMapPullback AddCommGrpCat.{w} f).mapArrow.obj (Arrow.mk δ))).symmetric ⟨op T⟩
    letI : MonoidalCategory (sliceQuotientObjects (J.over U) A B δ (Over.mk (T.hom ≫ f))) :=
      (PicardStackDiagram.ofArrow (J.over U) (Arrow.mk δ)).monoidal
        ((Over.map f).op.toPseudofunctor.obj ⟨op T⟩)
    letI : MonoidalCategory (sliceQuotientObjects (J.over V)
        ((J.overMapPullback AddCommGrpCat.{w} f).obj A)
        ((J.overMapPullback AddCommGrpCat.{w} f).obj B)
        ((J.overMapPullback AddCommGrpCat.{w} f).map δ) T) :=
      (PicardStackDiagram.ofArrow (J.over V)
        ((J.overMapPullback AddCommGrpCat.{w} f).mapArrow.obj (Arrow.mk δ))).monoidal ⟨op T⟩
    letI : SymmetricCategory (sliceQuotientObjects (J.over U) A B δ (Over.mk (T.hom ≫ f))) :=
      (PicardStackDiagram.ofArrow (J.over U) (Arrow.mk δ)).symmetric
        ((Over.map f).op.toPseudofunctor.obj ⟨op T⟩)
    letI : SymmetricCategory (sliceQuotientObjects (J.over V)
        ((J.overMapPullback AddCommGrpCat.{w} f).obj A)
        ((J.overMapPullback AddCommGrpCat.{w} f).obj B)
        ((J.overMapPullback AddCommGrpCat.{w} f).map δ) T) :=
      (PicardStackDiagram.ofArrow (J.over V)
        ((J.overMapPullback AddCommGrpCat.{w} f).mapArrow.obj (Arrow.mk δ))).symmetric ⟨op T⟩
    letI : BraidedCategory (sliceQuotientObjects (J.over U) A B δ (Over.mk (T.hom ≫ f))) :=
      (inferInstance : SymmetricCategory
        (sliceQuotientObjects (J.over U) A B δ (Over.mk (T.hom ≫ f)))).toBraidedCategory
    letI : BraidedCategory (sliceQuotientObjects (J.over V)
        ((J.overMapPullback AddCommGrpCat.{w} f).obj A)
        ((J.overMapPullback AddCommGrpCat.{w} f).obj B)
        ((J.overMapPullback AddCommGrpCat.{w} f).map δ) T) :=
      (inferInstance : SymmetricCategory
        (sliceQuotientObjects (J.over V)
          ((J.overMapPullback AddCommGrpCat.{w} f).obj A)
          ((J.overMapPullback AddCommGrpCat.{w} f).obj B)
          ((J.overMapPullback AddCommGrpCat.{w} f).map δ) T)).toBraidedCategory
    ∀ Bf : (overmapFunctor J f A B δ T).Braided,
      HEq (quotientPicard_overmapBraidedSel J f A B δ T) Bf →
    ∀ (x y : sliceQuotientObjects (J.over U) A B δ (Over.mk (T.hom ≫ f)))
        (W : Over (Over.mk T.hom))
        (p : x.torsor.sheaf.obj.obj (op ((overMapSliceForward f T).obj W)))
        (q : y.torsor.sheaf.obj.obj (op ((overMapSliceForward f T).obj W))),
      (@CategoryTheory.Functor.LaxMonoidal.μ _ _ _ _ _ _ _ Bf.toMonoidal.toLaxMonoidal
        x y).toIso.hom.hom.hom.app (op W)
          (quotientPicardSection (J.over V) ((J.overMapPullback AddCommGrpCat.{w} f).obj A)
            ((J.overMapPullback AddCommGrpCat.{w} f).obj B)
            ((J.overMapPullback AddCommGrpCat.{w} f).map δ) T
            ((overmapFunctor J f A B δ T).obj x)
            ((overmapFunctor J f A B δ T).obj y) W
            (overmapOfSection J f A B δ T x W p)
            (overmapOfSection J f A B δ T y W q)) =
        overmapOfSection J f A B δ T (x ⊗ y) W
          (quotientPicardSection (J.over U) A B δ (Over.mk (T.hom ≫ f)) x y
            ((overMapSliceForward f T).obj W) p q) := by
  exact Classical.choose_spec (quotientPicard_overmapBraided J f A B δ T)

end OverMapBraided

end HodgeAtoms.Stack
