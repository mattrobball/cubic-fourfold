module

public meta import HodgeAtoms.Blueprint.Attr

public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.local_additivity
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.homotopy_isomorphism

public section

universe w v u

open CategoryTheory Opposite MonoidalCategory

namespace HodgeAtoms.Stack

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  [∀ U : C, HasWeakSheafify (J.over U) (Type w)]
  [∀ U : C, (J.over U).WEqualsLocallyBijective (Type w)]
  {A B A' B' : Sheaf J AddCommGrpCat.{w}}

/-- The homotopy isomorphism commutes with the tensor comparisons. -/
@[blueprint "homotopy_additivity_tensor_compatibility"]
theorem QuotientObject.homotopy_additive_tensor_compatibility
    {d : A ⟶ B} {d' : A' ⟶ B'} (U : C)
    {φ₀ ψ₀ : A.over U ⟶ A'.over U} {φ₁ ψ₁ : B.over U ⟶ B'.over U}
    (comm : ((J.overPullback AddCommGrpCat U).map d) ≫ φ₁ =
      φ₀ ≫ ((J.overPullback AddCommGrpCat U).map d'))
    (comm' : ((J.overPullback AddCommGrpCat U).map d) ≫ ψ₁ =
      ψ₀ ≫ ((J.overPullback AddCommGrpCat U).map d'))
    (k : B.over U ⟶ A'.over U)
    (hk₀ : ((J.overPullback AddCommGrpCat U).map d) ≫ k = ψ₀ - φ₀)
    (hk₁ : k ≫ ((J.overPullback AddCommGrpCat U).map d') = ψ₁ - φ₁)
    (x y : sliceQuotientObjects J A B d U) :
    let M := Classical.choose (abelianQuotientStack_picardStructure J A B d)
    let M' := Classical.choose (abelianQuotientStack_picardStructure J A' B' d')
    let S := Classical.choose (Classical.choose_spec (abelianQuotientStack_picardStructure J A B d))
    let S' := Classical.choose (Classical.choose_spec
      (abelianQuotientStack_picardStructure J A' B' d'))
    letI := M U; letI := M' U; letI := S U; letI := S' U
    letI := Classical.choose
      (QuotientObject.pushforward_local_additive (d := d) (d' := d') U φ₀ φ₀ φ₁ φ₁ comm comm).1
    letI := Classical.choose
      (QuotientObject.pushforward_local_additive (d := d) (d' := d') U ψ₀ ψ₀ ψ₁ ψ₁ comm' comm').1
    Functor.LaxMonoidal.μ (QuotientObject.pushforward φ₀ φ₁ comm) x y ≫
      (QuotientObject.homotopyIso comm comm' k hk₀ hk₁).hom.app (x ⊗ y) =
    ((QuotientObject.homotopyIso comm comm' k hk₀ hk₁).hom.app x ⊗ₘ
      (QuotientObject.homotopyIso comm comm' k hk₀ hk₁).hom.app y) ≫
      Functor.LaxMonoidal.μ (QuotientObject.pushforward ψ₀ ψ₁ comm') x y := by
  let M := Classical.choose (abelianQuotientStack_picardStructure J A B d)
  let M' := Classical.choose (abelianQuotientStack_picardStructure J A' B' d')
  let S := Classical.choose (Classical.choose_spec (abelianQuotientStack_picardStructure J A B d))
  let S' := Classical.choose (Classical.choose_spec
    (abelianQuotientStack_picardStructure J A' B' d'))
  letI := M U; letI := M' U; letI := S U; letI := S' U
  letI := Classical.choose
    (QuotientObject.pushforward_local_additive (d := d) (d' := d') U φ₀ φ₀ φ₁ φ₁ comm comm).1
  letI := Classical.choose
    (QuotientObject.pushforward_local_additive (d := d) (d' := d') U ψ₀ ψ₀ ψ₁ ψ₁ comm' comm').1
  apply QuotientIso.ext
  apply Iso.ext
  apply Sheaf.Torsor.hom_ext
  ext W r
  have hpic := quotientPicardSection_spec J A B d
  have hpic' := quotientPicardSection_spec J A' B' d'
  have local_ext (T : Sheaf (J.over U) (Type w)) (W : (Over U)ᵒᵖ)
      (r : ((QuotientObject.pushforward φ₀ φ₁ comm).obj x ⊗
        (QuotientObject.pushforward φ₀ φ₁ comm).obj y).torsor.sheaf.obj.obj W)
      (a b : T.obj.obj W)
      (h : ∀ (Z : Over U) (f : Z ⟶ W.unop) (p₁ : x.torsor.sheaf.obj.obj (op Z))
        (q₁ : y.torsor.sheaf.obj.obj (op Z))
        (p : ((QuotientObject.pushforward φ₀ φ₁ comm).obj x).torsor.sheaf.obj.obj (op Z))
        (q : ((QuotientObject.pushforward φ₀ φ₁ comm).obj y).torsor.sheaf.obj.obj (op Z)),
        ((QuotientObject.pushforward φ₀ φ₁ comm).obj x ⊗
          (QuotientObject.pushforward φ₀ φ₁ comm).obj y).torsor.sheaf.obj.map f.op r =
            quotientPicardSection J A' B' d' U _ _ Z p q →
        T.obj.map f.op a = T.obj.map f.op b) : a = b := by
    have hS := (J.over U).intersection_covering
      ((J.over U).intersection_covering
        (((QuotientObject.pushforward φ₀ φ₁ comm).obj x).torsor.coversTop W.unop)
        (((QuotientObject.pushforward φ₀ φ₁ comm).obj y).torsor.coversTop W.unop))
      ((J.over U).intersection_covering (x.torsor.coversTop W.unop) (y.torsor.coversTop W.unop))
    apply (T.property.isSheafFor _ hS).isSeparatedFor.ext
    rintro Z f ⟨⟨⟨⟨X₁, ⟨p⟩⟩, ⟨i₁⟩⟩, ⟨⟨X₂, ⟨q⟩⟩, ⟨i₂⟩⟩⟩, ⟨⟨⟨X₃, ⟨p₁⟩⟩, ⟨i₃⟩⟩, ⟨⟨X₄, ⟨q₁⟩⟩, ⟨i₄⟩⟩⟩⟩
    let p' := ((QuotientObject.pushforward φ₀ φ₁ comm).obj x).torsor.sheaf.obj.map i₁.op p
    let q' := ((QuotientObject.pushforward φ₀ φ₁ comm).obj y).torsor.sheaf.obj.map i₂.op q
    let p₁' := x.torsor.sheaf.obj.map i₃.op p₁
    let q₁' := y.torsor.sheaf.obj.map i₄.op q₁
    obtain ⟨k, hk⟩ := MulAction.exists_smul_eq
      (((abelianSheafToGrpSheaf (J.over U)).obj (A'.over U)).obj.obj (op Z))
      (quotientPicardSection J A' B' d' U _ _ Z p' q')
      (((QuotientObject.pushforward φ₀ φ₁ comm).obj x ⊗
        (QuotientObject.pushforward φ₀ φ₁ comm).obj y).torsor.sheaf.obj.map f.op r)
    obtain ⟨c, rfl⟩ := (abelianSheafToGrpSheafObjEquiv (A'.over U) (op Z)).surjective k
    exact h Z f p₁' q₁' (_ • p') q'
      (hk.symm.trans ((hpic'.1 U).2.1 _ _ Z c p' q').1.symm)
  exact local_ext _ W r _ _ (by
    intro Z f p₁ q₁ p q hpmu
    erw [← NatTrans.naturality_apply, hpmu, ← NatTrans.naturality_apply, hpmu]
    change ((QuotientObject.homotopyIso comm comm' k hk₀ hk₁).hom.app (x ⊗ y)).toIso.hom.hom.hom.app (op Z)
        ((Functor.LaxMonoidal.μ (QuotientObject.pushforward φ₀ φ₁ comm) x y).toIso.hom.hom.hom.app (op Z)
          (quotientPicardSection J A' B' d' U _ _ Z p q)) =
      (Functor.LaxMonoidal.μ (QuotientObject.pushforward ψ₀ ψ₁ comm') x y).toIso.hom.hom.hom.app (op Z)
        (((QuotientObject.homotopyIso comm comm' k hk₀ hk₁).hom.app x ⊗ₘ
          (QuotientObject.homotopyIso comm comm' k hk₀ hk₁).hom.app y).toIso.hom.hom.hom.app (op Z)
          (quotientPicardSection J A' B' d' U _ _ Z p q))
    obtain ⟨_, _, htoB, _, _, _, _, _, _⟩ := hpic.1 U
    obtain ⟨_, _, _, _, _, _, _, _, hcon⟩ := hpic'.1 U
    have hφ := Classical.choose_spec
      (QuotientObject.pushforward_local_additive (d := d) (d' := d') U φ₀ φ₀ φ₁ φ₁ comm comm).1
    have hψ := Classical.choose_spec
      (QuotientObject.pushforward_local_additive (d := d) (d' := d') U ψ₀ ψ₀ ψ₁ ψ₁ comm' comm').1
    have keyH : ∀ (z : sliceQuotientObjects J A B d U) (w : z.torsor.sheaf.obj.obj (op Z)),
        ((QuotientObject.homotopyIso comm comm' k hk₀ hk₁).hom.app z).toIso.hom.hom.hom.app (op Z)
            ((z.torsor.toMap ((abelianSheafToGrpSheaf (J.over U)).map φ₀)).hom.app (op Z) w) =
          abelianSheafToGrpSheafObjEquiv (A'.over U) (op Z)
              (Multiplicative.ofAdd (-k.hom.app (op Z) (z.toB Z w))) •
            ((z.torsor.toMap ((abelianSheafToGrpSheaf (J.over U)).map ψ₀)).hom.app (op Z) w) := by
      intro z w
      have key :
          (z.homotopyCarrierMap k hk₀).hom.hom.app (op Z)
              ((z.torsor.toMap ((abelianSheafToGrpSheaf (J.over U)).map φ₀)).hom.app (op Z) w) =
            abelianSheafToGrpSheafObjEquiv (A'.over U) (op Z)
                (Multiplicative.ofAdd (-k.hom.app (op Z) (z.toB Z w))) •
              ((z.torsor.toMap ((abelianSheafToGrpSheaf (J.over U)).map ψ₀)).hom.app (op Z) w) :=
        congrArg (fun g => g.hom.app (op Z) w)
          (Sheaf.Torsor.toMap_mapLift _ _ : z.torsor.toMap ((abelianSheafToGrpSheaf (J.over U)).map φ₀) ≫
            (z.homotopyCarrierMap k hk₀).hom = _)
      exact key
    obtain ⟨α, hα⟩ : ∃ a : (A'.over U).obj.obj (op Z),
        abelianSheafToGrpSheafObjEquiv (A'.over U) (op Z) (Multiplicative.ofAdd a) •
          ((x.torsor.toMap ((abelianSheafToGrpSheaf (J.over U)).map φ₀)).hom.app (op Z) p₁) = p := by
      obtain ⟨m, hm⟩ := MulAction.exists_smul_eq
        (((abelianSheafToGrpSheaf (J.over U)).obj (A'.over U)).obj.obj (op Z))
        ((x.torsor.toMap ((abelianSheafToGrpSheaf (J.over U)).map φ₀)).hom.app (op Z) p₁) p
      obtain ⟨c, rfl⟩ := (abelianSheafToGrpSheafObjEquiv (A'.over U) (op Z)).surjective m
      exact ⟨c.toAdd, by rw [ofAdd_toAdd]; exact hm⟩
    obtain ⟨β, hβ⟩ : ∃ a : (A'.over U).obj.obj (op Z),
        abelianSheafToGrpSheafObjEquiv (A'.over U) (op Z) (Multiplicative.ofAdd a) •
          ((y.torsor.toMap ((abelianSheafToGrpSheaf (J.over U)).map φ₀)).hom.app (op Z) q₁) = q := by
      obtain ⟨m, hm⟩ := MulAction.exists_smul_eq
        (((abelianSheafToGrpSheaf (J.over U)).obj (A'.over U)).obj.obj (op Z))
        ((y.torsor.toMap ((abelianSheafToGrpSheaf (J.over U)).map φ₀)).hom.app (op Z) q₁) q
      obtain ⟨c, rfl⟩ := (abelianSheafToGrpSheafObjEquiv (A'.over U) (op Z)).surjective m
      exact ⟨c.toAdd, by rw [ofAdd_toAdd]; exact hm⟩
    rw [← hα, ← hβ, hφ x y Z p₁ q₁ α β]
    beta_reduce
    erw [((QuotientObject.homotopyIso comm comm' k hk₀ hk₁).hom.app (x ⊗ y)).toIso.hom.map_smul
      (op Z) (abelianSheafToGrpSheafObjEquiv (A'.over U) (op Z) (Multiplicative.ofAdd (α + β)))
      (((x ⊗ y).torsor.toMap ((abelianSheafToGrpSheaf (J.over U)).map φ₀)).hom.app (op Z)
        (quotientPicardSection J A B d U x y Z p₁ q₁)),
      keyH (x ⊗ y) (quotientPicardSection J A B d U x y Z p₁ q₁),
      htoB x y Z p₁ q₁,
      hcon ((QuotientObject.homotopyIso comm comm' k hk₀ hk₁).hom.app x)
        ((QuotientObject.homotopyIso comm comm' k hk₀ hk₁).hom.app y) Z _ _,
      ((QuotientObject.homotopyIso comm comm' k hk₀ hk₁).hom.app x).toIso.hom.map_smul
        (op Z) (abelianSheafToGrpSheafObjEquiv (A'.over U) (op Z) (Multiplicative.ofAdd α))
        ((x.torsor.toMap ((abelianSheafToGrpSheaf (J.over U)).map φ₀)).hom.app (op Z) p₁),
      ((QuotientObject.homotopyIso comm comm' k hk₀ hk₁).hom.app y).toIso.hom.map_smul
        (op Z) (abelianSheafToGrpSheafObjEquiv (A'.over U) (op Z) (Multiplicative.ofAdd β))
        ((y.torsor.toMap ((abelianSheafToGrpSheaf (J.over U)).map φ₀)).hom.app (op Z) q₁),
      keyH x p₁, keyH y q₁]
    erw [smul_smul, smul_smul, smul_smul]
    have hcoeff : ∀ (u v : (A'.over U).obj.obj (op Z)),
        abelianSheafToGrpSheafObjEquiv (A'.over U) (op Z) (Multiplicative.ofAdd u) *
          abelianSheafToGrpSheafObjEquiv (A'.over U) (op Z) (Multiplicative.ofAdd v) =
          abelianSheafToGrpSheafObjEquiv (A'.over U) (op Z) (Multiplicative.ofAdd (u + v)) := by
      intro u v
      exact (map_mul (abelianSheafToGrpSheafObjEquiv (A'.over U) (op Z)) _ _).symm.trans
        (congrArg (abelianSheafToGrpSheafObjEquiv (A'.over U) (op Z)) (ofAdd_add u v).symm)
    simp only [hcoeff]
    erw [hψ x y Z p₁ q₁
      (α + -(k.hom.app (op Z) (x.toB Z p₁)))
      (β + -(k.hom.app (op Z) (y.toB Z q₁)))]
    have hkadd : ∀ a b : (B.over U).obj.obj (op Z),
        (ConcreteCategory.hom (k.hom.app (op Z))) (a + b) =
          (ConcreteCategory.hom (k.hom.app (op Z))) a +
            (ConcreteCategory.hom (k.hom.app (op Z))) b :=
      fun a b => (k.hom.app (op Z)).hom.map_add _ _
    erw [hkadd]
    have hc : ∀ a b c d : (A'.over U).obj.obj (op Z),
        a + b + -(c + d) = (a + -c) + (b + -d) := by
      intro a b c d
      abel
    erw [hc]
    rfl)

end HodgeAtoms.Stack
