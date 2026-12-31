module

public meta import HodgeAtoms.Blueprint.Attr

public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.pushforward_functor
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.abelian_quotient_stack_picard_public.abelianQuotientStack_picardStructure

public section

universe w v u

open CategoryTheory Opposite MonoidalCategory

namespace HodgeAtoms.Stack

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  {A B A' B' : Sheaf J AddCommGrpCat.{w}}

@[blueprint "def.stack_layer.users.normal_cone.local_additivity.braided_part.braiding_compatibility"]
theorem QuotientObject.pushforward_local_additive_braiding_compatibility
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
    ∀ (F : (QuotientObject.pushforward φ₀ φ₁ comm).Monoidal),
    ∀ (hF :
      ∀ (x y : sliceQuotientObjects J A B d U) (W : Over U)
        (p : x.torsor.sheaf.obj.obj (op W)) (q : y.torsor.sheaf.obj.obj (op W))
        (ν ν' : (A'.over U).obj.obj (op W)),
        (@Functor.LaxMonoidal.μ _ _ _ _ _ _ _ F.toLaxMonoidal x y).toIso.hom.hom.hom.app
            (op W)
            (μ' U _ _ W
              (abelianSheafToGrpSheafObjEquiv (A'.over U) (op W) (Multiplicative.ofAdd ν) •
                (x.torsor.toMap ((abelianSheafToGrpSheaf (J.over U)).map φ₀)).hom.app (op W) p)
              (abelianSheafToGrpSheafObjEquiv (A'.over U) (op W) (Multiplicative.ofAdd ν') •
                (y.torsor.toMap ((abelianSheafToGrpSheaf (J.over U)).map φ₀)).hom.app (op W) q)) =
          abelianSheafToGrpSheafObjEquiv (A'.over U) (op W) (Multiplicative.ofAdd (ν + ν')) •
            ((x ⊗ y).torsor.toMap ((abelianSheafToGrpSheaf (J.over U)).map φ₀)).hom.app (op W)
              (μ U x y W p q)),
    ∃ b : (QuotientObject.pushforward φ₀ φ₁ comm).Braided, b.toMonoidal = F := by
  classical
  let M := Classical.choose (abelianQuotientStack_picardStructure J A B d)
  let S := Classical.choose (Classical.choose_spec (abelianQuotientStack_picardStructure J A B d))
  let μ := Classical.choose (Classical.choose_spec (Classical.choose_spec
    (abelianQuotientStack_picardStructure J A B d)))
  let M' := Classical.choose (abelianQuotientStack_picardStructure J A' B' d')
  let S' := Classical.choose (Classical.choose_spec
    (abelianQuotientStack_picardStructure J A' B' d'))
  let μ' := Classical.choose (Classical.choose_spec (Classical.choose_spec
    (abelianQuotientStack_picardStructure J A' B' d')))
  letI := M U
  letI := M' U
  letI := S U
  letI := S' U
  let G := QuotientObject.pushforward φ₀ φ₁ comm
  change ∀ (F : G.Monoidal), ∀ (hF : _), ∃ b : G.Braided, b.toMonoidal = F
  intro F hF
  refine ⟨{ toMonoidal := F, braided := ?_ }, ?_⟩
  · intro x y
    apply QuotientIso.ext (Iso.ext (Sheaf.Torsor.hom_ext ?_))
    ext W r
    have hS := (J.over U).intersection_covering
      (x.torsor.coversTop W.unop) (y.torsor.coversTop W.unop)
    apply ((G.obj (y ⊗ x)).torsor.sheaf.property.isSheafFor _ hS).isSeparatedFor.ext
    rintro Z k ⟨⟨⟨X, ⟨p₀⟩⟩, ⟨i⟩⟩, ⟨⟨Y, ⟨q₀⟩⟩, ⟨j⟩⟩⟩
    change (G.obj (y ⊗ x)).torsor.sheaf.obj.map k.op
        ((G.map (β_ x y).hom).toIso.hom.hom.hom.app W
          ((@Functor.LaxMonoidal.μ _ _ _ _ _ _ _ F.toLaxMonoidal x y).toIso.hom.hom.hom.app
            W r)) =
      (G.obj (y ⊗ x)).torsor.sheaf.obj.map k.op
        ((@Functor.LaxMonoidal.μ _ _ _ _ _ _ _ F.toLaxMonoidal y x).toIso.hom.hom.hom.app
          W ((β_ (G.obj x) (G.obj y)).hom.toIso.hom.hom.hom.app W r))
    rw [← NatTrans.naturality_apply
      ((G.map (β_ x y).hom).toIso.hom.hom.hom) k.op _]
    rw [← NatTrans.naturality_apply
      (@Functor.LaxMonoidal.μ _ _ _ _ _ _ _ F.toLaxMonoidal x y).toIso.hom.hom.hom k.op r]
    rw [← NatTrans.naturality_apply
      (@Functor.LaxMonoidal.μ _ _ _ _ _ _ _ F.toLaxMonoidal y x).toIso.hom.hom.hom k.op _]
    rw [← NatTrans.naturality_apply
      ((β_ (G.obj x) (G.obj y)).hom.toIso.hom.hom.hom) k.op r]
    let p : x.torsor.sheaf.obj.obj (op Z) := x.torsor.sheaf.obj.map i.op p₀
    let q : y.torsor.sheaf.obj.obj (op Z) := y.torsor.sheaf.obj.map j.op q₀
    let φ := (abelianSheafToGrpSheaf (J.over U)).map φ₀
    let pφ := (x.torsor.toMap φ).hom.app (op Z) p
    let qφ := (y.torsor.toMap φ).hom.app (op Z) q
    let s := μ' U (G.obj x) (G.obj y) Z pφ qφ
    let rZ := (G.obj x ⊗ G.obj y).torsor.sheaf.obj.map k.op r
    obtain ⟨g, hg⟩ := MulAction.exists_smul_eq
      (((abelianSheafToGrpSheaf (J.over U)).obj (A'.over U)).obj.obj (op Z)) s rZ
    change g • s = (G.obj x ⊗ G.obj y).torsor.sheaf.obj.map k.op r at hg
    apply (smul_left_cancel_iff g).mp
    rw [← hg]
    rw [(@Functor.LaxMonoidal.μ _ _ _ _ _ _ _ F.toLaxMonoidal x y).toIso.hom.map_smul,
      (G.map (β_ x y).hom).toIso.hom.map_smul,
      (β_ (G.obj x) (G.obj y)).hom.toIso.hom.map_smul,
      (@Functor.LaxMonoidal.μ _ _ _ _ _ _ _ F.toLaxMonoidal y x).toIso.hom.map_smul]
    have hFxy := hF x y Z p q 0 0
    have hFyx := hF y x Z q p 0 0
    have hFxy' :
        (@Functor.LaxMonoidal.μ _ _ _ _ _ _ _ F.toLaxMonoidal x y).toIso.hom.hom.hom.app
            (op Z) s =
          ((x ⊗ y).torsor.toMap φ).hom.app (op Z) (μ U x y Z p q) := by
      simpa [s, pφ, qφ, φ] using hFxy
    have hFyx' :
        (@Functor.LaxMonoidal.μ _ _ _ _ _ _ _ F.toLaxMonoidal y x).toIso.hom.hom.hom.app
            (op Z) (μ' U (G.obj y) (G.obj x) Z qφ pφ) =
          ((y ⊗ x).torsor.toMap φ).hom.app (op Z) (μ U y x Z q p) := by
      simpa [pφ, qφ, φ] using hFyx
    have hPicardSrc := Classical.choose_spec (Classical.choose_spec (Classical.choose_spec
      (abelianQuotientStack_picardStructure J A B d)))
    have hPicardTgt := Classical.choose_spec (Classical.choose_spec (Classical.choose_spec
      (abelianQuotientStack_picardStructure J A' B' d')))
    have hPicardSrcAtU := hPicardSrc.1 U
    have hPicardTgtAtU := hPicardTgt.1 U
    have hβsrc := hPicardSrcAtU.2.2.2.2.2.1 x y Z p q
    have hβtgt := hPicardTgtAtU.2.2.2.2.2.1 (G.obj x) (G.obj y) Z pφ qφ
    have hpushβ :
        (G.map (β_ x y).hom).toIso.hom.hom.hom.app (op Z)
            (((x ⊗ y).torsor.toMap φ).hom.app (op Z) (μ U x y Z p q)) =
          ((y ⊗ x).torsor.toMap φ).hom.app (op Z)
            ((β_ x y).hom.toIso.hom.hom.hom.app (op Z) (μ U x y Z p q)) := by
      change ((β_ x y).hom.pushforwardCarrierMap φ₀).hom.hom.app (op Z)
          (((x ⊗ y).torsor.toMap φ).hom.app (op Z) (μ U x y Z p q)) = _
      exact congrArg (fun f => f.hom.app (op Z) (μ U x y Z p q))
        (Sheaf.Torsor.toMap_mapLift _ _ :
          (x ⊗ y).torsor.toMap φ ≫
              ((β_ x y).hom.pushforwardCarrierMap φ₀).hom =
            (β_ x y).hom.toIso.hom.hom ≫ (y ⊗ x).torsor.toMap φ)
    rw [hFxy', hpushβ, hβsrc, hβtgt, hFyx']
  · rfl

end HodgeAtoms.Stack
