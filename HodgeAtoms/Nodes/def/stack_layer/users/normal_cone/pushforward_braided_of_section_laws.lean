module

public meta import HodgeAtoms.Blueprint.Attr

public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.pushforward_functor
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.slice_contracted_product_laws
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.local_additivity_braided_part_monoidal_comparison

/-!
# Pushforward is braided for any two tensor products given on sections

The monoidal comparison of `QuotientObject.pushforward_monoidal_of_section_laws` respects the
symmetries when both of them exchange the two arguments of the section maps.
-/

public section

universe w v u

open CategoryTheory Opposite MonoidalCategory

namespace HodgeAtoms.Stack

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  {A B A' B' : Sheaf J AddCommGrpCat.{w}}

/-- Pushforward of quotient objects along a map of arrows is braided for symmetric tensor products
on the two fibres which are given on sections, the second one by the contracted product. -/
theorem QuotientObject.pushforward_braided_of_section_laws
    [∀ V : C, HasWeakSheafify (J.over V) (Type w)]
    [∀ V : C, (J.over V).WEqualsLocallyBijective (Type w)]
    {d : A ⟶ B} {d' : A' ⟶ B'} (U : C)
    (φ₀ : A.over U ⟶ A'.over U) (φ₁ : B.over U ⟶ B'.over U)
    (comm : ((J.overPullback AddCommGrpCat U).map d) ≫ φ₁ =
      φ₀ ≫ ((J.overPullback AddCommGrpCat U).map d'))
    [M : MonoidalCategory (sliceQuotientObjects J A B d U)]
    [S : SymmetricCategory (sliceQuotientObjects J A B d U)]
    [M' : MonoidalCategory (sliceQuotientObjects J A' B' d' U)]
    [S' : SymmetricCategory (sliceQuotientObjects J A' B' d' U)]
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
    (braidLaw : ∀ (x y : sliceQuotientObjects J A B d U) (W : Over U)
        (p : x.torsor.sheaf.obj.obj (op W)) (q : y.torsor.sheaf.obj.obj (op W)),
      (β_ x y).hom.toIso.hom.hom.hom.app (op W) (μ x y W p q) = μ y x W q p)
    (μ' : ∀ (x y : sliceQuotientObjects J A' B' d' U) (W : Over U),
      x.torsor.sheaf.obj.obj (op W) → y.torsor.sheaf.obj.obj (op W) →
        (x ⊗ y).torsor.sheaf.obj.obj (op W))
    (hμ' : SliceContractedProductLaws J A' B' d' U M' S' μ') :
    ∃ F : (QuotientObject.pushforward φ₀ φ₁ comm).Braided,
      letI := F
      ∀ (x y : sliceQuotientObjects J A B d U) (W : Over U)
        (p : x.torsor.sheaf.obj.obj (op W)) (q : y.torsor.sheaf.obj.obj (op W)),
        (Functor.LaxMonoidal.μ (QuotientObject.pushforward φ₀ φ₁ comm) x y).toIso.hom.hom.hom.app
            (op W)
            (μ' _ _ W
              ((x.torsor.toMap ((abelianSheafToGrpSheaf (J.over U)).map φ₀)).hom.app (op W) p)
              ((y.torsor.toMap ((abelianSheafToGrpSheaf (J.over U)).map φ₀)).hom.app (op W) q)) =
          ((x ⊗ y).torsor.toMap ((abelianSheafToGrpSheaf (J.over U)).map φ₀)).hom.app (op W)
            (μ x y W p q) := by
  classical
  let G := QuotientObject.pushforward φ₀ φ₁ comm
  obtain ⟨F, hF⟩ := QuotientObject.pushforward_monoidal_of_section_laws U φ₀ φ₁ comm μ hμnat
    hμbal hμtoB unitLaw assocLaw tensorLaw μ' hμ'.1.2.1 hμ'.1.2.2.1 hμ'.2.1 hμ'.1.2.2.2.1
    hμ'.1.2.2.2.2.1 hμ'.2.2
  change G.Monoidal at F
  suffices h : ∀ x y : sliceQuotientObjects J A B d U,
      @Functor.LaxMonoidal.μ _ _ _ _ _ _ G F.toLaxMonoidal x y ≫ G.map (β_ x y).hom =
        (β_ (G.obj x) (G.obj y)).hom ≫ @Functor.LaxMonoidal.μ _ _ _ _ _ _ G F.toLaxMonoidal y x by
    refine ⟨{ toMonoidal := F, braided := h }, fun x y W p q => ?_⟩
    simpa using hF x y W p q 0 0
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
    let s := μ' (G.obj x) (G.obj y) Z pφ qφ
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
          ((x ⊗ y).torsor.toMap φ).hom.app (op Z) (μ x y Z p q) := by
      simpa [s, pφ, qφ, φ] using hFxy
    have hFyx' :
        (@Functor.LaxMonoidal.μ _ _ _ _ _ _ _ F.toLaxMonoidal y x).toIso.hom.hom.hom.app
            (op Z) (μ' (G.obj y) (G.obj x) Z qφ pφ) =
          ((y ⊗ x).torsor.toMap φ).hom.app (op Z) (μ y x Z q p) := by
      simpa [pφ, qφ, φ] using hFyx
    have hβsrc := braidLaw x y Z p q
    have hβtgt := hμ'.1.2.2.2.2.2 (G.obj x) (G.obj y) Z pφ qφ
    have hpushβ :
        (G.map (β_ x y).hom).toIso.hom.hom.hom.app (op Z)
            (((x ⊗ y).torsor.toMap φ).hom.app (op Z) (μ x y Z p q)) =
          ((y ⊗ x).torsor.toMap φ).hom.app (op Z)
            ((β_ x y).hom.toIso.hom.hom.hom.app (op Z) (μ x y Z p q)) := by
      change ((β_ x y).hom.pushforwardCarrierMap φ₀).hom.hom.app (op Z)
          (((x ⊗ y).torsor.toMap φ).hom.app (op Z) (μ x y Z p q)) = _
      exact congrArg (fun f => f.hom.app (op Z) (μ x y Z p q))
        (Sheaf.Torsor.toMap_mapLift _ _ :
          (x ⊗ y).torsor.toMap φ ≫
              ((β_ x y).hom.pushforwardCarrierMap φ₀).hom =
            (β_ x y).hom.toIso.hom.hom ≫ (y ⊗ x).torsor.toMap φ)
    rw [hFxy', hpushβ, hβsrc, hβtgt, hFyx']

end HodgeAtoms.Stack
