module

public meta import HodgeAtoms.Blueprint.Attr

public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.slice_contracted_product_laws
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.picard_stack_diagram_public.quotientPicardSymmetric
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.abelian_quotient_stack_picard_public.sliceContractedSection
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.abelian_quotient_stack_picard_public.sliceContractedSymmetric
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.pushforward_braided_of_section_laws
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.coherence
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.slice_monoidal_contracted_product_public.sliceMonoidalContractedProduct
import StacksFrontier.CategoryTheory.Monoidal.BraidedFunctorTransport

/-!
# The two tensor products on a fibre of the quotient stack

Two symmetric tensor products on the quotient objects over an object of the site, both given on
sections by a bilinear map of torsors, agree through the identity functor. This applies to the
Picard structure chosen for the quotient stack and to the contracted product.
-/

public section

universe w v u

open CategoryTheory Opposite MonoidalCategory

namespace HodgeAtoms.Stack

/-- A braided structure moves along an isomorphism of functors, with its tensor comparison
conjugated by the isomorphism. -/
private theorem exists_braided_of_natIso {E E' : Type*} [Category* E] [Category* E']
    [MonoidalCategory E] [BraidedCategory E] [MonoidalCategory E'] [BraidedCategory E']
    {F F' : E ⥤ E'} (ι : F ≅ F') (hF : F.Braided) :
    ∃ h : F'.Braided, ∀ x y : E,
      @Functor.LaxMonoidal.μ _ _ _ _ _ _ F' h.toMonoidal.toLaxMonoidal x y =
        (ι.inv.app x ⊗ₘ ι.inv.app y) ≫
          @Functor.LaxMonoidal.μ _ _ _ _ _ _ F hF.toMonoidal.toLaxMonoidal x y ≫
          ι.hom.app (x ⊗ y) := by
  letI := hF
  refine ⟨_root_.Stacks.CategoryTheory.Functor.Braided.transport ι, fun x y => ?_⟩
  rw [_root_.Stacks.CategoryTheory.Functor.Braided.transport_toMonoidal]
  exact Functor.Monoidal.transport_μ ι x y

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  [∀ V : C, HasWeakSheafify (J.over V) (Type w)]
  [∀ V : C, (J.over V).WEqualsLocallyBijective (Type w)]

/-- For two symmetric tensor products on quotient objects given on sections, the second one by the
contracted product, the identity functor is braided and its tensor comparison sends the second
section map to the first. -/
theorem sliceQuotient_identity_braided_of_section_laws {A B : Sheaf J AddCommGrpCat.{w}}
    {d : A ⟶ B} (U : C)
    [M : MonoidalCategory (sliceQuotientObjects J A B d U)]
    [S : SymmetricCategory (sliceQuotientObjects J A B d U)]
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
    (M' : MonoidalCategory (sliceQuotientObjects J A B d U))
    (S' : @SymmetricCategory (sliceQuotientObjects J A B d U) _ M')
    (μ' : letI := M'; ∀ (x y : sliceQuotientObjects J A B d U) (W : Over U),
      x.torsor.sheaf.obj.obj (op W) → y.torsor.sheaf.obj.obj (op W) →
        (x ⊗ y).torsor.sheaf.obj.obj (op W))
    (hμ' : SliceContractedProductLaws J A B d U M' S' μ') :
    ∃ F : @Functor.Braided (sliceQuotientObjects J A B d U) _ M S.toBraidedCategory
        (sliceQuotientObjects J A B d U) _ M' S'.toBraidedCategory (𝟭 _),
      ∀ (x y : sliceQuotientObjects J A B d U) (W : Over U)
        (p : x.torsor.sheaf.obj.obj (op W)) (q : y.torsor.sheaf.obj.obj (op W)),
        (@Functor.LaxMonoidal.μ (sliceQuotientObjects J A B d U) _ M
            (sliceQuotientObjects J A B d U) _ M' (𝟭 _)
            F.toMonoidal.toLaxMonoidal x y).toIso.hom.hom.hom.app (op W) (μ' x y W p q) =
          μ x y W p q := by
  obtain ⟨F, hF⟩ := @QuotientObject.pushforward_braided_of_section_laws C _ J A B A B _ _ d d U
    (𝟙 _) (𝟙 _) (by simp) M S M' S' μ hμnat hμbal hμtoB unitLaw assocLaw tensorLaw braidLaw μ' hμ'
  obtain ⟨ι, c, -, -, -, -, hι, -⟩ := QuotientObject.pushforward_coherence (J := J.over U)
  let e := ι ((J.overPullback AddCommGrpCat.{w} U).map d)
  obtain ⟨G, hG⟩ := @exists_braided_of_natIso (sliceQuotientObjects J A B d U)
    (sliceQuotientObjects J A B d U) _ _ M S.toBraidedCategory M' S'.toBraidedCategory _ _ e F
  refine ⟨G, fun x y W p q => ?_⟩
  rw [hG x y]
  refine (congrArg (fun r => (e.hom.app (@MonoidalCategoryStruct.tensorObj _ _
      M.toMonoidalCategoryStruct x y)).toIso.hom.hom.hom.app (op W)
    ((@Functor.LaxMonoidal.μ (sliceQuotientObjects J A B d U) _ M
      (sliceQuotientObjects J A B d U) _ M' _ F.toMonoidal.toLaxMonoidal
      x y).toIso.hom.hom.hom.app (op W) r))
    (hμ'.2.2 (e.inv.app x) (e.inv.app y) W p q)).trans ?_
  refine (congrArg (fun r => (e.hom.app (@MonoidalCategoryStruct.tensorObj _ _
      M.toMonoidalCategoryStruct x y)).toIso.hom.hom.hom.app (op W)
    ((@Functor.LaxMonoidal.μ (sliceQuotientObjects J A B d U) _ M
      (sliceQuotientObjects J A B d U) _ M' _ F.toMonoidal.toLaxMonoidal
      x y).toIso.hom.hom.hom.app (op W) r))
    (congrArg₂ (μ' _ _ W) (hι _ x W p) (hι _ y W q))).trans ?_
  refine (congrArg (fun r => (e.hom.app (@MonoidalCategoryStruct.tensorObj _ _
      M.toMonoidalCategoryStruct x y)).toIso.hom.hom.hom.app (op W) r)
    ((hF x y W p q).trans (hι _ _ W (μ x y W p q)).symm)).trans ?_
  exact congrArg (fun k => k.toIso.hom.hom.hom.app (op W) (μ x y W p q))
    (e.inv_hom_id_app (@MonoidalCategoryStruct.tensorObj _ _ M.toMonoidalCategoryStruct x y))

/-- The identity functor of a fibre of the quotient stack is braided from the chosen Picard
structure to the contracted product, and its tensor comparison sends contracted sections to the
chosen sections. -/
theorem quotientPicard_identity_braided (A B : Sheaf J AddCommGrpCat.{w}) (d : A ⟶ B) (U : C) :
    ∃ F : @Functor.Braided (sliceQuotientObjects J A B d U) _
        (Classical.choose (abelianQuotientStack_picardStructure J A B d) U)
        (Classical.choose (Classical.choose_spec
          (abelianQuotientStack_picardStructure J A B d)) U).toBraidedCategory
        (sliceQuotientObjects J A B d U) _ (sliceContractedMonoidal J A B d U)
        (sliceContractedSymmetric J A B d U).toBraidedCategory (𝟭 _),
      ∀ (x y : sliceQuotientObjects J A B d U) (W : Over U)
        (p : x.torsor.sheaf.obj.obj (op W)) (q : y.torsor.sheaf.obj.obj (op W)),
        (@Functor.LaxMonoidal.μ (sliceQuotientObjects J A B d U) _
            (Classical.choose (abelianQuotientStack_picardStructure J A B d) U)
            (sliceQuotientObjects J A B d U) _ (sliceContractedMonoidal J A B d U) (𝟭 _)
            F.toMonoidal.toLaxMonoidal x y).toIso.hom.hom.hom.app (op W)
            (sliceContractedSection J A B d U x y W p q) =
          quotientPicardSection J A B d U x y W p q := by
  have h := (quotientPicardSection_spec J A B d).1 U
  exact @sliceQuotient_identity_braided_of_section_laws C _ J _ _ A B d U
    (Classical.choose (abelianQuotientStack_picardStructure J A B d) U)
    (Classical.choose (Classical.choose_spec (abelianQuotientStack_picardStructure J A B d)) U)
    (quotientPicardSection J A B d U) h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2.1
    h.2.2.2.2.2.2.2.2 h.2.2.2.2.2.1 (sliceContractedMonoidal J A B d U)
    (sliceContractedSymmetric J A B d U) (sliceContractedSection J A B d U)
    (contractedProductSliceLaws J A B d U)

end HodgeAtoms.Stack
