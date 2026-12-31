module

public meta import HodgeAtoms.Blueprint.Attr

public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.quotient_picard_identity_square
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.picard_stack_diagram_public.quotientPicardSection
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.slice_monoidal_contracted_product_public.sliceMonoidalContractedProduct

/-!
# The unit comparison between two tensor products of quotient objects

If the identity functor of a fibre of the quotient stack is monoidal between two tensor products
and its tensor comparison matches given product sections, then its unit comparison sends a left
unit section of one unit object to any left unit section of the other.
-/

public section

universe w v u

open CategoryTheory Opposite MonoidalCategory

namespace HodgeAtoms.Stack

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}

/-- The unit comparison of a monoidal identity functor between two tensor products of quotient
objects sends a left unit section to every left unit section. -/
theorem sliceQuotient_identity_unit_section {A B : Sheaf J AddCommGrpCat.{w}} {d : A ⟶ B} {U : C}
    (M M' : MonoidalCategory (sliceQuotientObjects J A B d U))
    (F : @Functor.Monoidal (sliceQuotientObjects J A B d U) _ M
      (sliceQuotientObjects J A B d U) _ M' (𝟭 _))
    (μ : ∀ (x y : sliceQuotientObjects J A B d U) (W : Over U),
      x.torsor.sheaf.obj.obj (op W) → y.torsor.sheaf.obj.obj (op W) →
        (M.tensorObj x y).torsor.sheaf.obj.obj (op W))
    (μ' : ∀ (x y : sliceQuotientObjects J A B d U) (W : Over U),
      x.torsor.sheaf.obj.obj (op W) → y.torsor.sheaf.obj.obj (op W) →
        (M'.tensorObj x y).torsor.sheaf.obj.obj (op W))
    (hF : ∀ (x y : sliceQuotientObjects J A B d U) (W : Over U)
        (p : x.torsor.sheaf.obj.obj (op W)) (q : y.torsor.sheaf.obj.obj (op W)),
      (@Functor.LaxMonoidal.μ (sliceQuotientObjects J A B d U) _ M
          (sliceQuotientObjects J A B d U) _ M' (𝟭 _)
          F.toLaxMonoidal x y).toIso.hom.hom.hom.app (op W) (μ' x y W p q) = μ x y W p q)
    (hbal : ∀ (x y : sliceQuotientObjects J A B d U) (W : Over U) (a : (A.over U).obj.obj (op W))
        (p : x.torsor.sheaf.obj.obj (op W)) (q : y.torsor.sheaf.obj.obj (op W)),
      μ x y W (abelianSheafToGrpSheafObjEquiv (A.over U) (op W) (Multiplicative.ofAdd a) • p) q =
        abelianSheafToGrpSheafObjEquiv (A.over U) (op W) (Multiplicative.ofAdd a) • μ x y W p q)
    (hnat : ∀ {x x' y y' : sliceQuotientObjects J A B d U} (f : x ⟶ x') (g : y ⟶ y')
        (W : Over U) (p : x.torsor.sheaf.obj.obj (op W)) (q : y.torsor.sheaf.obj.obj (op W)),
      (M'.tensorHom f g).toIso.hom.hom.hom.app (op W) (μ' x y W p q) =
        μ' x' y' W (f.toIso.hom.hom.hom.app (op W) p) (g.toIso.hom.hom.hom.app (op W) q))
    (W : Over U) (e' : M'.tensorUnit.torsor.sheaf.obj.obj (op W))
    (he' : ∀ (y : sliceQuotientObjects J A B d U) (q : y.torsor.sheaf.obj.obj (op W)),
      (M'.leftUnitor y).hom.toIso.hom.hom.hom.app (op W) (μ' _ y W e' q) = q)
    (e : M.tensorUnit.torsor.sheaf.obj.obj (op W))
    (he : ∀ (y : sliceQuotientObjects J A B d U) (q : y.torsor.sheaf.obj.obj (op W)),
      (M.leftUnitor y).hom.toIso.hom.hom.hom.app (op W) (μ _ y W e q) = q) :
    (@Functor.LaxMonoidal.ε (sliceQuotientObjects J A B d U) _ M
      (sliceQuotientObjects J A B d U) _ M' (𝟭 _)
      F.toLaxMonoidal).toIso.hom.hom.hom.app (op W) e' = e := by
  let X : sliceQuotientObjects J A B d U := M.tensorUnit
  let ε : M'.tensorUnit ⟶ X := @Functor.LaxMonoidal.ε (sliceQuotientObjects J A B d U) _ M
    (sliceQuotientObjects J A B d U) _ M' (𝟭 _) F.toLaxMonoidal
  obtain ⟨g, hg⟩ := MulAction.exists_smul_eq
    (((abelianSheafToGrpSheaf (J.over U)).obj (A.over U)).obj.obj (op W)) e
    (ε.toIso.hom.hom.hom.app (op W) e')
  obtain ⟨a, rfl⟩ := (abelianSheafToGrpSheafObjEquiv (A.over U) (op W)).surjective g
  have hu : (M'.leftUnitor X).hom = M'.whiskerRight ε X ≫
      @Functor.LaxMonoidal.μ (sliceQuotientObjects J A B d U) _ M
        (sliceQuotientObjects J A B d U) _ M' (𝟭 _) F.toLaxMonoidal M.tensorUnit X ≫
      (M.leftUnitor X).hom :=
    @Functor.LaxMonoidal.left_unitality (sliceQuotientObjects J A B d U) _ M
      (sliceQuotientObjects J A B d U) _ M' (𝟭 _) F.toLaxMonoidal X
  have hw : M'.whiskerRight ε X = M'.tensorHom ε (𝟙 X) :=
    (@MonoidalCategory.tensorHom_id (sliceQuotientObjects J A B d U) _ M' _ _ ε X).symm
  have h₁ : (M'.whiskerRight ε X).toIso.hom.hom.hom.app (op W) (μ' _ X W e' e) =
      μ' X X W (ε.toIso.hom.hom.hom.app (op W) e') e := by
    rw [hw]
    exact hnat ε (𝟙 X) W e' e
  have h₂ : e = (M.leftUnitor X).hom.toIso.hom.hom.hom.app (op W)
      ((@Functor.LaxMonoidal.μ (sliceQuotientObjects J A B d U) _ M
        (sliceQuotientObjects J A B d U) _ M' (𝟭 _) F.toLaxMonoidal
          M.tensorUnit X).toIso.hom.hom.hom.app (op W)
        ((M'.whiskerRight ε X).toIso.hom.hom.hom.app (op W) (μ' _ X W e' e))) :=
    (he' X e).symm.trans (congrArg (fun k => k.toIso.hom.hom.hom.app (op W) (μ' _ X W e' e)) hu)
  have h₃ : e = abelianSheafToGrpSheafObjEquiv (A.over U) (op W) a • e := by
    refine h₂.trans ?_
    refine (congrArg (fun r => (M.leftUnitor X).hom.toIso.hom.hom.hom.app (op W)
      ((@Functor.LaxMonoidal.μ (sliceQuotientObjects J A B d U) _ M
        (sliceQuotientObjects J A B d U) _ M' (𝟭 _) F.toLaxMonoidal
          M.tensorUnit X).toIso.hom.hom.hom.app (op W) r)) h₁).trans ?_
    refine (congrArg (fun r => (M.leftUnitor X).hom.toIso.hom.hom.hom.app (op W) r)
      (hF X X W _ e)).trans ?_
    refine (congrArg (fun r => (M.leftUnitor X).hom.toIso.hom.hom.hom.app (op W) (μ X X W r e))
      hg.symm).trans ?_
    refine (congrArg (fun r => (M.leftUnitor X).hom.toIso.hom.hom.hom.app (op W) r)
      (hbal X X W a.toAdd e e)).trans ?_
    refine ((M.leftUnitor X).hom.toIso.hom.map_smul (op W) _ _).trans ?_
    exact congrArg (fun r => abelianSheafToGrpSheafObjEquiv (A.over U) (op W) a • r) (he X e)
  exact hg.symm.trans h₃.symm

variable [∀ V : C, HasWeakSheafify (J.over V) (Type w)]
  [∀ V : C, (J.over V).WEqualsLocallyBijective (Type w)]

/-- The unit comparison of the identity functor from the chosen Picard structure to the contracted
product sends a left unit section for contracted sections to every left unit section for the
chosen sections. -/
theorem quotientPicardIdentityBraided_unit (A B : Sheaf J AddCommGrpCat.{w}) (d : A ⟶ B) (U : C)
    (W : Over U) (e' : (sliceContractedMonoidal J A B d U).tensorUnit.torsor.sheaf.obj.obj (op W))
    (he' : ∀ (y : sliceQuotientObjects J A B d U) (q : y.torsor.sheaf.obj.obj (op W)),
      ((sliceContractedMonoidal J A B d U).leftUnitor y).hom.toIso.hom.hom.hom.app (op W)
        (sliceContractedSection J A B d U _ y W e' q) = q)
    (e : (Classical.choose (abelianQuotientStack_picardStructure J A B d)
      U).tensorUnit.torsor.sheaf.obj.obj (op W))
    (he : ∀ (y : sliceQuotientObjects J A B d U) (q : y.torsor.sheaf.obj.obj (op W)),
      ((Classical.choose (abelianQuotientStack_picardStructure J A B d)
        U).leftUnitor y).hom.toIso.hom.hom.hom.app (op W)
        (quotientPicardSection J A B d U _ y W e q) = q) :
    (@Functor.LaxMonoidal.ε (sliceQuotientObjects J A B d U) _
        (Classical.choose (abelianQuotientStack_picardStructure J A B d) U)
        (sliceQuotientObjects J A B d U) _ (sliceContractedMonoidal J A B d U) (𝟭 _)
        (quotientPicardIdentityBraided A B d
          U).toMonoidal.toLaxMonoidal).toIso.hom.hom.hom.app (op W) e' = e :=
  sliceQuotient_identity_unit_section _ _ (quotientPicardIdentityBraided A B d U).toMonoidal
    (quotientPicardSection J A B d U) (sliceContractedSection J A B d U)
    (quotientPicardIdentityBraided_section A B d U)
    (fun x y W a p q => (((quotientPicardSection_spec J A B d).1 U).2.1 x y W a p q).1)
    (contractedProductSliceLaws J A B d U).2.2 W e' he' e he

end HodgeAtoms.Stack
