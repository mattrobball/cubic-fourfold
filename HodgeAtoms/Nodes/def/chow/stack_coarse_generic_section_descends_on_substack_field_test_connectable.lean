module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.closed_substack_inclusion_over
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.substack_function_field_public.substackFunctionField.api
import HodgeAtoms.Nodes.«def».chow.stack_coarse_generic_point_eq_of_iso
import HodgeAtoms.Nodes.«def».chow.stack_coarse_generic_section_descends_common_field_test
import HodgeAtoms.Nodes.«def».chow.stack_coarse_generic_section_descends_generic_map_extensionality
public import Mathlib.CategoryTheory.Limits.Shapes.Countable
public import Mathlib.CategoryTheory.Limits.Shapes.Opposites.Filtered
public import Mathlib.CategoryTheory.Monoidal.Braided.Opposite
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Mod
public import Mathlib.CategoryTheory.Monoidal.Subcategory

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

open IntegralSubstack

universe u

/-- Two field-valued test objects over the generic point of the substack become isomorphic
over a common field extension. This is the connectivity of the residual gerbe at the generic
point (Stacks Project, tag 06QK), stated for tests of the substack. -/
@[blueprint "stack_coarse_generic_section_descends_on_substack_field_test_connectable"]
theorem coarseGenericSectionDescendsOnSubstack_fieldTestConnectable
    {B : Scheme.{u}} [B.IsSeparated] [CompactSpace B] [IsLocallyNoetherian B]
    (X : StackOver B) (W : IntegralClosedSubstack X) (ξ : StackPoints X.X)
    (hξ : ∃ (U : Scheme.{u}) (t : StackInGroupoids.Hom (schemeStack U) W.W.toStack),
      IsRepresentableWith (HoldsViaSome @Etale) t ∧
      IsRepresentableWith (HoldsViaSome @Surjective) t ∧
      closure {ξ} = Set.range (StackPoints.ofScheme
        (t.vcomp (ClosedSubstack.inclusionOver X W.W).left))) :
    let c := selectedCoarseDenseAffineOpen X W
    let V := c.2.2.1
    letI : IsIntegral V := (selectedCoarseDenseAffineOpen_properties X W).2.2
    let fieldIso : Spec (substackFunctionField X W) ≅ Spec V.functionField :=
      eqToIso (congrArg Spec (substackFunctionField_def X W))
    let i := (ClosedSubstack.inclusionOver X W.W).left
    ∀ (T₁ : Scheme.{u}) (x₁ : W.W.toStack.toSchPseudofunctor.obj (.mk (op T₁)))
      (hT₁ : IsReduced T₁)
      (hx₁ : ∀ t : T₁, StackPoints.ofObj ((i.app (.mk (op T₁))).toFunctor.obj x₁) t = ξ)
      (g₁ : T₁ ⟶ Spec (substackFunctionField X W)),
      IsSpecOfField T₁ →
      c.2.2.2.1.app (op T₁) (g₁ ≫ fieldIso.hom ≫ V.fromSpecStalk (genericPoint V)) =
        pt c.1.left.obj ((c.2.1.left.app (.mk (op T₁))).toFunctor.obj x₁) →
      ∀ (T₂ : Scheme.{u}) (x₂ : W.W.toStack.toSchPseudofunctor.obj (.mk (op T₂)))
      (hT₂ : IsReduced T₂)
      (hx₂ : ∀ t : T₂, StackPoints.ofObj ((i.app (.mk (op T₂))).toFunctor.obj x₂) t = ξ)
      (g₂ : T₂ ⟶ Spec (substackFunctionField X W)),
      IsSpecOfField T₂ →
      c.2.2.2.1.app (op T₂) (g₂ ≫ fieldIso.hom ≫ V.fromSpecStalk (genericPoint V)) =
        pt c.1.left.obj ((c.2.1.left.app (.mk (op T₂))).toFunctor.obj x₂) →
      ∃ (M : Type u) (_ : Field M) (h₁ : Spec (CommRingCat.of M) ⟶ T₁)
        (h₂ : Spec (CommRingCat.of M) ⟶ T₂),
        h₁ ≫ g₁ = h₂ ≫ g₂ ∧
        Nonempty (((W.W.toStack.toSchPseudofunctor.map h₁.op.toLoc).toFunctor.obj x₁) ≅
          ((W.W.toStack.toSchPseudofunctor.map h₂.op.toLoc).toFunctor.obj x₂)) ∧
        (∀ t : Spec (CommRingCat.of M), StackPoints.ofObj
          ((i.app (.mk (op (Spec (CommRingCat.of M))))).toFunctor.obj
            ((W.W.toStack.toSchPseudofunctor.map h₁.op.toLoc).toFunctor.obj x₁)) t = ξ) ∧
        (∀ t : Spec (CommRingCat.of M), StackPoints.ofObj
          ((i.app (.mk (op (Spec (CommRingCat.of M))))).toFunctor.obj
            ((W.W.toStack.toSchPseudofunctor.map h₂.op.toLoc).toFunctor.obj x₂)) t = ξ) := by
  classical
  dsimp only
  intro T₁ x₁ _hT₁ hx₁ g₁ hField₁ hGen₁ T₂ x₂ _hT₂ hx₂ g₂ hField₂ hGen₂
  let c := selectedCoarseDenseAffineOpen X W
  let V := c.2.2.1
  haveI : IsIntegral V := (selectedCoarseDenseAffineOpen_properties X W).2.2
  let i := (ClosedSubstack.inclusionOver X W.W).left
  -- Pullback invariance of the stack point of an object.
  have hPull : ∀ {S U : Scheme.{u}} (q : U ⟶ S)
      (y : X.X.toSchPseudofunctor.obj (.mk (op S))) (t : U),
      StackPoints.ofObj ((X.X.toSchPseudofunctor.map q.op.toLoc).toFunctor.obj y) t =
        StackPoints.ofObj y (q t) := by
    intro S U q y t
    show (Quot.mk _ _) = (Quot.mk _ _)
    refine Quot.sound ⟨Spec (U.residueField t),
      ⟨U.residueField t, Field.toIsField _, ⟨Iso.refl _⟩⟩,
      𝟙 _, Spec.map (q.residueFieldMap t), ⟨?_⟩⟩
    have hComm : Spec.map (q.residueFieldMap t) ≫ S.fromSpecResidueField (q t) =
        U.fromSpecResidueField t ≫ q :=
      Scheme.Hom.SpecMap_residueFieldMap_fromSpecResidueField q t
    have hMid : q.op.toLoc ≫ (U.fromSpecResidueField t).op.toLoc =
        (S.fromSpecResidueField (q t)).op.toLoc ≫ (Spec.map (q.residueFieldMap t)).op.toLoc := by
      change (U.fromSpecResidueField t ≫ q).op.toLoc =
        (Spec.map (q.residueFieldMap t) ≫ S.fromSpecResidueField (q t)).op.toLoc
      rw [hComm]
    exact (Cat.Hom.toNatIso
        (X.X.toSchPseudofunctor.mapId (.mk (op (Spec (U.residueField t)))))).app _ ≪≫
      (Cat.Hom.toNatIso
        (X.X.toSchPseudofunctor.mapComp q.op.toLoc (U.fromSpecResidueField t).op.toLoc)).symm.app y ≪≫
      eqToIso (by rw [hMid]) ≪≫
      (Cat.Hom.toNatIso
        (X.X.toSchPseudofunctor.mapComp
          (S.fromSpecResidueField (q t)).op.toLoc
          (Spec.map (q.residueFieldMap t)).op.toLoc)).app y
  -- Two field points of the same stack point become isomorphic in X over a common field.
  obtain ⟨L, hL, p₁, p₂, _hLred, _hLp₁, _hLp₂, hIsoX⟩ :=
    coarseGenericSectionDescendsOnSubstack_commonFieldTest X W ξ T₁ T₂ x₁ x₂ hField₁ hx₁ hField₂ hx₂
  obtain ⟨K, hK, ⟨e⟩⟩ := hL
  let fieldIso : Spec (substackFunctionField X W) ≅ Spec V.functionField :=
    eqToIso (congrArg Spec (substackFunctionField_def X W))
  have hMapL : p₁ ≫ g₁ = p₂ ≫ g₂ := by
    apply (cancel_mono fieldIso.hom).mp
    simpa only [Category.assoc] using
      coarseGenericSectionDescendsOnSubstack_genericMapExtensionality
        X W T₁ T₂ x₁ x₂ (g₁ ≫ fieldIso.hom) (g₂ ≫ fieldIso.hom) L p₁ p₂ hIsoX
        (by simpa only [Category.assoc] using hGen₁)
        (by simpa only [Category.assoc] using hGen₂)
  -- Hence they are already isomorphic in W over L.
  have eW : (W.W.toStack.toSchPseudofunctor.map p₁.op.toLoc).toFunctor.obj x₁ ≅
      (W.W.toStack.toSchPseudofunctor.map p₂.op.toLoc).toFunctor.obj x₂ := by
    exact CategoryTheory.ObjectProperty.isoMk (W.W.objects.prop (.mk (op L)))
      (Classical.choice hIsoX)
  have pullCompW : ∀ {A B C : Scheme.{u}} (u' : A ⟶ B) (v : B ⟶ C)
      (o : W.W.toStack.toSchPseudofunctor.obj (.mk (op C))),
      ((W.W.toStack.toSchPseudofunctor.map (u' ≫ v).op.toLoc).toFunctor.obj o) ≅
        (W.W.toStack.toSchPseudofunctor.map u'.op.toLoc).toFunctor.obj
          ((W.W.toStack.toSchPseudofunctor.map v.op.toLoc).toFunctor.obj o) := by
    intro A B C u' v o
    let e' := W.W.toStack.toSchPseudofunctor.mapComp v.op.toLoc u'.op.toLoc
    exact {
      hom := e'.hom.toNatTrans.app o
      inv := e'.inv.toNatTrans.app o
      hom_inv_id := by simp
      inv_hom_id := by simp
    }
  have hPoint : ∀ {S : Scheme.{u}} (x : W.W.toStack.toSchPseudofunctor.obj (.mk (op S)))
      (hx : ∀ t : S, StackPoints.ofObj ((i.app (.mk (op S))).toFunctor.obj x) t = ξ)
      (q : Spec (CommRingCat.of ↥K) ⟶ S) (t : Spec (CommRingCat.of ↥K)),
      StackPoints.ofObj ((i.app (.mk (op (Spec (CommRingCat.of ↥K))))).toFunctor.obj
        ((W.W.toStack.toSchPseudofunctor.map q.op.toLoc).toFunctor.obj x)) t = ξ := by
    intro S x hx q t
    have hNat : ((i.app (.mk (op (Spec (CommRingCat.of ↥K))))).toFunctor.obj
          ((W.W.toStack.toSchPseudofunctor.map q.op.toLoc).toFunctor.obj x)) ≅
        (X.X.toSchPseudofunctor.map q.op.toLoc).toFunctor.obj
          ((i.app (.mk (op S))).toFunctor.obj x) :=
      (Cat.Hom.toNatIso (i.naturality q.op.toLoc)).app x
    exact (coarseGenericPoint_eq_of_iso _ _ hNat t).trans
      ((hPull q ((i.app (.mk (op S))).toFunctor.obj x) t).trans (hx (q t)))
  refine ⟨↥K, hK.toField, e.inv ≫ p₁, e.inv ≫ p₂, ?_, ⟨?_⟩, ?_, ?_⟩
  · calc (e.inv ≫ p₁) ≫ g₁ = e.inv ≫ (p₁ ≫ g₁) := Category.assoc e.inv p₁ g₁
      _ = e.inv ≫ (p₂ ≫ g₂) := by rw [hMapL]
      _ = (e.inv ≫ p₂) ≫ g₂ := (Category.assoc e.inv p₂ g₂).symm
  · exact pullCompW e.inv p₁ x₁ ≪≫
      ((W.W.toStack.toSchPseudofunctor.map e.inv.op.toLoc).toFunctor.mapIso eW) ≪≫
      (pullCompW e.inv p₂ x₂).symm
  · intro t
    exact hPoint x₁ hx₁ (e.inv ≫ p₁) t
  · intro t
    exact hPoint x₂ hx₂ (e.inv ≫ p₂) t

end HodgeAtoms.Stack

