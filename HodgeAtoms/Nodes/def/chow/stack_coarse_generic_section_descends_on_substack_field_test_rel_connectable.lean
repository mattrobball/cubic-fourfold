module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.closed_substack_inclusion_over
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.substack_function_field_public.selectedCoarseDenseAffineOpen_properties
import HodgeAtoms.Nodes.«def».chow.stack_coarse_generic_point_eq_of_iso
import HodgeAtoms.Nodes.«def».chow.stack_coarse_generic_section_descends_on_substack_field_test_connectable
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.geometric_point_bijection.api
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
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

/-- Alignment of the two pullbacks of one field-valued test object along two maps to its
field-valued base that agree over the coarse function field: after a further field
extension (by a single map), the two pullbacks are isomorphic in the substack. This is
the residual-gerbe connectivity for a single object (Stacks Project, tag 06QK) relative
to the common coarse map. -/
private theorem coarseGenericSectionDescendsOnSubstack_fieldTestSameObjectAlign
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
    let i := (ClosedSubstack.inclusionOver X W.W).left
    ∀ (T : Scheme.{u}) (z : W.W.toStack.toSchPseudofunctor.obj (.mk (op T)))
      (hz : ∀ t : T, StackPoints.ofObj ((i.app (.mk (op T))).toFunctor.obj z) t = ξ)
      (g : T ⟶ Spec V.functionField),
      IsSpecOfField T →
      c.2.2.2.1.app (op T) (g ≫ V.fromSpecStalk (genericPoint V)) =
        pt c.1.left.obj ((c.2.1.left.app (.mk (op T))).toFunctor.obj z) →
      ∀ (M : Type u) (_ : Field M) (h₁ h₂ : Spec (CommRingCat.of M) ⟶ T),
      h₁ ≫ g = h₂ ≫ g →
      ∃ (N : Type u) (_ : Field N) (k : Spec (CommRingCat.of N) ⟶ Spec (CommRingCat.of M)),
        Nonempty (((W.W.toStack.toSchPseudofunctor.map (k ≫ h₁).op.toLoc).toFunctor.obj z) ≅
          ((W.W.toStack.toSchPseudofunctor.map (k ≫ h₂).op.toLoc).toFunctor.obj z)) := by
  classical
  dsimp only
  intro T z _hz g _hField hGen M hM h₁ h₂ hagree
  letI := hM
  let c := selectedCoarseDenseAffineOpen X W
  let V := c.2.2.1
  haveI : IsIntegral V := (selectedCoarseDenseAffineOpen_properties X W).2.2
  let π := c.2.1.left
  let j := c.2.2.2.1
  -- The single field extension: the algebraic closure of `M`.
  let a : Spec (CommRingCat.of (AlgebraicClosure M)) ⟶ Spec (CommRingCat.of M) :=
    Spec.map (CommRingCat.ofHom (algebraMap M (AlgebraicClosure M)))
  let q₁ := a ≫ h₁
  let q₂ := a ≫ h₂
  -- The coarse map of `W` is a bijection on geometric points.
  have hBij : IsGeometricPointBijection W.W.toStack c.1.left π :=
    c.2.2.2.2.2.2.2.1.2
  -- Pullbacks of the generic coarse point agree.
  have hNat : ∀ (q : Spec (CommRingCat.of (AlgebraicClosure M)) ⟶ T),
      pt c.1.left.obj
          ((π.app (.mk (op (Spec (CommRingCat.of (AlgebraicClosure M)))))).toFunctor.obj
            ((W.W.toStack.toSchPseudofunctor.map q.op.toLoc).toFunctor.obj z)) =
        c.1.left.obj.map q.op
          (pt c.1.left.obj ((π.app (.mk (op T))).toFunctor.obj z)) := by
    intro q
    have hIso := (Cat.Hom.toNatIso (π.naturality q.op.toLoc)).app z
    exact hom_eq c.1.left.obj hIso.hom
  have hJ : ∀ (q : Spec (CommRingCat.of (AlgebraicClosure M)) ⟶ T),
      c.1.left.obj.map q.op
          (ConcreteCategory.hom (j.app (op T))
            (g ≫ V.fromSpecStalk (genericPoint V))) =
        ConcreteCategory.hom (j.app (op (Spec (CommRingCat.of (AlgebraicClosure M)))))
          (q ≫ (g ≫ V.fromSpecStalk (genericPoint V))) := by
    intro q
    have h : ConcreteCategory.hom (j.app (op T) ≫ c.1.left.obj.map q.op)
          (g ≫ V.fromSpecStalk (genericPoint V)) =
        ConcreteCategory.hom ((yoneda.obj V).map q.op ≫
            j.app (op (Spec (CommRingCat.of (AlgebraicClosure M)))))
          (g ≫ V.fromSpecStalk (genericPoint V)) := by
      rw [j.naturality q.op]
    simpa using h
  have hGen' : ConcreteCategory.hom (j.app (op T))
        (g ≫ V.fromSpecStalk (genericPoint V)) =
      pt c.1.left.obj ((π.app (.mk (op T))).toFunctor.obj z) := hGen
  have hqg : q₁ ≫ (g ≫ V.fromSpecStalk (genericPoint V)) =
      q₂ ≫ (g ≫ V.fromSpecStalk (genericPoint V)) := by
    have hag : q₁ ≫ g = q₂ ≫ g := by
      calc q₁ ≫ g = a ≫ (h₁ ≫ g) := Category.assoc a h₁ g
        _ = a ≫ (h₂ ≫ g) := by rw [hagree]
        _ = q₂ ≫ g := (Category.assoc a h₂ g).symm
    calc q₁ ≫ (g ≫ V.fromSpecStalk (genericPoint V))
        = (q₁ ≫ g) ≫ V.fromSpecStalk (genericPoint V) :=
          (Category.assoc q₁ g (V.fromSpecStalk (genericPoint V))).symm
      _ = (q₂ ≫ g) ≫ V.fromSpecStalk (genericPoint V) := by rw [hag]
      _ = q₂ ≫ (g ≫ V.fromSpecStalk (genericPoint V)) :=
          Category.assoc q₂ g (V.fromSpecStalk (genericPoint V))
  -- Both pullbacks have the same coarse point over the algebraic closure.
  have heq : pt c.1.left.obj
        ((π.app (.mk (op (Spec (CommRingCat.of (AlgebraicClosure M)))))).toFunctor.obj
          ((W.W.toStack.toSchPseudofunctor.map q₁.op.toLoc).toFunctor.obj z)) =
      pt c.1.left.obj
        ((π.app (.mk (op (Spec (CommRingCat.of (AlgebraicClosure M)))))).toFunctor.obj
          ((W.W.toStack.toSchPseudofunctor.map q₂.op.toLoc).toFunctor.obj z)) := by
    calc pt c.1.left.obj
            ((π.app (.mk (op (Spec (CommRingCat.of (AlgebraicClosure M)))))).toFunctor.obj
              ((W.W.toStack.toSchPseudofunctor.map q₁.op.toLoc).toFunctor.obj z))
        = c.1.left.obj.map q₁.op
            (pt c.1.left.obj ((π.app (.mk (op T))).toFunctor.obj z)) := hNat q₁
      _ = c.1.left.obj.map q₁.op
            (ConcreteCategory.hom (j.app (op T))
              (g ≫ V.fromSpecStalk (genericPoint V))) := by rw [← hGen']
      _ = ConcreteCategory.hom (j.app (op (Spec (CommRingCat.of (AlgebraicClosure M)))))
            (q₁ ≫ (g ≫ V.fromSpecStalk (genericPoint V))) := hJ q₁
      _ = ConcreteCategory.hom (j.app (op (Spec (CommRingCat.of (AlgebraicClosure M)))))
            (q₂ ≫ (g ≫ V.fromSpecStalk (genericPoint V))) := by rw [hqg]
      _ = c.1.left.obj.map q₂.op
            (ConcreteCategory.hom (j.app (op T))
              (g ≫ V.fromSpecStalk (genericPoint V))) := (hJ q₂).symm
      _ = c.1.left.obj.map q₂.op
            (pt c.1.left.obj ((π.app (.mk (op T))).toFunctor.obj z)) := by rw [hGen']
      _ = pt c.1.left.obj
            ((π.app (.mk (op (Spec (CommRingCat.of (AlgebraicClosure M)))))).toFunctor.obj
              ((W.W.toStack.toSchPseudofunctor.map q₂.op.toLoc).toFunctor.obj z)) :=
          (hNat q₂).symm
  have hIso : Nonempty
      (((W.W.toStack.toSchPseudofunctor.map q₁.op.toLoc).toFunctor.obj z) ≅
        ((W.W.toStack.toSchPseudofunctor.map q₂.op.toLoc).toFunctor.obj z)) :=
    IsGeometricPointBijection.nonempty_iso_obj hBij (AlgebraicClosure M) heq
  exact ⟨AlgebraicClosure M, inferInstance, a, hIso⟩

/-- Two field-valued test objects over the same base become isomorphic after a field
extension when their maps to the coarse function field agree. This is the connectivity of
the residual gerbe at the generic point relative to that common map (Stacks Project, tag
06QK), stated for tests of the substack over a common field-valued scheme. -/
@[blueprint "stack_coarse_generic_section_descends_on_substack_field_test_rel_connectable"]
theorem coarseGenericSectionDescendsOnSubstack_fieldTestRelConnectable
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
    let i := (ClosedSubstack.inclusionOver X W.W).left
    ∀ (T : Scheme.{u}) (x₁ : W.W.toStack.toSchPseudofunctor.obj (.mk (op T)))
      (hx₁ : ∀ t : T, StackPoints.ofObj ((i.app (.mk (op T))).toFunctor.obj x₁) t = ξ)
      (g : T ⟶ Spec V.functionField),
      IsSpecOfField T →
      c.2.2.2.1.app (op T) (g ≫ V.fromSpecStalk (genericPoint V)) =
        pt c.1.left.obj ((c.2.1.left.app (.mk (op T))).toFunctor.obj x₁) →
      ∀ (x₂ : W.W.toStack.toSchPseudofunctor.obj (.mk (op T)))
      (g₂ : T ⟶ Spec V.functionField),
      (∀ t : T, StackPoints.ofObj ((i.app (.mk (op T))).toFunctor.obj x₂) t = ξ) →
      c.2.2.2.1.app (op T) (g₂ ≫ V.fromSpecStalk (genericPoint V)) =
        pt c.1.left.obj ((c.2.1.left.app (.mk (op T))).toFunctor.obj x₂) →
      g = g₂ →
      ∃ (M : Type u) (_ : Field M) (h : Spec (CommRingCat.of M) ⟶ T),
        Nonempty (((W.W.toStack.toSchPseudofunctor.map h.op.toLoc).toFunctor.obj x₁) ≅
          ((W.W.toStack.toSchPseudofunctor.map h.op.toLoc).toFunctor.obj x₂)) ∧
        (∀ t : Spec (CommRingCat.of M), StackPoints.ofObj
          ((i.app (.mk (op (Spec (CommRingCat.of M))))).toFunctor.obj
            ((W.W.toStack.toSchPseudofunctor.map h.op.toLoc).toFunctor.obj x₁)) t = ξ) ∧
        (∀ t : Spec (CommRingCat.of M), StackPoints.ofObj
          ((i.app (.mk (op (Spec (CommRingCat.of M))))).toFunctor.obj
            ((W.W.toStack.toSchPseudofunctor.map h.op.toLoc).toFunctor.obj x₂)) t = ξ) := by
  classical
  dsimp only
  intro T x₁ hx₁ g hField hGen₁ x₂ g₂ hx₂ hGen₂ hgg
  subst hgg
  let c := selectedCoarseDenseAffineOpen X W
  let V := c.2.2.1
  haveI : IsIntegral V := (selectedCoarseDenseAffineOpen_properties X W).2.2
  let i := (ClosedSubstack.inclusionOver X W.W).left
  have hTred : IsReduced T := by
    obtain ⟨K, hK, ⟨e⟩⟩ := hField
    let _ : Field K := hK.toField
    exact ObjectProperty.prop_of_iso (C := Scheme) (IsReduced ·) e.symm (by infer_instance)
  -- The two-object connectivity over two maps to the common field-valued base.
  let fieldIso : Spec (substackFunctionField X W) ≅ Spec V.functionField :=
    eqToIso (congrArg Spec (substackFunctionField_def X W))
  obtain ⟨M, hM, h₁, h₂, hagree, ⟨eW12⟩, _hpt₁, _hpt₂⟩ :=
    coarseGenericSectionDescendsOnSubstack_fieldTestConnectable X W ξ hξ
      T x₁ hTred hx₁ (g ≫ fieldIso.inv) hField
      (by simpa only [fieldIso, Category.assoc, Iso.inv_hom_id_assoc] using hGen₁)
      T x₂ hTred hx₂ (g ≫ fieldIso.inv) hField
      (by simpa only [fieldIso, Category.assoc, Iso.inv_hom_id_assoc] using hGen₂)
  have hagreeV : h₁ ≫ g = h₂ ≫ g := by
    simpa only [Category.assoc, Iso.inv_hom_id, Category.comp_id] using
      congrArg (· ≫ fieldIso.hom) hagree
  letI := hM
  -- Align the two pullbacks of `x₂` along `h₁` and `h₂` over a further field extension.
  obtain ⟨N, hN, k, ⟨eAlign⟩⟩ :=
    coarseGenericSectionDescendsOnSubstack_fieldTestSameObjectAlign
      X W ξ hξ T x₂ hx₂ g hField hGen₂ M hM h₁ h₂ hagreeV
  letI := hN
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
  have hPoint : ∀ {S : Scheme.{u}} {N : Type u} [Field N]
      (x : W.W.toStack.toSchPseudofunctor.obj (.mk (op S)))
      (hx : ∀ t : S, StackPoints.ofObj ((i.app (.mk (op S))).toFunctor.obj x) t = ξ)
      (q : Spec (CommRingCat.of N) ⟶ S) (t : Spec (CommRingCat.of N)),
      StackPoints.ofObj ((i.app (.mk (op (Spec (CommRingCat.of N))))).toFunctor.obj
        ((W.W.toStack.toSchPseudofunctor.map q.op.toLoc).toFunctor.obj x)) t = ξ := by
    intro S N _ x hx q t
    have hNat : ((i.app (.mk (op (Spec (CommRingCat.of N))))).toFunctor.obj
          ((W.W.toStack.toSchPseudofunctor.map q.op.toLoc).toFunctor.obj x)) ≅
        (X.X.toSchPseudofunctor.map q.op.toLoc).toFunctor.obj
          ((i.app (.mk (op S))).toFunctor.obj x) :=
      (Cat.Hom.toNatIso (i.naturality q.op.toLoc)).app x
    exact (coarseGenericPoint_eq_of_iso _ _ hNat t).trans
      ((hPull q ((i.app (.mk (op S))).toFunctor.obj x) t).trans (hx (q t)))
  refine ⟨N, hN, k ≫ h₁, ⟨?_⟩, ?_, ?_⟩
  · exact pullCompW k h₁ x₁ ≪≫
      ((W.W.toStack.toSchPseudofunctor.map k.op.toLoc).toFunctor.mapIso eW12) ≪≫
      (pullCompW k h₂ x₂).symm ≪≫ eAlign.symm
  · intro t
    exact hPoint x₁ hx₁ (k ≫ h₁) t
  · intro t
    exact hPoint x₂ hx₂ (k ≫ h₁) t

end HodgeAtoms.Stack
