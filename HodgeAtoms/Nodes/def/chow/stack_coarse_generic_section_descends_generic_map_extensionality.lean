module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.closed_substack_inclusion_over
import Mathlib.CategoryTheory.Limits.FunctorCategory.EpiMono
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.substack_function_field_public.selectedCoarseDenseAffineOpen_properties
import Mathlib.CategoryTheory.Limits.Shapes.Countable

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

open IntegralSubstack

universe u

/-- A common-field isomorphism makes two generic coarse maps determine the same function-field map. -/
@[blueprint "stack_coarse_generic_section_descends_generic_map_extensionality"]
theorem coarseGenericSectionDescendsOnSubstack_genericMapExtensionality
    {B : Scheme.{u}} [B.IsSeparated] [CompactSpace B] [IsLocallyNoetherian B]
    (X : StackOver B) (W : IntegralClosedSubstack X) :
    let c := selectedCoarseDenseAffineOpen X W
    let V := c.2.2.1
    letI : IsIntegral V := (selectedCoarseDenseAffineOpen_properties X W).2.2
    ∀ (T₀ T : Scheme.{u})
      (x₀ : W.W.toStack.toSchPseudofunctor.obj (.mk (op T₀)))
      (x : W.W.toStack.toSchPseudofunctor.obj (.mk (op T)))
      (g₀ : T₀ ⟶ Spec V.functionField) (g : T ⟶ Spec V.functionField)
      (L : Scheme.{u}) (p₀ : L ⟶ T₀) (p : L ⟶ T),
      Nonempty ((X.X.toSchPseudofunctor.map p₀.op.toLoc).toFunctor.obj
        (((ClosedSubstack.inclusionOver X W.W).left.app (.mk (op T₀))).toFunctor.obj x₀) ≅
        (X.X.toSchPseudofunctor.map p.op.toLoc).toFunctor.obj
          (((ClosedSubstack.inclusionOver X W.W).left.app (.mk (op T))).toFunctor.obj x)) →
      c.2.2.2.1.app (op T₀) (g₀ ≫ V.fromSpecStalk (genericPoint V)) =
        pt c.1.left.obj ((c.2.1.left.app (.mk (op T₀))).toFunctor.obj x₀) →
      c.2.2.2.1.app (op T) (g ≫ V.fromSpecStalk (genericPoint V)) =
        pt c.1.left.obj ((c.2.1.left.app (.mk (op T))).toFunctor.obj x) →
      p₀ ≫ g₀ = p ≫ g := by
  classical
  dsimp only
  intro T₀ T x₀ x g₀ g L p₀ p hIso hGen₀ hGen
  let c := selectedCoarseDenseAffineOpen X W
  let V := c.2.2.1
  letI : IsIntegral V := (selectedCoarseDenseAffineOpen_properties X W).2.2
  let i := (ClosedSubstack.inclusionOver X W.W).left
  -- The pulled-back W-objects are isomorphic, since their X-images are.
  have eW : (W.W.toStack.toSchPseudofunctor.map p₀.op.toLoc).toFunctor.obj x₀ ≅
      (W.W.toStack.toSchPseudofunctor.map p.op.toLoc).toFunctor.obj x := by
    have eX := Classical.choice hIso
    exact (CategoryTheory.ObjectProperty.isoMk (W.W.objects.prop (.mk (op L))) eX)
  let π := c.2.1.left
  have eM : (π.app (.mk (op L))).toFunctor.obj
        ((W.W.toStack.toSchPseudofunctor.map p₀.op.toLoc).toFunctor.obj x₀) ≅
      (π.app (.mk (op L))).toFunctor.obj
        ((W.W.toStack.toSchPseudofunctor.map p.op.toLoc).toFunctor.obj x) :=
    (π.app (.mk (op L))).toFunctor.mapIso eW
  -- Pullbacks of the generic coarse points agree.
  have hNat₀ : pt c.1.left.obj
        ((π.app (.mk (op L))).toFunctor.obj
          ((W.W.toStack.toSchPseudofunctor.map p₀.op.toLoc).toFunctor.obj x₀)) =
      c.1.left.obj.map p₀.op
        (pt c.1.left.obj ((π.app (.mk (op T₀))).toFunctor.obj x₀)) := by
    have hIso := (Cat.Hom.toNatIso (π.naturality p₀.op.toLoc)).app x₀
    have hEq := hom_eq c.1.left.obj hIso.hom
    exact hEq
  have hNat : pt c.1.left.obj
        ((π.app (.mk (op L))).toFunctor.obj
          ((W.W.toStack.toSchPseudofunctor.map p.op.toLoc).toFunctor.obj x)) =
      c.1.left.obj.map p.op
        (pt c.1.left.obj ((π.app (.mk (op T))).toFunctor.obj x)) := by
    have hIso := (Cat.Hom.toNatIso (π.naturality p.op.toLoc)).app x
    have hEq := hom_eq c.1.left.obj hIso.hom
    exact hEq
  let j := c.2.2.2.1
  have hJ₀ : c.1.left.obj.map p₀.op
        (ConcreteCategory.hom (j.app (op T₀))
          (g₀ ≫ V.fromSpecStalk (genericPoint V))) =
      ConcreteCategory.hom (j.app (op L))
        (p₀ ≫ (g₀ ≫ V.fromSpecStalk (genericPoint V))) := by
    have h : ConcreteCategory.hom (j.app (op T₀) ≫ c.1.left.obj.map p₀.op)
          (g₀ ≫ V.fromSpecStalk (genericPoint V)) =
        ConcreteCategory.hom ((yoneda.obj V).map p₀.op ≫ j.app (op L))
          (g₀ ≫ V.fromSpecStalk (genericPoint V)) := by
      rw [j.naturality p₀.op]
    simpa using h
  have hJ : c.1.left.obj.map p.op
        (ConcreteCategory.hom (j.app (op T))
          (g ≫ V.fromSpecStalk (genericPoint V))) =
      ConcreteCategory.hom (j.app (op L))
        (p ≫ (g ≫ V.fromSpecStalk (genericPoint V))) := by
    have h : ConcreteCategory.hom (j.app (op T) ≫ c.1.left.obj.map p.op)
          (g ≫ V.fromSpecStalk (genericPoint V)) =
        ConcreteCategory.hom ((yoneda.obj V).map p.op ≫ j.app (op L))
          (g ≫ V.fromSpecStalk (genericPoint V)) := by
      rw [j.naturality p.op]
    simpa using h
  have hGen₀' : ConcreteCategory.hom (j.app (op T₀))
        (g₀ ≫ V.fromSpecStalk (genericPoint V)) =
      pt c.1.left.obj ((π.app (.mk (op T₀))).toFunctor.obj x₀) := hGen₀
  have hGen' : ConcreteCategory.hom (j.app (op T))
        (g ≫ V.fromSpecStalk (genericPoint V)) =
      pt c.1.left.obj ((π.app (.mk (op T))).toFunctor.obj x) := hGen
  have hPt : pt c.1.left.obj
        ((π.app (.mk (op L))).toFunctor.obj
          ((W.W.toStack.toSchPseudofunctor.map p₀.op.toLoc).toFunctor.obj x₀)) =
      pt c.1.left.obj
        ((π.app (.mk (op L))).toFunctor.obj
          ((W.W.toStack.toSchPseudofunctor.map p.op.toLoc).toFunctor.obj x)) :=
    hom_eq c.1.left.obj eM.hom
  have hPullPt : c.1.left.obj.map p₀.op
        (pt c.1.left.obj ((π.app (.mk (op T₀))).toFunctor.obj x₀)) =
      c.1.left.obj.map p.op
        (pt c.1.left.obj ((π.app (.mk (op T))).toFunctor.obj x)) := by
    rw [← hNat₀, ← hNat, hPt]
  have hJeq : ConcreteCategory.hom (j.app (op L))
        (p₀ ≫ (g₀ ≫ V.fromSpecStalk (genericPoint V))) =
      ConcreteCategory.hom (j.app (op L))
        (p ≫ (g ≫ V.fromSpecStalk (genericPoint V))) := by
    calc ConcreteCategory.hom (j.app (op L))
            (p₀ ≫ (g₀ ≫ V.fromSpecStalk (genericPoint V)))
        = c.1.left.obj.map p₀.op
            (ConcreteCategory.hom (j.app (op T₀))
              (g₀ ≫ V.fromSpecStalk (genericPoint V))) := hJ₀.symm
      _ = c.1.left.obj.map p₀.op
            (pt c.1.left.obj ((π.app (.mk (op T₀))).toFunctor.obj x₀)) := by
          rw [hGen₀']
      _ = c.1.left.obj.map p.op
            (pt c.1.left.obj ((π.app (.mk (op T))).toFunctor.obj x)) := hPullPt
      _ = c.1.left.obj.map p.op
            (ConcreteCategory.hom (j.app (op T))
              (g ≫ V.fromSpecStalk (genericPoint V))) := by
          rw [← hGen']
      _ = ConcreteCategory.hom (j.app (op L))
            (p ≫ (g ≫ V.fromSpecStalk (genericPoint V))) := hJ
  have hjProof : (@IsOpenImmersion).presheaf j := c.2.2.2.2.2.2.2.2.2.1
  have hjMono : Mono j := by
    have hOpenMono : @IsOpenImmersion ≤ MorphismProperty.monomorphisms Scheme.{u} :=
      IsOpenImmersion.le_monomorphisms
    have hj' : (MorphismProperty.monomorphisms Scheme.{u}).presheaf j :=
      MorphismProperty.relative_monotone (F := yoneda) hOpenMono j hjProof
    exact MorphismProperty.presheaf_monomorphisms_le_monomorphisms j hj'
  have hV : p₀ ≫ (g₀ ≫ V.fromSpecStalk (genericPoint V)) =
      p ≫ (g ≫ V.fromSpecStalk (genericPoint V)) := by
    haveI : Mono (j.app (op L)) := (Iff.mp (NatTrans.mono_iff_mono_app j) hjMono) (op L)
    have hInj : Function.Injective (ConcreteCategory.hom (j.app (op L))) :=
      (Iff.mp (CategoryTheory.mono_iff_injective (j.app (op L))))
        (inferInstance : Mono (j.app (op L)))
    exact hInj hJeq
  have hCancel : (p₀ ≫ g₀) ≫ V.fromSpecStalk (genericPoint V) =
      (p ≫ g) ≫ V.fromSpecStalk (genericPoint V) := by
    rw [Category.assoc, Category.assoc]
    exact hV
  haveI : Mono (V.fromSpecStalk (genericPoint V)) := inferInstance
  exact (cancel_mono (V.fromSpecStalk (genericPoint V))).mp hCancel

end HodgeAtoms.Stack
