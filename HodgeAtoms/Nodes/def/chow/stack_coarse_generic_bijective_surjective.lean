module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.stack_function_field
import HodgeAtoms.Nodes.«def».chow.stack_coarse_generic_factorization_exists
import HodgeAtoms.Nodes.«def».chow.stack_coarse_generic_point_eq_of_iso
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.closed_substack_inclusion_over
import HodgeAtoms.Nodes.«def».chow.stack_coarse_generic_section_descends_on_substack
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.substack_function_field_public.selectedCoarseDenseAffineOpen_properties
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.substack_function_field_public.substackFunctionField

@[expose] public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

open IntegralSubstack

universe u

/-- Surjectivity of any evaluation-compatible ring hom. -/
@[blueprint "stack_coarse_generic_bijective_surjective"]
theorem coarseGenericBijective_surjective {B : Scheme.{u}} [B.IsSeparated] [CompactSpace B]
    [IsLocallyNoetherian B]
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
    ∀ φ : substackFunctionField X W →+* functionField X.X ξ,
      (∀ f : substackFunctionField X W,
        ∀ (T : Scheme.{u}) (x : W.W.toStack.toSchPseudofunctor.obj (.mk (op T)))
          (hT : IsReduced T)
          (hx : ∀ t : T, StackPoints.ofObj ((i.app (.mk (op T))).toFunctor.obj x) t = ξ)
          (g : T ⟶ Spec V.functionField),
          c.2.2.2.1.app (op T) (g ≫ V.fromSpecStalk (genericPoint V)) =
            pt c.1.left.obj ((c.2.1.left.app (.mk (op T))).toFunctor.obj x) →
          (φ f).1 ⟨⟨T, (i.app (.mk (op T))).toFunctor.obj x⟩, hT, hx⟩ =
            g.appTop ((Scheme.ΓSpecIso V.functionField).inv f)) →
      Function.Surjective φ := by
  intro c V i φ hφ s
  letI : IsIntegral V := (selectedCoarseDenseAffineOpen_properties X W).2.2
  obtain ⟨f, hdesc⟩ := coarseGenericSectionDescendsOnSubstack X W ξ hξ s
  refine ⟨f, ?_⟩
  apply Subtype.ext
  funext a
  obtain ⟨⟨T, y⟩, hT, hy⟩ := a
  obtain ⟨x, g, hIso, hg⟩ :=
    coarseGenericFactorization_exists X W ξ hξ T y hT hy
  let hW : ∀ t : T, StackPoints.ofObj ((i.app (.mk (op T))).toFunctor.obj x) t = ξ := by
    intro t
    have hIso' : (i.app (.mk (op T))).toFunctor.obj x ≅ y := Classical.choice hIso
    have hEq := coarseGenericPoint_eq_of_iso
      ((i.app (.mk (op T))).toFunctor.obj x) y hIso' t
    exact hEq.trans (hy t)
  have hφx := hφ f T x hT hW g hg
  have hsx := hdesc T x hT hW g hg
  have hIso' : (i.app (.mk (op T))).toFunctor.obj x ≅ y := Classical.choice hIso
  have hIsoPull : y ≅ (X.X.toSchPseudofunctor.map (𝟙 T).op.toLoc).toFunctor.obj
      ((i.app (.mk (op T))).toFunctor.obj x) :=
    hIso'.symm.trans ((Cat.Hom.toNatIso (X.X.toSchPseudofunctor.mapId (.mk (op T)))).symm.app _)
  have hmem := s.property
  have hcompat := hmem ⟨⟨T, (i.app (.mk (op T))).toFunctor.obj x⟩, hT, hW⟩
      ⟨⟨T, y⟩, hT, hy⟩ (𝟙 T) ⟨hIsoPull⟩
  have hcompat' : s.1 ⟨⟨T, y⟩, hT, hy⟩ =
      s.1 ⟨⟨T, (i.app (.mk (op T))).toFunctor.obj x⟩, hT, hW⟩ := by
    simpa [Scheme.Hom.appTop] using hcompat
  have hφcompat := (φ f).property
      ⟨⟨T, (i.app (.mk (op T))).toFunctor.obj x⟩, hT, hW⟩
      ⟨⟨T, y⟩, hT, hy⟩ (𝟙 T) ⟨hIsoPull⟩
  have hφcompat' : (φ f).1 ⟨⟨T, y⟩, hT, hy⟩ =
      (φ f).1 ⟨⟨T, (i.app (.mk (op T))).toFunctor.obj x⟩, hT, hW⟩ := by
    simpa [Scheme.Hom.appTop] using hφcompat
  calc
    (φ f).1 ⟨⟨T, y⟩, hT, hy⟩ =
        (φ f).1 ⟨⟨T, (i.app (.mk (op T))).toFunctor.obj x⟩, hT, hW⟩ := hφcompat'
    _ = g.appTop ((Scheme.ΓSpecIso V.functionField).inv f) := hφx
    _ = s.1 ⟨⟨T, (i.app (.mk (op T))).toFunctor.obj x⟩, hT, hW⟩ := hsx.symm
    _ = s.1 ⟨⟨T, y⟩, hT, hy⟩ := hcompat'.symm

end HodgeAtoms.Stack
