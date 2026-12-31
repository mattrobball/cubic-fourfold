module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.closed_substack_inclusion_over
import HodgeAtoms.Nodes.«def».chow.stack_coarse_generic_factorization_exists
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.substack_function_field_public.selectedCoarseDenseAffineOpen_properties

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

open IntegralSubstack

universe u

/-- The generic residual point has a field-valued test in the substack. -/
@[blueprint "stack_coarse_generic_section_descends_on_substack_generic_field_test_exists"]
theorem coarseGenericSectionDescendsOnSubstack_genericFieldTestExists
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
    ∃ (T : Scheme.{u}) (x : W.W.toStack.toSchPseudofunctor.obj (.mk (op T)))
      (hT : IsReduced T)
      (hx : ∀ t : T, StackPoints.ofObj ((i.app (.mk (op T))).toFunctor.obj x) t = ξ)
      (g : T ⟶ Spec V.functionField),
      IsSpecOfField T ∧
        c.2.2.2.1.app (op T) (g ≫ V.fromSpecStalk (genericPoint V)) =
          pt c.1.left.obj ((c.2.1.left.app (.mk (op T))).toFunctor.obj x) := by
  classical
  let c := selectedCoarseDenseAffineOpen X W
  let V := c.2.2.1
  let _ : IsIntegral V := (selectedCoarseDenseAffineOpen_properties X W).2.2
  let i := (ClosedSubstack.inclusionOver X W.W).left
  obtain ⟨U, t, hEtale, hSurjective, hclosure⟩ := hξ
  have hξmem : ξ ∈ Set.range (StackPoints.ofScheme (t.vcomp i)) := by
    rw [← hclosure]
    exact subset_closure rfl
  obtain ⟨u, hu⟩ := hξmem
  let T := Spec (U.residueField u)
  let z := (t.vcomp i).app (.mk (op U)) |>.toFunctor.obj
    (show ULift.{u + 1} (Discrete (U ⟶ U)) from ⟨⟨𝟙 U⟩⟩)
  let y := (X.X.toSchPseudofunctor.map (U.fromSpecResidueField u).op.toLoc).toFunctor.obj z
  have hT : IsReduced T := by infer_instance
  have hTfield : IsSpecOfField T :=
    ⟨U.residueField u, Field.toIsField _, ⟨Iso.refl _⟩⟩
  let s₀ : T := Classical.choice (inferInstance : Nonempty T)
  have hEq : StackPoints.ofObj y s₀ = StackPoints.ofObj z u := by
    apply Quot.sound
    let L := Spec (T.residueField s₀)
    let f := T.fromSpecResidueField s₀
    refine ⟨L, ⟨T.residueField s₀, Field.toIsField _, ⟨Iso.refl _⟩⟩,
      𝟙 L, f, ?_⟩
    exact ⟨(Cat.Hom.toNatIso (X.X.toSchPseudofunctor.mapId (.mk (op L)))).app
      ((X.X.toSchPseudofunctor.map f.op.toLoc).toFunctor.obj y)⟩
  have hy : ∀ s : T, StackPoints.ofObj y s = ξ := by
    intro s
    have hs : s = s₀ := Subsingleton.elim _ _
    subst s
    exact hEq.trans hu
  obtain ⟨x, g, hxy, hg⟩ :=
    (coarseGenericFactorization_exists X W ξ ⟨U, t, hEtale, hSurjective, hclosure⟩)
      T y hT hy
  have hx : ∀ s : T, StackPoints.ofObj ((i.app (.mk (op T))).toFunctor.obj x) s = ξ := by
    intro s
    obtain ⟨e⟩ := hxy
    have hxs :
        StackPoints.ofObj ((i.app (.mk (op T))).toFunctor.obj x) s =
          StackPoints.ofObj y s := by
      apply Quot.sound
      refine ⟨Spec (T.residueField s),
        ⟨T.residueField s, Field.toIsField _, ⟨Iso.refl _⟩⟩,
        𝟙 (Spec (T.residueField s)), 𝟙 (Spec (T.residueField s)), ?_⟩
      exact ⟨(X.X.toSchPseudofunctor.map (𝟙 (Spec (T.residueField s))).op.toLoc).toFunctor.mapIso
        ((X.X.toSchPseudofunctor.map (T.fromSpecResidueField s).op.toLoc).toFunctor.mapIso e)⟩
    exact hxs.trans (hy s)
  exact ⟨T, x, hT, hx, g, hTfield, hg⟩

end HodgeAtoms.Stack
