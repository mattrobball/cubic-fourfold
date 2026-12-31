module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.stack_function_field
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.closed_substack_inclusion_over
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.substack_function_field_public.selectedCoarseDenseAffineOpen_properties
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.substack_function_field_public.substackFunctionField

@[expose] public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

open IntegralSubstack

universe u

/-- Injectivity of any evaluation-compatible ring hom. -/
@[blueprint "stack_coarse_generic_bijective_injective"]
theorem coarseGenericBijective_injective {B : Scheme.{u}} [B.IsSeparated] [CompactSpace B]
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
      Function.Injective φ := by
  classical
  dsimp only
  intro φ hCompat
  let A := {a : (T : Scheme.{u}) × X.X.toSchPseudofunctor.obj (.mk (op T)) //
    IsReduced a.1 ∧ ∀ t : a.1, StackPoints.ofObj a.2 t = ξ}
  have hIdx : ∃ a : A, Nonempty a.1.1 := by
    obtain ⟨U, t, hEt, hSurj, hcl⟩ := hξ
    let i := (ClosedSubstack.inclusionOver X W.W).left
    have hξmem : ξ ∈ Set.range (StackPoints.ofScheme (t.vcomp i)) := by
      rw [← hcl]
      exact subset_closure rfl
    obtain ⟨u, hu⟩ := hξmem
    let z := (t.vcomp i).app (.mk (op U)) |>.toFunctor.obj
      (show ULift.{u + 1} (Discrete (U ⟶ U)) from ⟨⟨𝟙 U⟩⟩)
    let T := Spec (U.residueField u)
    let y := (X.X.toSchPseudofunctor.map (U.fromSpecResidueField u).op.toLoc).toFunctor.obj z
    have hT : IsReduced T := by infer_instance
    refine ⟨⟨⟨T, y⟩, hT, ?_⟩, ⟨Classical.choice (inferInstance : Nonempty T)⟩⟩
    intro s
    have hs : s = Classical.choice (inferInstance : Nonempty T) := Subsingleton.elim _ _
    subst s
    change StackPoints.ofObj y (Classical.choice (inferInstance : Nonempty T)) = ξ
    have hEq : StackPoints.ofObj y (Classical.choice (inferInstance : Nonempty T)) =
        StackPoints.ofObj z u := by
      apply Quot.sound
      let L := Spec (T.residueField (Classical.choice (inferInstance : Nonempty T)))
      let s := Classical.choice (inferInstance : Nonempty T)
      let f := T.fromSpecResidueField s
      refine ⟨L, ⟨T.residueField s, Field.toIsField _, ⟨Iso.refl _⟩⟩,
        𝟙 L, f, ?_⟩
      exact ⟨(Cat.Hom.toNatIso (X.X.toSchPseudofunctor.mapId (.mk (op L)))).app
        ((X.X.toSchPseudofunctor.map f.op.toLoc).toFunctor.obj y)⟩
    exact hEq.trans hu
  have htarget : Nontrivial ↥(functionField X.X ξ) := by
    obtain ⟨a, ⟨t⟩⟩ := hIdx
    letI : Nonempty a.1.1 := ⟨t⟩
    refine ⟨⟨0, 1, ?_⟩⟩
    intro h
    have hv := congrFun (congrArg Subtype.val h) a
    change (0 : Γ(a.1.1, ⊤)) = 1 at hv
    exact zero_ne_one hv
  let V := (selectedCoarseDenseAffineOpen X W).2.2.1
  letI : IsIntegral V := (selectedCoarseDenseAffineOpen_properties X W).2.2
  letI : Field ↥(substackFunctionField X W) := by
    unfold substackFunctionField
    infer_instance
  intro a b hab
  by_contra hne
  have hsub : a - b ≠ 0 := sub_ne_zero.mpr hne
  have hzero : φ (a - b) = 0 := by rw [map_sub, hab, sub_self]
  have hone : φ 1 = 0 := by
    calc
      φ 1 = φ ((a - b)⁻¹ * (a - b)) := by rw [inv_mul_cancel₀ hsub]
      _ = φ ((a - b)⁻¹) * φ (a - b) := map_mul φ _ _
      _ = 0 := by rw [hzero]; simp
  exact one_ne_zero ((φ.map_one).symm.trans hone)


end HodgeAtoms.Stack
