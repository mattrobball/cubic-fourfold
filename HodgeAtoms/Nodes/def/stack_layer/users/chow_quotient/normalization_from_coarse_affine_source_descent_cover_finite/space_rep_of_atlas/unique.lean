module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.representation_projection
import HodgeAtoms.Nodes.«def».stack_layer.representation_projection.toBase_app
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points_public.pointOf_eq_iff
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points_public.pointOf_restrict

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- Two representations of the same 2-fibre product `F ×_G h_T` by algebraic spaces have
isomorphic representing spaces, by an isomorphism compatible with the projections to `h_T`.

Direct argument (not Stacks Tag 0041, which proves existence of 2-fibre products): over each
`b`, send `x : X₁(b)` to the point of `R₂.objOf x` under `R₂`; the inverse map is symmetric, the
two composites are the identity by `pointOf_objOf` and `pointOf_eq_iff`, naturality in `b`
follows from `R₁.naturality` and `pointOf_restrict`, and compatibility with the projections to
`h_T` follows because the second component of the pullback is discrete (`eq_of_hom` for the
yoneda presheaf applied to the second component of the comparison isomorphism). -/
@[blueprint "def.stack_layer.users.chow_quotient.normalization_from_coarse_affine_source_descent_cover_finite.space_rep_of_atlas.unique"]
theorem spaceRep_space_iso {F G : SchPseudofunctor.{u}} {f : F.StrongTrans G} {T : Scheme.{u}}
    {t : (schemeStack T).toSchPseudofunctor.StrongTrans G} (R₁ R₂ : SpaceRep f t) :
    ∃ φ : R₁.space ≅ R₂.space, φ.hom ≫ R₂.toBase = R₁.toBase := by
  classical
  -- every object of the 2-fibre product is isomorphic to the object of its point
  have hback : ∀ (R : SpaceRep f t) {b : Scheme.{u}ᵒᵖ}
      (c : CategoricalPullback (f.app ⟨b⟩).toFunctor (t.app ⟨b⟩).toFunctor),
      Nonempty (R.objOf (R.pointOf c) ≅ c) := fun R _ c =>
    (R.pointOf_eq_iff).1 (R.pointOf_objOf _)
  let E : ∀ (Ra Rb : SpaceRep f t) (b : Scheme.{u}ᵒᵖ), Ra.space.obj b → Rb.space.obj b :=
    fun Ra Rb _ x => Rb.pointOf (Ra.objOf x)
  have hEE : ∀ (Ra Rb : SpaceRep f t) (b : Scheme.{u}ᵒᵖ) (y : Rb.space.obj b),
      E Ra Rb b (E Rb Ra b y) = y := by
    intro Ra Rb b y
    obtain ⟨e⟩ := hback Ra (Rb.objOf y)
    change Rb.pointOf (Ra.objOf (Ra.pointOf (Rb.objOf y))) = y
    rw [(Rb.pointOf_eq_iff).2 ⟨e⟩, Rb.pointOf_objOf]
  have hnat : ∀ (Ra Rb : SpaceRep f t) {b b' : Scheme.{u}ᵒᵖ} (v : b ⟶ b') (x : Ra.space.obj b),
      E Ra Rb b' (Ra.space.map v x) = Rb.space.map v (E Ra Rb b x) := by
    intro Ra Rb b b' v x
    change Rb.pointOf (Ra.objOf (Ra.space.map v x)) = Rb.space.map v (Rb.pointOf (Ra.objOf x))
    rw [← Rb.pointOf_restrict]
    exact (Rb.pointOf_eq_iff).2
      ⟨(Ra.naturality v).app (show ULift.{u + 1} (Discrete (Ra.space.obj b)) from ⟨⟨x⟩⟩)⟩
  let φ : R₁.space ≅ R₂.space := NatIso.ofComponents
    (fun b => Equiv.toIso
      { toFun := E R₁ R₂ b
        invFun := E R₂ R₁ b
        left_inv := fun x => hEE R₂ R₁ b x
        right_inv := fun y => hEE R₁ R₂ b y })
    (fun {b b'} v => by
      ext x
      exact hnat R₁ R₂ v x)
  refine ⟨φ, ?_⟩
  ext b x
  change R₂.toBase.app b (E R₁ R₂ b x) = R₁.toBase.app b x
  rw [SpaceRep.toBase_app, SpaceRep.toBase_app]
  obtain ⟨e⟩ := hback R₂ (R₁.objOf x)
  exact Pseudofunctor.ofPresheaf.eq_of_hom (P := yoneda.obj T) e.hom.snd

end HodgeAtoms.Stack
