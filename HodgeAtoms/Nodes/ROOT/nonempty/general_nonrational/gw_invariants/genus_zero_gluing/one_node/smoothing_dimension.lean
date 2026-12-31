module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.smooth_algebraic_stack_of_dimension
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.separating_dimension
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.etale_quotient_chart.representable_of_fiberwise_equiv
import HodgeAtoms.Nodes.«def».stack_layer.users.concepts.representable_open_immersion.api.iff

/-! # The dimensions of a smooth family of curves and of its nodes -/

public section
open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack

/-- The identity of a stack is a representable open immersion. -/
theorem representableOpenImmersion_id (N : StackInGroupoids.{0}) :
    representableOpenImmersion N.toSchPseudofunctor N.toSchPseudofunctor
      (Pseudofunctor.StrongTrans.id N.toSchPseudofunctor) := by
  refine (representableOpenImmersion_iff 
    (Pseudofunctor.StrongTrans.id N.toSchPseudofunctor)).mpr ?_
  refine IsRepresentableWith.of_fiberwiseEquiv (X := N) (Y := N)
    (Pseudofunctor.StrongTrans.id N.toSchPseudofunctor) (StackInGroupoids.Hom.isFiberwiseEquiv_id N) _
    fun S => ⟨S, Iso.refl _, ?_⟩
  have h : yoneda.preimage ((Iso.refl (yoneda.obj S)).inv ≫ 𝟙 (yoneda.obj S)) = 𝟙 S :=
    yoneda.map_injective (by simp)
  rw [h]
  infer_instance

/-- **The dimensions of a smooth family of curves and of its nodes.** Let `T ⟶ B` be a flat family of
curves with `T` smooth and `B` smooth of dimension `b`, and let `N` be a smooth substack of `T` that is
regularly embedded with codimension two. Then `T` has dimension `b + 1` and `N` has dimension `b - 1`. -/
theorem smoothDimensions_of_curve_family {N T B : StackOver (Spec (.of ℂ))} {b : ℤ}
    (hN : IsSeparatedDMFiniteType N) (hT : IsSeparatedDMFiniteType T) (hB : IsSeparatedDMFiniteType B)
    (dB : SmoothAlgebraicStackOfDimension B b) (sT : IsSmoothOver T) (sN : IsSmoothOver N)
    (ρ : StackOver.Hom T B) (hρ : IsFlatMorphismDMStacks ρ.left)
    (h1 : IsPureRelativeDimensionDMStacks ρ.left 1) (i : StackOver.Hom N T)
    (hi : IsStackRegularClosedImmersionOfCodimension 2 i.left) :
    SmoothAlgebraicStackOfDimension T (b + 1) ∧ SmoothAlgebraicStackOfDimension N (b - 1) := by
  constructor
  · obtain ⟨c, hc, hd⟩ := exists_etale_atlas_smoothOfRelativeDimension_succ hT hB dB sT ρ hρ h1
    refine ⟨hT.1.isAlgebraicStack, sT, hasDimensionAt_of_smoothOfRelativeDimension_atlas c hc ?_⟩
    intro hne
    rcases hd with ⟨n, rfl, hn⟩ | he
    · exact ⟨n + 1, by push_cast; rfl, hn⟩
    · exact (hne.elim he.false).elim
  · exact smoothOfDimension_of_regular_in_curve hN hN hT hB dB sT sN ρ hρ h1
      (Over.homMk (𝟙 N.X) (Category.id_comp _))
      (representableOpenImmersion_id N.X) i hi

end HodgeAtoms.Stack
