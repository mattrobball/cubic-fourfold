module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.substack_function_field_public.selectedCoarseDenseAffineOpen_properties
public import HodgeAtoms.Nodes.«def».stack_layer.discrete_hom

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

open IntegralSubstack

universe u

/-- The scheme pullback of the atlas `t` over the coarse space to the generic
point: first pull back `α : h_U ⟶ M` (the coarse map composed with `t`) along
the representable open immersion `e : h_V ⟶ M`, represented by a scheme `Q`
with an open immersion `aQ : Q ⟶ U` and a morphism `ψ : Q ⟶ V`; then pull back
`ψ` along `Spec κ(η) ⟶ V` in schemes. The resulting scheme `P` with
`a : P ⟶ U` and `b : P ⟶ Spec κ(η)` is universal for cones over `α` and `β`.
This is a step of `coarseGenericPullbackEtale_of_generic`; no étaleness of `t`
is used. -/
@[blueprint "stack_coarse_generic_pullback_scheme"]
theorem coarseGenericPullbackScheme_of_generic
    {B : Scheme.{u}} [B.IsSeparated] [CompactSpace B] [IsLocallyNoetherian B]
    (X : StackOver B) (W : IntegralClosedSubstack X)
    (U : Scheme.{u}) (t : StackInGroupoids.Hom (schemeStack U) W.W.toStack) :
    let c := selectedCoarseDenseAffineOpen X W
    let V := c.2.2.1
    letI : IsIntegral V := (selectedCoarseDenseAffineOpen_properties X W).2.2
    let α : yoneda.obj U ⟶ c.1.left.obj :=
      homOfStrongTrans (t.vcomp c.2.1.left)
    let β : yoneda.obj (Spec (V.residueField (genericPoint V))) ⟶ c.1.left.obj :=
      yoneda.map (V.fromSpecResidueField (genericPoint V)) ≫ c.2.2.2.1
    ∃ (Q : Scheme.{u}) (aQ : Q ⟶ U) (ψ : Q ⟶ V),
      IsOpenImmersion aQ ∧
      IsPullback (yoneda.map ψ) (yoneda.map aQ) c.2.2.2.1 α ∧
      yoneda.map (Limits.pullback.fst ψ (V.fromSpecResidueField (genericPoint V)) ≫ aQ) ≫ α =
        yoneda.map (Limits.pullback.snd ψ (V.fromSpecResidueField (genericPoint V))) ≫ β ∧
      ∀ (S : Scheme.{u}) (f : S ⟶ U)
        (g : S ⟶ Spec (V.residueField (genericPoint V))),
        yoneda.map f ≫ α = yoneda.map g ≫ β →
        ∃! h : S ⟶ Limits.pullback ψ (V.fromSpecResidueField (genericPoint V)),
          h ≫ (Limits.pullback.fst ψ (V.fromSpecResidueField (genericPoint V)) ≫ aQ) = f ∧
          h ≫ Limits.pullback.snd ψ (V.fromSpecResidueField (genericPoint V)) = g := by
  classical
  dsimp only
  let c := selectedCoarseDenseAffineOpen X W
  let V := c.2.2.1
  letI : IsIntegral V := (selectedCoarseDenseAffineOpen_properties X W).2.2
  let e : yoneda.obj V ⟶ c.1.left.obj := c.2.2.2.1
  let α : yoneda.obj U ⟶ c.1.left.obj := homOfStrongTrans (t.vcomp c.2.1.left)
  have he : (@IsOpenImmersion).presheaf e := c.2.2.2.2.2.2.2.2.2.1
  let Q := he.rep.pullback α
  let ψ : Q ⟶ V := he.rep.fst' α
  let aQ : Q ⟶ U := he.rep.snd α
  have hpb : IsPullback (yoneda.map ψ) (yoneda.map aQ) e α := he.rep.isPullback' α
  have haQopen : IsOpenImmersion aQ := he.property_snd α
  let ι : Spec (V.residueField (genericPoint V)) ⟶ V :=
    V.fromSpecResidueField (genericPoint V)
  let P := Limits.pullback ψ ι
  let a : P ⟶ U := Limits.pullback.fst ψ ι ≫ aQ
  let b : P ⟶ Spec (V.residueField (genericPoint V)) := Limits.pullback.snd ψ ι
  refine ⟨Q, aQ, ψ, haQopen, hpb, ?_, ?_⟩
  · calc yoneda.map a ≫ α
        = yoneda.map (Limits.pullback.fst ψ ι) ≫ (yoneda.map aQ ≫ α) := by
          simp only [a, yoneda.map_comp, Category.assoc]
      _ = yoneda.map (Limits.pullback.fst ψ ι) ≫ (yoneda.map ψ ≫ e) := by
          rw [← hpb.w]
      _ = yoneda.map (Limits.pullback.fst ψ ι ≫ ψ) ≫ e := by
          rw [yoneda.map_comp, Category.assoc]
      _ = yoneda.map (Limits.pullback.snd ψ ι ≫ ι) ≫ e := by
          rw [Limits.pullback.condition]
      _ = yoneda.map b ≫ (yoneda.map ι ≫ e) := by
          simp only [b, yoneda.map_comp, Category.assoc]
  · intro S f g hfg
    have hfg' : yoneda.map (g ≫ ι) ≫ e = yoneda.map f ≫ α := by
      calc yoneda.map (g ≫ ι) ≫ e
          = yoneda.map g ≫ (yoneda.map ι ≫ e) := by
            simp only [yoneda.map_comp, Category.assoc]
        _ = yoneda.map f ≫ α := hfg.symm
    let s : S ⟶ Q := he.rep.lift' (g ≫ ι) f hfg'
    have hsψ : s ≫ ψ = g ≫ ι := he.rep.lift'_fst _ _ _
    have hsa : s ≫ aQ = f := he.rep.lift'_snd _ _ _
    let h : S ⟶ P := Limits.pullback.lift s g hsψ
    refine ⟨h, ⟨?_, ?_⟩, ?_⟩
    · show Limits.pullback.lift s g hsψ ≫ (Limits.pullback.fst ψ ι ≫ aQ) = f
      rw [← Category.assoc, Limits.pullback.lift_fst]
      exact hsa
    · show Limits.pullback.lift s g hsψ ≫ Limits.pullback.snd ψ ι = g
      exact Limits.pullback.lift_snd s g hsψ
    · intro h' hh'
      obtain ⟨h'a, h'b⟩ := hh'
      apply Limits.pullback.hom_ext
      · have h1 : (h' ≫ Limits.pullback.fst ψ ι) ≫ ψ =
            (h ≫ Limits.pullback.fst ψ ι) ≫ ψ := by
          rw [show (h ≫ Limits.pullback.fst ψ ι) ≫ ψ = g ≫ ι from by
            show (Limits.pullback.lift s g hsψ ≫ Limits.pullback.fst ψ ι) ≫ ψ = g ≫ ι
            rw [Limits.pullback.lift_fst]; exact hsψ]
          calc (h' ≫ Limits.pullback.fst ψ ι) ≫ ψ
              = h' ≫ (Limits.pullback.snd ψ ι ≫ ι) := by
                rw [Category.assoc, Limits.pullback.condition]
            _ = g ≫ ι := by
                rw [← Category.assoc]; exact congrArg (· ≫ ι) h'b
        have h2 : (h' ≫ Limits.pullback.fst ψ ι) ≫ aQ =
            (h ≫ Limits.pullback.fst ψ ι) ≫ aQ := by
          rw [show (h ≫ Limits.pullback.fst ψ ι) ≫ aQ = f from by
            show (Limits.pullback.lift s g hsψ ≫ Limits.pullback.fst ψ ι) ≫ aQ = f
            rw [Limits.pullback.lift_fst]; exact hsa]
          calc (h' ≫ Limits.pullback.fst ψ ι) ≫ aQ
              = h' ≫ a := by
                show (h' ≫ Limits.pullback.fst ψ ι) ≫ aQ =
                  h' ≫ (Limits.pullback.fst ψ ι ≫ aQ)
                rw [Category.assoc]
            _ = f := h'a
        exact he.rep.hom_ext' h1 h2
      · have h2 : h' ≫ Limits.pullback.snd ψ ι = g := h'b
        rw [h2]
        exact (Limits.pullback.lift_snd s g hsψ).symm

end HodgeAtoms.Stack
