module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.substack_function_field_public.selectedCoarseDenseAffineOpen_properties
public import HodgeAtoms.Nodes.«def».stack_layer.discrete_hom
public import StacksFrontier.AlgebraicGeometry.Morphisms.Etale.Defs
public import HodgeAtoms.Nodes.«def».chow.stack_coarse_generic_pullback_scheme
public import HodgeAtoms.Nodes.«def».chow.stack_coarse_generic_pullback_etaleAt_generic
import StacksFrontier.AlgebraicGeometry.Descent.LocalOnSource.PolynomialGeometry

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

open IntegralSubstack

universe u

/-- The base change of the atlas `t` to the residue field at the generic point
`η` of the selected coarse open `V` is the scheme `P = U ×_M Spec κ(η)` (for
the coarse map `π : W → M` composed with `t`, and `Spec κ(η) → V → M`), and
its projection to `Spec κ(η)` is étale: over `Spec K` the generic gerbe
`W ×_M Spec K` is étale over `Spec K` (Stacks Project Tags 06QK, 0DUT, 06QI,
06QJ, 0CJ1), and `P` is its pullback along the étale atlas `t`. This is a step
of `coarseGenericResidueFiniteSeparable_of_generic`. -/
@[blueprint "stack_coarse_generic_pullback_etaleAt_of_generic"]
theorem coarseGenericPullbackEtale_of_generic
    {B : Scheme.{u}} [B.IsSeparated] [CompactSpace B] [IsLocallyNoetherian B]
    (X : StackOver B) (W : IntegralClosedSubstack X)
    (U : Scheme.{u}) (t : StackInGroupoids.Hom (schemeStack U) W.W.toStack)
    (hEtale : IsRepresentableWith (HoldsViaSome @Etale) t) :
    let c := selectedCoarseDenseAffineOpen X W
    let V := c.2.2.1
    letI : AlgebraicGeometry.IsIntegral V := (selectedCoarseDenseAffineOpen_properties X W).2.2
    let α : yoneda.obj U ⟶ c.1.left.obj :=
      homOfStrongTrans (t.vcomp c.2.1.left)
    let β : yoneda.obj (Spec (V.residueField (genericPoint V))) ⟶ c.1.left.obj :=
      yoneda.map (V.fromSpecResidueField (genericPoint V)) ≫ c.2.2.2.1
    ∃ (P : Scheme.{u}) (a : P ⟶ U)
      (b : P ⟶ Spec (V.residueField (genericPoint V))),
      Etale b ∧
      yoneda.map a ≫ α = yoneda.map b ≫ β ∧
      ∀ (S : Scheme.{u}) (f : S ⟶ U)
        (g : S ⟶ Spec (V.residueField (genericPoint V))),
        yoneda.map f ≫ α = yoneda.map g ≫ β →
        ∃! h : S ⟶ P, h ≫ a = f ∧ h ≫ b = g := by
  classical
  dsimp only
  let c := selectedCoarseDenseAffineOpen X W
  let V := c.2.2.1
  letI : AlgebraicGeometry.IsIntegral V := (selectedCoarseDenseAffineOpen_properties X W).2.2
  let ι : Spec (V.residueField (genericPoint V)) ⟶ V :=
    V.fromSpecResidueField (genericPoint V)
  obtain ⟨Q, aQ, ψ, _haQopen, hpb, hcone, huniv⟩ :=
    coarseGenericPullbackScheme_of_generic X W U t
  have hbEt : Etale (Limits.pullback.snd ψ ι) := by
    apply (Stacks.AlgebraicGeometry.etale_iff_forall_etaleAt _).mpr
    intro p
    have hψ : ψ (Limits.pullback.fst ψ ι p) = genericPoint V := by
      have h := congrArg (fun m : Limits.pullback ψ ι ⟶ V => m p)
        (Limits.pullback.condition (f := ψ) (g := ι))
      simp only [AlgebraicGeometry.Scheme.Hom.comp_apply] at h
      rw [h, AlgebraicGeometry.Scheme.fromSpecResidueField_apply]
    have hEt := coarseGenericPullbackEtaleAt_of_generic X W U t hEtale Q aQ ψ hpb
      (Limits.pullback.fst ψ ι p) hψ
    exact Stacks.AlgebraicGeometry.etaleAt_of_isPullback (IsPullback.of_hasPullback ψ ι) p hEt
  exact ⟨Limits.pullback ψ ι, Limits.pullback.fst ψ ι ≫ aQ,
    Limits.pullback.snd ψ ι, hbEt, hcone, huniv⟩

end HodgeAtoms.Stack
