module

public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.chart_rational_pullback
import all HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.chart_rational_pullback
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.chart_rational_pullback_generic_map
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.chart_rational_pullback_represented_value

public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack.IntegralSubstack

universe u

/-- The chosen chart pullback evaluates affine sections at a compatible generic point. -/
theorem chartRationalPullback_genericMap_spec {B : Scheme.{u}} [B.IsSeparated] [CompactSpace B]
    [IsLocallyNoetherian B] (X : StackOver B)
    (W : IntegralClosedSubstack X) (N : normalizationDatum X W) (U : Scheme.{u})
    (p : StackInGroupoids.Hom (schemeStack U) N.source.X)
    (hEt : IsRepresentableWith (HoldsViaSome @Etale) p)
    (hSurj : IsRepresentableWith (HoldsViaSome @Surjective) p) (u : U) :
    let AS := selectedCoarseDenseAffineOpen N.source N.sourceWhole
    letI : IsIntegral AS.2.2.1 :=
      (selectedCoarseDenseAffineOpen_properties N.source N.sourceWhole).2.2
    letI : Nonempty AS.2.2.1 :=
      (selectedCoarseDenseAffineOpen_properties N.source N.sourceWhole).2.1
    let A := U.presheaf.stalk u
    ∃ (pW : StackInGroupoids.Hom (schemeStack U) N.sourceWhole.W.toStack)
      (e : Spec (.of (FractionRing A)) ⟶ AS.2.2.1),
      IsDominant e ∧
      Nonempty (Pseudofunctor.StrongTrans.Modification
        (pW.vcomp (ClosedSubstack.inclusionOver N.source N.sourceWhole.W).left) p) ∧
      Nonempty (Pseudofunctor.StrongTrans.Modification
        ((HodgeAtoms.Stack.ofPresheafHom
          (yoneda.map (Spec.map (CommRingCat.ofHom (algebraMap A (FractionRing A))) ≫
            U.fromSpecStalk u))).vcomp (pW.vcomp AS.2.1.left))
        (HodgeAtoms.Stack.ofPresheafHom
          (yoneda.map e ≫ AS.2.2.2.1))) ∧
      ∀ r : Γ(AS.2.2.1, ⊤), chartRationalPullback X W N U p hEt hSurj u (AS.2.2.1.germToFunctionField ⊤ r) =
        (Scheme.ΓSpecIso (.of (FractionRing A))).hom (e.appTop r) := by
  obtain ⟨ρ, pW, e, he, hp, hc, hρ⟩ := chartRationalPullback_genericMap X W N U p hEt hSurj u
  have h : chartRationalPullback X W N U p hEt hSurj u = ρ :=
    (chartRationalPullback_existsUnique X W N U p hEt hSurj u).choose_eq_iff.mpr
      (chartRationalPullback_representedValue X W N U p hEt hSurj u ρ pW e he hp hc hρ)
  refine ⟨pW, e, he, hp, hc, ?_⟩
  rw [h]
  exact hρ

end HodgeAtoms.Stack.IntegralSubstack
