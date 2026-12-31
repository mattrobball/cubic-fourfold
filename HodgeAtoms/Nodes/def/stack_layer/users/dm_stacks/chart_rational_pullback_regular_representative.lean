module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.normalization_datum
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.chart_regular_rep_substack
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.chart_regular_rep_open_restriction
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.chart_regular_rep_integral_nbhd
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.chart_regular_rep_fraction
public import Mathlib.AlgebraicGeometry.AffineSpace

/-!
# Regular functions on the selected open have chart representatives

Step of `chartRationalPullback_existsUnique`.
-/

@[expose] public noncomputable section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces

namespace HodgeAtoms.Stack.IntegralSubstack

universe u

/-- Every regular function `r` on the selected dense affine open `V_S` of the coarse space of `S` is
represented on a dense open substack `V` of `S` by a morphism `g : V ⟶ 𝔸¹_B`, and on the chart
`p : h_U ⟶ S` near `u` the induced function is a fraction `a / b` on an integral affine open `Ω ∋ u`
with `b ≠ 0` as a section (hence its germ `b_u ≠ 0` in the domain `A`; `b` need not be a unit at
`u`, so `a / b` may have a pole at `u` and `r` need not be regular at `u`). -/
@[blueprint "def.stack_layer.users.dm_stacks.chart_rational_pullback_regular_representative"]
theorem chartRationalPullback_regularRepresentative {B : Scheme.{u}} [B.IsSeparated]
    [CompactSpace B]
    [IsLocallyNoetherian B] (X : StackOver B)
    (W : IntegralClosedSubstack X) (N : normalizationDatum X W) (U : Scheme.{u})
    (p : StackInGroupoids.Hom (schemeStack U) N.source.X)
    (_hEt : IsRepresentableWith (HoldsViaSome @Etale) p)
    (_hSurj : IsRepresentableWith (HoldsViaSome @Surjective) p) (u : U) :
    let AS := selectedCoarseDenseAffineOpen N.source N.sourceWhole
    letI : AlgebraicGeometry.IsIntegral AS.2.2.1 :=
      (selectedCoarseDenseAffineOpen_properties N.source N.sourceWhole).2.2
    let A := U.presheaf.stalk u
    let A1 : StackOver B :=
      StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map (𝔸(PUnit.{u + 1}; B) ↘ B)))
    let coord : Γ(𝔸(PUnit.{u + 1}; B), ⊤) := AffineSpace.coord B PUnit.unit
    letI : TopologicalSpace (dmFiniteTypeProperStacks.points N.source.X) :=
      dmFiniteTypeProperStacks.pointsTopology N.source.X
    letI : Nonempty AS.2.2.1 :=
      (selectedCoarseDenseAffineOpen_properties N.source N.sourceWhole).2.1
    ∀ r : Γ(AS.2.2.1, ⊤),
      ∃ (V : StackOver B) (jV : StackOver.Hom V N.source)
        (_hjV : dmStackOpenImmersion N.source V jV)
        (fV : dmFiniteTypeProperStacks.points V.X → dmFiniteTypeProperStacks.points N.source.X)
        (_hfV : (letI : TopologicalSpace (dmFiniteTypeProperStacks.points V.X) :=
            dmFiniteTypeProperStacks.pointsTopology V.X
          Continuous fV) ∧
          (∀ (T : Scheme.{u}) (t : StackInGroupoids.Hom (schemeStack T) V.X) (s : T),
            fV (dmFiniteTypeProperStacks.pointOfScheme V.X T t s) =
              dmFiniteTypeProperStacks.pointOfScheme N.source.X T (t.vcomp jV.left) s) ∧
          DenseRange fV)
        (g : StackOver.Hom V A1),
        (∃ (T : Scheme.{u}) (i : T ⟶ AS.2.2.1) (_hT : AlgebraicGeometry.IsIntegral T)
          (_hiDom : IsDominant i)
          (tV : StackInGroupoids.Hom (schemeStack T) V.X)
          (tS : StackInGroupoids.Hom (schemeStack T) N.sourceWhole.W.toStack)
          (γ : T ⟶ 𝔸(PUnit.{u + 1}; B)),
          Nonempty (Pseudofunctor.StrongTrans.Modification
            (tS.vcomp (ClosedSubstack.inclusionOver N.source N.sourceWhole.W).left)
            (tV.vcomp jV.left)) ∧
          Nonempty (Pseudofunctor.StrongTrans.Modification (tS.vcomp AS.2.1.left)
            (HodgeAtoms.Stack.ofPresheafHom
              (yoneda.map i ≫ AS.2.2.2.1))) ∧
          Nonempty (Pseudofunctor.StrongTrans.Modification (tV.vcomp g.left)
            (HodgeAtoms.Stack.ofPresheafHom (yoneda.map γ))) ∧
          ∃ (_ : Nonempty T),
            (AlgebraicGeometry.Scheme.Hom.functionFieldMap i) (AS.2.2.1.germToFunctionField ⊤ r) =
              T.germToFunctionField ⊤ (γ.appTop coord)) ∧
        ∃ (O : U.Opens)
          (_hO : (O : Set U) = {x | ∃ v, fV v =
            dmFiniteTypeProperStacks.pointOfScheme N.source.X U p x})
          (tO : StackInGroupoids.Hom (schemeStack O.toScheme) V.X)
          (γO : O.toScheme ⟶ 𝔸(PUnit.{u + 1}; B)),
          Nonempty (Pseudofunctor.StrongTrans.Modification (tO.vcomp jV.left)
            ((HodgeAtoms.Stack.ofPresheafHom (yoneda.map O.ι)).vcomp
              p)) ∧
          Nonempty (Pseudofunctor.StrongTrans.Modification (tO.vcomp g.left)
            (HodgeAtoms.Stack.ofPresheafHom (yoneda.map γO))) ∧
          ∃ (Ω : U.Opens) (_hΩaff : IsAffineOpen Ω) (_hΩint : AlgebraicGeometry.IsIntegral Ω.toScheme)
            (hu : u ∈ Ω) (a b : Γ(U, Ω)),
            b ≠ 0 ∧ U.presheaf.germ Ω u hu b ≠ 0 ∧
            U.presheaf.map (homOfLE inf_le_left : Ω ⊓ O ⟶ Ω).op a =
              U.presheaf.map (homOfLE inf_le_left : Ω ⊓ O ⟶ Ω).op b *
                U.presheaf.map (homOfLE inf_le_right : Ω ⊓ O ⟶ O).op
                  (O.topIso.hom (γO.appTop coord)) := by
  intro AS _A A1 coord r
  obtain ⟨V, jV, hjV, fV, hfV, g, hT⟩ := chartRegularRep_substack X W N r
  obtain ⟨O, hO, tO, γO, h1, h2⟩ :=
    chartRegularRep_openRestriction N.source V jV hjV fV hfV.2.1 g U p
  obtain ⟨Ω, hΩaff, hΩint, hu⟩ := chartRegularRep_integralNbhd X W N U p _hEt u
  obtain ⟨a, b, hb, hbu, hab⟩ :=
    chartRegularRep_fraction Ω O hΩaff hΩint u hu (O.topIso.hom (γO.appTop coord))
  exact ⟨V, jV, hjV, fV, hfV, g, hT, O, hO, tO, γO, h1, h2, Ω, hΩaff, hΩint, hu, a, b, hb, hbu,
    hab⟩

end HodgeAtoms.Stack.IntegralSubstack
