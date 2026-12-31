module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.chart_rational_pullback_generic_map
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.chart_rational_pullback_regular_representative
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.chart_rational_pullback_represented_value
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.normalization_datum
public import Mathlib.AlgebraicGeometry.AffineSpace

/-!
# Pullback of rational functions to the local rings of an étale chart

New-layer restatement (stacks over a separated Noetherian base scheme `B`, any universe `u`) of the
old `chartRationalPullback_existsUnique` (stated there over `Spec ℂ` at universe 0 with `ℂ`-algebra
maps; nothing in it uses the complex numbers). The affine line is `𝔸¹_B` with its coordinate, maps
to it are maps over `B`, and the pullback of rational functions is a ring map. The base is separated
and Noetherian because the function field is read on the selected coarse space, which asks for it.
-/

@[expose] public noncomputable section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces

namespace HodgeAtoms.Stack.IntegralSubstack

universe u

/-- Let `X` be a stack over a separated Noetherian scheme `B`, `W` an integral closed substack of
`X`, `N` a normalization datum of `W` with source `S`, `p : h_U ⟶ S` a representable étale
surjective chart from a scheme `U`, `u ∈ U` and `A = O_{U,u}`. There is a unique ring map `ρ : κ(S)
→ Frac(A)` (`κ(S)` the function field of the selected coarse dense affine open of `S`) such that:
whenever `f ∈ κ(S)` is represented by a morphism `g : V ⟶ 𝔸¹_B` over `B` on a dense open substack `j
: V ⟶ S` (a representable open immersion whose point map is continuous with dense range; `f` and `g`
agree on a common integral open chart of `V` and of the selected open), then for the open `O ⊆ U` of
points whose image in `|S|` lies in the image of `|V|`, a lift `h_O ⟶ V` of `p|_O` and the induced
function `g|_O ∈ Γ(O)`, and every integral affine open `Ω ∋ u` of `U` with `a, b ∈ Γ(Ω)`, `b_u ≠ 0`,
`a = g|_O · b` on `Ω ∩ O`, one has `ρ f = a_u / b_u` in `Frac(A)`. -/
@[blueprint "def.stack_layer.users.dm_stacks.chart_rational_pullback_exists_unique"]
theorem chartRationalPullback_existsUnique {B : Scheme.{u}} [B.IsSeparated] [CompactSpace B]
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
    ∃! ρ : AS.2.2.1.functionField →+* FractionRing A,
      ∀ (f : AS.2.2.1.functionField) (V : StackOver B) (jV : StackOver.Hom V N.source)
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
            (AlgebraicGeometry.Scheme.Hom.functionFieldMap i) f = T.germToFunctionField ⊤ (γ.appTop coord)) →
        ∀ (O : U.Opens)
          (_hO : (O : Set U) = {x | ∃ v, fV v =
            dmFiniteTypeProperStacks.pointOfScheme N.source.X U p x})
          (tO : StackInGroupoids.Hom (schemeStack O.toScheme) V.X)
          (γO : O.toScheme ⟶ 𝔸(PUnit.{u + 1}; B)),
          Nonempty (Pseudofunctor.StrongTrans.Modification (tO.vcomp jV.left)
            ((HodgeAtoms.Stack.ofPresheafHom (yoneda.map O.ι)).vcomp
              p)) →
          Nonempty (Pseudofunctor.StrongTrans.Modification (tO.vcomp g.left)
            (HodgeAtoms.Stack.ofPresheafHom (yoneda.map γO))) →
          ∀ (Ω : U.Opens) (_hΩaff : IsAffineOpen Ω) (_hΩint : AlgebraicGeometry.IsIntegral Ω.toScheme)
            (hu : u ∈ Ω) (a b : Γ(U, Ω)),
            U.presheaf.germ Ω u hu b ≠ 0 →
            U.presheaf.map (homOfLE inf_le_left : Ω ⊓ O ⟶ Ω).op a =
              U.presheaf.map (homOfLE inf_le_left : Ω ⊓ O ⟶ Ω).op b *
                U.presheaf.map (homOfLE inf_le_right : Ω ⊓ O ⟶ O).op
                  (O.topIso.hom (γO.appTop coord)) →
            ρ f * algebraMap A (FractionRing A) (U.presheaf.germ Ω u hu b) =
              algebraMap A (FractionRing A) (U.presheaf.germ Ω u hu a) := by
  intro AS A A1 coord
  have : AlgebraicGeometry.IsIntegral AS.2.2.1 :=
    (selectedCoarseDenseAffineOpen_properties N.source N.sourceWhole).2.2
  have : Nonempty AS.2.2.1 :=
    (selectedCoarseDenseAffineOpen_properties N.source N.sourceWhole).2.1
  have : IsAffine AS.2.2.1 :=
    (selectedCoarseDenseAffineOpen_properties N.source N.sourceWhole).1
  obtain ⟨ρ, pW, e, hDom, hLift, hCoarse, hρ⟩ :=
    chartRationalPullback_genericMap X W N U p _hEt _hSurj u
  refine ⟨ρ, chartRationalPullback_representedValue X W N U p _hEt _hSurj u ρ pW e hDom hLift
    hCoarse hρ, fun ρ' hρ' => ?_⟩
  have hNormal : IsNormalScheme U := N.normal U p _hEt _hSurj
  have : IsDomain A := hNormal.isDomain_stalk u
  have hEq : ∀ r : Γ(AS.2.2.1, ⊤), ρ' (AS.2.2.1.germToFunctionField ⊤ r) =
      ρ (AS.2.2.1.germToFunctionField ⊤ r) := by
    intro r
    obtain ⟨V, jV, hjV, fV, hfV, g, hRep, O, hO, tO, γO, hO1, hO2, Ω, hΩaff, hΩint, hu, a, b,
      _hbSeg, hb, hab⟩ := chartRationalPullback_regularRepresentative X W N U p _hEt _hSurj u r
    have h₁ := hρ' _ V jV hjV fV hfV g hRep O hO tO γO hO1 hO2 Ω hΩaff hΩint hu a b hb hab
    have h₂ := chartRationalPullback_representedValue X W N U p _hEt _hSurj u ρ pW e hDom hLift
      hCoarse hρ _ V jV hjV fV hfV g hRep O hO tO γO hO1 hO2 Ω hΩaff hΩint hu a b hb hab
    have hb' : algebraMap A (FractionRing A) (U.presheaf.germ Ω u hu b) ≠ 0 := by
      exact (map_ne_zero_iff _ (IsFractionRing.injective A (FractionRing A))).2 hb
    exact mul_right_cancel₀ hb' (h₁.trans h₂.symm)
  have : IsFractionRing Γ(AS.2.2.1, ⊤) AS.2.2.1.functionField :=
    functionField_isFractionRing_of_isAffineOpen AS.2.2.1 ⊤ (isAffineOpen_top _)
  exact IsLocalization.ringHom_ext (nonZeroDivisors Γ(AS.2.2.1, ⊤)) (RingHom.ext hEq)

end HodgeAtoms.Stack.IntegralSubstack
