module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.normalization_datum
public import Mathlib.CategoryTheory.Bicategory.FunctorBicategory.Pseudo
public import TauCeti.RingTheory.DiscreteValuationRing.IntegrallyClosed
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.chart_local_dvr.stalk_dim_one
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.chart_local_dvr.chart_locally_of_finite_type
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.chart_local_dvr.atlas_pure_dimension
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.chart_local_dvr.source_dimension_eq
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.chart_local_dvr.whole_atlas
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.chart_local_dvr.closed_chart_atlas

/-!
# Local rings of an étale chart of a normalization at generic points of a divisor are DVRs

New-layer restatement (stacks over `Spec K` for a field `K`, any universe `u`) of the old
`chart_local_dvr` (stated there over `Spec ℂ` at universe 0). Nothing in it uses the complex
numbers, but it needs a field base: over a general base an integral closed substack of dimension
`k` in one of dimension `k + 1` need not have codimension one (non-catenary bases), and a normal
local ring of dimension one need not be noetherian. Over a field, everything is of finite type,
hence noetherian and catenary.
-/

@[expose] public noncomputable section

open CategoryTheory Bicategory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack.IntegralSubstack

universe u

/-- Let `K` be a field, `X` a separated Deligne–Mumford stack of finite type over `K`, `W` an
integral closed substack of `X` of dimension `k + 1`, `N` a normalization datum of `W` with normal
source `S`, and `D` an integral closed substack of `S` of dimension `k`. For every representable
étale surjective chart `p : h_U ⟶ S`, every closed immersion `j : Z ⟶ U` with an equivalence
`e : h_Z ≃ D ×_S h_U` over `h_U` (the second projection of `e(φ)` is `j ∘ φ`), and every point `z`
generic in an irreducible component of `Z`, the stalk `O_{U,j(z)}` is a domain and a discrete
valuation ring. -/
@[blueprint "def.stack_layer.users.dm_stacks.chart_local_dvr"]
theorem chart_local_dvr (K : Type u) [Field K] (X : StackOver (Spec (CommRingCat.of K))) (k : ℕ)
    (W : IntegralClosedSubstack X) (hW : W.dimension = ((k + 1 : ℕ) : WithBot ℕ∞))
    (N : normalizationDatum X W)
    (D : IntegralClosedSubstack N.source) (hD : D.dimension = ((k : ℕ) : WithBot ℕ∞))
    (U : Scheme.{u}) (p : StackInGroupoids.Hom (schemeStack U) N.source.X)
    (hpe : IsRepresentableWith (HoldsViaSome @Etale) p)
    (hps : IsRepresentableWith (HoldsViaSome @Surjective) p) :
    let ιD := (ClosedSubstack.inclusionOver N.source D.W).left
    ∀ (Z : Scheme.{u}) (j : Z ⟶ U) (_ : AlgebraicGeometry.IsClosedImmersion j)
      (e : @Bicategory.Equivalence (LocallyDiscrete Scheme.{u}ᵒᵖ ⥤ᵖ Cat.{u, u + 1}) _
        (schemeStack Z).toSchPseudofunctor (TauCeti.Stack.twoFiberProduct.{u + 1, u} ιD p)),
      (∀ (T : LocallyDiscrete Scheme.{u}ᵒᵖ) (φ : (schemeStack Z).toSchPseudofunctor.obj T),
        (((TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} ιD p).app T).toFunctor.obj
          ((e.hom.app T).toFunctor.obj φ)).down.as = φ.down.as ≫ j) →
      ∀ z : Z, (∃ C ∈ irreducibleComponents Z, IsGenericPoint z C) →
        ∃ _ : IsDomain (U.presheaf.stalk (j z)),
          IsDiscreteValuationRing (U.presheaf.stalk (j z)) := by
  intro ιD Z j hj e he z hz
  have hnormal : IsNormalScheme U := N.normal U p hpe hps
  have hdom : IsDomain (U.presheaf.stalk (j z)) := hnormal.isDomain_stalk (j z)
  have hic : IsIntegrallyClosed (U.presheaf.stalk (j z)) := hnormal.isIntegrallyClosed_stalk (j z)
  obtain ⟨p', hpe', hps'⟩ := whole_atlas N.source N.sourceWhole N.source_is_whole U p hpe hps
  obtain ⟨pZ, hZe, hZs⟩ := closed_chart_atlas N.source D.W U p hpe hps Z e
  have hSdim : N.sourceWhole.dimension = ((k + 1 : ℕ) : WithBot ℕ∞) :=
    (source_dimension_eq X W N).trans hW
  have hUpure := atlas_isPureDimensional K N.source N.sourceWhole (k + 1) hSdim U p' hpe' hps'
  have hZpure := atlas_isPureDimensional K N.source D k hD Z pZ hZe hZs
  let f : U ⟶ Spec (CommRingCat.of K) := N.source.str ((p.app (.mk (op U))).toFunctor.obj
    (show ULift.{u + 1} (Discrete (U ⟶ U)) from ⟨⟨𝟙 U⟩⟩))
  have hf : LocallyOfFiniteType f :=
    chart_locallyOfFiniteType N.source N.sourceWhole.isFiniteType U p hpe
  have hdim : ringKrullDim (U.presheaf.stalk (j z)) = 1 :=
    stalk_ringKrullDim_eq_one K f k hUpure j hZpure z hz
  have hUnoeth : IsLocallyNoetherian U := LocallyOfFiniteType.isLocallyNoetherian f
  exact ⟨hdom, IsDiscreteValuationRing.of_ringKrullDim_eq_one hdim⟩

end HodgeAtoms.Stack.IntegralSubstack
