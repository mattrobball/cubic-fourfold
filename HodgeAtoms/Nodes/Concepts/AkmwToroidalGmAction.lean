module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_embedding.is_toroidal_embedding
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.torification.locally_toric_action
public import Mathlib.Analysis.Complex.Polynomial.Basic

public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open MonoidalCategory CartesianMonoidalCategory
open scoped CategoryTheory.MonObj

namespace HodgeAtoms

local notation "𝐒" => Spec (CommRingCat.of ℂ)

/-- Let K be any algebraically closed field of characteristic zero (AKMW, TeX 219-220).
Let U ⊆ W be a toroidal embedding over K and let W have an algebraic G_m-action with quotient
W//G_m. The action is toroidal for U ⊆ W if and only if its locally toric action charts
can be chosen toroidal for U: for every closed p ∈ W the saturated chart η_p : V_p → X_p is
equivariant and strongly étale for a one-parameter subgroup G_m ⊆ T_p, and U ∩ V_p = η_p⁻¹(T_p),
where T_p is the torus of X_p. The quotient W//G_m is `pi : W ⟶ Q`, an affine good quotient onto
an integral separated scheme of finite type. This Lean predicate is specialized to ℂ because the existing
toroidal-chart provider is stated over ℂ. It uses the existing toroidal-chart condition in addition
to the locally toric action conditions; it does not redefine ordinary toroidal embeddings or
morphisms. -/
@[blueprint "ROOT.nonempty.general_nonrational.weak_factorization.torification.toroidal_action"]
def akmwToroidalGmAction
    (W : Over 𝐒)
    [IsIntegral W.left]
    [IsSeparated W.hom]
    [LocallyOfFiniteType W.hom]
    [QuasiCompact W.hom]
    (U : W.left.Opens)
    (actW : ModObj (TauCeti.DiagonalizableGroup.multiplicativeGroupScheme ℂ).X W)
    (Q : Over 𝐒)
    [IsIntegral Q.left]
    [IsSeparated Q.hom]
    [LocallyOfFiniteType Q.hom]
    [QuasiCompact Q.hom]
    (pi : W ⟶ Q)
    (hpi : actW.smul ≫ pi = snd (TauCeti.DiagonalizableGroup.multiplicativeGroupScheme ℂ).X W ≫ pi)
    (_hpi_good : affineGoodQuotient
      (TauCeti.DiagonalizableGroup.multiplicativeGroupScheme ℂ).X W Q actW pi hpi) : Prop :=
  HodgeAtoms.IsToroidalEmbedding W U ∧
  ∀ (p : W.left), IsClosed ({p} : Set W.left) →
    ∃ (chart : HodgeAtoms.ToroidalChartAtPoint W U p),
      locallyToricGmActionOnChart ℂ W actW Q pi p chart.chart

end HodgeAtoms
