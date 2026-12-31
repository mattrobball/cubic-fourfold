module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.etale_composite_section_pair_naturality
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.section_pair_functor

/-!
# Section pairs along the sides of a square of stacks
-/

public section

open CategoryTheory Opposite TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms

universe u

set_option backward.isDefEq.respectTransparency false

local notation "Cell(" A ", " B "; " a ", " b ")" =>
  @CategoryTheory.Iso (StackInGroupoids.toSchPseudofunctor A ⟶ StackInGroupoids.toSchPseudofunctor B)
    (Pseudofunctor.StrongTrans.homCategory) a b

/-- In a square of Deligne-Mumford stacks with 2-isomorphism `c`, section pairs `σ`, `τ` along one
side and `σ'`, `τ'` along the other have the same composite, compared by `c`. -/
def IsSectionPairSquare {F X F' X' : StackInGroupoids.{u}}
    (hF : IsDeligneMumford F) (hX : IsDeligneMumford X)
    (hF' : IsDeligneMumford F') (hX' : IsDeligneMumford X')
    (i : StackInGroupoids.Hom F X) (f : StackInGroupoids.Hom X' X)
    (g : StackInGroupoids.Hom F' F) (i' : StackInGroupoids.Hom F' X')
    (c : Cell(F', X; g.vcomp i, i'.vcomp f))
    {V : AlgebraicSpaceEtaleObject X.toSchPseudofunctor}
    {U : AlgebraicSpaceEtaleObject F.toSchPseudofunctor}
    {V' : AlgebraicSpaceEtaleObject X'.toSchPseudofunctor}
    {W : AlgebraicSpaceEtaleObject F'.toSchPseudofunctor}
    (σ : ((sectionPairFunctor i hX hF).obj V).obj.obj (op U))
    (τ : ((sectionPairFunctor g hF hF').obj U).obj.obj (op W))
    (σ' : ((sectionPairFunctor f hX hX').obj V).obj.obj (op V'))
    (τ' : ((sectionPairFunctor i' hX' hF').obj V').obj.obj (op W)) : Prop :=
  (⟨(etaleCompositeSectionPair i g hX hF hF' V U W σ τ).1,
      (etaleCompositeSectionPair i g hX hF hF' V U W σ τ).2 ≪≫
        Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) W.v c⟩ :
      (sectionPairPresheaf (i'.vcomp f) V hX hF').obj (op W)) =
    etaleCompositeSectionPair f i' hX hX' hF' V V' W σ' τ'

end HodgeAtoms
