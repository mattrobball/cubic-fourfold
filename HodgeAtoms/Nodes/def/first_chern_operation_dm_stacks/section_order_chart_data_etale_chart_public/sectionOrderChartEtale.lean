module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.normalization_datum
import Hironaka.Resolution.Algebraic.Kol07.Thm36.Identification

@[expose] public noncomputable section

open CategoryTheory Bicategory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack.IntegralSubstack

universe u

/-- An integral locally Noetherian scheme `U` with representable étale chart `p` of the
normalization source `S`, and a point `u` over the generic point of an integral closed
substack `D` of `S`, with the induced continuous point map. -/
structure sectionOrderChartEtale
    {B : Scheme.{u}} [B.IsSeparated] [CompactSpace B] [IsLocallyNoetherian B]
    (Y : StackOver B) (W : IntegralClosedSubstack Y)
    (a : normalizationDatum Y W)
    (D : IntegralClosedSubstack a.source) where
  U : Scheme.{u}
  p : StackInGroupoids.Hom (schemeStack U) a.source.X
  hp : IsRepresentableWith (HoldsViaSome @Etale) p
  hSchemeDM : IsDeligneMumford (schemeStack U)
  fPts : dmFiniteTypeProperStacks.points (schemeStack U) →
    dmFiniteTypeProperStacks.points a.source.X
  hfPts : @Continuous _ _ (dmFiniteTypeProperStacks.pointsTopology (schemeStack U))
    (dmFiniteTypeProperStacks.pointsTopology a.source.X) fPts
  hfPtsEq : ∀ (T : Scheme.{u})
      (t : StackInGroupoids.Hom (schemeStack T) (schemeStack U)) (x : T),
      fPts (dmFiniteTypeProperStacks.pointOfScheme (schemeStack U) T t x) =
        dmFiniteTypeProperStacks.pointOfScheme a.source.X T
          (Pseudofunctor.StrongTrans.vcomp t p) x
  hPullDense : ∀ A : Set (dmFiniteTypeProperStacks.points a.source.X),
      @IsOpen _ (dmFiniteTypeProperStacks.pointsTopology a.source.X) A →
      @Dense _ (dmFiniteTypeProperStacks.pointsTopology a.source.X) A →
      @Dense _ (dmFiniteTypeProperStacks.pointsTopology (schemeStack U)) (fPts ⁻¹' A)
  hIntegral : IsIntegral U
  hLocallyNoetherian : IsLocallyNoetherian U
  u : U
  /-- The chart point lies over the generic point of the given integral closed substack. -/
  hGeneric :
    ∃ (T : Scheme.{u}) (t : StackInGroupoids.Hom (schemeStack T) D.W.toStack) (x : T),
      @IsGenericPoint (dmFiniteTypeProperStacks.points D.W.toStack)
        (dmFiniteTypeProperStacks.pointsTopology D.W.toStack)
        (dmFiniteTypeProperStacks.pointOfScheme D.W.toStack T t x) Set.univ ∧
      dmFiniteTypeProperStacks.pointOfScheme a.source.X U p u =
        dmFiniteTypeProperStacks.pointOfScheme a.source.X T
          (Pseudofunctor.StrongTrans.vcomp t
            (show StackInGroupoids.Hom D.W.toStack a.source.X from
              (ClosedSubstack.inclusionOver a.source D.W).left)) x


end HodgeAtoms.Stack.IntegralSubstack
