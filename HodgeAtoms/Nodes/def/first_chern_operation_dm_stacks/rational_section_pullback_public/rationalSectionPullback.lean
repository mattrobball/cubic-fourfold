module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.rational_section.api
public import Mathlib.CategoryTheory.Limits.Shapes.Countable
public import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.rational_section_pullback_public.pullback.api

@[expose] public noncomputable section

open CategoryTheory Opposite TauCeti.AlgebraicGeometry HodgeAtoms
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms.Stack

universe u

section construction

variable {X Y : StackInGroupoids.{u}}
    (φ : StackInGroupoids.Hom X Y) (hX : IsDeligneMumford X) (hY : IsDeligneMumford Y)
    (L : SheafOfModules.{u + 1} (structureSheaf Y.toSchPseudofunctor))





variable (fPts : dmFiniteTypeProperStacks.points X → dmFiniteTypeProperStacks.points Y)
    (hfPts : @Continuous _ _ (dmFiniteTypeProperStacks.pointsTopology X)
      (dmFiniteTypeProperStacks.pointsTopology Y) fPts)
    (hfPtsEq : ∀ (T : AlgebraicGeometry.Scheme.{u})
      (t : StackInGroupoids.Hom (schemeStack T) X) (s : T),
      fPts (dmFiniteTypeProperStacks.pointOfScheme X T t s) =
        dmFiniteTypeProperStacks.pointOfScheme Y T (Pseudofunctor.StrongTrans.vcomp t φ) s)
    (hPullDense : ∀ A : Set (dmFiniteTypeProperStacks.points Y),
      @IsOpen _ (dmFiniteTypeProperStacks.pointsTopology Y) A →
      @Dense _ (dmFiniteTypeProperStacks.pointsTopology Y) A →
      @Dense _ (dmFiniteTypeProperStacks.pointsTopology X) (fPts ⁻¹' A))



/-- Pullback of rational sections along a morphism `φ : X ⟶ Y` of Deligne-Mumford stacks whose
induced map of point spaces `F` (continuous, with the defining equation of the induced point map
of `points_map_continuous`) has dense preimages of dense opens. A representative `(A, s)` on a
dense open `A` of `|Y|` is sent to its sheaf-theoretic pullback on `F⁻¹(A)`: the family `s` is a
morphism `a Z_A ⟶ |L|` of sheaves of sets out of the sheafified subterminal presheaf of `A`; its
inverse image `f⁻¹(a Z_A) ⟶ f⁻¹|L|` followed by the unit `f⁻¹|L| ⟶ |f^*L|` of extension of scalars
(the module pullback `f^*L` of the induced étale ringed-topos morphism) is evaluated, on every étale
object of `X` over `F⁻¹(A)`, at the unique section of `f⁻¹(a Z_A)` there. The germ of the result
is well defined by `rationalSectionRepresentative.pullback_germ`. -/
@[blueprint "def.first_chern_operation_dm_stacks.rational_section_pullback"]
def rationalSectionPullback (fPts : dmFiniteTypeProperStacks.points X → dmFiniteTypeProperStacks.points Y)
    (hfPts : @Continuous _ _ (dmFiniteTypeProperStacks.pointsTopology X)
      (dmFiniteTypeProperStacks.pointsTopology Y) fPts)
    (hfPtsEq : ∀ (T : AlgebraicGeometry.Scheme.{u})
      (t : StackInGroupoids.Hom (schemeStack T) X) (s : T),
      fPts (dmFiniteTypeProperStacks.pointOfScheme X T t s) =
        dmFiniteTypeProperStacks.pointOfScheme Y T (Pseudofunctor.StrongTrans.vcomp t φ) s)
    (hPullDense : ∀ A : Set (dmFiniteTypeProperStacks.points Y),
      @IsOpen _ (dmFiniteTypeProperStacks.pointsTopology Y) A →
      @Dense _ (dmFiniteTypeProperStacks.pointsTopology Y) A →
      @Dense _ (dmFiniteTypeProperStacks.pointsTopology X) (fPts ⁻¹' A)) :
    rationalSection Y L →
    rationalSection X ((SheafOfModules.restrictScalars.{u + 1}
      (structureSheafComparison X).inv).obj
      ((CategoryTheory.Sheaf.modulePullback
        (structureSheafCommRing Y.toSchPseudofunctor)
        (structureSheafCommRing X.toSchPseudofunctor)
        (inducedEtaleRingedToposMorphism φ hY hX)).obj
        ((SheafOfModules.restrictScalars.{u + 1}
          (structureSheafComparison Y).hom).obj L))) :=
  rationalSection.lift
    (fun r => rationalSection.mk
      (rationalSectionRepresentative.pullback φ hX hY L fPts hfPts hfPtsEq hPullDense r))
    (fun a b h => rationalSection.sound
      (rationalSectionRepresentative.pullback_germ φ hX hY L fPts hfPts hfPtsEq hPullDense a b h))

end construction

end HodgeAtoms.Stack
