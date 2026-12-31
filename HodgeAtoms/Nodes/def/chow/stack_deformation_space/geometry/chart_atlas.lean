module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.stack_deformation_space
public import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.is_representable_with_fst
public import HodgeAtoms.Nodes.«def».stack_layer.holds_via_some_etale_presentation
public import HodgeAtoms.Nodes.«def».stack_layer.representable_with

/-!
# Rees charts form an étale surjective atlas of the deformation space

A chart datum of a stack deformation space over a scheme `T` gives a morphism
`a : h_{D(i.ker)} ⟶ D.total` from the scheme deformation space of the pulled-back
closed immersion.  Base change of the chart square makes `a` representable étale
surjective whenever the test map `T ⟶ Z` is representable étale surjective.
-/

public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- The Rees chart attached to a closed chart of a deformation space is a representable
étale surjective atlas of the total space. -/
theorem StackDeformationSpace.chart_atlas
    {B : Scheme.{u}} {W Z : StackOver B} {w : StackOver.Hom W Z}
    (D : StackDeformationSpace w)
    (T : Over B) (t : StackOver.Hom (schemeOverStack T) Z)
    (ht : IsRepresentableWith (HoldsViaSome @Etale) t.left)
    (hs : IsRepresentableWith (HoldsViaSome @Surjective) t.left)
    (U : Scheme.{u}) (i : U ⟶ T.left) [AlgebraicGeometry.IsClosedImmersion i]
    (j : StackInGroupoids.Hom (schemeStack U) W.X)
    (hcart : IsTwoCartesian j (schemeStackMap i) w.left t.left) :
    ∃ a : StackInGroupoids.Hom
        (schemeStack (Scheme.IdealSheafData.deformationSpace i.ker).left) D.total.X,
      IsRepresentableWith (HoldsViaSome @Etale) a ∧
      IsRepresentableWith (HoldsViaSome @Surjective) a ∧
      IsTwoCartesian a
        (schemeStackMap ((Scheme.IdealSheafData.deformationSpace i.ker).hom ≫
          (𝔸(PUnit.{u + 1}; T.left) ↘ T.left)))
        D.projection.left t.left ∧
      a.vcomp D.parameter = schemeStackMap
        ((Scheme.IdealSheafData.deformationSpace i.ker).hom ≫
          AffineSpace.map PUnit.{u + 1} T.hom) := by
  obtain ⟨a, hchart_a, hpar⟩ := D.chart T t ht U i j hcart
  refine ⟨a, ?_, ?_, hchart_a, hpar⟩
  · exact isRepresentableWith_fst_of_isTwoCartesian hchart_a ht
  · exact isRepresentableWith_fst_of_isTwoCartesian hchart_a hs

end HodgeAtoms.Stack

