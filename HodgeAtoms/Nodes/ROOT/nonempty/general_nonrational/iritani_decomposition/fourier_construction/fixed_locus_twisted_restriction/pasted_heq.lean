module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.descended_cell
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.presentation_heq
public section
open CategoryTheory CategoryTheory.Sheaf AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack
attribute [local instance] smallEtaleHasDerivedCategory cechSiteHasDerivedCategory _root_.Child1

/-- Compatible maps with scheme target give the same descended comparison over the identity base. -/
theorem bigJFixed_pasted_heq {X Y B : StackInGroupoids.{0}} {S : Scheme.{0}}
    (hX : IsDeligneMumford X) (hY : IsDeligneMumford Y)
    (hS : IsAlgebraicStack (schemeStack S)) (hB : IsAlgebraicStack B)
    {f : X.toSchPseudofunctor ⟶ (schemeStack S).toSchPseudofunctor}
    {f' : Y.toSchPseudofunctor ⟶ B.toSchPseudofunctor}
    {A : RelativeDmCotangentPresentation f} {C : RelativeDmCotangentPresentation f'}
    {g g' : Y.toSchPseudofunctor ⟶ X.toSchPseudofunctor}
    {h h' : B.toSchPseudofunctor ⟶ (schemeStack S).toSchPseudofunctor}
    {e : g ≫ f ≅ f' ≫ h} {e' : g' ≫ f ≅ f' ≫ h'}
    (P : RelativeDmCotangentPresentationMap A C g h e)
    (Q : RelativeDmCotangentPresentationMap A C g' h' e')
    (hg : g = g') (hh : h = h') (he : HEq P Q) :
    HEq (ringedToposCotangentDescendedMap _ _ (inducedEtaleRingedToposMorphism g hX hY) _
        (RingedToposMorphism.id _) _ _
        (P.totalSquares hX hY hS hB).2.choose_spec.choose_spec.choose
        ((P.totalSquares hX hY hS hB).1.choose_spec.choose.trans
          (ringedToposIsoSymm (RingedToposMorphism.leftUnitor _))))
      (ringedToposCotangentDescendedMap _ _ (inducedEtaleRingedToposMorphism g' hX hY) _
        (RingedToposMorphism.id _) _ _
        (Q.totalSquares hX hY hS hB).2.choose_spec.choose_spec.choose
        ((Q.totalSquares hX hY hS hB).1.choose_spec.choose.trans
          (ringedToposIsoSymm (RingedToposMorphism.leftUnitor _)))) := by
  subst g' h'
  have he' : e = e' := bigJFixed_scheme_iso_eq e e'
  subst e'
  have hq := eq_of_heq he
  subst Q
  rfl

end HodgeAtoms.Stack
