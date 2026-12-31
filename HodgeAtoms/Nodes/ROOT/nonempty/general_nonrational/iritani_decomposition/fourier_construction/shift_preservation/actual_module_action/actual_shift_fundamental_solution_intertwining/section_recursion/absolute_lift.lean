module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.absolute_lift
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.relative_evaluation.marked
public section

open CategoryTheory CategoryTheory.Pretriangulated TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms

universe u
attribute [local instance] smallEtaleHasDerivedCategory

set_option backward.isDefEq.respectTransparency false in
theorem seidelAbsoluteLift
    {X B S Y : StackInGroupoids.{0}}
    {g : StackInGroupoids.Hom X B} {h : StackInGroupoids.Hom B S}
    {f : StackInGroupoids.Hom X S} {hf : f = g.vcomp h}
    {hX : IsDeligneMumford X} {hB : IsAlgebraicStack B} {hS : IsAlgebraicStack S}
    {rel : RelativePerfectObstructionTheory g hX hB}
    (Ob : RelativePerfectObstructionTheory f hX hS)
    {trans : StackCotangentTransitivityForComposite g h hX hB hS
      rel.presentation (hf ▸ Ob.presentation)}
    (A : StableMapAbsoluteObstructionTheory g h f hf hX hB hS rel Ob.presentation trans)
    (j : DerivedCategory.Q.obj Ob.resolution ≅ A.homotopyFiber.fiber)
    (hm : ∃ tr : (hf ▸ Ob.presentation : RelativeDmCotangentPresentation
        (g.vcomp h)).cotangentObject hX hS = Ob.presentation.cotangentObject hX hS,
      Ob.morphism = j.hom ≫ A.morphism ≫ eqToHom tr)
    (hY : IsDeligneMumford Y) {y : StackInGroupoids.Hom Y S}
    (K : RelativeDmCotangentPresentation y) (ev : StackInGroupoids.Hom X Y)
    (e : @Iso _ (Pseudofunctor.StrongTrans.homCategory (F := X.toSchPseudofunctor) (G := S.toSchPseudofunctor)) (ev.vcomp y) (f.vcomp (Pseudofunctor.StrongTrans.id _)))
    (b : (dmStackDerivedPullback ev hY hX).obj (K.cotangentObject hY hS) ⟶
      DerivedCategory.Q.obj rel.resolution)
    (lift : ∀ e' : @Iso _ (Pseudofunctor.StrongTrans.homCategory (F := X.toSchPseudofunctor) (G := S.toSchPseudofunctor)) (ev.vcomp y) ((g.vcomp h).vcomp (Pseudofunctor.StrongTrans.id _)),
      b ≫ rel.morphism =
        (RelativeDmCotangentDescent hY hX hS hS y (g.vcomp h) ev (𝟙 _) e' K (hf ▸ Ob.presentation)).val ≫
        relativeDmCotangentChangeBaseMap h _ trans.chartComparison hX hB hS) :
    ∃ v : (dmStackDerivedPullback ev hY hX).obj (K.cotangentObject hY hS) ⟶
      DerivedCategory.Q.obj Ob.resolution,
      v ≫ Ob.morphism = (RelativeDmCotangentDescent hY hX hS hS y f ev (𝟙 _) e K Ob.presentation).val ∧
      v ≫ j.hom ≫ A.homotopyFiber.inclusion = b := by
  subst f
  obtain ⟨tr,hm⟩ := hm
  have ha : Ob.morphism = j.hom ≫ A.morphism := by
    simpa only [eqToHom_refl, Category.comp_id] using hm
  exact bigJFixed_absolute_lift A j Ob.morphism ha _ b (lift e)
end HodgeAtoms
