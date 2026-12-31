module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.source_triangle

public section

open CategoryTheory CategoryTheory.Pretriangulated TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms

universe u
attribute [local instance] smallEtaleHasDerivedCategory

/-- Lift the absolute evaluation differential while preserving a chosen
relative lift through the stable map obstruction arrow. -/
theorem bigJFixed_absolute_lift
    {X B S : StackInGroupoids.{u}}
    {g : StackInGroupoids.Hom X B} {h : StackInGroupoids.Hom B S}
    {f : StackInGroupoids.Hom X S} {hf : f = g.vcomp h}
    {hX : IsDeligneMumford X} {hB : IsAlgebraicStack B} {hS : IsAlgebraicStack S}
    {rel : RelativePerfectObstructionTheory g hX hB}
    {pF : RelativeDmCotangentPresentation f}
    {trans : StackCotangentTransitivityForComposite g h hX hB hS
      rel.presentation (hf ▸ pF)}
    (A : StableMapAbsoluteObstructionTheory g h f hf hX hB hS rel pF trans)
    {W : DerivedCategory (SheafOfModules.{u + 1}
      (TauCeti.SheafOfModules.ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)))}
    (j : W ≅ A.homotopyFiber.fiber)
    (a : W ⟶ (hf ▸ pF : RelativeDmCotangentPresentation (g.vcomp h)).cotangentObject hX hS)
    (ha : a = j.hom ≫ A.morphism) 
    {U : DerivedCategory (SheafOfModules.{u + 1}
      (TauCeti.SheafOfModules.ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)))}
    (d : U ⟶ (hf ▸ pF : RelativeDmCotangentPresentation (g.vcomp h)).cotangentObject hX hS)
    (b : U ⟶ DerivedCategory.Q.obj rel.resolution)
    (lift : b ≫ rel.morphism = d ≫
      relativeDmCotangentChangeBaseMap h _ trans.chartComparison hX hB hS) :
    ∃ v : U ⟶ W, v ≫ a = d ∧ v ≫ j.hom ≫ A.homotopyFiber.inclusion = b := by
  let q := relativeDmCotangentChangeBaseMap h _ trans.chartComparison hX hB hS
  have lower : Triangle.mk trans.first q trans.transitivity ∈ distTriang _ := by
    apply (rotate_distinguished_triangle _).mpr
    apply (rotate_distinguished_triangle _).mpr
    have t := trans.distinguished
    rw [trans.middle_eq, trans.boundary_eq] at t
    exact t
  let i := j.hom ≫ A.homotopyFiber.inclusion
  let δ := A.homotopyFiber.out ≫ j.inv⟦(1 : ℤ)⟧'
  obtain ⟨upper,square,last⟩ := bigJFixed_source_triangle A j a ha
  have hq : q ≫ trans.transitivity = 0 := comp_distTriang_mor_zero₂₃ _ lower
  have hb : b ≫ rel.morphism ≫ trans.transitivity = 0 := by
    rw [← Category.assoc, lift, Category.assoc]
    exact (congrArg (fun f => d ≫ f) hq).trans (Limits.comp_zero)
  have lifted : ∃ v : U ⟶ W, b = v ≫ i := Triangle.coyoneda_exact₂ _ upper b hb
  obtain ⟨v,hv⟩ := lifted
  change b = v ≫ i at hv
  change a ≫ q = i ≫ rel.morphism at square
  have hz : (d - v ≫ a) ≫ q = 0 := by
    rw [Preadditive.sub_comp, Category.assoc, square, ← Category.assoc, ← hv, lift]
    exact sub_self _
  let S := shiftFunctor (DerivedCategory (SheafOfModules.{u + 1} (TauCeti.SheafOfModules.ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)))) (1 : ℤ)
  have hδ : δ ≫ S.map i = 0 := comp_distTriang_mor_zero₃₁ _ upper
  have hz' : S.map (d - v ≫ a) ≫ trans.boundary = 0 := by
    rw [trans.boundary_eq, Preadditive.comp_neg]
    change -(S.map _ ≫ S.map q) = 0
    rw [← Functor.map_comp, hz, Functor.map_zero, neg_zero]
  obtain ⟨x,hx⟩ := Triangle.coyoneda_exact₃ _ trans.distinguished (S.map (d - v ≫ a)) hz'
  change S.map (d - v ≫ a) = x ≫ trans.middle at hx
  change δ ≫ S.map a = trans.middle at last
  let y := S.preimage (x ≫ δ)
  have hy : y ≫ a = d - v ≫ a := by
    apply S.map_injective
    rw [Functor.map_comp, show S.map y = _ from S.map_preimage _, Category.assoc, last, hx]
  have hy' : y ≫ i = 0 := by
    apply S.map_injective
    rw [Functor.map_comp, show S.map y = _ from S.map_preimage _, Category.assoc, hδ,
      Limits.comp_zero, Functor.map_zero]
  refine ⟨y + v, ?_, ?_⟩
  · rw [Preadditive.add_comp, hy, sub_add_cancel]
  · change (y + v) ≫ i = b
    rw [Preadditive.add_comp, hy', zero_add, ← hv]

end HodgeAtoms
