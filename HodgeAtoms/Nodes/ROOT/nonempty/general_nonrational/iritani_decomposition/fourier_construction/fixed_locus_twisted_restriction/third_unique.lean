module
public import HodgeAtoms.Nodes.Concepts.cotangent_tower_comparison
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.prism_cochain.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.third_factor.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.tower_prism.api

public section
open CategoryTheory
open TauCeti.SheafOfModules (ringCatSheaf)
namespace HodgeAtoms.Stack
open PresheafCotangent
universe u
set_option backward.isDefEq.respectTransparency false

/-- The derived third-term comparison is independent of the chosen
polynomial lift, including its factorization through the quotient. -/
theorem bigJFixed_third_unique {E : Type u} [SmallCategory E] {J : GrothendieckTopology E}
    [J.HasSheafCompose (forget₂ CommRingCat RingCat.{u})]
    [HasWeakSheafify J AddCommGrpCat.{u}] [J.WEqualsLocallyBijective AddCommGrpCat.{u}]
    {A P R : Sheaf J CommRingCat.{u}} [HasDerivedCategory (SheafOfModules.{u} (ringCatSheaf R))]
    (a : A ⟶ P) (b : P ⟶ R)
    {r s : (cotangentTowerRow a b).X₃ ⟶ cotangentCochainComplexOfSheafMap b}
    (hr : IsCotangentTowerComparison a b r) (hs : IsCotangentTowerComparison a b s) :
    DerivedCategory.Q.map r = DerivedCategory.Q.map s := by
  obtain ⟨q,F,e,c,h⟩ := bigJFixed_third_factor a b
  obtain ⟨f,rfl⟩ := h r hr
  obtain ⟨g,rfl⟩ := h s hs
  obtain ⟨_,hp⟩ := bigJFixed_tower_prism a.hom b.hom
  have key := towerCochainFunctor_homotopy R (F ⋙ augmentedDifferentials b.hom) (hp f g)
  let L := towerCochainFunctor R ⋙ DerivedCategory.Q
  let D := augmentedDifferentials b.hom
  rw [DerivedCategory.Q.map_comp, DerivedCategory.Q.map_comp]
  congr 1
  change L.map (Functor.whiskerRight (Functor.whiskerRight f F ≫ c) D) =
    L.map (Functor.whiskerRight (Functor.whiskerRight g F ≫ c) D)
  rw [Functor.whiskerRight_comp, Functor.whiskerRight_comp, L.map_comp, L.map_comp]
  exact congrArg (fun k => k ≫ L.map (Functor.whiskerRight c D)) key

end HodgeAtoms.Stack
