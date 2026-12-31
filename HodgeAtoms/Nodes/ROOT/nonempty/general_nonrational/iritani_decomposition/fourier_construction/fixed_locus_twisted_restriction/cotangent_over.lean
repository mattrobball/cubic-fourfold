module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.cotangent_paste
public import HodgeAtoms.Nodes.Concepts.fixed_component_obstruction_cohomology.differentials.api
import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.linearization_laws.pasting

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms
universe u
attribute [local instance] smallEtaleHasDerivedCategory
set_option backward.isDefEq.respectTransparency false

/-- Augment a comparison over a stack base by first changing that base to a scheme.
The result depends only on the map on relative differentials on sections. -/
theorem bigJFixed_cotangent_over
    {S T : Scheme.{u}} (X : StackOver S) (Y : StackOver T)
    (hX : IsDeligneMumford X.X) (hY : IsDeligneMumford Y.X)
    {B : StackInGroupoids.{u}} (hB : IsAlgebraicStack B)
    (f : StackInGroupoids.Hom Y.X B) (g : StackInGroupoids.Hom Y.X X.X)
    (b : StackInGroupoids.Hom B (schemeStack S))
    (j : StackInGroupoids.Hom (schemeStack T) B)
    (e : (g ≫ X.toBase : Y.X.toSchPseudofunctor ⟶ (schemeStack S).toSchPseudofunctor) ≅ f ≫ b)
    (t : (𝟙 Y.X.toSchPseudofunctor ≫ f : Y.X.toSchPseudofunctor ⟶ B.toSchPseudofunctor) ≅
      Y.toBase ≫ j)
    (A : RelativeDmCotangentPresentation X.toBase)
    (D : RelativeDmCotangentPresentation f)
    (C : RelativeDmCotangentPresentation Y.toBase)
    (d : (dmModulePullback g hX hY).obj (dmBaseDifferentials hX X.toBase) ⟶
        dmBaseDifferentials hY Y.toBase)
    (hd : DmRelativeDifferentialOnSections (schemeStack_isDeligneMumford S) hX
      (schemeStack_isDeligneMumford T) hY X.toBase Y.toBase g d) :
    let hS := (schemeStack_isDeligneMumford S).isAlgebraicStack
    let hT := (schemeStack_isDeligneMumford T).isAlgebraicStack
    (RelativeDmCotangentDescent hX hY hS hB X.toBase f g b e A D).val ≫
      (dmDerivedPullbackIdentityIso Y.X hY).inv.app (D.cotangentObject hY hB) ≫
      (RelativeDmCotangentDescent hY hY hB hT f Y.toBase (𝟙 Y.X.toSchPseudofunctor) j t D C).val ≫
      dmCotangentToDifferentials (X := Y) hY C =
    (dmStackDerivedPullback g hX hY).map (dmCotangentToDifferentials (X := X) hX A) ≫
      dmDegreeZeroPullback g hX hY (dmBaseDifferentials hX X.toBase) ≫
      (DerivedCategory.singleFunctor _ 0).map d := by
  intro hS hT
  obtain ⟨cell, hp⟩ := bigJFixed_cotangent_paste hX hY hS hB hT e t A D C
  obtain ⟨d', hd', h⟩ := dmCotangentToDifferentials_square X Y hX hY g (j.vcomp b) cell A C
  have hh := dmRelativeDifferentialOnSections_unique (schemeStack_isDeligneMumford S) hX
    (schemeStack_isDeligneMumford T) hY X.toBase Y.toBase g (j.vcomp b) cell hd' hd
  subst d'
  have hp' := congrArg (fun z => z ≫ dmCotangentToDifferentials (X := Y) hY C) hp
  simp only [Category.assoc] at hp'
  exact hp'.trans h

end HodgeAtoms
