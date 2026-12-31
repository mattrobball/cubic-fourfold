module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.domain_rank
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.point_rank
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.domain_amplitude
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.point_presentation
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.single_rank
import HodgeAtoms.Nodes.Concepts.nonempty_homotopy_fiber_of_morphism
import HodgeAtoms.Nodes.Concepts.pot_hasRanks_stabilization_partition.pot_rank_free_biprod
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_open_restriction_cone_witness.geometry
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.behrend_fantechi_zero_section_class.point_zero_obstruction_and_cone.zero_finite_locally_free
import TauCeti.CategoryTheory.Limits.Shapes.Biproduct.Basic

public section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TauCeti.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)
open Pretriangulated
open scoped ZeroObject Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack
attribute [local instance] smallEtaleHasDerivedCategory
set_option backward.isDefEq.respectTransparency false

/-- **The rank of the shifted domain term.** For a map from a Deligne-Mumford stack to a smooth
algebraic stack of dimension `d`, the shifted domain term of the transitivity triangle has rank
`-d` at every geometric point. -/
theorem bigJFixed_domain_point_rank
    {X : StackInGroupoids.{0}} {B : StackOver (Spec (CommRingCat.of ℂ))} {d : ℤ}
    (hsm : SmoothAlgebraicStackOfDimension B d)
    (g : StackInGroupoids.Hom X B.X)
    (hX : IsDeligneMumford X) (hB : IsAlgebraicStack B.X)
    (hS : IsAlgebraicStack (schemeStack (Spec (CommRingCat.of ℂ))))
    (pG : RelativeDmCotangentPresentation g)
    (pF : RelativeDmCotangentPresentation (g.vcomp B.toBase))
    (trans : StackCotangentTransitivityForComposite g B.toBase hX hB hS pG pF)
    (hj : pF.base = schemeStackSmoothAtlas _)
    (x : GeometricPoint X) :
    bigJFixed_point_rank hX x (trans.pullback⟦(1 : ℤ)⟧) = -d := by
  have hZ := schemeStack_isDeligneMumford (Spec (CommRingCat.of x.K))
  have hM := bigJFixed_domain_amplitude hX hB hS g B.toBase pG pF trans hsm.2.1
  obtain ⟨Gc, s₁, s₀, hG, ⟨eG⟩⟩ := bigJFixed_point_presentation hX _ hM x
  rw [bigJFixed_point_rank_eq hX x _ Gc s₁ s₀ hG ⟨eG⟩]
  obtain ⟨A⟩ := nonemptyHomotopyFiberOfMorphism eG.hom
  have hA : IsZero A.fiber :=
    (Triangle.isZero₁_iff_isIso₂ _ A.distinguished).mpr (inferInstance : IsIso eG.hom)
  let F := SheafOfModules.restrictScalars.{1}
    (structureSheafComparison (schemeStack (Spec (CommRingCat.of x.K)))).inv
  have h₀ : IsZero (⨁ fun _ : Fin 0 => SheafOfModules.unit (ringCatSheaf (structureSheafCommRing
      (schemeStack (Spec (CommRingCat.of x.K))).toSchPseudofunctor))) :=
    TauCeti.isZero_biproduct_of_isEmpty _
  have hr : EtaleModuleHasRank
      (F.obj (0 : DifferentialStackModules (schemeStack (Spec (CommRingCat.of x.K))))) 0 :=
    etaleModuleHasRank_of_iso (F.mapIso (h₀.iso (isZero_zero _))) (pot_rank_free_biprod _ hZ 0)
  obtain ⟨-, Z, -, hZc, -, hz⟩ := bigJFixed_single_rank hZ 0 0
    (isFiniteLocallyFree_of_isZero.{1,1,1} (isZero_zero _)) hr
  have key := bigJFixed_domain_rank hsm g hX hB hS pG pF trans hj hZ x.point
    (GeometricPoint.mk x.K (𝟙 (schemeStack (Spec (CommRingCat.of x.K))))) Z Gc eG.hom A ⟨hz.iso hA⟩ 0 0 s₁ s₀ hZc hG
  have key' : ((0 : ℕ) : ℤ) - ((0 : ℕ) : ℤ) = ((s₀ : ℤ) - s₁) + d := key
  omega

end HodgeAtoms.Stack
