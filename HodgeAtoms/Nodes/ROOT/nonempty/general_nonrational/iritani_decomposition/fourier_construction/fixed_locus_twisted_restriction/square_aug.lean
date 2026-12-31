module

public import HodgeAtoms.Nodes.«def».chow.virtual_localization.coherent_fixed_conormal_existence.square_pullback_map
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.single_square.api

public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms
universe u
attribute [local instance] smallEtaleHasDerivedCategory
set_option backward.isDefEq.respectTransparency false

/-- Transport an augmentation across a square using its specified cell. -/
theorem bigJFixed_square_augmentation {F X TF TX : StackInGroupoids.{u}}
    (i : StackInGroupoids.Hom F X) (h : StackInGroupoids.Hom TF TX)
    (p : StackInGroupoids.Hom TX X) (q : StackInGroupoids.Hom TF F)
    (c : (q ≫ i : TF.toSchPseudofunctor ⟶ X.toSchPseudofunctor) ≅ h ≫ p)
    (hX : IsDeligneMumford X) (hF : IsDeligneMumford F)
    (hTX : IsDeligneMumford TX) (hTF : IsDeligneMumford TF)
    {K : DerivedCategory (DifferentialStackModules X)}
    {M : DifferentialStackModules X} {N : DifferentialStackModules TX}
    (φ : K ⟶ dmDegreeZero M) (d : (dmModulePullback p hX hTX).obj M ⟶ N) :
    (dmDerivedPullbackSquareOfTwoCell i q p h c hX hF hTX hTF).hom.app K ≫
      (dmStackDerivedPullback h hTX hTF).map
        ((dmStackDerivedPullback p hX hTX).map φ ≫ dmDegreeZeroPullback p hX hTX M ≫
          (DerivedCategory.singleFunctor _ 0).map d) ≫ dmDegreeZeroPullback h hTX hTF N =
    (dmStackDerivedPullback q hF hTF).map
        ((dmStackDerivedPullback i hX hF).map φ ≫ dmDegreeZeroPullback i hX hF M) ≫
      dmDegreeZeroPullback q hF hTF ((dmModulePullback i hX hF).obj M) ≫
      (DerivedCategory.singleFunctor _ 0).map
        (squarePullbackMap hF hX hTF hTX i p q h c d) := by
  let L := dmStackDerivedPullback h hTX hTF
  let R := dmStackDerivedPullback q hF hTF
  let e := dmDerivedPullbackSquareOfTwoCell i q p h c hX hF hTX hTF
  have nat : R.map ((dmStackDerivedPullback i hX hF).map φ) ≫ e.hom.app (dmDegreeZero M) =
      e.hom.app K ≫ L.map ((dmStackDerivedPullback p hX hTX).map φ) := e.hom.naturality φ
  rw [L.map_comp, L.map_comp, R.map_comp, Category.assoc, Category.assoc, Category.assoc,
      bigJFixed_single_natural, ← Category.assoc, ← nat, Category.assoc,
      bigJFixed_single_square, squarePullbackMap_def]

end HodgeAtoms
