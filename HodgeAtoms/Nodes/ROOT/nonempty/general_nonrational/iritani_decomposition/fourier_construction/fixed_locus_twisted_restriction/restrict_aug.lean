module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.fixed_obstruction_descent_iso
import HodgeAtoms.Nodes.Concepts.fixed_obstruction_descent_iso.api

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.square_aug
public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms

universe u

attribute [local instance] smallEtaleHasDerivedCategory
set_option backward.isDefEq.respectTransparency false

/-- The restriction of an equivariant augmentation via two action squares
intertwines derived descent with ordinary descent. -/
theorem bigJFixed_restrict_augmentation
    {F X TF TX : StackInGroupoids.{u}}
    (i : StackInGroupoids.Hom F X) (h : StackInGroupoids.Hom TF TX)
    (p a : StackInGroupoids.Hom TX X) (q b : StackInGroupoids.Hom TF F)
    (c : (q ≫ i : TF.toSchPseudofunctor ⟶ X.toSchPseudofunctor) ≅ h ≫ p)
    (d : (b ≫ i : TF.toSchPseudofunctor ⟶ X.toSchPseudofunctor) ≅ h ≫ a)
    (hX : IsDeligneMumford X) (hF : IsDeligneMumford F)
    (hTX : IsDeligneMumford TX) (hTF : IsDeligneMumford TF)
    {K : DerivedCategory (DifferentialStackModules X)}
    {M : DifferentialStackModules X} {N : DifferentialStackModules TX}
    (φ : K ⟶ dmDegreeZero M)
    (δ : (dmStackDerivedPullback p hX hTX).obj K ≅ (dmStackDerivedPullback a hX hTX).obj K)
    (u : (dmModulePullback p hX hTX).obj M ≅ N)
    (v : (dmModulePullback a hX hTX).obj M ≅ N)
    (hs : (dmStackDerivedPullback p hX hTX).map φ ≫ dmDegreeZeroPullback p hX hTX M ≫
        (DerivedCategory.singleFunctor _ 0).map u.hom =
      δ.hom ≫ (dmStackDerivedPullback a hX hTX).map φ ≫ dmDegreeZeroPullback a hX hTX M ≫
        (DerivedCategory.singleFunctor _ 0).map v.hom) :
    let ψ := (dmStackDerivedPullback i hX hF).map φ ≫ dmDegreeZeroPullback i hX hF M
    let U := (dmModulePullback i hX hF).obj M
    let γ := fixedModuleDescentIso i h p a q b c d hX hF hTX hTF M (u ≪≫ v.symm)
    (dmStackDerivedPullback q hF hTF).map ψ ≫ dmDegreeZeroPullback q hF hTF U ≫
        (DerivedCategory.singleFunctor _ 0).map γ.hom =
      (fixedObstructionDescentIso i h p a q b c d hX hF hTX hTF K δ).hom ≫
        (dmStackDerivedPullback b hF hTF).map ψ ≫ dmDegreeZeroPullback b hF hTF U := by
  let S := DerivedCategory.singleFunctor (DifferentialStackModules TF) 0
  let L := dmStackDerivedPullback h hTX hTF
  let z := squarePullbackMap hF hX hTF hTX i a b h d v.hom
  have : IsIso z := isIso_squarePullbackMap hF hX hTF hTX i a b h d v.hom
  apply (cancel_mono (S.map z)).mp
  simp only [Category.assoc]
  rw [← S.map_comp, fixedModuleDescentIso_hom_comp_squarePullbackMap,
    ← bigJFixed_square_augmentation, ← bigJFixed_square_augmentation, hs,
    L.map_comp δ.hom, fixedObstructionDescentIso_def]
  simp only [L, Iso.trans_hom, Iso.symm_hom, Iso.app_hom, Iso.app_inv,
    CategoryTheory.Functor.mapIso_hom, Category.assoc, Iso.inv_hom_id_app_assoc]

end HodgeAtoms
