module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.pot_hasRanks_stabilization_partition
public import HodgeAtoms.Nodes.Concepts.pot_hasRanks_stabilization_partition.pot_rank_biprod
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_open_restriction_cone_witness.geometry
public import Mathlib.Algebra.Homology.HomologicalComplexBiprod

public section
namespace HodgeAtoms
open CategoryTheory Limits HodgeAtoms.Stack TauCeti.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)
attribute [local instance] Abelian.hasFiniteBiproducts hasBinaryBiproducts_of_finite_biproducts

set_option backward.isDefEq.respectTransparency false in
/-- The termwise sum is two-term, with finite locally free terms of the sum
of the prescribed ranks in each degree. -/
theorem bigJFixed_product_resolution
    (X : StackInGroupoids.{0})
    (A B : CochainComplex (SheafOfModules.{1}
      (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor))) ℤ)
    (ha : A.IsStrictlyGE (-1)) (ha' : A.IsStrictlyLE 0)
    (hb : B.IsStrictlyGE (-1)) (hb' : B.IsStrictlyLE 0) :
    let F := SheafOfModules.restrictScalars.{1} (structureSheafComparison X).inv
    (A ⊞ B).IsStrictlyGE (-1) ∧ (A ⊞ B).IsStrictlyLE 0 ∧
    ∀ (i : ℤ) (r s : ℕ), EtaleModuleHasRank (F.obj (A.X i)) r →
      EtaleModuleHasRank (F.obj (B.X i)) s →
      SheafOfModules.isFiniteLocallyFree
        (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)) ((A ⊞ B).X i) ∧
      EtaleModuleHasRank (F.obj ((A ⊞ B).X i)) (r+s) := by
  intro F
  refine ⟨?_,?_,?_⟩
  · rw [CochainComplex.isStrictlyGE_iff] at ha hb ⊢
    intro i hi
    exact IsZero.of_iso ((biprod_isZero_iff _ _).mpr ⟨ha i hi,hb i hi⟩)
      (HomologicalComplex.biprodXIso A B i)
  · rw [CochainComplex.isStrictlyLE_iff] at ha' hb' ⊢
    intro i hi
    exact IsZero.of_iso ((biprod_isZero_iff _ _).mpr ⟨ha' i hi,hb' i hi⟩)
      (HomologicalComplex.biprodXIso A B i)
  · intro i r s hr hs
    have rank := etaleModuleHasRank_of_iso (F.mapIso (HomologicalComplex.biprodXIso A B i).symm)
      (pot_rank_biprod X _ _ r s hr hs)
    refine ⟨?_,rank⟩
    obtain ⟨q,hq,rq⟩ := rank.exists_frames
    obtain ⟨u,hu,ru⟩ := rankData_of_restrictScalars_cancel
      (structureSheafComparison X) ((A ⊞ B).X i) (r+s) q hq rq
    letI : u.IsLocallyFreeData := hu
    letI : u.IsFiniteType := ⟨fun k => ⟨((ru k).some.finite_iff).mpr inferInstance⟩⟩
    exact ⟨u.isLocallyFree,u.isFinitePresentation⟩

end HodgeAtoms
