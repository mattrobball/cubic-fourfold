module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.power_coordinate

public section
open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

attribute [local instance] smallEtaleHasDerivedCategory
local notation "D[" X "]" => DerivedCategory (DifferentialStackModules X)
local notation "St" => StackInGroupoids.toSchPseudofunctor

variable {B C C' F Y : StackInGroupoids.{0}} (hB : IsDeligneMumford B)
    (hC : IsDeligneMumford C) (hC' : IsDeligneMumford C') (hF : IsDeligneMumford F)
    (hY : IsDeligneMumford Y) (u : St B ⟶ St C) (pF : St C ⟶ St F) (i : St F ⟶ St Y)
    (J : St C ⟶ St C') (pY : St C' ⟶ St Y) (hk : pF ≫ i = J ≫ pY) (K : D[Y])

/-- An arm evaluation natural in its cell can be read along the fixed coordinate.
The resulting value after the two pullback comparisons is the value along the ambient
coordinate transported through the commuting square. -/
theorem bigJFixed_arm_power_coordinate {A : D[B]} {s : St B ⟶ St Y}
    (b : ∀ t : St B ⟶ St Y, (s ≅ t) → (A ⟶ (dmStackDerivedPullback t hY hB).obj K))
    (hb : ∀ (t' t : St B ⟶ St Y) (R : s ≅ t') (c : t' ≅ t),
      b t (R ≪≫ c) = b t' R ≫ (dmEtaleDerivedTwoMorphism hY hB c).hom.app K)
    (R : s ≅ (u ≫ J) ≫ pY) :
    ∃ R' : s ≅ (u ≫ pF) ≫ i,
      b _ R' ≫ (dmDerivedPullbackCompIso i (u ≫ pF) hY hF hB).hom.app K ≫
        (dmDerivedPullbackCompIso pF u hF hC hB).hom.app ((dmStackDerivedPullback i hY hF).obj K) =
      b _ R ≫
        ((dmDerivedPullbackCompIso pY (u ≫ J) hY hC' hB).app K ≪≫
          (dmDerivedPullbackCompIso J u hC' hC hB).app ((dmStackDerivedPullback pY hY hC').obj K) ≪≫
          ((dmStackDerivedPullback u hC hB).mapIso (((dmDerivedPullbackCompIso i pF hY hF hC).app K).symm ≪≫
            eqToIso (congrArg (fun c : St C ⟶ St Y => (dmStackDerivedPullback c hY hC).obj K) hk) ≪≫
            (dmDerivedPullbackCompIso pY J hY hC' hC).app K)).symm).hom := by
  let c := Bicategory.associator (B := SchPseudofunctor.{0}) u J pY ≪≫
    Bicategory.whiskerLeftIso u (eqToIso hk.symm) ≪≫ (Bicategory.associator u pF i).symm
  refine ⟨R ≪≫ c, ?_⟩
  exact (congrArg (fun z => z ≫ _ ≫ _) (hb _ _ R c)).trans
    ((Category.assoc _ _ _).trans (congrArg (fun z => b _ R ≫ z)
      (bigJFixed_power_coordinate hB hC hC' hF hY u pF i J pY hk K)))

end HodgeAtoms.Stack
