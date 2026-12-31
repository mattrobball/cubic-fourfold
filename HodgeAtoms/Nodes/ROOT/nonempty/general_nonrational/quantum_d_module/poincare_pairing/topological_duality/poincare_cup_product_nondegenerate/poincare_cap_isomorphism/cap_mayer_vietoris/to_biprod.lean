module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicTopology.Cohomology.CompactSupport.Duality.Basic
public import TauCeti.AlgebraicTopology.Cohomology.CompactSupport.MayerVietoris

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Topology TopologicalSpace AlgebraicTopology

namespace HodgeAtoms

/-- Duality commutes with the signed maps from the intersection. -/
@[blueprint "cap_mv_to_biprod"]
theorem capMayerVietorisToBiprod (n : ℕ) (M : Type) [TopologicalSpace M] [T2Space M]
    [ChartedSpace (Fin n → ℝ) M]
    (o : TauCeti.HomologicalOrientation M (Fin n → ℝ) n) (L : ModuleCat.{0} ℤ)
    (U V : Opens M) (p q : ℕ) (h : p + q = n) :
    let X := TopCat.of M
    let I := ModuleCat.of ℤ (ULift.{0} ℤ)
    let W := U ⊓ V
    let hn : Module.finrank ℝ (Fin n → ℝ) = n := Module.finrank_fin_fun ℝ
    let HcO (A : Opens M) (p : ℕ) :=
      ((Opens.toTopCat X).obj A).compactSupportCohomology I ℤ L p
    let _HomO (A : Opens M) (q : ℕ) :=
      ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) q).obj L).obj
        ((Opens.toTopCat X).obj A)
    let flipV (p : ℕ) : HcO U p ⊞ HcO V p ⟶ HcO U p ⊞ HcO V p :=
      biprod.map (𝟙 (HcO U p)) (-(𝟙 (HcO V p)))
    let toC (p : ℕ) :=
      TopCat.compactSupportCohomologyMayerVietorisToBiprod (X := X) I ℤ L U V p ≫ flipV p
    let DRes (A : Opens M) (p q : ℕ) (h : p + q = n) :=
      letI : ChartedSpace (Fin n → ℝ) A := Opens.instChartedSpace A
      (o.comap (j := (Subtype.val : A → M))
        A.2.isOpenEmbedding_subtypeVal).dualityMap hn L p q h
    let DU (p q : ℕ) (h : p + q = n) := DRes U p q h
    let DV (p q : ℕ) (h : p + q = n) := DRes V p q h
    let DW (p q : ℕ) (h : p + q = n) := DRes W p q h
    let ψTo (q : ℕ) :=
      SSet.mayerVietorisToBiprod L
        (TopCat.toSSet.map
          (TopCat.ofHom (ContinuousMap.inclusion
            (Set.inter_subset_left (t := (V : Set M))))))
        (TopCat.toSSet.map
          (TopCat.ofHom (ContinuousMap.inclusion
            (Set.inter_subset_right (s := (U : Set M)))))) q
    DW p q h ≫ ψTo q = toC p ≫ biprod.map (DU p q h) (-(DV p q h)) := by
  intro X I W hn HcO HomO flipV toC DRes DU DV DW ψTo
  let F := (singularHomologyFunctor (ModuleCat.{0} ℤ) q).obj L
  apply biprod.hom_ext (X := HomO U q) (Y := HomO V q)
  · have hψ : ψTo q ≫ biprod.fst =
        F.map ((Opens.toTopCat X).map (homOfLE inf_le_left : W ⟶ U)) :=
      SSet.mayerVietorisToBiprod_fst L _ _ q
    have hproj : toC p ≫ biprod.fst =
        TopCat.compactSupportCohomologyExtend
          (Opens.isOpenEmbedding_toTopCat_map (homOfLE inf_le_left : W ⟶ U)) p := by
      dsimp only [toC, flipV]
      simp
      exact TopCat.compactSupportCohomologyMayerVietorisToBiprod_fst (X := X) I ℤ L U V p
    have hmap : biprod.map (DU p q h) (-(DV p q h)) ≫
        (biprod.fst : HomO U q ⊞ HomO V q ⟶ HomO U q) = biprod.fst ≫ DU p q h :=
      biprod.map_fst _ _
    erw [Category.assoc (DW p q h), hψ, Category.assoc (toC p), hmap,
      ← Category.assoc (toC p), hproj]
    exact (o.compactSupportCohomologyExtend_toTopCat_map_dualityMap hn L
      (homOfLE inf_le_left : W ⟶ U) p q h).symm
  · have hψ : ψTo q ≫ biprod.snd =
        -F.map ((Opens.toTopCat X).map (homOfLE inf_le_right : W ⟶ V)) :=
      SSet.mayerVietorisToBiprod_snd L _ _ q
    have hproj : toC p ≫ biprod.snd =
        TopCat.compactSupportCohomologyExtend
          (Opens.isOpenEmbedding_toTopCat_map (homOfLE inf_le_right : W ⟶ V)) p := by
      dsimp only [toC, flipV]
      simp
      have hs := TopCat.compactSupportCohomologyMayerVietorisToBiprod_snd (X := X) I ℤ L U V p
      simpa only [Preadditive.neg_comp, neg_neg] using congrArg Neg.neg hs
    have hmap : biprod.map (DU p q h) (-(DV p q h)) ≫
        (biprod.snd : HomO U q ⊞ HomO V q ⟶ HomO V q) = biprod.snd ≫ (-(DV p q h)) :=
      biprod.map_snd _ _
    erw [Category.assoc (DW p q h), hψ, Category.assoc (toC p), hmap,
      ← Category.assoc (toC p), hproj, Preadditive.comp_neg, Preadditive.comp_neg]
    exact congrArg Neg.neg (o.compactSupportCohomologyExtend_toTopCat_map_dualityMap hn L
      (homOfLE inf_le_right : W ⟶ V) p q h).symm

end HodgeAtoms
