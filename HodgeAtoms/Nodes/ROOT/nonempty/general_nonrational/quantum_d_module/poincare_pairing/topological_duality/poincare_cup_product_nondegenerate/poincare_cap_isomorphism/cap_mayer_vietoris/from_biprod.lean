module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicTopology.Cohomology.CompactSupport.Duality.Basic
public import TauCeti.AlgebraicTopology.Cohomology.CompactSupport.MayerVietoris

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Topology TopologicalSpace AlgebraicTopology

namespace HodgeAtoms

/-- Duality commutes with the signed maps from the two open pieces to the ambient space. -/
@[blueprint "cap_mv_from_biprod"]
theorem capMayerVietorisFromBiprod (n : ℕ) (M : Type) [TopologicalSpace M] [T2Space M]
    [ChartedSpace (Fin n → ℝ) M]
    (o : TauCeti.HomologicalOrientation M (Fin n → ℝ) n) (L : ModuleCat.{0} ℤ)
    (U V : Opens M) (p q : ℕ) (h : p + q = n) :
    let X := TopCat.of M
    let I := ModuleCat.of ℤ (ULift.{0} ℤ)
    let hn : Module.finrank ℝ (Fin n → ℝ) = n := Module.finrank_fin_fun ℝ
    let HcO (A : Opens M) (p : ℕ) :=
      ((Opens.toTopCat X).obj A).compactSupportCohomology I ℤ L p
    let flipV (p : ℕ) : HcO U p ⊞ HcO V p ⟶ HcO U p ⊞ HcO V p :=
      biprod.map (𝟙 (HcO U p)) (-(𝟙 (HcO V p)))
    let fromC (p : ℕ) :=
      flipV p ≫
        TopCat.compactSupportCohomologyMayerVietorisFromBiprod (X := X) I ℤ L U V p
    let DRes (A : Opens M) (p q : ℕ) (h : p + q = n) :=
      letI : ChartedSpace (Fin n → ℝ) A := Opens.instChartedSpace A
      (o.comap (j := (Subtype.val : A → M))
        A.2.isOpenEmbedding_subtypeVal).dualityMap hn L p q h
    let D (p q : ℕ) (h : p + q = n) := o.dualityMap hn L p q h
    let DU (p q : ℕ) (h : p + q = n) := DRes U p q h
    let DV (p q : ℕ) (h : p + q = n) := DRes V p q h
    let ψFrom (q : ℕ) :=
      SSet.mayerVietorisFromBiprod L
        (TopCat.toSSet.map (TopCat.ofHom (ContinuousMap.subtypeVal (U : Set M))))
        (TopCat.toSSet.map (TopCat.ofHom (ContinuousMap.subtypeVal (V : Set M)))) q
    fromC p ≫ D p q h = biprod.map (DU p q h) (-(DV p q h)) ≫ ψFrom q := by
  intro X I hn HcO flipV fromC DRes D DU DV ψFrom
  let F := (singularHomologyFunctor (ModuleCat.{0} ℤ) q).obj L
  let HU := F.obj ((Opens.toTopCat X).obj U)
  let HV := F.obj ((Opens.toTopCat X).obj V)
  apply biprod.hom_ext' (X := HcO U p) (Y := HcO V p)
  · have hψ : (biprod.inl : HU ⟶ HU ⊞ HV) ≫ ψFrom q = F.map (Opens.inclusion' (X := X) U) :=
      SSet.inl_mayerVietorisFromBiprod L
        (TopCat.toSSet.map (Opens.inclusion' (X := X) U))
        (TopCat.toSSet.map (Opens.inclusion' (X := X) V)) q
    have hin : biprod.inl ≫ fromC p = TopCat.compactSupportCohomologyExtend (R := I) (k := ℤ) (M := L)
        (Opens.isOpenEmbedding (X := X) U) p := by
      dsimp only [fromC, flipV]
      simp
      exact TopCat.inl_compactSupportCohomologyMayerVietorisFromBiprod (X := X) I ℤ L U V p
    have hmap : (biprod.inl : HcO U p ⟶ HcO U p ⊞ HcO V p) ≫
        biprod.map (DU p q h) (-(DV p q h)) = DU p q h ≫ biprod.inl := biprod.inl_map _ _
    erw [← Category.assoc, hin, ← Category.assoc, hmap, Category.assoc, hψ]
    exact o.compactSupportCohomologyExtend_inclusion'_dualityMap hn L U p q h
  · have hψ : (biprod.inr : HV ⟶ HU ⊞ HV) ≫ ψFrom q = F.map (Opens.inclusion' (X := X) V) :=
      SSet.inr_mayerVietorisFromBiprod L
        (TopCat.toSSet.map (Opens.inclusion' (X := X) U))
        (TopCat.toSSet.map (Opens.inclusion' (X := X) V)) q
    have hin : biprod.inr ≫ fromC p = -TopCat.compactSupportCohomologyExtend (R := I) (k := ℤ) (M := L)
        (Opens.isOpenEmbedding (X := X) V) p := by
      dsimp only [fromC, flipV]
      simp
      exact TopCat.inr_compactSupportCohomologyMayerVietorisFromBiprod (X := X) I ℤ L U V p
    have hmap : (biprod.inr : HcO V p ⟶ HcO U p ⊞ HcO V p) ≫
        biprod.map (DU p q h) (-(DV p q h)) = (-(DV p q h)) ≫ (biprod.inr : HV ⟶ HU ⊞ HV) :=
      biprod.inr_map (DU p q h) (-(DV p q h))
    erw [← Category.assoc, hin, ← Category.assoc, hmap, Category.assoc, hψ,
      Preadditive.neg_comp, Preadditive.neg_comp]
    exact congrArg Neg.neg (o.compactSupportCohomologyExtend_inclusion'_dualityMap hn L V p q h)

end HodgeAtoms
