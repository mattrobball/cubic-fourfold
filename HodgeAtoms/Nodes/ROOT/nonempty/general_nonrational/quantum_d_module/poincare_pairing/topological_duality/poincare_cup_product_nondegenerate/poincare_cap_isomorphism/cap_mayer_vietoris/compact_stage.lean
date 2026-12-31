module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicTopology.Cohomology.CompactSupport.Duality.Basic
public import TauCeti.AlgebraicTopology.Cohomology.MayerVietoris.Compl
import TauCeti.AlgebraicTopology.Cohomology.Cap.MayerVietoris.Basic

@[expose] public noncomputable section

open CategoryTheory Topology TopologicalSpace

namespace HodgeAtoms

/-- The signed Mayer–Vietoris cap identity at one pair of compact supports, using
`TopCat.mayerVietorisδ` for the ordered cover `(U, V)` and
`TopCat.singularCohomologyComplMayerVietorisδ` for the ordered supports `(K, S)`. -/
@[blueprint "cap_mv_compact_stage"]
theorem capMayerVietorisCompactStage (n : ℕ) (M : Type) [TopologicalSpace M] [T2Space M]
    [ChartedSpace (Fin n → ℝ) M] (o : TauCeti.HomologicalOrientation M (Fin n → ℝ) n)
    (L : ModuleCat.{0} ℤ) (U V : Opens (TopCat.of M))
    (hUV : (U : Set (TopCat.of M)) ∪ V = Set.univ)
    {K S : Set (TopCat.of M)} (hK : IsCompact K) (hS : IsCompact S)
    (hKU : K ⊆ U) (hSV : S ⊆ V)
    (N : Compacts ((Opens.toTopCat (TopCat.of M)).obj (U ⊓ V)))
    (hN : (N.map (Opens.inclusion' (U ⊓ V)) (Opens.inclusion' (U ⊓ V)).hom.continuous :
      Set (TopCat.of M)) = K ∩ S)
    (p q : ℕ) (hpq : p + q + 1 = n) :
    let I := ModuleCat.of ℤ (ULift.{0} ℤ)
    let hn : Module.finrank ℝ (Fin n → ℝ) = n := Module.finrank_fin_fun ℝ
    letI : ChartedSpace (Fin n → ℝ) (U ⊓ V : Opens M) := Opens.instChartedSpace _
    let δHom := TopCat.mayerVietorisδ (X := TopCat.of M) (U := U) (V := V)
      L U.isOpen V.isOpen hUV (q + 1) q
    let δCohom := TopCat.singularCohomologyComplMayerVietorisδ (X := TopCat.of M) (S := K) (T := S)
      I ℤ L hK.isClosed hS.isClosed p (p + 1)
    o.capFundamentalClassOn hn L (hK.union hS) p (q + 1) (by omega) ≫ δHom =
      ((-1 : ℤ) ^ (p + 1)) •
        (δCohom ≫
          TopCat.singularCohomologyComplRestrict I ℤ L hN.symm.subset (p + 1) ≫
          TopCat.singularCohomologyComplCompactsMap (U ⊓ V).isOpenEmbedding.injective N (p + 1) ≫
          (o.comap (U ⊓ V).isOpenEmbedding).capFundamentalClassOn hn L N.isCompact
            (p + 1) q (by omega)) := by
  intro I hn δHom δCohom
  let X := TopCat.of M
  have hsup : U ⊔ V = (⊤ : Opens X) :=
    Opens.ext (by simpa only [Opens.coe_sup, Opens.coe_top] using hUV)
  let C : Compacts X := ⟨K ∪ S, hK.union hS⟩
  let oW := o.comap (U ⊓ V).isOpenEmbedding
  suffices
      ∀ (hdeg : p + (q + 1) = n) (hdegW : p + 1 + q = n),
        o.capFundamentalClassOn hn L (hK.union hS) p (q + 1) hdeg ≫ δHom =
          ((-1 : ℤ) ^ (p + 1)) •
            (δCohom ≫
              TopCat.singularCohomologyComplRestrict (X := X) I ℤ L hN.symm.subset (p + 1) ≫
              TopCat.singularCohomologyComplCompactsMap (U ⊓ V).isOpenEmbedding.injective N
                (p + 1) ≫
              oW.capFundamentalClassOn hn L N.isCompact (p + 1) q hdegW) by
    exact this _ _
  intro hdeg hdegW
  have hId : TopCat.singularCohomologyComplRestrict (X := X) I ℤ L
      (Set.Subset.refl (K ∪ S)) p = 𝟙 _ := by
    unfold TopCat.singularCohomologyComplRestrict
    rw [TopPair.ofSubsetMap_id, TopPair.singularCohomologyMap_id]
  have hδCohom :
      TopCat.singularCohomologyComplMayerVietorisδ (X := X) (S := K) (T := S) I ℤ L
        hK.isClosed hS.isClosed p (p + 1) rfl = δCohom := by
    dsimp only [δCohom]
  have hstage :=
    TopCat.compactSupportCohomologyι_compactSupportCohomologyMayerVietorisδ
      (X := X) (R := I) (k := ℤ) (M := L) U V hsup C hK hS hKU hSV
      (Set.Subset.refl (K ∪ S)) N hN.symm.subset p (p + 1) rfl
  have hstage' :
      TopCat.compactSupportCohomologyι (R := I) (k := ℤ) (M := L) p C ≫
        TopCat.compactSupportCohomologyMayerVietorisδ (X := X) I ℤ L U V hsup p (p + 1) rfl =
      δCohom ≫
        TopCat.singularCohomologyComplRestrict (X := X) I ℤ L hN.symm.subset (p + 1) ≫
        TopCat.singularCohomologyComplCompactsMap (U ⊓ V).isOpenEmbedding.injective N (p + 1) ≫
        TopCat.compactSupportCohomologyι (p + 1) N := by
    rw [hId, Category.id_comp, hδCohom] at hstage
    exact hstage
  let δHomLib := TopCat.mayerVietorisδ (X := X) (U := U) (V := V) L U.isOpen V.isOpen
    (congrArg (fun W : Opens X => (W : Set X)) hsup) (q + 1) q rfl
  have hδHom : δHom = δHomLib := by
    dsimp only [δHom, δHomLib]
  have hoW :
      o.comap (j := (Opens.inclusion' (U ⊓ V)).hom) (U ⊓ V).isOpenEmbedding = oW := by
    rfl
  have hDU := o.dualityMap_mayerVietorisδ L hn U V hsup p q hdeg
  have hDU' :
      o.dualityMap hn L p (q + 1) hdeg ≫ δHom =
        ((-1 : ℤ) ^ (p + 1)) •
          (TopCat.compactSupportCohomologyMayerVietorisδ (X := X) I ℤ L U V hsup p (p + 1) rfl ≫
            oW.dualityMap hn L (p + 1) q hdegW) := by
    rw [hδHom]
    simpa only [hoW, δHomLib] using hDU
  erw [← o.compactSupportCohomologyι_dualityMap hn L p (q + 1) hdeg C,
    Category.assoc, hDU', Preadditive.comp_zsmul, ← Category.assoc, hstage',
    Category.assoc, Category.assoc, Category.assoc,
    oW.compactSupportCohomologyι_dualityMap hn L (p + 1) q hdegW N]
  congr

end HodgeAtoms
