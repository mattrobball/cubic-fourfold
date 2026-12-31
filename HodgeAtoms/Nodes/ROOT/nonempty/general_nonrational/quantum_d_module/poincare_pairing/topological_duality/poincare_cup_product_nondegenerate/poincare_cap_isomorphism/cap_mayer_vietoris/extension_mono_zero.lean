module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicTopology.Cohomology.CompactSupport.Extension

@[expose] public noncomputable section

open CategoryTheory Topology

namespace HodgeAtoms

/-- Extension by zero is injective on degree-zero compactly supported singular cohomology. -/
@[blueprint "compact_support_extension_mono_zero"]
theorem mono_compactSupportCohomologyExtend_zero {k : Type u} [Ring k]
    [Linear k (ModuleCat.{u} k)]
    (R L : ModuleCat.{u} k) {X Y : TopCat.{u}} [T2Space Y] {j : X ⟶ Y}
    (hj : IsOpenEmbedding j) :
    Mono (TopCat.compactSupportCohomologyExtend (R := R) (k := k) (M := L) hj 0) := by
  -- Degree 0: relative-to-absolute cohomology is mono, so enlarging a compact support is mono,
  -- so each stage map into the filtered colimit is mono. Extension on a stage is inverse
  -- excision followed by that stage map, and every compactly supported class comes from a stage.
  refine (ModuleCat.mono_iff_injective _).2 ((injective_iff_map_eq_zero _).2 ?_)
  intro x hx
  obtain ⟨K, _, y, rfl⟩ :=
    TopCat.exists_compactSupportCohomologyι_eq (R := R) (k := k) (M := L) x
      (⊥ : TopologicalSpace.Compacts X)
  have stage_zero {Z : TopCat.{u}} {S : TopologicalSpace.Compacts Z}
      {z : (TopPair.ofSubset (S : Set Z)ᶜ).singularCohomology R k L 0}
      (hz : TopCat.compactSupportCohomologyι (R := R) (k := k) (M := L) 0 S z = 0) : z = 0 := by
    rw [TopCat.compactSupportCohomologyι_eq_zero_iff] at hz
    obtain ⟨T, hST, hmap⟩ := hz
    have hfac := TopPair.singularCohomologyMap_ofSubsetMap_id_comp_singularCohomologyπ
      (R := R) (k := k) (M := L) (TopCat.mapsTo_id_compl_compacts hST) 0
    have hfac_z := ConcreteCategory.congr_hom hfac z
    simp only [ConcreteCategory.comp_apply, hmap, map_zero] at hfac_z
    exact (ModuleCat.mono_iff_injective _).1
      (TopPair.instMonoModuleCatSingularCohomologyπOfNatNat
        (TopPair.ofSubset (S : Set Z)ᶜ) R k L)
      (hfac_z.symm.trans (map_zero _).symm)
  have hstage :
      TopCat.compactSupportCohomologyι (R := R) (k := k) (M := L) 0
          (K.map j j.hom.continuous)
          ((TopCat.singularCohomologyComplCompactsMapIso R k L hj K 0).inv y) = 0 := by
    have hcomp := ConcreteCategory.congr_hom
      (TopCat.compactSupportCohomologyι_comp_extend (R := R) (k := k) (M := L) hj 0 K) y
    simp only [ConcreteCategory.comp_apply] at hcomp
    exact hcomp.symm.trans hx
  rw [← CategoryTheory.Iso.inv_hom_id_apply
      (TopCat.singularCohomologyComplCompactsMapIso R k L hj K 0) y,
    stage_zero hstage, map_zero, map_zero]

end HodgeAtoms
