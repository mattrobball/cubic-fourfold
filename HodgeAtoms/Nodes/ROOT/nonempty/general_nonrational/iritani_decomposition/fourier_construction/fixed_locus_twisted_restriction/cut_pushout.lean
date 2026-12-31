module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.branch_closure
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.cut_chart
import Hironaka.Scheme.BlowUp.Descent
import TauCeti.AlgebraicGeometry.IdealSheaf.Locality
import StacksFrontier.AlgebraicGeometry.Curves.ContractingRationalBridges.UnionStructureSquare

public section
open CategoryTheory Limits AlgebraicGeometry TauCeti TauCeti.NodeAlgebra
open AlgebraicGeometry.Scheme.IdealSheafData
namespace HodgeAtoms

/-- Cut along labelled persistent nodes. Away from the two opens it suffices to
have flat node charts on which those opens are the punctured branches. Taking
schematic closures recovers the source as a pushout over their intersection. -/
theorem bigJFixed_cut_pushout {C : Scheme.{0}} (U V : C.Opens)
    [QuasiCompact U.ι] [QuasiCompact V.ι]
    (charts : ∀ z : C, z ∉ U → z ∉ V →
      ∃ (R B : Type) (_ : CommRing R) (_ : CommRing B)
        (_ : Algebra (NodeAlgebra R 0) B) (_ : Module.Flat (NodeAlgebra R 0) B)
        (f : Spec (.of B) ⟶ C), Flat f ∧ z ∈ Set.range f ∧
        let x := algebraMap (NodeAlgebra R 0) B (coord (0 : R) 0)
        let y := algebraMap (NodeAlgebra R 0) B (coord (0 : R) 1)
        f ⁻¹' Set.range U.ι = Set.range (Spec.map (CommRingCat.ofHom (algebraMap B (Localization.Away x)))) ∧
        f ⁻¹' Set.range V.ι = Set.range (Spec.map (CommRingCat.ofHom (algebraMap B (Localization.Away y))))) :
    let I := U.ι.ker
    let J := V.ι.ker
    I ⊓ J = ⊥ ∧ IsPushout (inclusion (I := I) (J := I ⊔ J) le_sup_left)
      (inclusion (I := J) (J := I ⊔ J) le_sup_right) I.subschemeι J.subschemeι := by
  intro I J
  suffices h : I ⊓ J = ⊥ from
    ⟨h, (Stacks.AlgebraicGeometry.isPushout_subscheme_of_inf_eq_bot I J h).flip⟩
  apply eq_bot_iff.mpr
  apply le_of_stalkIdeal_le
  intro z
  have test {Y : Scheme.{0}} (f : Y ⟶ C) [Flat f] (hz : z ∈ Set.range f)
      (h : (I ⊓ J).comap f ≤ (⊥ : C.IdealSheafData).comap f) :
      (I ⊓ J).stalkIdeal z ≤ (⊥ : C.IdealSheafData).stalkIdeal z := by
    obtain ⟨u, rfl⟩ := hz
    have hh := stalkIdeal_mono h u
    rw [stalkIdeal_comap, stalkIdeal_comap] at hh
    exact Ideal.le_comap_map.trans ((Ideal.comap_mono hh).trans
      (f.comap_stalkMap_map_eq_self u _).le)
  by_cases hu : z ∈ U
  · apply test U.ι ⟨⟨z, hu⟩, rfl⟩
    exact (comap_mono U.ι (inf_le_left : I ⊓ J ≤ I)).trans
      (by rw [comap_bot]; exact U.ι.comap_ker_self.le)
  by_cases hv : z ∈ V
  · apply test V.ι ⟨⟨z, hv⟩, rfl⟩
    exact (comap_mono V.ι (inf_le_right : I ⊓ J ≤ J)).trans
      (by rw [comap_bot]; exact V.ι.comap_ker_self.le)
  obtain ⟨R, B, _, _, _, _, f, hf, hz, hU, hV⟩ := charts z hu hv
  apply test f hz
  rw [comap_bot]
  let K := (I ⊓ J).comap f
  let x := algebraMap (NodeAlgebra R 0) B (coord (0 : R) 0)
  let y := algebraMap (NodeAlgebra R 0) B (coord (0 : R) 1)
  let i := Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (Ideal.span {x})))
  let j := Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (Ideal.span {y})))
  have hki : K.subschemeι.ker ≤ i.ker := by
    rw [ker_subschemeι]
    exact (comap_mono f (inf_le_right : I ⊓ J ≤ J)).trans
      (bigJFixed_branch_closure R B 1 V f hV).le
  have hkj : K.subschemeι.ker ≤ j.ker := by
    rw [ker_subschemeι]
    exact (comap_mono f (inf_le_left : I ⊓ J ≤ I)).trans
      (bigJFixed_branch_closure R B 0 U f hU).le
  let a := IsClosedImmersion.lift K.subschemeι i hki
  let b := IsClosedImmersion.lift K.subschemeι j hkj
  have ha : a ≫ K.subschemeι = i := IsClosedImmersion.lift_fac ..
  have hb : b ≫ K.subschemeι = j := IsClosedImmersion.lift_fac ..
  have po := (bigJFixed_cut_chart R B).2
  obtain ⟨d, hd, hd'⟩ := po.exists_desc a b (by
    apply (cancel_mono K.subschemeι).mp
    rw [Category.assoc, ha, Category.assoc, hb]
    exact po.w)
  have e : d ≫ K.subschemeι = 𝟙 _ := po.hom_ext
    (by rw [← Category.assoc, hd, ha, Category.comp_id])
    (by rw [← Category.assoc, hd', hb, Category.comp_id])
  have hle := d.le_ker_comp K.subschemeι
  rw [e, ker_subschemeι, Scheme.Hom.ker_eq_bot_of_isIso] at hle
  exact hle

end HodgeAtoms
