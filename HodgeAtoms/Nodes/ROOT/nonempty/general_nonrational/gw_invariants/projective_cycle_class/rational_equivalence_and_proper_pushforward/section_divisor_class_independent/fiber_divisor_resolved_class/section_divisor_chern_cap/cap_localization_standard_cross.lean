module

public meta import HodgeAtoms.Blueprint.Attr
public import SymplecticGeometry.AlgebraicTopology.Singular.Kunneth.RelativePair
public import SymplecticGeometry.AlgebraicTopology.Singular.RelativeClass
public import SymplecticGeometry.Topology.Category.TopCat.Monoidal
public import HodgeAtoms.Nodes.ROOT.low_degree_hodge_classes.hyperplane_powers_nonzero.intersection_number.projective_fundamental_class_comparison.local_images_source.real_model_normalization.simplex_class_bridge
import HodgeAtoms.Nodes.ROOT.low_degree_hodge_classes.hyperplane_powers_nonzero.intersection_number.projective_fundamental_class_comparison.local_images_source.real_model_normalization.tau_ceti_sign
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.rational_equivalence_and_proper_pushforward.section_divisor_class_independent.fiber_divisor_resolved_class.section_divisor_chern_cap.cap_localization_cross_cast
import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.Orientation.Cross.Sign
import SymplecticGeometry.AlgebraicTopology.SimplicialSet.Homology.Relative.RestrictScalars

public section

open CategoryTheory AlgebraicTopology AlgebraicTopology.Singular MonoidalCategory
  CartesianMonoidalCategory TauCeti Module
open scoped Simplicial

namespace HodgeAtoms

/-- The integral cross product of the classes of the standard simplices of `ℝ^{a+1}` and
`ℝ^{b+1}`, read in `ℝ^{a+b+2}` by joining the coordinates, is the class of the standard simplex. -/
private theorem capLoc_standardCross_int (a b : ℕ) (h : (a + 1) + (b + 1) = a + b + 1 + 1)
    (k : TopCat.of (Fin (a + 1) → ℝ) ⊗ TopCat.of (Fin (b + 1) → ℝ) ⟶
      TopCat.of (Fin (a + b + 1 + 1) → ℝ))
    (hk : ∀ w i, (k w : Fin (a + b + 1 + 1) → ℝ) i =
      Sum.elim (fst (TopCat.of (Fin (a + 1) → ℝ)) (TopCat.of (Fin (b + 1) → ℝ)) w)
        (snd (TopCat.of (Fin (a + 1) → ℝ)) (TopCat.of (Fin (b + 1) → ℝ)) w)
        (finSumFinEquiv.symm (Fin.cast h.symm i)))
    (hmaps : Set.MapsTo k
      (fst (TopCat.of (Fin (a + 1) → ℝ)) (TopCat.of (Fin (b + 1) → ℝ)) ⁻¹' ({0}ᶜ : Set _) ∪
        snd (TopCat.of (Fin (a + 1) → ℝ)) (TopCat.of (Fin (b + 1) → ℝ)) ⁻¹' ({0}ᶜ : Set _))
      ({0}ᶜ : Set (Fin (a + b + 1 + 1) → ℝ))) :
    (TopPair.singularHomologyMap (TopPair.ofSubsetMap k hmaps) (ModuleCat.of ℤ (ULift.{0} ℤ))
        (a + b + 1 + 1)).hom
      ((TopPair.singularHomologyCoefficientMap (ModuleCat.uliftTensorSelfIso ℤ).hom _
          (a + b + 1 + 1)).hom
        ((TopCat.singularHomologyCrossRelPair (TopCat.of (Fin (a + 1) → ℝ))
            (TopCat.of (Fin (b + 1) → ℝ)) ({0}ᶜ : Set _) ({0}ᶜ : Set _)
            (ModuleCat.of ℤ (ULift.{0} ℤ)) (ModuleCat.of ℤ (ULift.{0} ℤ))
            (a + 1) (b + 1) (a + b + 1 + 1) h).hom
          (((puncturedPair ℝ (a + 1)).relClass (ModuleCat.of ℤ (ULift.{0} ℤ))
              (standardSingularSimplex (a + 1))
              (standardSingularSimplex_faces_avoid_origin a)).hom (ULift.up 1) ⊗ₜ
            ((puncturedPair ℝ (b + 1)).relClass (ModuleCat.of ℤ (ULift.{0} ℤ))
              (standardSingularSimplex (b + 1))
              (standardSingularSimplex_faces_avoid_origin b)).hom (ULift.up 1)))) =
      ((puncturedPair ℝ (a + b + 1 + 1)).relClass (ModuleCat.of ℤ (ULift.{0} ℤ))
        (standardSingularSimplex (a + b + 1 + 1))
        (standardSingularSimplex_faces_avoid_origin (a + b + 1))).hom (ULift.up 1) := by
  have hE : finrank ℝ (Fin (a + 1) → ℝ) = a + 1 := finrank_fin_fun ℝ
  have hF : finrank ℝ (Fin (b + 1) → ℝ) = b + 1 := finrank_fin_fun ℝ
  have hG : finrank ℝ (Fin (a + b + 1 + 1) → ℝ) = a + b + 1 + 1 := finrank_fin_fun ℝ
  have hP : finrank ℝ ((Fin (a + 1) → ℝ) × (Fin (b + 1) → ℝ)) = a + b + 1 + 1 := by
    rw [finrank_prod, hE, hF, h]
  let e : Fin (a + 1) ⊕ Fin (b + 1) ≃ Fin (a + b + 1 + 1) := finSumFinEquiv.trans (finCongr h)
  let L0 : ((Fin (a + 1) → ℝ) × (Fin (b + 1) → ℝ)) ≃ₗ[ℝ] (Fin (a + b + 1 + 1) → ℝ) :=
    (LinearEquiv.sumArrowLequivProdArrow (Fin (a + 1)) (Fin (b + 1)) ℝ ℝ).symm.trans
      (LinearEquiv.funCongrLeft ℝ ℝ e.symm)
  have hL0 : ∀ (z : (Fin (a + 1) → ℝ) × (Fin (b + 1) → ℝ)) (i : Fin (a + b + 1 + 1)),
      L0 z i = Sum.elim z.1 z.2 (e.symm i) := fun _ _ => rfl
  let pa := Pi.basisFun ℝ (Fin (a + 1))
  let pb := Pi.basisFun ℝ (Fin (b + 1))
  have hbasis : (((pa.prod pb).reindex finSumFinEquiv).reindex (finCongr h)).map L0 =
      Pi.basisFun ℝ (Fin (a + b + 1 + 1)) := by
    apply Basis.eq_of_apply_eq
    intro i
    obtain ⟨x, rfl⟩ := e.surjective i
    have hx : finSumFinEquiv.symm ((finCongr h).symm (e x)) = x := by
      change finSumFinEquiv.symm ((finCongr h).symm (finCongr h (finSumFinEquiv x))) = x
      rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
    rw [Basis.map_apply, Basis.reindex_apply, Basis.reindex_apply, hx]
    funext j
    obtain ⟨y, rfl⟩ := e.surjective j
    rw [hL0, e.symm_apply_apply, Pi.basisFun_apply, Pi.single_apply]
    simp only [e.apply_eq_iff_eq]
    rcases x with x | x <;> rcases y with y | y <;>
      simp [pa, pb, Basis.prod_apply, Pi.single_apply]
  let ω := Orientation.reindex ℝ ((Fin (a + 1) → ℝ) × (Fin (b + 1) → ℝ)) (finCongr h)
    (pa.orientation.prod pb.orientation hE hF)
  have hor : Orientation.map (Fin (a + b + 1 + 1)) L0 ω =
      (Pi.basisFun ℝ (Fin (a + b + 1 + 1))).orientation := by
    dsimp only [ω]
    rw [Orientation.prod_basis_orientation, ← Basis.orientation_reindex,
      ← Basis.orientation_map]
    exact congrArg Basis.orientation hbasis
  let L := L0.toContinuousLinearEquiv
  have hmap := Orientation.localOrientation_map L ω hP hG
  have hor' : Orientation.map (Fin (a + b + 1 + 1)) L.toLinearEquiv ω =
      (Pi.basisFun ℝ (Fin (a + b + 1 + 1))).orientation := hor
  rw [hor'] at hmap
  have hmapv := congrArg Subtype.val hmap
  rw [TauCeti.LocalOrientation.coe_map] at hmapv
  have hcross := TauCeti.LocalOrientation.coe_cross_localOrientation_eq_neg_one_pow_smul
    hE hF h pa.orientation pb.orientation
  rw [TauCeti.LocalOrientation.coe_cross, SymplecticGeometry.localHomologyCross_eq] at hcross
  have ha := realModelNormalizationTauCetiPi a
  have hb := realModelNormalizationTauCetiPi b
  have hc := realModelNormalizationTauCetiPi (a + b + 1)
  change (pa.orientation.localOrientation hE).val = _ at ha
  change (pb.orientation.localOrientation hF).val = _ at hb
  have ha' : ((puncturedPair ℝ (a + 1)).relClass (ModuleCat.of ℤ (ULift.{0} ℤ))
        (standardSingularSimplex (a + 1))
        (standardSingularSimplex_faces_avoid_origin a)).hom (ULift.up 1) =
      ((-1 : ℤ) ^ (a * (a + 1) / 2)) • (pa.orientation.localOrientation hE).val := by
    rw [ha]
    rcases neg_one_pow_eq_or ℤ (a * (a + 1) / 2) with s | s <;> rw [s] <;> simp
  have hb' : ((puncturedPair ℝ (b + 1)).relClass (ModuleCat.of ℤ (ULift.{0} ℤ))
        (standardSingularSimplex (b + 1))
        (standardSingularSimplex_faces_avoid_origin b)).hom (ULift.up 1) =
      ((-1 : ℤ) ^ (b * (b + 1) / 2)) • (pb.orientation.localOrientation hF).val := by
    rw [hb]
    rcases neg_one_pow_eq_or ℤ (b * (b + 1) / 2) with s | s <;> rw [s] <;> simp
  have hprodmaps : Set.MapsTo (TopCat.tensorObjIsoProd (TopCat.of (Fin (a + 1) → ℝ))
        (TopCat.of (Fin (b + 1) → ℝ))).hom
      (fst (TopCat.of (Fin (a + 1) → ℝ)) (TopCat.of (Fin (b + 1) → ℝ)) ⁻¹' ({0}ᶜ : Set _) ∪
        snd (TopCat.of (Fin (a + 1) → ℝ)) (TopCat.of (Fin (b + 1) → ℝ)) ⁻¹' ({0}ᶜ : Set _))
      ({((0 : Fin (a + 1) → ℝ), (0 : Fin (b + 1) → ℝ))}ᶜ : Set _) := by
    intro w hw hh
    rw [Set.mem_singleton_iff] at hh
    erw [TopCat.tensorObjIsoProd_hom_apply] at hh
    rcases hw with hw | hw
    exacts [hw (congrArg Prod.fst hh), hw (congrArg Prod.snd hh)]
  have hsigned : (TopPair.singularHomologyMap (TopPair.ofSubsetMap (TopCat.tensorObjIsoProd
          (TopCat.of (Fin (a + 1) → ℝ)) (TopCat.of (Fin (b + 1) → ℝ))).hom
          hprodmaps)
        (ModuleCat.of ℤ (ULift.{0} ℤ)) (a + b + 1 + 1)).hom
      ((TopPair.singularHomologyCoefficientMap (ModuleCat.uliftTensorSelfIso ℤ).hom _
          (a + b + 1 + 1)).hom
        ((TopCat.singularHomologyCrossRelPair (TopCat.of (Fin (a + 1) → ℝ))
            (TopCat.of (Fin (b + 1) → ℝ)) ({0}ᶜ : Set _) ({0}ᶜ : Set _)
            (ModuleCat.of ℤ (ULift.{0} ℤ)) (ModuleCat.of ℤ (ULift.{0} ℤ))
            (a + 1) (b + 1) (a + b + 1 + 1) h).hom
          (((puncturedPair ℝ (a + 1)).relClass (ModuleCat.of ℤ (ULift.{0} ℤ))
              (standardSingularSimplex (a + 1))
              (standardSingularSimplex_faces_avoid_origin a)).hom (ULift.up 1) ⊗ₜ
            ((puncturedPair ℝ (b + 1)).relClass (ModuleCat.of ℤ (ULift.{0} ℤ))
              (standardSingularSimplex (b + 1))
              (standardSingularSimplex_faces_avoid_origin b)).hom (ULift.up 1)))) =
      (((-1 : ℤ) ^ (a * (a + 1) / 2)) * ((-1) ^ (b * (b + 1) / 2)) *
          (-1) ^ ((a + 1) * (b + 1))) • (ω.localOrientation hP).val := by
    have hΦ : ∀ {M N P : ModuleCat.{0} ℤ} (Φ : MonoidalCategoryStruct.tensorObj M N ⟶ P)
        (r s : ℤ) (x : M) (y : N),
        Φ.hom ((r • x) ⊗ₜ[ℤ] (s • y)) = (r * s) • Φ.hom (x ⊗ₜ[ℤ] y) := by
      intro M N P Φ r s x y
      have h1 : ∀ (z : M) (w : N) (t : ℤ), Φ.hom (z ⊗ₜ[ℤ] (t • w)) = t • Φ.hom (z ⊗ₜ[ℤ] w) :=
        fun z w t => map_zsmul (AddMonoidHom.mk' (fun w' : N => Φ.hom (z ⊗ₜ[ℤ] w')) fun u v =>
          (congrArg Φ.hom (TensorProduct.tmul_add z u v)).trans (map_add Φ.hom _ _)) t w
      have h2 : ∀ (z : M) (w : N) (t : ℤ), Φ.hom ((t • z) ⊗ₜ[ℤ] w) = t • Φ.hom (z ⊗ₜ[ℤ] w) :=
        fun z w t => map_zsmul (AddMonoidHom.mk' (fun z' : M => Φ.hom (z' ⊗ₜ[ℤ] w)) fun u v =>
          (congrArg Φ.hom (TensorProduct.add_tmul u v w)).trans (map_add Φ.hom _ _)) t z
      rw [h2, h1, smul_smul]
    rw [ha', hb']
    exact (hΦ _ _ _ _ _).trans ((congrArg (fun z => ((-1 : ℤ) ^ (a * (a + 1) / 2) *
      (-1) ^ (b * (b + 1) / 2)) • z) hcross).trans (smul_smul _ _ _))
  have hcross' := congrArg (TopPair.singularHomologyMap L.complZeroPairIso.hom
    (ModuleCat.of ℤ (ULift.{0} ℤ)) (a + b + 1 + 1)).hom hsigned
  simp only [map_zsmul] at hcross'
  erw [← hmapv] at hcross'
  erw [hc] at hcross'
  have hpair : TopPair.ofSubsetMap k hmaps =
      TopPair.ofSubsetMap (TopCat.tensorObjIsoProd (TopCat.of (Fin (a + 1) → ℝ))
          (TopCat.of (Fin (b + 1) → ℝ))).hom
          hprodmaps ≫ L.complZeroPairIso.hom := by
    apply TopPair.hom_ext_of_fst
    change _ = TopPair.Hom.fst (TopPair.ofSubsetMap _ _) ≫ TopPair.Hom.fst L.complZeroPairIso.hom
    rw [TopPair.ofSubsetMap_fst, TopPair.ofSubsetMap_fst]
    ext w i
    refine (hk w i).trans ?_
    change _ = (TopPair.Hom.fst L.complZeroPairIso.hom
      ((TopCat.tensorObjIsoProd (TopCat.of (Fin (a + 1) → ℝ))
        (TopCat.of (Fin (b + 1) → ℝ))).hom w) : Fin (a + b + 1 + 1) → ℝ) i
    erw [ContinuousLinearEquiv.complZeroPairIso_hom_fst_apply, TopCat.tensorObjIsoProd_hom_apply]
    rfl
  have hcomp : ∀ z, (TopPair.singularHomologyMap (TopPair.ofSubsetMap k hmaps)
        (ModuleCat.of ℤ (ULift.{0} ℤ)) (a + b + 1 + 1)).hom z =
      (TopPair.singularHomologyMap L.complZeroPairIso.hom (ModuleCat.of ℤ (ULift.{0} ℤ))
        (a + b + 1 + 1)).hom
        ((TopPair.singularHomologyMap (TopPair.ofSubsetMap (TopCat.tensorObjIsoProd
            (TopCat.of (Fin (a + 1) → ℝ)) (TopCat.of (Fin (b + 1) → ℝ))).hom
            hprodmaps)
          (ModuleCat.of ℤ (ULift.{0} ℤ)) (a + b + 1 + 1)).hom z) := by
    intro z
    rw [hpair, TopPair.singularHomologyMap_comp]
    rfl
  erw [← hcomp] at hcross'
  have hexp : (a + b + 1) * (a + b + 1 + 1) / 2 =
      a * (a + 1) / 2 + b * (b + 1) / 2 + (a + 1) * (b + 1) := by
    have h1 : ∀ n : ℕ, 2 * (n * (n + 1) / 2) = n * (n + 1) := fun n =>
      Nat.mul_div_cancel' (Nat.even_mul_succ_self n).two_dvd
    have h2 : (a + b + 1) * (a + b + 1 + 1) =
        a * (a + 1) + b * (b + 1) + 2 * ((a + 1) * (b + 1)) := by ring
    have h3 := h1 (a + b + 1)
    rw [h2, ← h1 a, ← h1 b] at h3
    rw [h2, ← h1 a, ← h1 b]
    omega
  have hsign : (-1 : ℤ) ^ ((a + 1) * (b + 1)) * (-1) ^ ((a + b + 1) * (a + b + 1 + 1) / 2) =
      (-1) ^ (a * (a + 1) / 2) * (-1) ^ (b * (b + 1) / 2) := by
    rw [hexp, ← pow_add, ← pow_add,
      show (a + 1) * (b + 1) + (a * (a + 1) / 2 + b * (b + 1) / 2 + (a + 1) * (b + 1)) =
        (a * (a + 1) / 2 + b * (b + 1) / 2) + 2 * ((a + 1) * (b + 1)) by ring,
      pow_add _ _ (2 * ((a + 1) * (b + 1))), pow_mul (-1 : ℤ) 2, neg_one_sq, one_pow, mul_one]
  have hunit : ((-1 : ℤ) ^ (a * (a + 1) / 2) * (-1) ^ (b * (b + 1) / 2)) *
      ((-1) ^ (a * (a + 1) / 2) * (-1) ^ (b * (b + 1) / 2)) = 1 := by
    rw [mul_mul_mul_comm, ← pow_add, ← pow_add, ← two_mul, ← two_mul, pow_mul, pow_mul,
      neg_one_sq, one_pow, one_pow, mul_one]
  rw [smul_smul, mul_assoc, hsign] at hcross'
  rw [hunit] at hcross'
  exact hcross'.trans (one_zsmul _)

/-- The rational cross product of the classes of the standard simplices of `ℝ^{a+1}` and
`ℝ^{b+1}`, read in `ℝ^{a+b+2}` by joining the coordinates, is the class of the standard simplex. -/
@[blueprint "HodgeAtoms.capLocalization_standardCross"]
theorem capLocalization_standardCross (a b : ℕ) (h : (a + 1) + (b + 1) = a + b + 1 + 1)
    (k : TopCat.of (Fin (a + 1) → ℝ) ⊗ TopCat.of (Fin (b + 1) → ℝ) ⟶
      TopCat.of (Fin (a + b + 1 + 1) → ℝ))
    (hk : ∀ w i, (k w : Fin (a + b + 1 + 1) → ℝ) i =
      Sum.elim (fst (TopCat.of (Fin (a + 1) → ℝ)) (TopCat.of (Fin (b + 1) → ℝ)) w)
        (snd (TopCat.of (Fin (a + 1) → ℝ)) (TopCat.of (Fin (b + 1) → ℝ)) w)
        (finSumFinEquiv.symm (Fin.cast h.symm i)))
    (hmaps : Set.MapsTo k
      (fst (TopCat.of (Fin (a + 1) → ℝ)) (TopCat.of (Fin (b + 1) → ℝ)) ⁻¹' ({0}ᶜ : Set _) ∪
        snd (TopCat.of (Fin (a + 1) → ℝ)) (TopCat.of (Fin (b + 1) → ℝ)) ⁻¹' ({0}ᶜ : Set _))
      ({0}ᶜ : Set (Fin (a + b + 1 + 1) → ℝ))) :
    (TopPair.singularHomologyMap (TopPair.ofSubsetMap k hmaps) (ModuleCat.of ℚ ℚ)
        (a + b + 1 + 1)).hom
      ((TopPair.singularHomologyCoefficientMap (λ_ (ModuleCat.of ℚ ℚ)).hom _
          (a + b + 1 + 1)).hom
        ((TopCat.singularHomologyCrossRelPair (TopCat.of (Fin (a + 1) → ℝ))
            (TopCat.of (Fin (b + 1) → ℝ)) ({0}ᶜ : Set _) ({0}ᶜ : Set _)
            (ModuleCat.of ℚ ℚ) (ModuleCat.of ℚ ℚ) (a + 1) (b + 1) (a + b + 1 + 1) h).hom
          (((puncturedPair ℝ (a + 1)).relClass (ModuleCat.of ℚ ℚ)
              (standardSingularSimplex (a + 1))
              (standardSingularSimplex_faces_avoid_origin a)).hom (1 : ℚ) ⊗ₜ
            ((puncturedPair ℝ (b + 1)).relClass (ModuleCat.of ℚ ℚ)
              (standardSingularSimplex (b + 1))
              (standardSingularSimplex_faces_avoid_origin b)).hom (1 : ℚ)))) =
      ((puncturedPair ℝ (a + b + 1 + 1)).relClass (ModuleCat.of ℚ ℚ)
        (standardSingularSimplex (a + b + 1 + 1))
        (standardSingularSimplex_faces_avoid_origin (a + b + 1))).hom (1 : ℚ) := by
  have hint := capLoc_standardCross_int a b h k hk hmaps
  have hcast := intCast_relClass_cross (X := TopCat.of (Fin (a + 1) → ℝ))
    (Y := TopCat.of (Fin (b + 1) → ℝ)) ({0}ᶜ : Set _) ({0}ᶜ : Set _) a b (a + b + 1 + 1) h
    (standardSingularSimplex (a + 1)) (standardSingularSimplex_faces_avoid_origin a)
    (standardSingularSimplex (b + 1)) (standardSingularSimplex_faces_avoid_origin b)
  have h1 := congrArg (SSetPair.intCastHomologyMap ℚ
    (TopPair.toSSetPair.obj (puncturedPair ℝ (a + b + 1 + 1))) (a + b + 1 + 1)).hom hint
  have hnat := ConcreteCategory.congr_hom (SSetPair.intCastHomologyMap_naturality (k := ℚ)
    (TopPair.toSSetPair.map (TopPair.ofSubsetMap k hmaps)) (a + b + 1 + 1))
  have hrel := ConcreteCategory.congr_hom (TopPair.relClass_intCastHomologyMap (k := ℚ)
    (Q := puncturedPair ℝ (a + b + 1 + 1)) (standardSingularSimplex (a + b + 1 + 1))
    (standardSingularSimplex_faces_avoid_origin (a + b + 1))) (ULift.up 1)
  have h2 := (hnat _).trans (congrArg ((ModuleCat.restrictScalars.{0} (algebraMap ℤ ℚ)).map
    (SSetPair.homologyMap (TopPair.toSSetPair.map (TopPair.ofSubsetMap k hmaps))
      (ModuleCat.of ℚ ℚ) (a + b + 1 + 1))).hom hcast)
  refine (h2.symm.trans (h1.trans hrel)).trans ?_
  erw [ModuleCat.comp_apply, ModuleCat.uliftUnitToRestrictScalars_apply]
  rw [show (algebraMap ℤ ℚ) (ULift.up.{0} (1 : ℤ)).down = (1 : ℚ) from map_one _]
  rfl

end HodgeAtoms
