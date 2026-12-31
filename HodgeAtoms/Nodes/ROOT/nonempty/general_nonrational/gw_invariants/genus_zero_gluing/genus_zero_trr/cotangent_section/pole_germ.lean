module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.cotangent_section.normal_pole
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.cotangent_section.normal_pole_compare
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.master_rationality_pole_support.contact_stalk_order
import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Section
import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Stalk
import TauCeti.AlgebraicGeometry.IdealSheaf.Locality
import Mathlib.RingTheory.Jacobson.Radical

public section
open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
namespace HodgeAtoms

/-- The reciprocal of a normalized pole vanishes to first order at its marking. -/
theorem NormalPole.u_germ_notMem_sq {n : ℕ} {K : Type} [Field K] [IsAlgClosed K]
    {P : PointedPrestableFamily (Spec (.of K)) n} {i j : Fin n} (F : NormalPole P i j ⊤)
    (t : Spec (.of K)) :
    (P.total.presheaf.germ _ (P.marking i t) (F.mark_mem t trivial)).hom F.u ∉
      IsLocalRing.maximalIdeal (P.total.presheaf.stalk (P.marking i t)) ^ 2 := by
  have := P.prestableFamily
  have closed : IsClosedImmersion (P.marking i) :=
    AlgebraicGeometry.isClosedImmersion_of_comp_eq_id P.toBase _ (P.marking_comp_toBase i)
  have cart : (P.marking i).ker.IsEffectiveCartier :=
    Scheme.Hom.isEffectiveCartier_ker_of_comp_eq_id (P.marking i)
      (P.marking_comp_toBase i) P.toBase.smoothLocus (P.range_marking_subset_smoothLocus i)
  let p := P.marking i t
  let R := P.total.presheaf.stalk p
  let m := IsLocalRing.maximalIdeal R
  have eqm : (P.marking i).ker.stalkIdeal p = m := by
    unfold m R p
    rw [Subsingleton.elim t (IsLocalRing.closedPoint K)]
    exact pointedPrestableFamily_marking_stalkIdeal_eq_maximalIdeal P i
  obtain ⟨V, hV, hp, le⟩ := TopologicalSpace.Opens.isBasis_iff_nbhd.mp
    P.total.isBasis_affineOpens (F.mark_mem t trivial)
  let U : P.total.affineOpens := ⟨V, hV⟩
  let a := (P.total.presheaf.map (homOfLE (show V ≤ F.near from le)).op).hom F.u
  have ha : (P.marking i).ker.ideal U ≤ Ideal.span {a} := by
    obtain ⟨T, _, z, hz, test⟩ := exists_zeroScheme U.2 a
    have hn : ⊤ ≤ z ⁻¹ᵁ F.near := fun _ h => le (hz h)
    have hu : (z.appLE F.near ⊤ hn).hom F.u = 0 := by
      have e := appLE_appLE_apply z (𝟙 P.total) (show V ≤ F.near from le) hz F.u
      rw [appLE_id_apply] at e
      exact (appLE_apply_congr (Category.comp_id z).symm hn _ F.u).trans
        (e.symm.trans ((test a).mpr (Ideal.mem_span_singleton_self a)))
    have he := (F.zero_iff z hn).mp hu
    have hk : (P.marking i).ker ≤ z.ker := by
      have h := Scheme.Hom.le_ker_comp (z ≫ P.toBase) (P.marking i)
      rwa [Category.assoc, he] at h
    exact fun x hx => (test x).mp ((P.marking i).ker.ideal_le_ker_appLE hk U hz hx)
  let u := (P.total.presheaf.germ _ p (F.mark_mem t trivial)).hom F.u
  have hm : m ≤ Ideal.span {u} := by
    rw [← eqm, Scheme.IdealSheafData.stalkIdeal_eq_map _ U p hp]
    refine (Ideal.map_mono ha).trans ?_
    rw [Ideal.map_span, Set.image_singleton]
    exact le_of_eq (congrArg (fun x : R => Ideal.span {x})
      (P.total.presheaf.germ_res_apply (homOfLE (show V ≤ F.near from le)) p hp F.u))
  intro h
  have hu : Ideal.span {u} ≤ m ^ 2 := (Ideal.span_singleton_le_iff_mem _).mpr h
  have fg : m.FG := by
    rw [le_antisymm hm (hu.trans (Ideal.pow_le_self (by decide)))]
    exact Submodule.fg_span_singleton _
  apply cart.stalkIdeal_ne_bot p
  rw [eqm]
  apply Submodule.FG.eq_bot_of_le_jacobson_smul (N := m) fg
  rw [IsLocalRing.ringJacobson_eq_maximalIdeal]
  exact (hm.trans hu).trans (le_of_eq (pow_two m))
end HodgeAtoms
