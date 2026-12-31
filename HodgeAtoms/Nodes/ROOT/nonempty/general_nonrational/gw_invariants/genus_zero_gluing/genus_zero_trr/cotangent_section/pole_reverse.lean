module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.cotangent_section.normal_pole
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.cotangent_section.normal_pole_compare
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.cotangent_section.pole_product
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.qstab2_faithful_base_iso
import TauCeti.AlgebraicGeometry.Pullback.Carrier
import TauCeti.AlgebraicGeometry.Scheme.Opens

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.cotangent_section.pole_disjoint
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.cotangent_section.cross_function
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.cotangent_section.pole_germ

public section
open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry TopologicalSpace
namespace HodgeAtoms
universe u
set_option quotPrecheck false in
/-- The restriction of a function to a smaller open set. -/
local notation "res[" X ", " h "]" => CommRingCat.Hom.hom ((X).presheaf.map (Quiver.Hom.op (homOfLE h)))
/-- The pull-back of a function along a map of schemes. -/
local notation "pb[" f ", " V ", " T ", " e "]" => CommRingCat.Hom.hom (Scheme.Hom.appLE f V T e)


open IsLocalRing
/-- The normalized pole has a simple zero at its other mark on an integral geometric curve. -/
theorem NormalPole.h_germ_notMem_sq {n : ℕ} {K : Type} [Field K] [IsAlgClosed K]
    {P : PointedPrestableFamily (Spec (.of K)) n} [IsIntegral P.total]
    (gen : Stack.GenusZero P.toBase) {i j : Fin n} (hji : j ≠ i) (F : NormalPole P i j ⊤)
    (t : Spec (.of K)) :
    (P.total.presheaf.germ _ (P.marking j t) (le_preimage_offMark P hji ⊤ (show t ∈ (⊤ : (Spec (.of K)).Opens) from trivial))).hom F.h ∉
      maximalIdeal (P.total.presheaf.stalk (P.marking j t)) ^ 2 := by
  let S := Spec (.of K)
  obtain ⟨B,hB,⟨G⟩⟩ := exists_normalPole P gen hji.symm t
  have top (W : S.Opens) (h : t ∈ W) : W = ⊤ :=
    top_unique fun z _ => (Subsingleton.elim t z) ▸ h
  obtain rfl := top B hB
  have hf := (F.at_eq hji).trans (F.value _)
  have hg := (G.at_eq hji.symm).trans (G.value _)
  obtain ⟨C,hC,_,a,eq⟩ := NormalPole.product_constant gen F G hji.symm hf hg (s := t) trivial
  obtain rfl := top C hC
  let W := F.near ⊓ G.near
  have ow : Nonempty W := by
    obtain ⟨x,hx,hy⟩ := nonempty_preirreducible_inter F.near.isOpen G.near.isOpen
      ⟨_,F.mark_mem t trivial⟩ ⟨_,G.mark_mem t trivial⟩
    exact ⟨⟨x,hx,hy⟩⟩
  have left : G.near ≤ P.toBase ⁻¹ᵁ ⊤ ⊓ offMark P i := by
    refine le_inf G.near_le ?_
    intro x hx
    rw [mem_offMark]
    rintro ⟨z,rfl⟩
    exact G.notMem_near_of_at_zero _ hg trivial hx
  have right : F.near ≤ P.toBase ⁻¹ᵁ ⊤ ⊓ offMark P j := by
    refine le_inf F.near_le ?_
    intro x hx
    rw [mem_offMark]
    rintro ⟨z,rfl⟩
    exact F.notMem_near_of_at_zero _ hf trivial hx
  have l : W ≤ G.near := inf_le_right
  have d : W ≤ F.near := inf_le_left
  have e := eq (l.trans G.near_le) (l.trans left) (d.trans right)
  have ha : a ≠ 0 := by
    intro hz
    rw [hz, map_zero] at e
    obtain ⟨x,hx⟩ := ow
    have h : x ∈ P.total.basicOpen (res[P.total,l.trans left] F.h * res[P.total,d.trans right] G.h) := by
      rw [Scheme.basicOpen_mul, Scheme.basicOpen_res, Scheme.basicOpen_res, ← F.near_off, ← G.near_off]
      exact ⟨⟨hx,d hx,(left (l hx)).2⟩,hx,l hx,(right (d hx)).2⟩
    rwa [e, Scheme.basicOpen_zero] at h
  have ha' : IsUnit a := by
    let E := Scheme.ΓSpecIso (.of K)
    have hu : E.hom.hom a ≠ 0 := fun h =>
      ha ((ConcreteCategory.bijective_of_isIso E.hom).1 (h.trans (map_zero _).symm))
    have h := (isUnit_iff_ne_zero.mpr (show (E.hom.hom a : K) ≠ 0 from hu)).map E.inv.hom
    exact (show E.inv.hom (E.hom.hom a) = a from ConcreteCategory.congr_hom E.hom_inv_id a) ▸ h
  have hmul : res[P.total,d.trans right] G.h * res[P.total,l] G.u = 1 := by
    have k : W ≤ G.near ⊓ offMark P j := le_inf l ((d.trans right).trans inf_le_right)
    have h := congrArg (res[P.total,k]) G.mul
    rwa [map_mul, functionRestrict_restrict, functionRestrict_restrict, map_one] at h
  have eqn : res[P.total,left] F.h = pb[P.toBase,⊤,G.near,G.near_le] a * G.u := by
    apply map_injective_of_isIntegral P.total (homOfLE l)
    change res[P.total,l] _ = res[P.total,l] _
    rw [functionRestrict_restrict, map_mul, functionRestrict_appLE, ← e, mul_assoc, hmul, mul_one]
  intro hm
  have h := congrArg (P.total.presheaf.germ _ _ (G.mark_mem t trivial)).hom eqn
  rw [map_mul] at h
  apply G.u_germ_notMem_sq t
  have hh := P.total.presheaf.germ_res_apply (homOfLE left) _ (G.mark_mem t trivial) F.h
  have hu := (ha'.map (P.toBase.appLE _ _ G.near_le).hom).map
    (P.total.presheaf.germ _ _ (G.mark_mem t trivial)).hom
  exact (Ideal.unit_mul_mem_iff_mem _ hu).mp
    ((congrArg (fun x => x ∈ maximalIdeal (P.total.presheaf.stalk (P.marking j t)) ^ 2)
      (h.symm.trans hh)).mpr hm)

end HodgeAtoms
