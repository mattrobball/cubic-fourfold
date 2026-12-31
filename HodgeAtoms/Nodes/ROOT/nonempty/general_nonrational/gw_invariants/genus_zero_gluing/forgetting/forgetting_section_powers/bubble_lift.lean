module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.qstab2_expansion_uniqueness_pole_data
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.qstab2_expansion_uniqueness_mark_case
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.qstab2_expansion_uniqueness_pole_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.qstab2_expansion_uniqueness_relations

public section
open CategoryTheory AlgebraicGeometry Polynomial

set_option quotPrecheck false in
local notation "pb[" f ", " V ", " T ", " e "]" =>
  CommRingCat.Hom.hom (Scheme.Hom.appLE f V T e)

namespace HodgeAtoms.PoleData
universe u
variable {S Y X T : Scheme.{u}} {r : X ⟶ Y} {p x : S ⟶ X} {Um : X.Opens} {V : Y.Opens}
  [IsClosedImmersion p] [IsClosedImmersion (p ≫ r)] [IsAffineHom (Um.ι ≫ r)]
  (D : PoleData r p Um V) (hV : IsAffineOpen V) (hUm : ∀ z, z ∈ Um ↔ z ∉ Set.range p)
  (hr : ∀ W : Y.Opens, IsIso (r.app W))

include hV hUm hr in
/-- Over a common image of two markings, the pole coordinate parametrizes the
complement of the pole in the fibre, including over nonreduced affine tests. -/
theorem existsUnique_lift_over_marking [IsAffine T]
    (hpx : p ≫ r = x ≫ r) (hxUm : ∀ s, x s ∈ Um)
    (hx : ∀ e : (x ≫ r) ⁻¹ᵁ V ≤ x ⁻¹ᵁ (r ⁻¹ᵁ V ⊓ Um),
      x.appLE (r ⁻¹ᵁ V ⊓ Um) ((x ≫ r) ⁻¹ᵁ V) e D.h = 0)
    (t : T ⟶ S) (ht : ⊤ ≤ (t ≫ p ≫ r) ⁻¹ᵁ V) (w : Γ(T, ⊤)) :
    ∃! m : T ⟶ X, m ≫ r = t ≫ p ≫ r ∧
      ∃ e : ⊤ ≤ m ⁻¹ᵁ (r ⁻¹ᵁ V ⊓ Um), pb[m, r ⁻¹ᵁ V ⊓ Um, ⊤, e] D.h = w := by
  let U := r ⁻¹ᵁ V ⊓ Um
  let φ := pb[r, V, U, inf_le_left]
  let ψ := pb[t ≫ p ≫ r, V, ⊤, ht]
  have hz (a : Γ(Y,V)) (ha : (p ≫ r).app V a = 0) : ψ a = 0 := by
    have e : ⊤ ≤ t ⁻¹ᵁ ((p ≫ r) ⁻¹ᵁ V) := ht
    have he : (p ≫ r).app V ≫ t.appLE _ ⊤ e = (t ≫ p ≫ r).appLE V ⊤ ht := by
      rw [Scheme.Hom.app_eq_appLE, Scheme.Hom.appLE_comp_appLE]
    change (t ≫ p ≫ r).appLE V ⊤ ht a = 0
    rw [← he]
    change pb[t, _, ⊤, e] ((p ≫ r).app V a) = 0
    rw [ha, map_zero]
  have hsurj : Function.Surjective (eval₂RingHom φ D.h) :=
    fun m => D.exists_eval_h hUm hr hV m
  have hker : RingHom.ker (eval₂RingHom φ D.h) ≤ RingHom.ker (eval₂RingHom ψ w) := by
    intro P hP
    refine D.mem_of_eval_h_eq_zero hUm hr _ ?_ P (RingHom.mem_ker.mp hP)
    intro f c hf hc
    have hc' := app_eq_zero_of_eq hpx.symm (D.app_relation_eq_zero_of_marking x hxUm hx f c hc)
    apply RingHom.mem_ker.mpr
    simp [hz f hf, hz c hc']
  let σ := RingHom.liftOfSurjective _ hsurj ⟨_, hker⟩
  have hσ : σ.comp (eval₂RingHom φ D.h) = eval₂RingHom ψ w :=
    RingHom.liftOfSurjective_comp _ hsurj ⟨_, hker⟩
  have hU : IsAffineOpen U := isAffineOpen_compl hV
  obtain ⟨m, hm, hmσ⟩ := exists_hom_appLE_eq hU (CommRingCat.ofHom σ)
  have hmap : pb[m, U, ⊤, hm] = σ := by rw [hmσ]; rfl
  have hmφ : σ.comp φ = ψ := by
    apply RingHom.ext
    intro a
    simpa using RingHom.congr_fun hσ (C a)
  have he (l : T ⟶ X) (hl : ⊤ ≤ l ⁻¹ᵁ U) (e : ⊤ ≤ (l ≫ r) ⁻¹ᵁ V) :
      (pb[l, U, ⊤, hl]).comp φ = pb[l ≫ r, V, ⊤, e] :=
    congrArg CommRingCat.Hom.hom (Scheme.Hom.appLE_comp_appLE l r V U ⊤ inf_le_left hl)
  have em : ⊤ ≤ (m ≫ r) ⁻¹ᵁ V := fun z hz => (hm hz).1
  refine ⟨m, ⟨hom_eq_of_appLE_eq hV _ _ em ht ?_, hm, ?_⟩, ?_⟩
  · rw [← he m hm em, hmap, hmφ]
  · rw [hmap]
    simpa using RingHom.congr_fun hσ Polynomial.X
  · rintro l ⟨hlr, hl, hlw⟩
    apply hom_eq_of_appLE_eq hU l m hl hm
    rw [hmap]
    have el : ⊤ ≤ (l ≫ r) ⁻¹ᵁ V := fun z hz => (hl hz).1
    have hlφ : (pb[l, U, ⊤, hl]).comp φ = ψ :=
      (he l hl el).trans (congrArg CommRingCat.Hom.hom (appLE_top_congr hlr el ht))
    apply RingHom.ext
    intro y
    obtain ⟨P, rfl⟩ := hsurj y
    change pb[l, U, ⊤, hl] (P.eval₂ φ D.h) = σ (P.eval₂ φ D.h)
    rw [hom_eval₂, hlφ, hlw]
    exact (RingHom.congr_fun hσ P).symm

end HodgeAtoms.PoleData
