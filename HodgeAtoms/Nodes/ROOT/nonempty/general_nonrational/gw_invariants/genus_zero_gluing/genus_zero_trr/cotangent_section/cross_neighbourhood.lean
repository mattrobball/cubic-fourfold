module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.cotangent_section.cross_function

public section
open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
namespace HodgeAtoms
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
local notation "pb[" f ", " V ", " T ", " e "]" => CommRingCat.Hom.hom (Scheme.Hom.appLE f V T e)
variable {S : Scheme.{0}} {n : ℕ} {P : PointedPrestableFamily S n} {i j k : Fin n}

/-- On the whole base of a normalized pole, the cross ratio is a base
multiple of an equation for the mark, including on nonreduced tests. -/
theorem exists_cross_neighbourhood (hg : Stack.GenusZero P.toBase)
    (hij : j ≠ i) (hk : k ≠ i) (F : NormalPole P i j ⊤) :
    ∃ (N : Scheme.{0}) (a : N ⟶ P.total) (_ : IsOpenImmersion a) (σ : S ⟶ N)
      (u : Γ(N, ⊤)) (h : ⊤ ≤ a ⁻¹ᵁ crossDomain P i j),
      σ ≫ a = P.marking i ∧
      (∀ {T : Scheme.{0}} (z : T ⟶ N), z.appTop u = 0 ↔ z ≫ a ≫ P.toBase ≫ σ = z) ∧
      pb[a, _, ⊤, h] (crossFunction P hg hij hk) = (a ≫ P.toBase).appTop (F.at hk) * u := by
  have hm : Set.range (P.marking i) ⊆ Set.range F.near.ι := by
    rw [Scheme.Opens.range_ι]
    rintro _ ⟨s,rfl⟩
    exact F.mark_mem s trivial
  let σ := IsOpenImmersion.lift F.near.ι (P.marking i) hm
  have hσ : σ ≫ F.near.ι = P.marking i := IsOpenImmersion.lift_fac _ _ _
  have hn := F.near.ι_preimage_self.ge
  have he : ⊤ ≤ F.near.ι ⁻¹ᵁ crossDomain P i j := fun _ hx => F.near_le_crossDomain (hn hx)
  refine ⟨_, F.near.ι, inferInstance, σ, pb[F.near.ι, _, ⊤, hn] F.u, he, hσ, ?_, ?_⟩
  · intro T z
    have hz : ⊤ ≤ z ⁻¹ᵁ (⊤ : F.near.toScheme.Opens) := le_top
    have eq := appLE_appLE_apply z F.near.ι hn hz F.u
    change (z.app ⊤).hom _ = 0 ↔ _
    rw [Scheme.Hom.app_eq_appLE]
    refine (iff_of_eq (congrArg (· = 0) eq)).trans ((F.zero_iff _ _).trans ?_)
    rw [← cancel_mono F.near.ι]
    simp only [Category.assoc, hσ]
  · have e := congrArg (pb[F.near.ι, _, ⊤, hn]) (crossFunction_res P hg hij hk F le_rfl F.near_le_crossDomain)
    simp only [homOfLE_refl, op_id, P.total.presheaf.map_id, map_mul] at e
    refine (appLE_functionRestrict F.near.ι hn F.near_le_crossDomain _).symm.trans (e.trans ?_)
    change _ = ((F.near.ι ≫ P.toBase).app ⊤).hom (F.at hk) * _
    rw [Scheme.Hom.app_eq_appLE]
    exact congrArg (· * pb[F.near.ι, _, ⊤, hn] F.u) (appLE_appLE_apply F.near.ι P.toBase F.near_le hn (F.at hk))

/-- Pull the universal cross function back along a chart point whose map
to the original family is the given test morphism. -/
theorem crossFunction_point {S' : Scheme.{0}} {P' : PointedPrestableFamily S' n}
    {g : S' ⟶ S} {φ : P'.total ⟶ P.total}
    (sq : IsPullback φ P'.toBase P.toBase g)
    (hm : ∀ b, P'.marking b ≫ φ = g ≫ P.marking b)
    (hg : Stack.GenusZero P.toBase) (hg' : Stack.GenusZero P'.toBase)
    (hij : j ≠ i) (hk : k ≠ i) (x : S' ⟶ P'.total) (a : S' ⟶ P.total)
    (ha : x ≫ φ = a) (h : ⊤ ≤ a ⁻¹ᵁ crossDomain P i j) :
    ∃ e : x ⁻¹ᵁ crossDomain P' i j = ⊤,
      pb[x, _, ⊤, e.ge] (crossFunction P' hg' hij hk) =
        pb[a, _, ⊤, h] (crossFunction P hg hij hk) := by
  have hc := crossDomain_baseChange sq hm hg hg' hij
  refine ⟨by rw [hc, ← Scheme.Hom.comp_preimage, ha]; exact top_unique h, ?_⟩
  rw [crossFunction_baseChange sq hm hg hg' hij hk hc.le]
  exact (appLE_appLE_apply _ _ _ _ _).trans (appLE_apply_congr ha _ _ _)
end HodgeAtoms
