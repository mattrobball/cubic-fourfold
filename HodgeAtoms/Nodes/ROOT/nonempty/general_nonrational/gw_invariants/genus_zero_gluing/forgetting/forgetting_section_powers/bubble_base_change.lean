module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.qstab2_expansion_uniqueness_pole_data
public import Mathlib.AlgebraicGeometry.IdealSheaf.Functorial
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.forgetting.forgetting_section_powers.bubble_coordinate
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.qstab2_expansion_uniqueness_factN_chart
import TauCeti.AlgebraicGeometry.IdealSheaf.Affine

public section
open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite

set_option quotPrecheck false in
local notation "pb[" f ", " V ", " T ", " e "]" =>
  CommRingCat.Hom.hom (Scheme.Hom.appLE f V T e)
set_option quotPrecheck false in
local notation "res[" X ", " h "]" =>
  CommRingCat.Hom.hom ((X).presheaf.map (Quiver.Hom.op (homOfLE h)))

namespace HodgeAtoms.PoleData
universe u
variable {S X Y T X' Y' : Scheme.{u}} {r : X ⟶ Y} {p x : S ⟶ X}
  {r' : X' ⟶ Y'} {p' x' : T ⟶ X'} {U : X.Opens} {U' : X'.Opens}
  {V : Y.Opens} {V' : Y'.Opens}

/-- A simple pole stays at most simple under a map pulling back the marking ideal. -/
theorem pullback_simple_pole (D : PoleData r p U V) (E : PoleData r' p' U' V')
    (f : X' ⟶ X) (hk : p'.ker = p.ker.comap f)
    (hU : ∀ z, z ∈ U ↔ z ∉ Set.range p) (hle : U' ≤ f ⁻¹ᵁ U)
    (e : r' ⁻¹ᵁ V' ⊓ U' ≤ f ⁻¹ᵁ (r ⁻¹ᵁ V ⊓ U))
    (t : T) (ht : p' t ∈ E.W) (hp : f (p' t) ∈ Set.range p)
    (hv : r (f (p' t)) ∈ V) :
    ∃ (N : X'.Opens) (hN : N ≤ E.W), p' t ∈ N ∧ ∃ c : Γ(X', N),
      res[X', inf_le_inf_right U' (hN.trans E.le)]
          (pb[f, r ⁻¹ᵁ V ⊓ U, r' ⁻¹ᵁ V' ⊓ U', e] D.h) *
        res[X', (inf_le_left.trans hN : N ⊓ U' ≤ E.W)] E.u =
      res[X', (inf_le_left : N ⊓ U' ≤ N)] c := by
  have hw : f (p' t) ∈ D.W :=
    (Opens.mem_sup.mp (D.cover (show f (p' t) ∈ r ⁻¹ᵁ V from hv))).resolve_left
      (fun h => (hU _).mp h hp)
  obtain ⟨N, hA, htN, hsub⟩ := (Opens.isBasis_iff_nbhd.mp X'.isBasis_affineOpens)
    (show p' t ∈ E.W ⊓ f ⁻¹ᵁ D.W from ⟨ht, hw⟩)
  have hN : N ≤ E.W := hsub.trans inf_le_left
  have hD : N ≤ f ⁻¹ᵁ D.W := hsub.trans inf_le_right
  have he : res[X', hN] E.u ∈ p'.ker.ideal ⟨N, hA⟩ := by
    rw [← p'.ker.map_ideal (U := ⟨N,hA⟩) (V := ⟨E.W,E.isAffine⟩) hN, E.ker,
      Ideal.map_span, Set.image_singleton]
    exact Ideal.mem_span_singleton_self _
  rw [hk, p.ker.ideal_comap_of_le f ⟨D.W,D.isAffine⟩ ⟨N,hA⟩ hD, D.ker,
    Ideal.map_span, Set.image_singleton] at he
  obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.mp he
  refine ⟨N, hN, htN, c, ?_⟩
  have hleft : N ⊓ U' ≤ N := inf_le_left
  have hu : N ⊓ U' ≤ f ⁻¹ᵁ X.basicOpen D.u := by
    rw [D.basic_u, Scheme.Hom.preimage_inf]
    exact inf_le_inf hD hle
  have hmul := congrArg (pb[f, X.basicOpen D.u, N ⊓ U', hu]) D.mul
  rw [map_mul, appLE_functionRestrict, appLE_functionRestrict, map_one] at hmul
  have hc' : c * pb[f, D.W, N, hD] D.u = res[X', hN] E.u := hc
  have hres := congrArg (res[X', hleft]) hc'
  rw [map_mul, functionRestrict_appLE, functionRestrict_restrict] at hres
  rw [functionRestrict_appLE, ← hres, mul_left_comm, hmul, mul_one]

/-- A normalized coordinate pulls back to the normalized coordinate of any
compatible chart when both marking ideals are pulled back. -/
theorem normalized_pullback [IsClosedImmersion p'] [IsClosedImmersion x']
    [IsClosedImmersion (p' ≫ r')]
    (D : PoleData r p U V) (E : PoleData r' p' U' V')
    (f : X' ⟶ X) (k : Y' ⟶ Y) (b : T ⟶ S)
    (hf : r' ≫ k = f ≫ r) (hp : p' ≫ f = b ≫ p) (hx : x' ≫ f = b ≫ x)
    (hk : p'.ker = p.ker.comap f) (hk' : (p' ≫ r').ker = (p ≫ r).ker.comap k)
    (hU : ∀ z, z ∈ U ↔ z ∉ Set.range p) (hU' : ∀ z, z ∈ U' ↔ z ∉ Set.range p')
    (hle : U' ≤ f ⁻¹ᵁ U) (hV : IsAffineOpen V) (hV' : IsAffineOpen V')
    (hv : V' ≤ k ⁻¹ᵁ V) (e : r' ⁻¹ᵁ V' ⊓ U' ≤ f ⁻¹ᵁ (r ⁻¹ᵁ V ⊓ U))
    (hr : ∀ W : Y'.Opens, IsIso (r'.app W))
    (hpx : p' ≫ r' = x' ≫ r') (hxU : ∀ s, x s ∈ U) (hxU' : ∀ t, x' t ∈ U')
    {g : Γ(Y,V)} {g' : Γ(Y',V')}
    (hg : (p ≫ r).ker.ideal ⟨V,hV⟩ = Ideal.span {g})
    (hg' : (p' ≫ r').ker.ideal ⟨V',hV'⟩ = Ideal.span {g'})
    (hreg : g' ∈ nonZeroDivisors Γ(Y',V'))
    (hD : pb[r,V,r ⁻¹ᵁ V ⊓ U,inf_le_left] g * D.h = pb[r,V,r ⁻¹ᵁ V ⊓ U,inf_le_left] g)
    (hE : pb[r',V',r' ⁻¹ᵁ V' ⊓ U',inf_le_left] g' * E.h =
      pb[r',V',r' ⁻¹ᵁ V' ⊓ U',inf_le_left] g')
    (hDx : ∀ a : (x ≫ r) ⁻¹ᵁ V ≤ x ⁻¹ᵁ (r ⁻¹ᵁ V ⊓ U),
      x.appLE _ ((x ≫ r) ⁻¹ᵁ V) a D.h = 0)
    (hEx : ∀ a : (x' ≫ r') ⁻¹ᵁ V' ≤ x' ⁻¹ᵁ (r' ⁻¹ᵁ V' ⊓ U'),
      x'.appLE _ ((x' ≫ r') ⁻¹ᵁ V') a E.h = 0) :
    pb[f, r ⁻¹ᵁ V ⊓ U, r' ⁻¹ᵁ V' ⊓ U', e] D.h = E.h := by
  let A := r ⁻¹ᵁ V ⊓ U
  let B := r' ⁻¹ᵁ V' ⊓ U'
  refine eq_poleData_h_of_normalized E hV' hU' hr hpx hxU' g' hg' hreg hE hEx _ ?_ ?_ ?_
  · intro t ht
    refine D.pullback_simple_pole E f hk hU hle e t ht ⟨b t, ?_⟩ ?_
    · change (b ≫ p) t = (p' ≫ f) t
      rw [hp]
    · change (f ≫ r) (p' t) ∈ V
      rw [← hf]
      exact hv (E.le ht)
  · have hmem : g' ∈ Ideal.span {pb[k,V,V',hv] g} := by
      have h : g' ∈ (p' ≫ r').ker.ideal ⟨V',hV'⟩ := by
        rw [hg']; exact Ideal.mem_span_singleton_self _
      rw [hk', (p ≫ r).ker.ideal_comap_of_le k ⟨V,hV⟩ ⟨V',hV'⟩ hv,
        hg, Ideal.map_span, Set.image_singleton] at h
      exact h
    obtain ⟨a, ha⟩ := Ideal.mem_span_singleton'.mp hmem
    have comp : k.appLE V V' hv ≫ r'.appLE V' B inf_le_left =
        r.appLE V A inf_le_left ≫ f.appLE A B e := by
      rw [Scheme.Hom.appLE_comp_appLE, Scheme.Hom.appLE_comp_appLE]
      exact appLE_congr hf _ _ _ _
    have hgk : pb[r',V',B,inf_le_left] (pb[k,V,V',hv] g) =
        pb[f,A,B,e] (pb[r,V,A,inf_le_left] g) := congrArg (fun φ => φ.hom g) comp
    rw [← ha, map_mul, hgk, mul_assoc, ← map_mul, hD]
  · intro a
    have d : (x ≫ r) ⁻¹ᵁ V ≤ x ⁻¹ᵁ A := fun s hs => ⟨hs,hxU s⟩
    have db : (x' ≫ r') ⁻¹ᵁ V' ≤ b ⁻¹ᵁ ((x ≫ r) ⁻¹ᵁ V) := by
      rw [← Scheme.Hom.comp_preimage, ← Category.assoc, ← hx, Category.assoc, ← hf,
        ← Category.assoc, Scheme.Hom.comp_preimage]
      exact (x' ≫ r').preimage_mono hv
    have comp : f.appLE A B e ≫ x'.appLE B _ a =
        x.appLE A _ d ≫ b.appLE _ _ db := by
      rw [Scheme.Hom.appLE_comp_appLE, Scheme.Hom.appLE_comp_appLE]
      exact appLE_congr hx _ _ _ _
    exact (congrArg (fun φ => φ.hom D.h) comp).trans
      (show pb[b, (x ≫ r) ⁻¹ᵁ V, (x' ≫ r') ⁻¹ᵁ V', db] (x.appLE A _ d D.h) = 0 by
        rw [hDx d, map_zero])

end HodgeAtoms.PoleData
