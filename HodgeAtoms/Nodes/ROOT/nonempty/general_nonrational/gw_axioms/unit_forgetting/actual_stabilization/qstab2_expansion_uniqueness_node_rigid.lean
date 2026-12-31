module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.qstab2_expansion_uniqueness_pole_data
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Mathlib.RingTheory.Flat.Basic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.qstab2_expansion_uniqueness_relations
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.qstab2_expansion_uniqueness_pole_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.qstab2_expansion_uniqueness_mark_unique
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.qstab2_expansion_uniqueness_mark_relation
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.qstab2_expansion_uniqueness_node_descent
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.qstab2_expansion_uniqueness_node_relations
import Mathlib.Tactic.LinearCombination

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite IsLocalRing

namespace HodgeAtoms

universe u

set_option quotPrecheck false in
local notation "res[" X ", " h "]" =>
  CommRingCat.Hom.hom ((X).presheaf.map (Quiver.Hom.op (homOfLE h)))

local notation "pb[" f ", " V ", " T ", " e "]" =>
  CommRingCat.Hom.hom (Scheme.Hom.appLE f V T e)

set_option quotPrecheck false in
local notation "tp[" O "]" =>
  CommRingCat.Hom.hom (Scheme.Hom.appLE (Scheme.Opens.ι O) O ⊤
    (le_of_eq (Scheme.Opens.ι_preimage_self O).symm))

/-- **Pulling back a function along a morphism, then restricting.** If a morphism `q` from an open
`UV` of `X` to `X` pulls `m` back to the global function `n` on `UV`, then the pullback along the
restriction of `q` to a smaller open `U'` of the restriction of `m` is the restriction of `n`. -/
theorem pullback_restrict {X : Scheme.{u}} {UV U' : X.Opens} (hle : U' ≤ UV)
    (q : UV.toScheme ⟶ X) (hq : ⊤ ≤ q ⁻¹ᵁ UV) (hq' : ⊤ ≤ (X.homOfLE hle ≫ q) ⁻¹ᵁ U')
    (m n : Γ(X, UV))
    (h : pb[q, UV, ⊤, hq] m = tp[UV] n) :
    pb[X.homOfLE hle ≫ q, U', ⊤, hq'] (res[X, hle] m) = tp[U'] (res[X, hle] n) := by
  have hq'' : ⊤ ≤ (X.homOfLE hle ≫ q) ⁻¹ᵁ UV := fun z _ => hq trivial
  have hμι : X.homOfLE hle ≫ UV.ι = U'.ι := X.homOfLE_ι hle
  have hU'ι : ⊤ ≤ U'.ι ⁻¹ᵁ U' := le_of_eq (Scheme.Opens.ι_preimage_self U').symm
  have e1 := appLE_functionRestrict (X.homOfLE hle ≫ q) hq' hle m
  have e2 := congrArg (fun φ => φ.hom m) (Scheme.Hom.appLE_comp_appLE (X.homOfLE hle) q UV ⊤ ⊤
    hq (fun _ _ => trivial))
  have e3 := congrArg (fun φ => φ.hom n) (Scheme.Hom.appLE_comp_appLE (X.homOfLE hle) UV.ι UV ⊤ ⊤
    (le_of_eq (Scheme.Opens.ι_preimage_self UV).symm) (fun _ _ => trivial))
  have e4 := appLE_functionRestrict U'.ι hU'ι hle n
  have e5 := congrArg (fun φ => φ.hom n) (appLE_top_congr (U := UV) hμι
    (fun z _ => (le_of_eq (Scheme.Opens.ι_preimage_self UV).symm) trivial)
    (fun z _ => z.2 |> hle))
  refine e1.trans (e2.symm.trans ?_)
  change pb[X.homOfLE hle, ⊤, ⊤, fun _ _ => trivial] (pb[q, UV, ⊤, hq] m) = _
  rw [h]
  exact e3.trans (e5.trans e4.symm)

/-- **Rigidity at a nondegenerate node.** Let `D` be a pole chart over an affine open `V` of the
target, near a point `y` of the image of the marking, with a flat local chart `A'` at `y` in which
the linear relations of `D` are nondegenerate. Then an automorphism of the preimage of `V` over `V`
which fixes the marking is the identity over a neighbourhood of `y`. -/
theorem PoleData.exists_rigid_of_nondegenerate {S Y X : Scheme.{u}} {r : X ⟶ Y} {p : S ⟶ X}
    {Um : X.Opens} {V : Y.Opens} [IsClosedImmersion p]
    [IsClosedImmersion (p ≫ r)] [IsAffineHom (Um.ι ≫ r)]
    (D : PoleData r p Um V) (hV : IsAffineOpen V)
    (hUm : ∀ x, x ∈ Um ↔ x ∉ Set.range p)
    (hr : ∀ W : Y.Opens, IsIso (r.app W))
    (y : Y) (hyV : y ∈ V)
    {A' : Type u} [CommRing A'] [Algebra Γ(Y, V) A'] [IsLocalRing A']
    [Module.Flat Γ(Y, V) A']
    (hQ : (maximalIdeal A').comap (algebraMap Γ(Y, V) A') =
      (hV.primeIdealOf ⟨y, hyV⟩).asIdeal)
    (φ₀ : ((p ≫ r).ker.ideal ⟨V, hV⟩).map (algebraMap Γ(Y, V) A') →ₗ[A'] A')
    (hgen : ∀ φ : ((p ≫ r).ker.ideal ⟨V, hV⟩).map (algebraMap Γ(Y, V) A') →ₗ[A'] A',
      ∃ l m : A', ∀ g, φ g = l * φ₀ g + m * (g : A'))
    (hex : ∀ l m : A', (∀ g : ((p ≫ r).ker.ideal ⟨V, hV⟩).map (algebraMap Γ(Y, V) A'),
        l * φ₀ g + m * (g : A') = 0) →
      ∃ hl : l ∈ ((p ≫ r).ker.ideal ⟨V, hV⟩).map (algebraMap Γ(Y, V) A'),
        φ₀ ⟨l, hl⟩ = -m)
    (hnd : ∀ l m : A', (∀ f : (p ≫ r).ker.ideal ⟨V, hV⟩, ∃ c : Γ(Y, V),
        pb[r, V, r ⁻¹ᵁ V ⊓ Um, inf_le_left] f.1 * D.h =
          pb[r, V, r ⁻¹ᵁ V ⊓ Um, inf_le_left] c ∧
        algebraMap Γ(Y, V) A' c = l * φ₀ ⟨algebraMap Γ(Y, V) A' f.1,
          Ideal.mem_map_of_mem _ f.2⟩ + m * algebraMap Γ(Y, V) A' f.1) → IsUnit l)
    (σ : (r ⁻¹ᵁ V).toScheme ≅ (r ⁻¹ᵁ V).toScheme) (hσ : σ.hom ≫ (r ∣_ V) = (r ∣_ V))
    (hσp : ∀ ⦃Z : Scheme.{u}⦄ (z : Z ⟶ S) (a : Z ⟶ (r ⁻¹ᵁ V).toScheme),
      a ≫ (r ⁻¹ᵁ V).ι = z ≫ p → a ≫ σ.hom ≫ (r ⁻¹ᵁ V).ι = z ≫ p) :
    ∃ (W : Y.Opens) (h : W ≤ V), y ∈ W ∧
      X.homOfLE (r.preimage_mono h) ≫ σ.hom = X.homOfLE (r.preimage_mono h) := by
  have hprime : (hV.primeIdealOf ⟨y, hyV⟩).asIdeal.IsPrime := (hV.primeIdealOf ⟨y, hyV⟩).isPrime
  have hcl : ∀ f : Γ(Y, V), (p ≫ r).app V f = 0 → f ∈ (p ≫ r).ker.ideal ⟨V, hV⟩ := fun f hf => by
    rw [Scheme.Hom.ker_apply]
    exact hf
  have hinj : ∀ m n : Γ(Y, V), pb[r, V, r ⁻¹ᵁ V ⊓ Um, inf_le_left] m =
      pb[r, V, r ⁻¹ᵁ V ⊓ Um, inf_le_left] n → m = n := fun m n h =>
    sub_eq_zero.mp (D.eq_zero_of_appLE_eq_zero hr _ (by rw [map_sub, h, sub_self]))
  obtain ⟨ψ, hψ⟩ := D.exists_linearMap_relation hUm hr ((p ≫ r).ker.ideal ⟨V, hV⟩)
    (fun f hf => by rwa [Scheme.Hom.ker_apply] at hf)
  obtain ⟨hU, a, b, hpull, htrans⟩ := D.exists_pullback_h_eq_linear hV hUm hr σ hσ hσp
  have aux1 : ∀ pf pa pbb RD pψ : Γ(X, r ⁻¹ᵁ V ⊓ Um),
      pf * RD = pψ → pf * (pa * RD + pbb) = pψ → (pa - 1) * pψ + pbb * pf = 0 := by
    intro pf pa pbb RD pψ h1 h2
    linear_combination (-pa) * h1 + h2
  have hab : ∀ f : (p ≫ r).ker.ideal ⟨V, hV⟩, (a - 1) * ψ f + b * f.1 = 0 := by
    intro f
    apply hinj
    have e := htrans f.1 (ψ f) (hψ f)
    rw [map_zero]
    simp only [map_add, map_mul, map_sub, map_one]
    exact aux1 _ _ _ _ _ (hψ f) e
  obtain ⟨s, hsQ, hsa, hsψ⟩ := exists_mem_of_nondegenerate
    (hV.primeIdealOf ⟨y, hyV⟩).asIdeal hQ ((p ≫ r).ker.ideal ⟨V, hV⟩) φ₀ hgen hex ψ
    (fun l m hlm => hnd l m (fun f => ⟨ψ f, hψ f, hlm f⟩)) (a - 1) b hab
  have hsrel := hψ ⟨s * (a - 1), hsa⟩
  rw [hsψ] at hsrel
  have hyW : y ∈ Y.basicOpen s := (mem_basicOpen_iff_notMem_prime hV y hyV s).mpr hsQ
  have hWV : Y.basicOpen s ≤ V := Y.basicOpen_le s
  have hW : IsAffineOpen (Y.basicOpen s) := hV.basicOpen s
  refine ⟨Y.basicOpen s, hWV, hyW, ?_⟩
  obtain ⟨E, hE⟩ := D.exists_restrict_basicOpen s
  have hmono : r ⁻¹ᵁ Y.basicOpen s ⊓ Um ≤ r ⁻¹ᵁ V ⊓ Um :=
    inf_le_inf_right Um (r.preimage_mono hWV)
  have hover0 : σ.hom ≫ (r ⁻¹ᵁ V).ι ≫ r = (r ⁻¹ᵁ V).ι ≫ r := by
    rw [← morphismRestrict_ι, ← Category.assoc, hσ, morphismRestrict_ι]
  have hover : (X.homOfLE (inf_le_left : r ⁻¹ᵁ V ⊓ Um ≤ r ⁻¹ᵁ V) ≫ σ.hom ≫ (r ⁻¹ᵁ V).ι) ≫ r =
      (r ⁻¹ᵁ V ⊓ Um).ι ≫ r := by
    rw [Category.assoc, Category.assoc, hover0, ← Category.assoc, X.homOfLE_ι]
  have hq' : ⊤ ≤ (X.homOfLE hmono ≫ (X.homOfLE (inf_le_left : r ⁻¹ᵁ V ⊓ Um ≤ r ⁻¹ᵁ V) ≫
      σ.hom ≫ (r ⁻¹ᵁ V).ι)) ⁻¹ᵁ (r ⁻¹ᵁ Y.basicOpen s ⊓ Um) := by
    intro z _
    have hcomp : (X.homOfLE hmono ≫ (X.homOfLE (inf_le_left : r ⁻¹ᵁ V ⊓ Um ≤ r ⁻¹ᵁ V) ≫
        σ.hom ≫ (r ⁻¹ᵁ V).ι)) ≫ r = (r ⁻¹ᵁ Y.basicOpen s ⊓ Um).ι ≫ r := by
      rw [Category.assoc, hover, X.homOfLE_ι_assoc]
    refine ⟨?_, (hU trivial).2⟩
    change r ((X.homOfLE hmono ≫ (X.homOfLE (inf_le_left : r ⁻¹ᵁ V ⊓ Um ≤ r ⁻¹ᵁ V) ≫
        σ.hom ≫ (r ⁻¹ᵁ V).ι)) z) ∈ Y.basicOpen s
    have : r ((X.homOfLE hmono ≫ (X.homOfLE (inf_le_left : r ⁻¹ᵁ V ⊓ Um ≤ r ⁻¹ᵁ V) ≫
        σ.hom ≫ (r ⁻¹ᵁ V).ι)) z) = r (z.1) := congrArg (fun φ => φ z) hcomp
    rw [this]
    exact z.2.1
  have hres := pullback_restrict hmono _ hU hq' D.h
    (pb[r, V, r ⁻¹ᵁ V ⊓ Um, inf_le_left] a * D.h + pb[r, V, r ⁻¹ᵁ V ⊓ Um, inf_le_left] b) hpull
  -- the pulled back function agrees with the pole function where `s` is invertible
  have aux2 : ∀ ps pa1 RD pbb : Γ(X, r ⁻¹ᵁ V ⊓ Um),
      (ps * pa1) * RD = -(ps * pbb) → ps * (pa1 * RD + pbb) = 0 := by
    intro ps pa1 RD pbb h
    linear_combination h
  have hzero : pb[r, V, r ⁻¹ᵁ V ⊓ Um, inf_le_left] s *
      (pb[r, V, r ⁻¹ᵁ V ⊓ Um, inf_le_left] (a - 1) * D.h +
        pb[r, V, r ⁻¹ᵁ V ⊓ Um, inf_le_left] b) = 0 := by
    simp only [map_mul, map_neg, map_sub, map_one] at hsrel ⊢
    exact aux2 _ _ _ _ hsrel
  have hunit : IsUnit (res[X, hmono] (pb[r, V, r ⁻¹ᵁ V ⊓ Um, inf_le_left] s)) := by
    rw [functionRestrict_appLE r inf_le_left hmono s]
    have e := appLE_functionRestrict r (inf_le_left : r ⁻¹ᵁ Y.basicOpen s ⊓ Um ≤
      r ⁻¹ᵁ Y.basicOpen s) hWV s
    rw [← e]
    exact (Y.toRingedSpace.isUnit_res_basicOpen s).map _
  have h3 : res[X, hmono] (pb[r, V, r ⁻¹ᵁ V ⊓ Um, inf_le_left] a * D.h +
      pb[r, V, r ⁻¹ᵁ V ⊓ Um, inf_le_left] b) = res[X, hmono] D.h := by
    have h4 : res[X, hmono] (pb[r, V, r ⁻¹ᵁ V ⊓ Um, inf_le_left] (a - 1) * D.h +
        pb[r, V, r ⁻¹ᵁ V ⊓ Um, inf_le_left] b) = 0 := by
      have h5 := congrArg (res[X, hmono]) hzero
      rw [map_mul, map_zero] at h5
      exact (hunit.mul_right_eq_zero).mp h5
    have aux3 : ∀ x y z : Γ(X, r ⁻¹ᵁ V ⊓ Um), x * y + z - y = (x - 1) * y + z := by
      intro x y z
      ring
    rw [← sub_eq_zero, ← map_sub, aux3]
    rw [map_sub, map_one] at h4
    exact h4
  rw [h3] at hres
  have hcomp1 : X.homOfLE (inf_le_left : r ⁻¹ᵁ Y.basicOpen s ⊓ Um ≤ r ⁻¹ᵁ Y.basicOpen s) ≫
      (X.homOfLE (r.preimage_mono hWV) ≫ σ.hom ≫ (r ⁻¹ᵁ V).ι) =
      X.homOfLE hmono ≫ (X.homOfLE (inf_le_left : r ⁻¹ᵁ V ⊓ Um ≤ r ⁻¹ᵁ V) ≫
        σ.hom ≫ (r ⁻¹ᵁ V).ι) := by
    simp only [← Category.assoc, Scheme.homOfLE_homOfLE]
  have hq'' : ⊤ ≤ (X.homOfLE (inf_le_left : r ⁻¹ᵁ Y.basicOpen s ⊓ Um ≤ r ⁻¹ᵁ Y.basicOpen s) ≫
      (X.homOfLE (r.preimage_mono hWV) ≫ σ.hom ≫ (r ⁻¹ᵁ V).ι)) ⁻¹ᵁ
        (r ⁻¹ᵁ Y.basicOpen s ⊓ Um) := by
    rw [hcomp1]
    exact hq'
  have hid : X.homOfLE (inf_le_left : r ⁻¹ᵁ Y.basicOpen s ⊓ Um ≤ r ⁻¹ᵁ Y.basicOpen s) ≫
      (r ⁻¹ᵁ Y.basicOpen s).ι = (r ⁻¹ᵁ Y.basicOpen s ⊓ Um).ι := X.homOfLE_ι _
  have hq2 : ⊤ ≤ (X.homOfLE (inf_le_left : r ⁻¹ᵁ Y.basicOpen s ⊓ Um ≤ r ⁻¹ᵁ Y.basicOpen s) ≫
      (r ⁻¹ᵁ Y.basicOpen s).ι) ⁻¹ᵁ (r ⁻¹ᵁ Y.basicOpen s ⊓ Um) := by
    rw [hid]
    exact le_of_eq (Scheme.Opens.ι_preimage_self _).symm
  have hgg := E.hom_unique_of_same_relations E hW hUm hUm hr rfl
    (X.homOfLE (r.preimage_mono hWV) ≫ σ.hom ≫ (r ⁻¹ᵁ V).ι) (r ⁻¹ᵁ Y.basicOpen s).ι
    (by rw [Category.assoc, Category.assoc, hover0, ← Category.assoc, X.homOfLE_ι])
    rfl
    (fun Z z a ha => by
      have := hσp z (a ≫ X.homOfLE (r.preimage_mono hWV))
        (by rw [Category.assoc, X.homOfLE_ι]; exact ha)
      simpa only [Category.assoc] using this)
    (fun Z z a ha => ha)
    ⟨hq'', by
      calc pb[_, r ⁻¹ᵁ Y.basicOpen s ⊓ Um, ⊤, hq''] E.h
          = pb[_, r ⁻¹ᵁ Y.basicOpen s ⊓ Um, ⊤, hq'] E.h :=
            congrArg (fun φ => φ.hom E.h) (appLE_top_congr hcomp1 hq'' hq')
        _ = pb[_, r ⁻¹ᵁ Y.basicOpen s ⊓ Um, ⊤, hq'] (res[X, hmono] D.h) := by rw [hE]
        _ = tp[r ⁻¹ᵁ Y.basicOpen s ⊓ Um] (res[X, hmono] D.h) := hres
        _ = tp[r ⁻¹ᵁ Y.basicOpen s ⊓ Um] E.h := by rw [hE]⟩
    ⟨hq2, congrArg (fun φ => φ E.h) (congrArg CommRingCat.Hom.hom (appLE_top_congr hid hq2 _))⟩
  rw [← cancel_mono (r ⁻¹ᵁ V).ι, Category.assoc, X.homOfLE_ι]
  exact hgg

end HodgeAtoms
