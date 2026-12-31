module
public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.Algebra.Group.Hom.Instances
import HodgeAtoms.Nodes.«def».iritani.master_fourier_homogeneous_input.finsum_prod
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Tactic.Abel
import Mathlib.Basic.Finite.Prod

public section
namespace HodgeAtoms

/-- A convolution along a split curve lattice descends under addition
of the curve weight. The operation may incorporate a monomial sign. -/
theorem push_split_convolution
    {B L M V W H : Type} [AddCommGroup B] [AddCommGroup L]
    [AddCommMonoid V] [AddCommMonoid W] [AddCommMonoid H]
    (P : B →+ L) (l : L) (op : M → V →+ W →+ H)
    (F : B × L → M → V) (G : B × L → M → W)
    (hF : ∀ x m, {a | F (a, x - P a) m ≠ 0}.Finite)
    (hG : ∀ x m, {a | G (a, x - P a) m ≠ 0}.Finite)
    (hfin : {s : L × M | ∃ a b, op s.2 (F (a, s.1 - P a) s.2)
      (G (b, l - s.1 - P b) s.2) ≠ 0}.Finite) :
    (∑ᶠ d, ∑ᶠ s : (B × L) × M,
      op s.2 (F s.1 s.2) (G ((d, l - P d) - s.1) s.2)) =
    ∑ᶠ s : L × M, op s.2 (∑ᶠ a, F (a, s.1 - P a) s.2)
      (∑ᶠ b, G (b, l - s.1 - P b) s.2) := by
  classical
  let e : B × ((B × L) × M) ≃ (L × M) × (B × B) :=
    { toFun := fun ⟨d,(a,x),m⟩ => ((x + P a,m), a,d - a)
      invFun := fun ⟨(x,m),a,b⟩ => (b + a, (a,x - P a),m)
      left_inv := by rintro ⟨d,⟨a,x⟩,m⟩; simp
      right_inv := by rintro ⟨⟨x,m⟩,a,b⟩; simp }
  let t (s : L × M) (q : B × B) :=
    op s.2 (F (q.1,s.1 - P q.1) s.2) (G (q.2,l - s.1 - P q.2) s.2)
  have ht (s : L × M) : (Function.support (t s)).Finite := by
    refine (Set.Finite.prod (hF s.1 s.2) (hG (l - s.1) s.2)).subset ?_
    rintro ⟨a,b⟩ h
    change op s.2 (F (a,s.1 - P a) s.2) (G (b,l - s.1 - P b) s.2) ≠ 0 at h
    exact ⟨fun ha => h (by rw [ha, map_zero]; rfl), fun hb => h (by rw [hb, map_zero])⟩
  let T (w : (L × M) × (B × B)) := t w.1 w.2
  have hT : (Function.support T).Finite := by
    refine (hfin.biUnion fun s _ => (ht s).image (Prod.mk s)).subset ?_
    rintro ⟨s,a,b⟩ h
    exact Set.mem_iUnion₂.mpr ⟨s, ⟨a,b,h⟩, ⟨(a,b),h,rfl⟩⟩
  have hTe : Function.HasFiniteSupport (fun w => T (e w)) :=
    hT.preimage e.injective.injOn
  have he (d : B) (s : (B × L) × M) :
      op s.2 (F s.1 s.2) (G ((d, l - P d) - s.1) s.2) = T (e (d,s)) := by
    rcases s with ⟨⟨a,x⟩,m⟩
    dsimp only [T, t, e, Equiv.coe_fn_mk, Prod.mk_sub_mk]
    rw [add_sub_cancel_right, map_sub, show l - (x + P a) - (P d - P a) = l - P d - x by abel]
  simp_rw [he]
  rw [finsum_prod_of_hasFiniteSupport _ hTe, finsum_comp_equiv e,
    ← finsum_prod_of_hasFiniteSupport _ hT]
  refine finsum_congr fun s => ?_
  change (∑ᶠ q, t s q) = _
  rw [← finsum_prod_of_hasFiniteSupport _ (ht s)]
  symm
  change (op s.2).flip (∑ᶠ b, G (b,l - s.1 - P b) s.2)
    (∑ᶠ a, F (a,s.1 - P a) s.2) = _
  rw [map_finsum _ (hF s.1 s.2)]
  refine finsum_congr fun a => ?_
  rw [AddMonoidHom.flip_apply, map_finsum _ (hG (l - s.1) s.2)]

end HodgeAtoms
