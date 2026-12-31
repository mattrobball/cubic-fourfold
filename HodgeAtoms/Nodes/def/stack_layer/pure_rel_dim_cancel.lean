module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import TauCeti.AlgebraicGeometry.Morphisms.PureRelativeDimension
import HodgeAtoms.Nodes.«def».chow.flat_pullback_fibre_dimension
import TauCeti.AlgebraicGeometry.Morphisms.Flat.Basic
import TauCeti.AlgebraicGeometry.Morphisms.Flat.Dimension
import TauCeti.Topology.KrullDimension.Basic
import StacksFrontier.Topology.Dimension.Krull
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.pure_comp_of_flat

public section

open CategoryTheory Limits AlgebraicGeometry TauCeti TauCeti.AlgebraicGeometry Topology

namespace HodgeAtoms.Stack

universe u

/-- Cancellation of pure relative dimension for a flat surjective first map:
if `f : A ⟶ B` is flat, surjective and of pure relative dimension `a`, and
`f ≫ g` has pure relative dimension `m`, then `g` has pure relative dimension
`m - a`. -/
theorem pureRelativeDimension_of_flat_surjective_comp {A B S : Scheme.{u}} (f : A ⟶ B)
    (g : B ⟶ S) (a m : ℕ) [Flat f] [Surjective f] [LocallyOfFiniteType f]
    [LocallyOfFiniteType g] [PureRelativeDimension a f]
    [PureRelativeDimension m (f ≫ g)] :
    PureRelativeDimension (m - a) g := by
  have generic_minimal : ∀ {X : Scheme.{u}} {Z : Set X}
      (hZ : Z ∈ irreducibleComponents X) (x : X),
      IsGenericPoint x Z → ∀ x' : X, x' ⤳ x → x' = x := by
    intro X Z hZ x hx x' hx'
    have hsub : Z ⊆ closure ({x'} : Set X) := by
      rw [← hx]
      exact closure_minimal (Set.singleton_subset_iff.mpr hx'.mem_closure) isClosed_closure
    have heq : closure ({x'} : Set X) = Z :=
      (hZ.eq_of_le isIrreducible_singleton.closure hsub).symm
    have hx'_gen : IsGenericPoint x' Z := heq
    exact hx'_gen.eq hx
  have key : ∀ (t : S) (Z' : Set (g.fiber t)), Z' ∈ irreducibleComponents (g.fiber t) →
      topologicalKrullDim Z' = ((m - a : ℕ) : WithBot ℕ∞) ∧ a ≤ m := by
    intro t Z' hZ'
    let K := S.residueField t
    let B_t : Scheme.{u} := g.fiber t
    let P : Scheme.{u} := Limits.pullback f (g.fiberι t)
    let f_t : P ⟶ B_t := Limits.pullback.snd f (g.fiberι t)
    have hIso : P ≅ (f ≫ g).fiber t :=
      pullbackRightPullbackFstIso g (S.fromSpecResidueField t) f
    have hPpure : IsPureDimensional m P :=
      (PureRelativeDimension.isPureDimensional_fiber (f ≫ g) t).homeomorph hIso.inv.homeomorph
    let : B_t.Over (Spec K) := g.fiberOverSpecResidueField t
    have : LocallyOfFiniteType (B_t ↘ Spec K) :=
      inferInstanceAs (LocallyOfFiniteType (Limits.pullback.snd g (S.fromSpecResidueField t)))
    let : P.Over (Spec K) := ⟨f_t ≫ (B_t ↘ Spec K)⟩
    have : f_t.IsOver (Spec K) := ⟨rfl⟩
    have : LocallyOfFiniteType f_t := inferInstance
    have : LocallyOfFiniteType (P ↘ Spec K) :=
      inferInstanceAs (LocallyOfFiniteType (f_t ≫ (B_t ↘ Spec K)))
    have : Flat f_t := inferInstance
    have : PureRelativeDimension a f_t := PureRelativeDimension.pullback_snd f (g.fiberι t)
    have hZ'_closed : IsClosed Z' := isClosed_of_mem_irreducibleComponents Z' hZ'
    let b' : B_t := hZ'.1.genericPoint
    have hb'_gen : IsGenericPoint b' Z' := hZ'.1.isGenericPoint_genericPoint hZ'_closed
    have hsurj : Function.Surjective f_t := (AlgebraicGeometry.surjective_iff f_t).mp inferInstance
    obtain ⟨x0, hx0⟩ := hsurj b'
    obtain ⟨W, hW, hsubW⟩ := exists_mem_irreducibleComponents_subset_of_isIrreducible
      (closure ({x0} : Set P)) isIrreducible_singleton.closure
    have hW_closed : IsClosed W := isClosed_of_mem_irreducibleComponents W hW
    let x : P := hW.1.genericPoint
    have hx_gen : IsGenericPoint x W := hW.1.isGenericPoint_genericPoint hW_closed
    have hx_min : ∀ x' : P, x' ⤳ x → x' = x := generic_minimal hW x hx_gen
    have hx0W : x0 ∈ W := hsubW (subset_closure (Set.mem_singleton x0))
    have hspec : x ⤳ x0 := hx_gen.specializes hx0W
    have hfx_comp : closure ({f_t x} : Set B_t) ∈ irreducibleComponents B_t := by
      obtain ⟨W', hW', hsub⟩ := exists_mem_irreducibleComponents_subset_of_isIrreducible
        (closure ({f_t x} : Set B_t)) isIrreducible_singleton.closure
      have hW'_closed : IsClosed W' := isClosed_of_mem_irreducibleComponents W' hW'
      let y : B_t := hW'.1.genericPoint
      have hy_gen : IsGenericPoint y W' := hW'.1.isGenericPoint_genericPoint hW'_closed
      have hy_spec : y ⤳ f_t x :=
        hy_gen.specializes (hsub (subset_closure (Set.mem_singleton _)))
      obtain ⟨x', hx'x, hfx'⟩ := (Flat.generalizingMap f_t) hy_spec
      have hx'_eq : x' = x := hx_min x' hx'x
      have hy_eq : y = f_t x := hfx'.symm.trans (congrArg f_t hx'_eq)
      have hW'_eq : closure ({f_t x} : Set B_t) = W' := by
        rw [← hy_eq]
        exact hy_gen
      rw [hW'_eq]
      exact hW'
    have hb'_mem : b' ∈ closure ({f_t x} : Set B_t) := by
      have h1 : f_t x ⤳ b' := by
        rw [← hx0]
        exact hspec.map f_t.continuous
      exact h1.mem_closure
    have hZ'sub : Z' ⊆ closure ({f_t x} : Set B_t) := by
      have hgen : closure ({b'} : Set B_t) = Z' := hb'_gen
      rw [← hgen]
      exact closure_minimal (Set.singleton_subset_iff.mpr hb'_mem) isClosed_closure
    have hcomp_eq : closure ({f_t x} : Set B_t) = Z' :=
      (hZ'.eq_of_le isIrreducible_singleton.closure hZ'sub).symm
    have hfx_gen : IsGenericPoint (f_t x) Z' := hcomp_eq
    have hfx_eq : f_t x = b' := hfx_gen.eq hb'_gen
    have hheight : Order.height x = Order.height (f_t x) + a :=
      HodgeAtoms.Chow.height_eq_height_add_of_maximal_in_fiber K f_t a x
        (fun x' _ hx' => hx_min x' hx')
    have hWdim : topologicalKrullDim W = (m : WithBot ℕ∞) :=
      isPureDimensional_iff.mp hPpure W hW
    have hx_height : (Order.height x : WithBot ℕ∞) = (m : WithBot ℕ∞) := by
      have h1 := TauCeti.height_eq_topologicalKrullDim_closure_singleton x
      have hgen : closure ({x} : Set P) = W := hx_gen
      rw [hgen] at h1
      exact h1.trans hWdim
    have hb'_height : (Order.height b' : WithBot ℕ∞) = topologicalKrullDim Z' := by
      have h1 := TauCeti.height_eq_topologicalKrullDim_closure_singleton b'
      have hgen : closure ({b'} : Set B_t) = Z' := hb'_gen
      rw [hgen] at h1
      exact h1
    have hheightWB : ((m : ℕ) : WithBot ℕ∞) =
        (Order.height (f_t x) : WithBot ℕ∞) + (a : WithBot ℕ∞) := by
      have h2 := congrArg (fun n : ℕ∞ => (n : WithBot ℕ∞)) hheight
      rw [hx_height] at h2
      simpa using h2
    have hfx_height : Order.height (f_t x) = ((m - a : ℕ) : ℕ∞) ∧ a ≤ m := by
      by_cases htop : Order.height (f_t x) = ⊤
      · rw [htop] at hheightWB
        have h1 : (((⊤ : ℕ∞) : WithBot ℕ∞)) + ((a : ℕ) : WithBot ℕ∞) =
            ((⊤ : ℕ∞) : WithBot ℕ∞) := by
          have ha : ((a : ℕ) : WithBot ℕ∞) = (((a : ℕ∞)) : WithBot ℕ∞) := by norm_cast
          rw [ha, ← WithBot.coe_add]
          congr 1
        rw [h1] at hheightWB
        have h2 : (((m : ℕ∞)) : WithBot ℕ∞) = ((m : ℕ) : WithBot ℕ∞) := by norm_cast
        rw [← h2] at hheightWB
        exact absurd (WithBot.coe_injective hheightWB) (ENat.natCast_ne_top m)
      · obtain ⟨n, hn⟩ := WithTop.ne_top_iff_exists.mp htop
        have hnat : m = n + a := by
          rw [← hn] at hheightWB
          have h3 : ((m : ℕ) : WithBot ℕ∞) = ((n + a : ℕ) : WithBot ℕ∞) := by
            rw [hheightWB]
            push_cast
            rfl
          exact_mod_cast h3
        refine ⟨?_, by omega⟩
        rw [← hn]
        congr 1
        omega
    have hZ'dim : topologicalKrullDim Z' = ((m - a : ℕ) : WithBot ℕ∞) := by
      rw [← hb'_height, ← hfx_eq, hfx_height.1]
      norm_cast
    exact ⟨hZ'dim, hfx_height.2⟩
  have hle : RelativeDimensionLE (m - a) g := by
    refine ⟨fun t => ?_⟩
    rw [TauCeti.topologicalKrullDim_eq_iSup_height]
    apply iSup_le
    intro y
    obtain ⟨Z', hZ', hsub⟩ := exists_mem_irreducibleComponents_subset_of_isIrreducible
      (closure ({y} : Set (g.fiber t))) isIrreducible_singleton.closure
    have hyheight : (Order.height y : WithBot ℕ∞) =
        topologicalKrullDim (closure ({y} : Set (g.fiber t))) :=
      TauCeti.height_eq_topologicalKrullDim_closure_singleton y
    rw [hyheight]
    exact (Stacks.topologicalKrullDim_le_of_subset hsub).trans (key t Z' hZ').1.le
  have hpure : ∀ t : S, IsPureDimensional (m - a) (g.fiber t) := by
    intro t
    rw [isPureDimensional_iff]
    intro Z' hZ'
    exact (key t Z' hZ').1
  exact (pureRelativeDimension_iff_relativeDimensionLE_and_isPureDimensional_fiber g).mpr
    ⟨hle, hpure⟩

/-- With nonempty source, cancellation also gives `a ≤ m`. -/
theorem le_of_pureRelativeDimension_flat_surjective_comp {A B S : Scheme.{u}} (f : A ⟶ B)
    (g : B ⟶ S) (a m : ℕ) [Flat f] [Surjective f] [LocallyOfFiniteType f]
    [LocallyOfFiniteType g] [PureRelativeDimension a f]
    [PureRelativeDimension m (f ≫ g)] [Nonempty A] :
    a ≤ m := by
  have hpure : PureRelativeDimension (m - a) g :=
    pureRelativeDimension_of_flat_surjective_comp f g a m
  have hcomp : PureRelativeDimension (m - a + a) (f ≫ g) :=
    pureRelativeDimension_comp_of_flat f g a (m - a) inferInstance inferInstance inferInstance
      inferInstance hpure
  have heq : m - a + a = m := PureRelativeDimension.unique (f ≫ g)
  omega

end HodgeAtoms.Stack
