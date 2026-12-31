module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import TauCeti.AlgebraicGeometry.Morphisms.PureRelativeDimension
import HodgeAtoms.Nodes.«def».chow.flat_pullback_fibre_dimension
import TauCeti.AlgebraicGeometry.Morphisms.Flat.Basic
import TauCeti.AlgebraicGeometry.Morphisms.Flat.Dimension
import TauCeti.AlgebraicGeometry.Morphisms.LocallyQuasiFinite
import TauCeti.Topology.KrullDimension.Basic

public section

open CategoryTheory Limits AlgebraicGeometry TauCeti TauCeti.AlgebraicGeometry Topology

namespace HodgeAtoms.Stack

universe u

/-- Pure relative dimension of a composite whose first morphism is flat: if `f : A ⟶ B`
and `g : B ⟶ S` are locally of finite type, `f` is flat, and `f` and `g` have pure relative
dimensions `a` and `b`, then `f ≫ g` has pure relative dimension `b + a`. This is the
`pure_comp` step of `scheme_flat_and_pure_rel_dim_of_etale_cover`, extracted for reuse. -/
theorem pureRelativeDimension_comp_of_flat {A B S : Scheme.{u}} (f : A ⟶ B) (g : B ⟶ S) (a b : ℕ)
    (hfFlat : Flat f) (hfLFT : LocallyOfFiniteType f) (hgLFT : LocallyOfFiniteType g)
    (hf : PureRelativeDimension a f) (hg : PureRelativeDimension b g) :
    PureRelativeDimension (b + a) (f ≫ g) := by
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
  have hle : RelativeDimensionLE (b + a) (f ≫ g) := by
    rw [add_comm]
    exact RelativeDimensionLE.comp f g
  refine (pureRelativeDimension_iff_relativeDimensionLE_and_isPureDimensional_fiber
    (f ≫ g)).mpr ⟨hle, fun t => ?_⟩
  let K := S.residueField t
  let B_t : Scheme.{u} := g.fiber t
  let P : Scheme.{u} := Limits.pullback f (g.fiberι t)
  let f_t : P ⟶ B_t := Limits.pullback.snd f (g.fiberι t)
  have hIso : P ≅ (f ≫ g).fiber t :=
    pullbackRightPullbackFstIso g (S.fromSpecResidueField t) f
  suffices hP : IsPureDimensional (b + a) P by
    exact hP.homeomorph hIso.hom.homeomorph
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
  have hBt_pure : IsPureDimensional b B_t := PureRelativeDimension.isPureDimensional_fiber g t
  rw [isPureDimensional_iff]
  intro Z hZ
  have hZ_closed : IsClosed Z := isClosed_of_mem_irreducibleComponents Z hZ
  let x : P := hZ.1.genericPoint
  have hx_gen : IsGenericPoint x Z := hZ.1.isGenericPoint_genericPoint hZ_closed
  have hx_min : ∀ x' : P, x' ⤳ x → x' = x := generic_minimal hZ x hx_gen
  have hheight : Order.height x = Order.height (f_t x) + a :=
    HodgeAtoms.Chow.height_eq_height_add_of_maximal_in_fiber K f_t a x
      (fun x' _ hx' => hx_min x' hx')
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
  have hfx_dim : topologicalKrullDim (closure ({f_t x} : Set B_t)) = (b : WithBot ℕ∞) :=
    isPureDimensional_iff.mp hBt_pure _ hfx_comp
  have hfx_height : (Order.height (f_t x) : WithBot ℕ∞) = (b : WithBot ℕ∞) :=
    (TauCeti.height_eq_topologicalKrullDim_closure_singleton (f_t x)).trans hfx_dim
  have hfx_height' : Order.height (f_t x) = (b : ℕ∞) := by
    exact_mod_cast hfx_height
  have hx_dim : topologicalKrullDim Z = (Order.height x : WithBot ℕ∞) := by
    rw [← hx_gen]
    exact (TauCeti.height_eq_topologicalKrullDim_closure_singleton x).symm
  rw [hx_dim, hheight, hfx_height']
  norm_cast

end HodgeAtoms.Stack
