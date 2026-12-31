module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.bounded_polarization_embedding.fiber_degree.nodal_dualizing_pullback_component_degree.split_node_chart
public import HodgeAtoms.Nodes.Concepts.scheme_differential_cotangent_map
public import TauCeti.AlgebraicGeometry.Curves.Prestable
public import TauCeti.AlgebraicGeometry.Modules.Pullback.Sections

public section

open CategoryTheory AlgebraicGeometry Opposite TopologicalSpace
open TauCeti.AlgebraicGeometry

namespace HodgeAtoms

universe u

set_option backward.isDefEq.respectTransparency.types false in
/-- The way a line bundle `ω` on a nodal curve `D` over a field `K` is the sheaf of differentials
with opposite simple poles at the two branches of each node. For every étale map `e : W → D` into
the smooth locus there is an isomorphism `e^* ω ≅ Ω_W`, compatible with étale maps over `D`; and
on every split node chart `ω` has a basis section `m` that becomes `(-1)^j d x_j / x_j` wherever
the coordinate `x_j` is invertible. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.bounded_polarization_embedding.fiber_degree.nodal_dualizing_pullback_component_degree.dualizing_differential_system"]
structure DualizingDifferentialSystem {K : Type u} [Field K] {D : Scheme.{u}}
    (ρ : D ⟶ Spec (CommRingCat.of K)) [PrestableFamily ρ] (ω : D.Modules) where
  /-- The identification with differentials on an étale chart of the smooth locus. -/
  iso : ∀ {W : Scheme.{u}} (e : W ⟶ D) [Etale e], (∀ x : W, e x ∈ ρ.smoothLocus) →
    ((Scheme.Modules.pullback e).obj ω ≅ (schemeDifferentialPair (e ≫ ρ)).1)
  natural : ∀ {W W' : Scheme.{u}} (e : W ⟶ D) [Etale e] (he : ∀ x : W, e x ∈ ρ.smoothLocus)
    (e' : W' ⟶ D) [Etale e'] (he' : ∀ x : W', e' x ∈ ρ.smoothLocus) (g : W' ⟶ W)
    (h : g ≫ e = e') (U : D.Opens) (V : W.Opens) (hV : V ≤ e ⁻¹ᵁ U) (V' : W'.Opens)
    (hV' : V' ≤ g ⁻¹ᵁ V) (hU : V' ≤ e' ⁻¹ᵁ U) (s : Γ(ω, U)),
    (iso e' he').hom.app V' (e'.pullbackSectionsLE ω U V' hU s) =
      (schemeDifferentialCotangentMap g (e ≫ ρ)
        (show g ≫ e ≫ ρ = e' ≫ ρ by rw [← Category.assoc, h])).app V'
        (g.pullbackSectionsLE _ V V' hV'
          ((iso e he).hom.app V (e.pullbackSectionsLE ω U V hV s)))
  node_basis : ∀ A : SplitNodeChart ρ, ∃ m : Γ((Scheme.Modules.pullback A.toCurve).obj ω, ⊤),
    (∀ (V : (Spec (CommRingCat.of A.chartRing)).Opens)
      (x : Γ((Scheme.Modules.pullback A.toCurve).obj ω, V)),
      ∃! c : Γ(Spec (CommRingCat.of A.chartRing), V),
        x = c • ((Scheme.Modules.pullback A.toCurve).obj ω).presheaf.map
          (homOfLE (le_top : V ≤ ⊤)).op m) ∧
    ∀ {W : Scheme.{u}} (e : W ⟶ D) [Etale e] (he : ∀ x : W, e x ∈ ρ.smoothLocus)
      (g : W ⟶ Spec (CommRingCat.of A.chartRing)) (_ : g ≫ A.toCurve = e)
      (j : Fin 2) (x : Γ(W, ⊤))
      (_ : x = g.appTop ((Scheme.ΓSpecIso (CommRingCat.of A.chartRing)).inv
        (A.restrict (algebraMap (MvPolynomial (Fin 2) K) A.ambientRing (MvPolynomial.X j)))))
      (_ : IsUnit x)
      (U : D.Opens) (V : (Spec (CommRingCat.of A.chartRing)).Opens) (hV : V ≤ A.toCurve ⁻¹ᵁ U)
      (V' : W.Opens) (hV' : V' ≤ g ⁻¹ᵁ V) (hU : V' ≤ e ⁻¹ᵁ U) (s : Γ(ω, U))
      (c : Γ(Spec (CommRingCat.of A.chartRing), V)),
      A.toCurve.pullbackSectionsLE ω U V hV s =
        c • ((Scheme.Modules.pullback A.toCurve).obj ω).presheaf.map
          (homOfLE (le_top : V ≤ ⊤)).op m →
      W.presheaf.map (homOfLE (le_top : V' ≤ ⊤)).op x •
          (iso e he).hom.app V' (e.pullbackSectionsLE ω U V' hU s) =
        ((-1) ^ (j : ℕ) * g.appLE V V' hV' c) •
          (schemeDifferentialPair (e ≫ ρ)).2.d (W.presheaf.map (homOfLE (le_top : V' ≤ ⊤)).op x)

end HodgeAtoms
