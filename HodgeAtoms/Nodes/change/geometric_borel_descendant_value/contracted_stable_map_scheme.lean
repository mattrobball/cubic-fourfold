module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.change.geometric_borel_descendant_value.contracted_stable_map_point
public import Mathlib.Topology.Connected.Basic

public noncomputable section

open AlgebraicGeometry CategoryTheory

namespace HodgeAtoms

/-- For an isomorphism in the category of schemes over a base, applying the inverse morphism
after the forward morphism to a point of the source returns the point. -/
theorem over_iso_hom_inv_left_apply {S : Scheme.{0}} {X Y : Over S} (e : X ≅ Y)
    (x : X.left) :
    (Over.Hom.left e.inv) ((Over.Hom.left e.hom) x) = x := by
  have hcomp : Over.Hom.left e.hom ≫ Over.Hom.left e.inv = 𝟙 X.left := by
    exact congrArg Over.Hom.left e.hom_inv_id
  have h := congrArg (fun f : X.left ⟶ X.left => f.base x) hcomp
  rw [Scheme.Hom.comp_apply] at h
  have hid : ((𝟙 X.left : X.left ⟶ X.left)).base x = x := by
    rw [Scheme.Hom.id_base]; rfl
  exact h.trans hid

/-- If a map to a variety factors through an inverse isomorphism on an irreducible component
and a map to a point, then every point of that component is sent to the point. -/
theorem scheme_map_nu_iota_eq_of_iso {S : Scheme.{0}} {Y B C N W P1 : Scheme.{0}}
    (rho : C ⟶ S) (p1 : P1 ⟶ S)
    (f : Y ⟶ B) (φmap : C ⟶ Y) (nu : N ⟶ C) (iota : W ⟶ N)
    (e : Over.mk ((iota ≫ nu) ≫ rho) ≅ Over.mk p1)
    (g : P1 ⟶ Y) (hg : g = (Over.Hom.left e.inv) ≫ (iota ≫ nu) ≫ φmap)
    (hmap : C ⟶ B) (hmap_eq : hmap = φmap ≫ f)
    (yv : B) (hyval : ∀ z : P1, f (g z) = yv) (y : W) :
    hmap (nu (iota y)) = yv := by
  let z : P1 := (Over.Hom.left e.hom) y
  have hinv : (Over.Hom.left e.inv) z = y := over_iso_hom_inv_left_apply e y
  have hval : g z = φmap (nu (iota y)) := by
    rw [hg]
    simp only [Scheme.Hom.comp_apply]
    rw [hinv]
  calc
    hmap (nu (iota y)) = f (φmap (nu (iota y))) := by rw [hmap_eq]; rfl
    _ = f (g z) := by rw [hval]
    _ = yv := hyval z

/-- A finite closed cover of a connected space by fibres of a map all map to a single value. -/
theorem eq_of_finite_closed_cover_connected {C B : Type*} [TopologicalSpace C] [TopologicalSpace B]
    [ConnectedSpace C] {V : Type} [Fintype V] (hmap : C → B) (hcont : Continuous hmap)
    (yv : V → B) (hyv_closed : ∀ v, IsClosed ({yv v} : Set B))
    (hcover : ∀ x : C, ∃ v : V, hmap x = yv v)
    (hattain : ∀ v : V, ∃ x : C, hmap x = yv v) :
    ∀ v w : V, yv v = yv w := by
  classical
  intro v w
  by_contra hne
  let U : Set C := hmap ⁻¹' ({yv v} : Set B)
  have hUclosed : IsClosed U := (hyv_closed v).preimage hcont
  have hUopen : IsOpen U := by
    have hcompl : Uᶜ = ⋃ u : {u : V // yv u ≠ yv v},
        hmap ⁻¹' ({yv u.1} : Set B) := by
      ext x
      simp only [U, Set.mem_compl_iff, Set.mem_preimage, Set.mem_singleton_iff, Set.mem_iUnion]
      constructor
      · intro hxv
        obtain ⟨u, hu⟩ := hcover x
        refine ⟨⟨u, ?_⟩, hu⟩
        intro huv
        exact hxv (hu.trans huv)
      · rintro ⟨u, hu⟩ hx
        exact u.2 (hu.symm.trans hx)
    rw [show U = (Uᶜ)ᶜ by simp, isOpen_compl_iff, hcompl]
    exact isClosed_iUnion_of_finite (fun u => (hyv_closed u.1).preimage hcont)
  have hUclopen : IsClopen U := ⟨hUclosed, hUopen⟩
  have hUne : U.Nonempty := by
    obtain ⟨x, hx⟩ := hattain v
    exact ⟨x, hx⟩
  have hUnu : U ≠ Set.univ := by
    intro hU
    obtain ⟨x, hx⟩ := hattain w
    have hxmem : x ∈ U := by rw [hU]; trivial
    exact hne (hx.symm.trans hxmem).symm
  rcases isClopen_iff.mp hUclopen with h0 | h1
  · exact hUne.ne_empty h0
  · exact hUnu h1

end HodgeAtoms
