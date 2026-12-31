module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.marked_curve_family
public import Mathlib.AlgebraicGeometry.Sites.Fpqc
public import StacksFrontier.AlgebraicGeometry.Quot.CurveFamiliesEtaleLocallyHProjective
import HodgeAtoms.Nodes.«def».stack_layer.marked_curve_families.is_stack.fppf_recognition.etale_locally.fppf_prestable_stacks_curve_family
import HodgeAtoms.Nodes.«def».stack_layer.marked_curve_families.is_stack.fppf_recognition.etale_locally.scheme_model_of_restricted_pullback

public section

open AlgebraicGeometry CategoryTheory Limits Opposite
open TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u v

/-- The schematic part of row 189, using the unconditional Stacks 0E6F proof at the
current pin. That proof constructs finite effective Cartier divisors meeting the
fibre components and proves their associated sheaf ample, so no polarization or
schematic-neighbourhood assumption is supplied here. The two open dependencies are
model comparisons (native curve-family properties and reflection of cartesian
squares); neither asserts that an etale schematic neighbourhood exists. -/
@[blueprint "etale_local_scheme_of_smooth_sections"]
theorem etale_local_scheme_of_smooth_sections {n : ℕ} {T : Scheme.{u}} {ι : Type v}
    {U : ι → Scheme.{u}} (f : ∀ i, U i ⟶ T)
    (hcover : Sieve.ofArrows U f ∈ Scheme.fppfTopology T)
    (X : SchemePresheaf.{u}) (hX : Spaces.IsAlgebraicSpace X) (π : X ⟶ yoneda.obj T)
    (F : ∀ i, MarkedCurveFamily (U i) n) (a : ∀ i, (F i).space.left.obj ⟶ X)
    (ha : ∀ i, IsPullback (a i) (F i).space.hom.hom π (yoneda.map (f i))) :
    ∃ 𝒱 : Scheme.Cover.{u} Scheme.etalePrecoverage T, ∀ i : 𝒱.I₀,
      ∃ (Z : Scheme.{u}) (z : Z ⟶ 𝒱.X i) (b : yoneda.obj Z ⟶ X),
        IsPullback b (yoneda.map z) π (yoneda.map (𝒱.f i)) ∧ Stacks.AlgebraicGeometry.IsProjectiveMorphism z := by
  obtain ⟨B, hZ, C, eT, eX, A, a₀, ha₀, hA, hcompat⟩ :=
    fppf_prestable_stacks_curve_family f hcover X hX π F a ha
  obtain ⟨J, V, φ, hφ, hcoverV, hmodels⟩ :=
    Stacks.AlgebraicGeometry.CurveFamily.exists_etaleCovering_isPullback_isProjectiveMorphism C
  let W : J → Scheme.{u} := fun j => (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B Stacks.AlgebraicGeometry.integerBase hZ).obj (V j)
  let w : ∀ j, W j ⟶ T := fun j =>
    (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B Stacks.AlgebraicGeometry.integerBase hZ).map (φ j) ≫ eT.hom
  have hwet : ∀ j, Etale (w j) := by
    intro j
    have := hφ j
    exact inferInstanceAs (Etale ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B Stacks.AlgebraicGeometry.integerBase hZ).map (φ j) ≫ eT.hom))
  have hpoint : ∀ t : T, ∃ j, t ∈ Set.range (w j) := by
    intro t
    obtain ⟨j, u, hu⟩ := hcoverV (eT.inv t)
    refine ⟨j, u, ?_⟩
    change eT.hom ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B Stacks.AlgebraicGeometry.integerBase hZ).map (φ j) u) = t
    rw [hu]
    change (eT.inv ≫ eT.hom) t = t
    rw [Iso.inv_hom_id]
    rfl
  refine ⟨Scheme.Cover.mkOfCovers J W w hpoint hwet, ?_⟩
  intro j
  obtain ⟨Z, p, z, hsq, hproj⟩ := hmodels j
  obtain ⟨b, hb⟩ := scheme_model_of_restricted_pullback B hZ C.base C.total.obj C.toBase.hom
    X hX π eT eX hcompat A a₀ ha₀ hA (φ j) z p.hom
      (Stacks.AlgebraicGeometry.AlgebraicSpaces.isPullback_hom B Stacks.AlgebraicGeometry.integerBase hZ hsq)
  exact ⟨(Stacks.AlgebraicGeometry.BigFppfOver.toScheme B Stacks.AlgebraicGeometry.integerBase hZ).obj Z,
    (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B Stacks.AlgebraicGeometry.integerBase hZ).map z, b, hb, hproj⟩

end HodgeAtoms.Stack
