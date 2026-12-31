module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.master_normal_chern_factors_public.normal_space_comparison.fibre
import HodgeAtoms.Nodes.«def».iritani.master_normal_chern_factors_public.normal_space_comparison.points.coordinates
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.blowup_hs_isomorphism.underlying_q_bijection.exceptional_gysin_self_intersection.normal_euler_class.evaluate_derivative
public import HodgeAtoms.Nodes.«def».iritani.closed_immersion_complex_points_smooth_embedding

public section

open AlgebraicGeometry CategoryTheory Topology
open scoped AlgebraicGeometry Manifold ContDiff Topology

namespace HodgeAtoms

/-- Chain rule on germs: the derivative of the germ of a regular function on `X` along the image
of a tangent vector of `Z` is the derivative of the restricted germ. -/
theorem germDerivFun_mfderiv_map {X Z : Over (Spec (CommRingCat.of ℂ))} (i : Z ⟶ X)
    (d m : ℕ) [SmoothOfRelativeDimension d X.hom] [SmoothOfRelativeDimension m Z.hom]
    [IsClosedImmersion i.left] (z : ComplexPoint Z) (u : TangentSpace 𝓘(ℂ, Fin m → ℂ) z)
    (α : X.left.presheaf.stalk (Point.map i z).underlying) :
    germDerivFun d (Point.map i z)
      (mfderiv 𝓘(ℂ, Fin m → ℂ) 𝓘(ℂ, Fin d → ℂ) (Point.map i : ComplexPoint Z → ComplexPoint X)
        z u) α =
      germDerivFun m z u (i.left.stalkMap z.underlying α) := by
  obtain ⟨U, hU, s, rfl⟩ := TopCat.Presheaf.exists_germ_eq X.left.presheaf α
  have hU' : z.underlying ∈ i.left ⁻¹ᵁ U := hU
  have hs : Z.left.presheaf.germ (i.left ⁻¹ᵁ U) z.underlying hU' (i.left.app U s) =
      i.left.stalkMap z.underlying (X.left.presheaf.germ U (Point.map i z).underlying hU s) :=
    (Scheme.Hom.germ_stalkMap_apply i.left U z.underlying hU s).symm
  have hi : MDifferentiableAt 𝓘(ℂ, Fin m → ℂ) 𝓘(ℂ, Fin d → ℂ)
      (Point.map i : ComplexPoint Z → ComplexPoint X) z :=
    ((closedImmersion_complexPoint_isSmoothEmbedding i d m).isImmersion.contMDiff
      z).mdifferentiableAt (by simp)
  rw [← germDerivFun_eq d _ _ _ U hU s rfl, ← germDerivFun_eq m z u _ _ hU' _ hs,
    ← mfderiv_comp_apply z (mdifferentiableAt_evaluate (Point.map i z) U hU s) hi u]
  congr 2
  funext x
  exact Point.evaluate_map i U s x

/-- A tangent vector of a smooth variety `X` at a point of a smooth closed subvariety `Z` which is
killed by the differentials of all functions vanishing on `Z` is tangent to `Z`. -/
theorem exists_tangent_of_ideal_differentials_eq_zero {X Z : Over (Spec (CommRingCat.of ℂ))}
    (i : Z ⟶ X) (d m : ℕ) [SmoothOfRelativeDimension d X.hom] [SmoothOfRelativeDimension m Z.hom]
    [IsClosedImmersion i.left] (z : ComplexPoint Z)
    (v : TangentSpace 𝓘(ℂ, Fin d → ℂ) (Point.map i z))
    (hv : ∀ α : X.left.presheaf.stalk (Point.map i z).underlying,
      i.left.stalkMap z.underlying α = 0 → germDerivFun d (Point.map i z) v α = 0) :
    ∃ u : TangentSpace 𝓘(ℂ, Fin m → ℂ) z,
      mfderiv 𝓘(ℂ, Fin m → ℂ) 𝓘(ℂ, Fin d → ℂ) (Point.map i : ComplexPoint Z → ComplexPoint X)
        z u = v := by
  let ρ : X.left.presheaf.stalk (Point.map i z).underlying →+* Z.left.presheaf.stalk z.underlying :=
    (i.left.stalkMap z.underlying).hom
  have hρ : Function.Surjective ρ := i.left.stalkMap_surjective z.underlying
  have hφ : ∀ α, z.stalkHom (ρ α) = (Point.map i z).stalkHom α := by
    intro α
    obtain ⟨U, hU, s, rfl⟩ := TopCat.Presheaf.exists_germ_eq X.left.presheaf α
    refine (congrArg z.stalkHom (Scheme.Hom.germ_stalkMap_apply i.left U z.underlying hU s)).trans ?_
    exact (evaluate_of_mem (i.left ⁻¹ᵁ U) (i.left.app U s) z hU).symm.trans
      ((Point.evaluate_map i U s z).symm.trans (evaluate_of_mem U s (Point.map i z) hU))
  have hsub : ∀ α β, germDerivFun d (Point.map i z) v (α - β) =
      germDerivFun d (Point.map i z) v α - germDerivFun d (Point.map i z) v β := fun α β => by
    rw [eq_sub_iff_add_eq, ← germDerivFun_add, sub_add_cancel]
  have hwd : ∀ α β, ρ α = ρ β →
      germDerivFun d (Point.map i z) v α = germDerivFun d (Point.map i z) v β := fun α β h => by
    rw [← sub_eq_zero, ← hsub]
    exact hv _ (show ρ (α - β) = 0 by rw [map_sub, h, sub_self])
  let δ : Z.left.presheaf.stalk z.underlying → ℂ :=
    fun b => germDerivFun d (Point.map i z) v (hρ b).choose
  have hδ : ∀ α, δ (ρ α) = germDerivFun d (Point.map i z) v α := fun α =>
    hwd _ _ (hρ (ρ α)).choose_spec
  let u : TangentSpace 𝓘(ℂ, Fin m → ℂ) z :=
    (show TangentSpace 𝓘(ℂ, Fin m → ℂ) z from fun a => δ (coordinateGerm m z a))
  refine ⟨u, ?_⟩
  have hconst : ∀ {Y : Over (Spec (CommRingCat.of ℂ))} (n : ℕ)
      [SmoothOfRelativeDimension n Y.hom] (y : ComplexPoint Y)
      (t : TangentSpace 𝓘(ℂ, Fin n → ℂ) y) (c : ℂ),
      germDerivFun n y t (@algebraMap ℂ (Y.left.presheaf.stalk y.underlying) _ _
        (Y.hom.stalkAlgebra y.underlying) c) = 0 := by
    intro Y n _ y t c
    letI : Algebra ℂ (Y.left.presheaf.stalk y.underlying) := Y.hom.stalkAlgebra y.underlying
    letI : Algebra (Y.left.presheaf.stalk y.underlying) ℂ := y.stalkHom.hom.toAlgebra
    rw [← germDerivation_apply]
    exact (germDerivation n y t).map_algebraMap c
  have hmul : ∀ {Y : Over (Spec (CommRingCat.of ℂ))} (n : ℕ)
      [SmoothOfRelativeDimension n Y.hom] (y : ComplexPoint Y)
      (t : TangentSpace 𝓘(ℂ, Fin n → ℂ) y) (a b : Y.left.presheaf.stalk y.underlying),
      germDerivFun n y t (a * b) =
        y.stalkHom a * germDerivFun n y t b + y.stalkHom b * germDerivFun n y t a :=
    fun n _ y t a b => germDerivFun_mul n y t a b
  -- the derivation along `u` is the descended derivation along `v`
  have hu : ∀ b, germDerivFun m z u b - δ b = 0 := by
    refine stalkDerivation_eq_zero_of_coordinates m z (fun b => germDerivFun m z u b - δ b)
      ?_ ?_ ?_ ?_
    · intro a b
      obtain ⟨α, rfl⟩ := hρ a
      obtain ⟨β, rfl⟩ := hρ b
      simp only [← map_add, hδ]
      rw [map_add, germDerivFun_add, germDerivFun_add]
      ring
    · intro a b
      obtain ⟨α, rfl⟩ := hρ a
      obtain ⟨β, rfl⟩ := hρ b
      simp only [← map_mul, hδ]
      rw [map_mul, hmul, hmul, ← hφ, ← hφ]
      ring
    · intro c
      have hc : ρ (@algebraMap ℂ (X.left.presheaf.stalk (Point.map i z).underlying) _ _
          (X.hom.stalkAlgebra (Point.map i z).underlying) c) =
          @algebraMap ℂ (Z.left.presheaf.stalk z.underlying) _ _
            (Z.hom.stalkAlgebra z.underlying) c := by
        have key : ∀ (h : Z.left ⟶ Spec (CommRingCat.of ℂ)), h = Z.hom →
            Z.left.presheaf.germ (h ⁻¹ᵁ ⊤) z.underlying trivial
              (h.app ⊤ ((Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv c)) =
            Z.left.presheaf.germ (Z.hom ⁻¹ᵁ ⊤) z.underlying trivial
              (Z.hom.app ⊤ ((Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv c)) := by
          rintro h rfl
          rfl
        refine (Scheme.Hom.germ_stalkMap_apply i.left (X.hom ⁻¹ᵁ ⊤) z.underlying trivial _).trans ?_
        refine Eq.trans ?_ (key (i.left ≫ X.hom) (Over.w i))
        rw [Scheme.Hom.comp_app]
        rfl
      simp only [← hc, hδ, hconst]
      rw [hc, hconst, sub_zero]
    · intro a
      simp only [germDerivFun_coordinateGerm]
      exact sub_self _
  -- the difference is killed by all germs, in particular by the coordinates of `X`
  have hall : ∀ α, germDerivFun d (Point.map i z)
      (mfderiv 𝓘(ℂ, Fin m → ℂ) 𝓘(ℂ, Fin d → ℂ) (Point.map i : ComplexPoint Z → ComplexPoint X)
        z u) α = germDerivFun d (Point.map i z) v α := fun α => by
    rw [germDerivFun_mfderiv_map, ← hδ]
    exact sub_eq_zero.mp (hu _)
  refine funext fun a => ?_
  have h := hall (coordinateGerm d (Point.map i z) a)
  rw [germDerivFun_coordinateGerm, germDerivFun_coordinateGerm] at h
  exact h

end HodgeAtoms
