module
public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.ResidueField
public import Mathlib.AlgebraicGeometry.Modules.Tilde
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import TauCeti.LinearAlgebra.SymmetricAlgebra.Grading
public import HodgeAtoms.Nodes.def.parameter_space_of_cubics.projective_space_of_forms
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.Basic
import HodgeAtoms.Nodes.def.cubic_fourfold.fiber_identification.factor_through_open
import HodgeAtoms.Nodes.def.parameter_space_of_cubics.smooth_fiber_locus.flat.fiber_section_nonzerodivisor.residueCubicFiberSpan.chartFrame
import Mathlib.LinearAlgebra.Dual.Basis


attribute [local instance] MvPolynomial.gradedAlgebra

@[expose] public section

noncomputable section

open CategoryTheory AlgebraicGeometry HomogeneousLocalization

namespace HodgeAtoms

set_option backward.isDefEq.respectTransparency false in
/-- The pulled-back degree-one coefficient sections over a parameter point span the
residue fiber of `O(1)`. Hence a dual functional vanishing on every one of them vanishes. -/
@[blueprint "residueCubicFiberSpan"]
theorem residueCubicFiberSpan
    (y : («def.parameter_space_of_cubics.projective_space_of_forms»).left) :
    let PV := «def.parameter_space_of_cubics.projective_space_of_forms»;
    let K := PV.left.residueField y;
    let r := PV.left.fromSpecResidueField y;
    let V := ↥(MvPolynomial.homogeneousSubmodule (Fin 6) ℂ 3);
    let 𝒜 := (TauCeti.SymmetricAlgebra.homogeneousSubmodule ℂ
                ((↥(MvPolynomial.homogeneousSubmodule (Fin 6) ℂ 3)) →ₗ[ℂ] ℂ));
    letI : GradedRing 𝒜 :=
      (TauCeti.SymmetricAlgebra.gradedAlgebra ℂ
                ((↥(MvPolynomial.homogeneousSubmodule (Fin 6) ℂ 3)) →ₗ[ℂ] ℂ));
    let M := (Scheme.Modules.pullback r).obj (Proj.twistingSheaf 𝒜 1);
    let E := {d : Fin 6 →₀ ℕ // d.degree = 3};
    letI : Fintype E := (Finsupp.finite_of_degree_eq (σ := Fin 6) 3).fintype;
    let s (d : E) : (moduleSpecΓFunctor (R := K)).obj M :=
      (((Scheme.Modules.pullbackPushforwardAdjunction r).unit.app
        (Proj.twistingSheaf 𝒜 1)).app ⊤)
        (AlgebraicGeometry.Proj.toTwistingSheaf 𝒜 (j := 1) rfl ⊤
          ⟨SymmetricAlgebra.ι ℂ (V →ₗ[ℂ] ℂ)
              ((MvPolynomial.lcoeff ℂ d.1).comp (Submodule.subtype _)), by
            change _ ∈ LinearMap.range (SymmetricAlgebra.ι ℂ (V →ₗ[ℂ] ℂ)) ^ (1 : ℕ)
            rw [pow_one]
            exact LinearMap.mem_range_self _ _⟩);
    ∀ (g : Module.Dual K ((moduleSpecΓFunctor (R := K)).obj M)),
      (∀ e, g (s e) = 0) → g = 0 := by
  intro PV K r V A M E s g hg
  letI : GradedRing A := TauCeti.SymmetricAlgebra.gradedAlgebra ℂ (V →ₗ[ℂ] ℂ)
  letI : Fintype E := (Finsupp.finite_of_degree_eq (σ := Fin 6) 3).fintype
  classical
  -- The coefficient functionals span the dual space: every linear form on the cubics
  -- is a combination of the coefficient functionals, since the monomials span the cubics.
  let b : Module.Basis E ℂ V :=
    TauCeti.homogeneousMonomialBasis (σ := Fin 6) (R := ℂ) 3
  have hcoord (e : E) :
      (MvPolynomial.lcoeff ℂ e.1).comp
        (Submodule.subtype (MvPolynomial.homogeneousSubmodule (Fin 6) ℂ 3)) =
          b.coord e := by
    ext p
    rw [Module.Basis.coord_apply]
    change p.val.coeff e.1 =
      (TauCeti.homogeneousMonomialBasis (σ := Fin 6) (R := ℂ) 3).repr p e
    rw [TauCeti.homogeneousMonomialBasis_repr_apply]
  have hcover : Submodule.span ℂ (Set.range fun e : E =>
      (MvPolynomial.lcoeff ℂ e.1).comp
        (Submodule.subtype (MvPolynomial.homogeneousSubmodule (Fin 6) ℂ 3))) = ⊤ := by
    rw [eq_top_iff]
    rintro ψ -
    rw [← Module.Basis.sum_dual_apply_smul_coord b ψ]
    apply Submodule.sum_mem
    intro e _
    apply Submodule.smul_mem
    exact Submodule.subset_span ⟨e, hcoord e⟩
  -- The standard opens D+(ι coeff_e) cover Proj, so some coefficient section
  -- does not vanish at y. That section will be the frame of the fiber.
  have hbig : (⨆ e : E, Proj.basicOpen A
      (SymmetricAlgebra.ι ℂ (V →ₗ[ℂ] ℂ)
        ((MvPolynomial.lcoeff ℂ e.1).comp
          (Submodule.subtype (MvPolynomial.homogeneousSubmodule (Fin 6) ℂ 3))))) = ⊤ :=
    TauCeti.SymmetricAlgebra.iSup_basicOpen_ι_eq_top ℂ (V →ₗ[ℂ] ℂ) _ hcover
  let y' : ↥(Proj A) := y
  obtain ⟨e0, he0⟩ : ∃ e0 : E, y' ∈ Proj.basicOpen A
      (SymmetricAlgebra.ι ℂ (V →ₗ[ℂ] ℂ)
        ((MvPolynomial.lcoeff ℂ e0.1).comp
          (Submodule.subtype (MvPolynomial.homogeneousSubmodule (Fin 6) ℂ 3)))) :=
    TopologicalSpace.Opens.mem_iSup.mp (hbig.ge (TopologicalSpace.Opens.mem_top y'))
  let f : SymmetricAlgebra ℂ (V →ₗ[ℂ] ℂ) :=
    SymmetricAlgebra.ι ℂ (V →ₗ[ℂ] ℂ)
      ((MvPolynomial.lcoeff ℂ e0.1).comp
        (Submodule.subtype (MvPolynomial.homogeneousSubmodule (Fin 6) ℂ 3)))
  have hf : f ∈ A 1 :=
    TauCeti.SymmetricAlgebra.ι_mem_homogeneousSubmodule ℂ (V →ₗ[ℂ] ℂ) _
  have hfactor : ∃ bB : Spec K ⟶ (Proj.basicOpen A f).toScheme,
      bB ≫ (Proj.basicOpen A f).ι = r :=
    (HodgeAtoms.exists_comp_opens_ι_iff (Proj.basicOpen A f) r).mpr (by
      show (PV.left.fromSpecResidueField y) (IsLocalRing.closedPoint K) ∈
        Proj.basicOpen A f
      rw [Scheme.fromSpecResidueField_apply]
      exact he0)
  have hgen := residueCubicFiberFrame A r hf hfactor
  have hgen' : ∀ x : (moduleSpecΓFunctor (R := K)).obj M,
      ∃ c : ↑K, x = c • s e0 := by
    simpa [s, f] using hgen
  apply LinearMap.ext
  intro x
  obtain ⟨c, hx⟩ := hgen' x
  rw [hx, map_smul, hg e0]
  simp

end HodgeAtoms
