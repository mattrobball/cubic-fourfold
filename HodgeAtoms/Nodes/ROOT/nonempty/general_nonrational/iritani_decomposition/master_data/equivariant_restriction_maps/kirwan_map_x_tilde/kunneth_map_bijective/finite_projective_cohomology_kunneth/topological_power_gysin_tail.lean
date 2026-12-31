module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicTopology.Cohomology.CrossProduct
public import TauCeti.Topology.VectorBundle.EulerClass
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_tilde.weight_one_chern_class.weight_one_line_bundle
import SymplecticGeometry.Topology.VectorBundle.Thom.CupEulerClass

open CategoryTheory MonoidalCategory

public section

noncomputable section

namespace HodgeAtoms

/-- Tail conversion for the weight-one line bundle: for a complex Thom class `uC` whose
Euler value, cast to degree `2`, is a class `e` in degree `2`, cup multiplication by `e`
(in the goal's left-unitor, degree `2 * (j + 1)` convention) is injective from degree
`2 * j`, assuming the complement cohomology vanishes in degree `2 * j + 1`. The proof is
the Gysin injectivity for the Euler class of `uC`, converted by a degree-transport and
unitor equality at the tensor unit. -/
@[blueprint "topological_power_gysin_tail"]
theorem topologicalPowerGysinTail_cup_injective
    (n j : ℕ) [NormedSpace ℝ ℂ]
    [∀ b, Module ℝ ((weightOneLineBundle n).Fiber b)]
    [VectorBundle ℝ ℂ (weightOneLineBundle n).Fiber]
    (hd2 : Module.finrank ℝ ℂ = 2)
    (hvanish : CategoryTheory.Limits.IsZero
      (((TauCeti.thomPair ℂ (weightOneLineBundle n).Fiber).snd).singularCohomology
        (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) (2 * j + 1)))
    {uC : (TauCeti.thomPair ℂ (weightOneLineBundle n).Fiber).singularCohomology
      (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) (Module.finrank ℝ ℂ)}
    (huC : TauCeti.IsThomClass ℂ (weightOneLineBundle n).Fiber uC)
    {e : (TopCat.of (TauCeti.ComplexProjectiveSpace n)).singularCohomology
      (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) 2}
    (heuler : (hd2 ▸ (TauCeti.eulerClass (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) ℂ
          (weightOneLineBundle n).Fiber (Module.finrank ℝ ℂ)).hom uC :
        (TopCat.of (TauCeti.ComplexProjectiveSpace n)).singularCohomology
          (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) 2) = e) :
    Function.Injective
      (fun x : (TopCat.of (TauCeti.ComplexProjectiveSpace n)).singularCohomology
          (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) (2 * j) =>
        (TopCat.of (TauCeti.ComplexProjectiveSpace n)).singularCup
          (R := ModuleCat.of ℂ ℂ) (S := ModuleCat.of ℂ ℂ) (T := ModuleCat.of ℂ ℂ)
          (M := ModuleCat.of ℂ ℂ) (N := ModuleCat.of ℂ ℂ) (P := ModuleCat.of ℂ ℂ) ℂ
          (λ_ (ModuleCat.of ℂ ℂ)).inv (λ_ (ModuleCat.of ℂ ℂ)).hom
          (2 * j) 2 (2 * (j + 1)) (by omega) x e) := by
  have hm : 2 * j + Module.finrank ℝ ℂ = 2 * j + 2 := by rw [hd2]
  have hinj : Function.Injective
      (((TopCat.of (TauCeti.ComplexProjectiveSpace n)).singularCup ℂ
          (λ_ (𝟙_ (ModuleCat.{0} ℂ))).inv (ρ_ (ModuleCat.of ℂ ℂ)).hom
          (2 * j) (Module.finrank ℝ ℂ) (2 * j + 2) (by rw [hd2])).flip
        (TauCeti.eulerClass (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) ℂ
          (weightOneLineBundle n).Fiber (Module.finrank ℝ ℂ) uC)) :=
    TauCeti.injective_singularCup_eulerClass (n := Module.finrank ℝ ℂ) (p := 2 * j)
      (l := 2 * j + 1) (m := 2 * j + 2) (by omega) hm uC
      (TauCeti.bijective_thomMap_of_compactSpace (ModuleCat.of ℂ ℂ) (2 * j) (2 * j + 2) hm
        huC).1 hvanish
  -- Convert the Euler-class cup product to the goal's cup product: degree transport and
  -- equality of the unitors at the tensor unit.
  have hcup : ∀ {d : ℕ} (h : d = 2)
      (x : (TopCat.of (TauCeti.ComplexProjectiveSpace n)).singularCohomology
        (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) (2 * j))
      (y : (TopCat.of (TauCeti.ComplexProjectiveSpace n)).singularCohomology
        (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) d),
      (TopCat.of (TauCeti.ComplexProjectiveSpace n)).singularCup
          (R := ModuleCat.of ℂ ℂ) (S := ModuleCat.of ℂ ℂ) (T := ModuleCat.of ℂ ℂ)
          (M := ModuleCat.of ℂ ℂ) (N := ModuleCat.of ℂ ℂ) (P := ModuleCat.of ℂ ℂ) ℂ
          (λ_ (ModuleCat.of ℂ ℂ)).inv (λ_ (ModuleCat.of ℂ ℂ)).hom
          (2 * j) 2 (2 * j + 2) (by omega) x (h ▸ y) =
        (TopCat.of (TauCeti.ComplexProjectiveSpace n)).singularCup
          (R := ModuleCat.of ℂ ℂ) (S := ModuleCat.of ℂ ℂ) (T := ModuleCat.of ℂ ℂ)
          (M := ModuleCat.of ℂ ℂ) (N := ModuleCat.of ℂ ℂ) (P := ModuleCat.of ℂ ℂ) ℂ
          (λ_ (𝟙_ (ModuleCat.{0} ℂ))).inv (ρ_ (ModuleCat.of ℂ ℂ)).hom
          (2 * j) d (2 * j + 2) (by omega) x y := by
    intro d h x y
    subst h
    have hu : (ρ_ (ModuleCat.of ℂ ℂ)).hom = (λ_ (ModuleCat.of ℂ ℂ)).hom :=
      (MonoidalCategory.unitors_equal (C := ModuleCat.{0} ℂ)).symm
    rw [hu]
    rfl
  have hfun : (fun x : (TopCat.of (TauCeti.ComplexProjectiveSpace n)).singularCohomology
        (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) (2 * j) =>
      (TopCat.of (TauCeti.ComplexProjectiveSpace n)).singularCup
          (R := ModuleCat.of ℂ ℂ) (S := ModuleCat.of ℂ ℂ) (T := ModuleCat.of ℂ ℂ)
          (M := ModuleCat.of ℂ ℂ) (N := ModuleCat.of ℂ ℂ) (P := ModuleCat.of ℂ ℂ) ℂ
          (λ_ (ModuleCat.of ℂ ℂ)).inv (λ_ (ModuleCat.of ℂ ℂ)).hom
          (2 * j) 2 (2 * (j + 1)) (by omega) x e) =
      ⇑(((TopCat.of (TauCeti.ComplexProjectiveSpace n)).singularCup
          (R := ModuleCat.of ℂ ℂ) (S := ModuleCat.of ℂ ℂ) (T := ModuleCat.of ℂ ℂ)
          (M := ModuleCat.of ℂ ℂ) (N := ModuleCat.of ℂ ℂ) (P := ModuleCat.of ℂ ℂ) ℂ
          (λ_ (𝟙_ (ModuleCat.{0} ℂ))).inv (ρ_ (ModuleCat.of ℂ ℂ)).hom
          (2 * j) (Module.finrank ℝ ℂ) (2 * j + 2) hm).flip
        ((TauCeti.eulerClass (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) ℂ
          (weightOneLineBundle n).Fiber (Module.finrank ℝ ℂ)).hom uC)) := by
    funext x
    rw [LinearMap.flip_apply]
    have h := hcup hd2 x ((TauCeti.eulerClass (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) ℂ
      (weightOneLineBundle n).Fiber (Module.finrank ℝ ℂ)).hom uC)
    rw [heuler] at h
    exact h
  rw [hfun]
  exact hinj

end HodgeAtoms
