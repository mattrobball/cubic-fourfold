module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.change.virtual_borel_pushforward
public import HodgeAtoms.Nodes.change.finite_borel_descendant_coefficient
public import HodgeAtoms.Nodes.«def».concept.poincare_dual.child2
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.lieberman.complexify

public import HodgeAtoms.Nodes.change.virtual_borel_pushforward.dual_cap
import HodgeAtoms.Nodes.change.f9c2b36de02e2b3dd7b0ea71.master_borel_pushforward_lambda.cap_base_change
import HodgeAtoms.Nodes.«def».iritani.equivariant_fundamental_solution_coefficient.stage_cap_coefficients
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.lieberman.complexify.naturality

public section

open CategoryTheory AlgebraicTopology.Singular
open scoped MonoidalCategory

namespace HodgeAtoms

local notation "H_ℂ[" q "](" X ")" => TopCat.singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) X q
local notation "H_ℚ[" q "](" X ")" => TopCat.singularCohomology (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) X q
local notation "capℂ" => fun (X : TopCat) (p q n : ℕ) (h : p + q = n) (u : H_ℂ[p](X)) =>
  ModuleCat.Hom.hom (TopCat.singularCap X ℂ (Iso.inv (λ_ (ModuleCat.of ℂ ℂ))) (Iso.hom (λ_ (ModuleCat.of ℂ ℂ))) p q n h u)
local notation "capℚ" => fun (X : TopCat) (p q n : ℕ) (h : p + q = n) (u : H_ℚ[p](X)) =>
  ModuleCat.Hom.hom (TopCat.singularCap X ℚ (Iso.inv (λ_ (ModuleCat.of ℚ ℚ))) (Iso.hom (λ_ (ModuleCat.of ℚ ℚ))) p q n h u)

/-- Let f, i, p and p′ be continuous maps in a square with p′ after f equal to i after p. Suppose a degree 2d complex class w on the larger base pulls back to a class capping a complexified rational class of degree 2m′ to the image under f of a complexified rational class of degree 2m, where m′=m+d. First cap those rational classes by a degree 2c rational class and its pullback, then complexify and cap by a complex class of degree j and its pullback. If the remaining degrees are r+2d and r, capping the larger pushforward by w gives the image by i of the smaller pushforward. -/
theorem pushforward_cap_image_of_classes
    {P P' B B' : Type} [TopologicalSpace P] [TopologicalSpace P']
    [TopologicalSpace B] [TopologicalSpace B'] {m m' d : ℕ}
    (f : TopCat.of P ⟶ TopCat.of P') (i : TopCat.of B ⟶ TopCat.of B')
    (p : TopCat.of P ⟶ TopCat.of B) (p' : TopCat.of P' ⟶ TopCat.of B') (hc : f ≫ p' = p ≫ i)
    (hm : 2 * d + 2 * m = 2 * m')
    (fP : Homology ℚ (TopCat.of P) (2 * m)) (fP' : Homology ℚ (TopCat.of P') (2 * m'))
    (w : H_ℂ[2 * d](TopCat.of B'))
    (hwP : capℂ _ _ _ _ hm (((TauCeti.singularCohomologyFunctor (ModuleCat.of ℂ ℂ) ℂ
        (ModuleCat.of ℂ ℂ) (2 * d)).map p'.op).hom w) (qToCHomology _ _ fP') =
      homologyMap ℂ (2 * m) f (qToCHomology _ _ fP))
    (c k k' : ℕ) (h : 2 * c + 2 * k = 2 * m) (h' : 2 * c + 2 * k' = 2 * m')
    (u : H_ℚ[2 * c](TopCat.of P'))
    {j r r' : ℕ} (x : H_ℂ[j](TopCat.of P')) (hj : j + r = 2 * k)
    (hj' : j + r' = 2 * k') (hd : 2 * d + r = r') :
    capℂ _ _ _ _ hd w (homologyMap ℂ r' p' (capℂ _ _ _ _ hj' x
      (qToCHomology _ _ (capℚ _ _ _ _ h' u fP')))) =
    homologyMap ℂ r i (homologyMap ℂ r p (capℂ _ _ _ _ hj
      (((TauCeti.singularCohomologyFunctor (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) j).map f.op).hom x)
      (qToCHomology _ _ (capℚ _ _ _ _ h (((TauCeti.singularCohomologyFunctor (ModuleCat.of ℚ ℚ) ℚ
          (ModuleCat.of ℚ ℚ) (2 * c)).map f.op).hom u) fP)))) := by
  subst r'
  simp only [TauCeti.singularCohomologyFunctor_map, Quiver.Hom.unop_op] at hwP ⊢
  have h1 : 2 * d + 2 * k = 2 * k' := by omega
  rw [qToCHomology_singularCap (TopCat.of P') (2 * c) (2 * k') (2 * m') h' u fP']
  rw [← homologyMap_cap_pullback p' (q := 2 * d) (m := r) (n := 2 * d + r) rfl w
    (capℂ (TopCat.of P') j (2 * d + r) (2 * k') hj' x
      (capℂ (TopCat.of P') (2 * c) (2 * k') (2 * m') h'
        (rationalToComplexCohomology (TopCat.of P') (2 * c) u)
        (qToCHomology (TopCat.of P') (2 * m') fP')))]
  rw [← singularCap_comm_of_even (c := d) (k := j) (r := r)
    (m₁ := 2 * k) (m₂ := 2 * d + r) (n := 2 * k') h1 hj hj' rfl
    ((TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ)
      (M := ModuleCat.of ℂ ℂ) p' (2 * d)).hom w) x
    (capℂ (TopCat.of P') (2 * c) (2 * k') (2 * m') h'
      (rationalToComplexCohomology (TopCat.of P') (2 * c) u)
      (qToCHomology (TopCat.of P') (2 * m') fP'))]
  rw [singularCap_comm_of_even (c := c) (k := 2 * d) (r := 2 * k)
    (m₁ := 2 * k') (m₂ := 2 * m) (n := 2 * m') h' h1 hm h
    (rationalToComplexCohomology (TopCat.of P') (2 * c) u)
    ((TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ)
      (M := ModuleCat.of ℂ ℂ) p' (2 * d)).hom w)
    (qToCHomology (TopCat.of P') (2 * m') fP')]
  refine (congrArg (fun t =>
    homologyMap ℂ r p'
      (capℂ (TopCat.of P') j r (2 * k) hj x
        (capℂ (TopCat.of P') (2 * c) (2 * k) (2 * m) h
          (rationalToComplexCohomology (TopCat.of P') (2 * c) u) t))) hwP).trans ?_
  refine (congrArg (fun t =>
    homologyMap ℂ r p' (capℂ (TopCat.of P') j r (2 * k) hj x t))
    (homologyMap_cap_pullback f (q := 2 * c) (m := 2 * k) (n := 2 * m) h
      (rationalToComplexCohomology (TopCat.of P') (2 * c) u)
      (qToCHomology (TopCat.of P) (2 * m) fP)).symm).trans ?_
  refine (congrArg (fun t =>
    homologyMap ℂ r p'
      (capℂ (TopCat.of P') j r (2 * k) hj x
        (homologyMap ℂ (2 * k) f
          (capℂ (TopCat.of P) (2 * c) (2 * k) (2 * m) h t
            (qToCHomology (TopCat.of P) (2 * m) fP)))))
    (rationalToComplexCohomology_naturality f (2 * c) u)).trans ?_
  refine (congrArg (fun t =>
    homologyMap ℂ r p' (capℂ (TopCat.of P') j r (2 * k) hj x
      (homologyMap ℂ (2 * k) f t)))
    (qToCHomology_singularCap (TopCat.of P) (2 * c) (2 * k) (2 * m) h
      ((TopCat.singularCohomologyMap (R := ModuleCat.of ℚ ℚ) (k := ℚ)
        (M := ModuleCat.of ℚ ℚ) f (2 * c)).hom u) fP).symm).trans ?_
  refine (congrArg (fun t => homologyMap ℂ r p' t)
    (homologyMap_cap_pullback f (q := j) (m := r) (n := 2 * k) hj x
      (qToCHomology (TopCat.of P) (2 * k)
        (capℚ (TopCat.of P) (2 * c) (2 * k) (2 * m) h
          ((TopCat.singularCohomologyMap (R := ModuleCat.of ℚ ℚ) (k := ℚ)
            (M := ModuleCat.of ℚ ℚ) f (2 * c)).hom u) fP))).symm).trans ?_
  have hcomp : ∀ Z : Homology ℂ (TopCat.of P) r,
      homologyMap ℂ r p' (homologyMap ℂ r f Z) =
        homologyMap ℂ r i (homologyMap ℂ r p Z) := by
    intro Z
    rw [← LinearMap.comp_apply,
      ← AlgebraicTopology.Singular.homologyMap_comp ℂ r f p', hc,
      AlgebraicTopology.Singular.homologyMap_comp ℂ r p i, LinearMap.comp_apply]
  exact hcomp _

end HodgeAtoms
