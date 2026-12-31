module

public import HodgeAtoms.Nodes.«def».chow.stack_ord_atlas_public.ordAtlas
public import HodgeAtoms.Nodes.«def».chow.stack_ord_atlas_public.ordAtlasRepresents
import HodgeAtoms.Nodes.«def».chow.stack_ord_atlas_public.ordAtlas.api
import HodgeAtoms.Nodes.«def».chow.chart_refinement_fraction_exists
import HodgeAtoms.Nodes.«def».chow.branch_order_finsum_minimal_prime
public import StacksFrontier.AlgebraicGeometry.Spaces.Chow.MinimalPrimeOrderIntegralComponent
import StacksFrontier.AlgebraicGeometry.Chow.KeyFormula.Local.StalkDimension
import StacksFrontier.AlgebraicGeometry.Chow.DenominatorQuotients.ComponentIndexDimension

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry Topology

namespace HodgeAtoms.Stack

universe u

/-- A total fraction on a minimal branch is determined by its cross-multiplied
equation in the function field of the component. -/
theorem regularSpecialization_componentFraction {A B L : Type*} [CommRing A] [CommRing B]
    [Field L] [Algebra B L] [IsFractionRing B L]
    (P : minimalPrimes A) (e : (A ⧸ P.val) ≃+* B) (a b : nonZeroDivisors A) (v : L)
    (h : algebraMap B L (e (Ideal.Quotient.mk P.val a.val)) =
      v * algebraMap B L (e (Ideal.Quotient.mk P.val b.val))) :
    IsFractionRing.ringEquivOfRingEquiv (L := L) e
      (Stacks.Ring.minimalPrimeFractionMap P
        (IsLocalization.mk' (Localization (nonZeroDivisors A)) a.val b)) = v := by
  let E := IsFractionRing.ringEquivOfRingEquiv (K := FractionRing (A ⧸ P.val)) (L := L) e
  let F := E.toRingHom.comp (Stacks.Ring.minimalPrimeFractionMap P
    (K := Localization (nonZeroDivisors A)))
  apply ((IsLocalization.map_units (Localization (nonZeroDivisors A)) b).map F).mul_right_cancel
  change F _ * F _ = v * F _
  rw [← map_mul, IsLocalization.mk'_spec]
  have he (x : A) : F (algebraMap A (Localization (nonZeroDivisors A)) x) =
      algebraMap B L (e (Ideal.Quotient.mk P.val x)) := by
    simp only [F, RingHom.comp_apply, Stacks.Ring.minimalPrimeFractionMap, IsLocalization.map_eq]
    exact IsFractionRing.ringEquivOfRingEquiv_algebraMap e _
  rw [he, he, h]

/-- On a component of a one-dimensional stalk, the branch order equals the
scheme order of any value satisfying the representing equation. -/
theorem regularSpecialization_componentOrder {V : Scheme.{u}} [IsLocallyNoetherian V]
    (z : V) [Ring.KrullDimLE 1 (V.presheaf.stalk z)]
    (hdim : ringKrullDim (V.presheaf.stalk z) = 1) (P : minimalPrimes (V.presheaf.stalk z))
    (a b : nonZeroDivisors (V.presheaf.stalk z))
    (hu : IsUnit (IsLocalization.mk' (Localization (nonZeroDivisors (V.presheaf.stalk z))) a.val b)) :
    let q : PrimeSpectrum (V.presheaf.stalk z) := ⟨P.val, P.property.1.1⟩
    let y := V.fromSpecStalk z q
    let C := cycleComponent V y
    letI : IsLocallyNoetherian C := LocallyOfFiniteType.isLocallyNoetherian (cycleComponentι V y)
    let w : C := Stacks.Chow.fromSpecStalkClosurePoint z q
    let g := (algebraMap (C.presheaf.stalk w) C.functionField).comp ((cycleComponentι V y).stalkMap w).hom
    ∀ v : C.functionField, g a.val = v * g b.val →
      Stacks.Ring.minimalPrimeOrd P _ hu = C.ord v w := by
  intro q y C w g v hv
  rw [Stacks.Chow.minimalPrimeOrd_eq_ord_integralComponentAt_of_ringKrullDim_stalk_eq_one hdim]
  have : IsLocallyNoetherian C := LocallyOfFiniteType.isLocallyNoetherian (cycleComponentι V y)
  let e : (V.presheaf.stalk z ⧸ P.val) ≃+* C.presheaf.stalk w :=
    Stacks.Chow.quotStalkEquivClosureStalk z q
  have he := regularSpecialization_componentFraction (B := ↥(C.presheaf.stalk w))
    (L := ↥C.functionField) P e a b v hv
  exact congrArg (fun t => C.ord t w) he

open Classical in
/-- The chart order is the sum of scheme orders of the evaluated rational
function on the irreducible branches through a codimension-one lift. -/
theorem regularSpecialization_atlasBranchSum {X : StackInGroupoids.{u}} (ξ : StackPoints X)
    (f : (functionField X ξ)ˣ) {U : Scheme.{u}} [IsLocallyNoetherian U]
    (p : StackInGroupoids.Hom (schemeStack U) X)
    (z : reducedClosedSubscheme (ordAtlasSupport ξ p)) (hz : Order.coheight z = 1) :
    let V := reducedClosedSubscheme (ordAtlasSupport ξ p)
    let i : V ⟶ U := reducedClosedSubschemeι (ordAtlasSupport ξ p)
    letI : IsLocallyNoetherian V := LocallyOfFiniteType.isLocallyNoetherian i
    let val := fun y : V =>
      let C := cycleComponent V y
      let K := C.functionField
      let t := (p.app (.mk (op (Spec K)))).toFunctor.obj
        (show ULift.{u + 1} (Discrete (Spec K ⟶ U)) from
          ⟨⟨C.fromSpecStalk (genericPoint C) ≫ cycleComponentι V y ≫ i⟩⟩)
      let v : K :=
        if StackPoints.ofScheme p (i y) = ξ then
          if h : IsReduced (Spec K) ∧ ∀ a : Spec K, StackPoints.ofObj t a = ξ then
            (Scheme.ΓSpecIso K).hom (f.val.1 ⟨⟨Spec K, t⟩, h⟩)
          else 0
        else 1
      v
    ordAtlas p (i z) f.val = ∑ᶠ P : minimalPrimes (V.presheaf.stalk z),
      let q : PrimeSpectrum (V.presheaf.stalk z) := ⟨P.val, P.property.1.1⟩
      let y := V.fromSpecStalk z q
      letI : IsLocallyNoetherian (cycleComponent V y) :=
        LocallyOfFiniteType.isLocallyNoetherian (cycleComponentι V y)
      (cycleComponent V y).ord (val y) (Stacks.Chow.fromSpecStalkClosurePoint z q) := by
  intro V i val
  have : IsLocallyNoetherian V := LocallyOfFiniteType.isLocallyNoetherian i
  obtain ⟨a, b, hr⟩ := ordAtlas_fraction_exists ξ f p z
  have : Ring.KrullDimLE 1 (V.presheaf.stalk z) := krullDimLE_of_coheight_le (by simpa using hz.le)
  have hdim := Stacks.Chow.ringKrullDim_stalk_eq_one_of_coheight_eq_one hz
  rw [ordAtlas_eq_branchOrder p _ f.val z rfl hz (a, b) hr,
    branchOrder_eq_finsum_minimalPrimeOrd _ hdim]
  apply finsum_congr
  intro P
  let q : PrimeSpectrum (V.presheaf.stalk z) := ⟨P.val, P.property.1.1⟩
  exact regularSpecialization_componentOrder z hdim P a b _ (val (V.fromSpecStalk z q))
    (hr (V.fromSpecStalk z q) (Stacks.Chow.fromSpecStalkClosurePoint z q)
      (Stacks.Chow.mem_genericPoints_fromSpecStalk_of_mem_minimalPrimes z (q := q) P.property) rfl)

end HodgeAtoms.Stack
