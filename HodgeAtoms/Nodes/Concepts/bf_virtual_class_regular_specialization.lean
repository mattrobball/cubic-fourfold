module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.relative_obstruction_base_change_compatibility
public import HodgeAtoms.Nodes.Concepts.behrend_fantechi_virtual_class_smooth_base_change
public import HodgeAtoms.Nodes.«def».chow.refined_gysin
public import HodgeAtoms.Nodes.Concepts.behrend_fantechi_virtual_class

import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.principal_sum
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.flat_closure
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.vistoli_branches
import HodgeAtoms.Nodes.«def».chow.refined_gysin.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.rational_stack_chow_negative

public section

set_option autoImplicit false

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

/-- Refined Gysin along the parameter immersion specializes the relative virtual class. -/
@[blueprint "bf_virtual_class_regular_specialization"]
theorem behrendFantechiVirtualClass_regularSpecialization
    {K : Type} [Field K]
    {X B T' T : StackOver (Spec (CommRingCat.of K))} {b : ℤ} {r₁ r₀ c : ℕ}
    (hX : IsSeparatedDMFiniteType X) (hT' : IsSeparatedDMFiniteType T')
    (hT : IsSeparatedDMFiniteType T) (hB : SmoothAlgebraicStackOfDimension B b)
    (p : StackOver.Hom X B) (t : StackOver.Hom B T) (i : StackOver.Hom T' T)
    (hi : IsStackRegularClosedImmersionOfCodimension c i.left)
    (E : RelativePerfectObstructionTheory p.left hX.1 hB.1)
    (hE : BehrendFantechiConeWitness (E := E) hX hB p r₁ r₀) :
    let test : StackOver.Hom X T :=
      @CategoryStruct.comp _ _ X.toOver B.toOver T.toOver p t
    let X' := StackOver.twoFibreProduct test i
    let B' := StackOver.twoFibreProduct t i
    let g : StackOver.Hom X' X := StackOver.twoFibreProductFst test i
    let j : StackOver.Hom B' B := StackOver.twoFibreProductFst t i
    let hX' : IsSeparatedDMFiniteType X' := twoFibreProduct_dmFiniteType hT' hT hX i test
    ∀ (hB' : SmoothAlgebraicStackOfDimension B' (b - (c : ℤ)))
      (p' : StackOver.Hom X' B')
      (e : (g.left ≫ p.left : X'.X.toSchPseudofunctor ⟶ B.X.toSchPseudofunctor) ≅ p'.left ≫ j.left)
      (cartesian : IsObstructionBaseChangeSquare
        (X := X) (X' := X') (B := B) (B' := B') p p' g j e)
      (E' : RelativePerfectObstructionTheory p'.left hX'.1 hB'.1)
      (compatible : E.IsBaseChangeCompatible
        (X := X.X) (X' := X'.X) (B := B.X) (B' := B'.X) E' g.left j.left e)
      (hE' : BehrendFantechiConeWitness (E := E') hX' hB' p' r₁ r₀),
      rationalChowReindex (X := X'.X)
        (show b + (r₀ : ℤ) - r₁ - c = (b - c) + r₀ - r₁ by omega)
        (refinedGysin hT' hT hX i test c hi _ (behrendFantechiVirtualClass hX hB p E hE)) =
        behrendFantechiVirtualClass hX' hB' p' E' hE' := by
  classical
  intro test X' B' g j hX' hB' p' e cartesian E' compatible hE'
  by_cases hk : (b - (c : ℤ)) + r₀ - r₁ < 0
  · exact (rationalChowGroup_subsingleton_of_neg X'.X _ hk).elim _ _
  obtain ⟨F, hF, hc, hm, hm₀, hδ, gV, φ, R, hs, he, hφ, hinv, hiff⟩ :=
    regularSpecialization_exists_transportedCone hX hT' hT hB p t i hi E hE hB' p' e
      cartesian E' compatible hE'
  apply hiff.mpr
  let S : Scheme.{0} := Spec (CommRingCat.of K)
  let V : StackOver S := ⟨hE.V₁.total, hE.V₁.proj.vcomp X.toBase⟩
  let hV := (hE.bundle_geometry hX hB p E).1
  let π : StackOver.Hom V X := Over.homMk hE.V₁.proj rfl
  let testV : StackOver.Hom V T := @CategoryStruct.comp _ _ V.toOver X.toOver T.toOver π test
  let P := StackOver.twoFibreProduct testV i
  let hP := twoFibreProduct_dmFiniteType hT' hT hV i testV
  let CE : ClosedSubstack V.X :=
    cast (congrArg (fun Y : StackOver S => ClosedSubstack Y.X) hE.bundleEq)
      (hE.presentation.cone.subcone.inverseImage hE.presentation.quotient.left)
  let a := b + (r₀ : ℤ) - r₁
  let d := a + (r₁ : ℤ)
  let k := (b - (c : ℤ)) + r₀ - r₁
  obtain ⟨G, hG⟩ := refinedGysin_eq_gysin hT' hT hV i testV c hi
  have hd : 0 ≤ d := by omega
  have hpure : ∀ x : GeometricPoint (CE.toStackOver V).X,
      HasDimensionAt (CE.toStackOver V) x d := by
    rw [show d = b + (r₀ : ℤ) by omega]
    have transport : ∀ (Y : StackOver S) (eq : hE.presentation.bundle = Y),
        let A := cast (congrArg (fun Z : StackOver S => ClosedSubstack Z.X) eq)
          (hE.presentation.cone.subcone.inverseImage hE.presentation.quotient.left)
        ∀ x : GeometricPoint (A.toStackOver Y).X,
          HasDimensionAt (A.toStackOver Y) x (b + (r₀ : ℤ)) := by
      intro Y eq
      cases eq
      exact hE.coneDimension
    exact transport V hE.bundleEq
  obtain ⟨L, hopen, hdim, hflat⟩ := regularSpecialization_flatClosure G hV CE d hd hpure
  rw [hG d]
  apply (G.gysin_eq_fundamental_iff_of_flat hV d hd CE R L hopen hdim hflat).mpr
  apply regularSpecialization_principalSum
  exact regularSpecialization_vistoliBranches hX hT' hT hB p t i hi E hE hB' p' e cartesian
    F hF hc hm hm₀ hδ gV φ R hs he hφ hinv G (le_of_not_gt hk) L hopen hflat

end HodgeAtoms.Stack
