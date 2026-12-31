module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.nodal_duality_on_composite_scheme_tests
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.nodal_duality_on_composite_scheme_tests
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_trace_on_composite_scheme_tests
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_trace_composite_test_compatibility
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.cartesian_duality_of_single.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.nodalCartesianDerivedComparison

public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open HodgeAtoms.Stack
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms

universe u

set_option backward.isDefEq.respectTransparency false

attribute [local instance] HasDerivedCategory.standard _root_.Child1
attribute [local instance] derived_monoidal_structure derived_symmetric_monoidal_tensor

local notation "Ring[" X "]" => structureSheafCommRing (StackInGroupoids.toSchPseudofunctor X)
local notation "Oet[" X "]" => ringCatSheaf (Ring[X])
local notation "Mod[" X "]" => HodgeAtoms.Stack.DifferentialStackModules X
local notation "E[" f "," hS "," hX "]" => inducedEtaleRingedToposMorphism f hS hX
local notation "Single[" X "]" => DerivedCategory.singleFunctor (Mod[X]) 0
local notation "Shift[" X "]" => DerivedCategory.singleFunctor (Mod[X]) (-1)
local notation "Square[" Y ";" k "," p ";" f "," a "]" =>
  @HodgeAtoms.Stack.TwoCartesianSquareAt _ _ _ _ _ Y f a k p

set_option synthInstance.maxSize 512

/-- Restrict Cartesian duality to the very same composite scheme-test
squares that witness compatibility of the descended trace. -/
theorem nodalDualityOnCompositeSchemeTests_of_cartesian
    {U M B : StackInGroupoids.{u}} (π : StackInGroupoids.Hom U M)
    (p : StackInGroupoids.Hom M B) (hU : IsDeligneMumford U) (hM : IsDeligneMumford M)
    (hB : IsAlgebraicStack B) (hc : hasAffineNodalSchemeCharts π)
    {tr : SchemeNodalTraceFamily.{u}} (system : NodalTraceDescentSystem tr)
    (hbc : ∀ (V : Mod[U]), SheafOfModules.isFiniteLocallyFree (Oet[U]) V →
      ∀ {T Y : StackInGroupoids.{u}} (g : StackInGroupoids.Hom T M)
        (k : StackInGroupoids.Hom Y U) (q : StackInGroupoids.Hom Y T)
        (sq : Square[Y.toSchPseudofunctor; k, q; π, g])
        (hT : IsDeligneMumford T) (hY : IsDeligneMumford Y),
      ∃ hq : hasAffineNodalSchemeCharts q,
        let D := (system.descent π hU hM hc).data
        let D' := (system.descent q hY hT hq).data
        let l := shiftedLinePullback E[k,hU,hY] D.line D'.line
          (system.lineBaseChange sq hU hM hY hT hc hq).hom
        EtaleTraceDualityBaseChangeSquare sq hU hM hY hT ((Single[U]).obj V)
          ((Shift[U]).obj D.line) ((Shift[Y]).obj D'.line) l D.trace D'.trace) :
    nodalDualityOnCompositeSchemeTests π p hU hM hc system := by
  have ht := nodalTraceCompositeTestCompatibility π p hU hM hB hc system
  unfold nodalTraceOnCompositeSchemeTests nodalTraceOnCompositeSchemeTestsWith at ht
  unfold nodalDualityOnCompositeSchemeTests nodalTraceOnCompositeSchemeTestsWith
  refine fun T a => ?_
  obtain ⟨hMT, hUT, πT, sq, hs, overT, hcT, hcell, htrace⟩ := ht T a
  refine ⟨hMT, hUT, πT, sq, hs, overT, hcT, hcell, htrace, ?_⟩
  refine fun V hV => ?_
  exact (hbc V hV _ _ πT (TwoCartesianSquareAt.mk sq hs.1 hs.2.1 hs.2.2) hMT hUT).choose_spec

/-- For an algebraic further base, single-degree base change on arbitrary
Cartesian squares suffices for duality on all composite scheme tests. -/
theorem nodalDualityOnCompositeSchemeTests_of_single
    {U M B : StackInGroupoids.{0}} (π : StackInGroupoids.Hom U M)
    (p : StackInGroupoids.Hom M B) (hU : IsDeligneMumford U) (hM : IsDeligneMumford M)
    (hB : IsAlgebraicStack B) (hc : hasAffineNodalSchemeCharts π)
    {tr : SchemeNodalTraceFamily.{0}} (system : NodalTraceDescentSystem tr)
    (atlas : NodalSchemeChart π)
    (het : IsRepresentableWith (HoldsViaSome @Etale) atlas.toBase)
    (hsurj : IsRepresentableWith (HoldsViaSome @Surjective) atlas.toBase)
    (hbc : ∀ {T Y : StackInGroupoids.{0}} {g : StackInGroupoids.Hom T M}
        {k : StackInGroupoids.Hom Y U} {q : StackInGroupoids.Hom Y T}
        (sq : Square[Y.toSchPseudofunctor; k, q; π, g])
        (hY : IsDeligneMumford Y) (hT : IsDeligneMumford T)
        (N : Mod[U]), SheafOfModules.isFiniteLocallyFree (Oet[U]) N →
        ∀ n : ℤ, n = 0 ∨ n = -1 → IsIso (nodalCartesianDerivedComparison sq hU hM hY hT
          ((DerivedCategory.singleFunctor (Mod[U]) n).obj N))) :
    nodalDualityOnCompositeSchemeTests π p hU hM hc system := by
  refine nodalDualityOnCompositeSchemeTests_of_cartesian π p hU hM hB hc system ?_
  intro V hV T Y g k q sq hT hY
  exact system.dualitySquareOfSingle sq hU hM hY hT hc atlas het hsurj V hV
    (hbc atlas.cartesian _ _ V hV 0 (.inl rfl)) (hbc sq hY hT V hV 0 (.inl rfl))
    (fun N hN => hbc sq hY hT N hN (-1) (.inr rfl))

end HodgeAtoms
