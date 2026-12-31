module

public meta import HodgeAtoms.Blueprint.Attr
public import StacksFrontier.AlgebraicGeometry.Perfect.RelativeDescentDerivedHom.HomSystem
public import StacksFrontier.AlgebraicGeometry.Modules.DerivedPullbackOpensHomGlueing
public import Mathlib.CategoryTheory.Shift.ShiftedHom
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.derivedHomTransport
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.affineCoverOpens
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_trace_base_change_public.etaleCoverHelpers
public import HodgeAtoms.Nodes.«def».SchemeDerivedPushforwardBaseChange
public import HodgeAtoms.Nodes.«def».SchemeModuleDerivedPullbackComposition_public.derivedPullbackComp
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.scheme_derived_base_change_is_iso_of_stacks

public section

open CategoryTheory AlgebraicGeometry
open Stacks.DerivedPullback (schemeFactorHom schemeFactorHom_comp schemeFactorIso)
open Stacks.AlgebraicGeometry.Scheme.DerivedPullbackOpensGlueing (resComp pullbackLE
  existsUnique_hom_of_derivedPullback_opens)

namespace HodgeAtoms

universe u

attribute [local instance] HasDerivedCategory.standard

local notation "B[" f "]" =>
  Stacks.Cohomology.DerivedAdjunctionOnRingedSpaces.derivedPullback
    (LocallyRingedSpace.Hom.toShHom (Scheme.Hom.toLRSHom f))

set_option quotPrecheck false in
local notation "L[" f "]" =>
  @Functor.totalLeftDerived _ _ _ _ _ _
    (Functor.mapHomologicalComplex (Scheme.Modules.pullback f) (ComplexShape.up ℤ) ⋙
      DerivedCategory.Q)
    DerivedCategory.Q
    (HomologicalComplex.quasiIso _ (ComplexShape.up ℤ))
    _
    (Scheme.Modules.hasAbsoluteLeftDerivedPullback f).choose

/-- The restriction of a map to an open image of an affine chart is the transport of its restriction to
the chart. -/
theorem derivedPullback_opens_map_eq {P : Scheme.{u}} {K L : DerivedCategory P.Modules} (κ κ' : K ⟶ L)
    {X : Scheme.{u}} (a : X ⟶ P) (U : P.Opens) (e : X ≅ U.toScheme) (he : e.inv ≫ a = U.ι)
    (h : B[a].map κ = B[a].map κ') : B[U.ι].map κ = B[U.ι].map κ' := by
  rw [← schemeFactorHom_map e.inv a U.ι he K L κ, ← schemeFactorHom_map e.inv a U.ι he K L κ', h]

/-- Maps in the derived category of a scheme that agree on a class of affine opens that cover it and is
stable under passing to smaller affine opens are equal, when the negative `Ext` groups on these opens
vanish. -/
theorem derivedHom_ext_of_affine_cover {P : Scheme.{u}} {K L : DerivedCategory P.Modules}
    (G : ∀ {A : CommRingCat.{u}}, (Spec A ⟶ P) → Prop)
    (hG : ∀ {A : CommRingCat.{u}} (a : Spec A ⟶ P), G a → IsOpenImmersion a)
    (hcov : ∀ p : P, ∃ (A : CommRingCat.{u}) (a : Spec A ⟶ P) (z : Spec A), G a ∧ a z = p)
    (hres : ∀ {A A' : CommRingCat.{u}} (a : Spec A ⟶ P) (j : Spec A' ⟶ Spec A) [IsOpenImmersion j],
      G a → G (j ≫ a))
    (hExt : ∀ {A : CommRingCat.{u}} (a : Spec A ⟶ P), G a → ∀ n : ℤ, n < 0 →
      Subsingleton (ShiftedHom (L[a].obj K) (L[a].obj L) n))
    (κ κ' : K ⟶ L) (h : ∀ {A : CommRingCat.{u}} (a : Spec A ⟶ P), G a → L[a].map κ = L[a].map κ') :
    κ = κ' := by
  let B : Set P.Opens := {U | ∃ (A : CommRingCat.{u}) (a : Spec A ⟶ P), G a ∧ Set.range a = U}
  have data (U : P.Opens) (hU : U ∈ B) : ∃ (A : CommRingCat.{u}) (a : Spec A ⟶ P) (_ : G a)
      (e : Spec A ≅ U.toScheme), e.hom ≫ U.ι = a := by
    obtain ⟨A, a, ha, hr⟩ := hU
    have ho := hG a ha
    exact ⟨A, a, ha, IsOpenImmersion.isoOfRangeEq a U.ι (by rw [hr, Scheme.Opens.range_ι]),
      IsOpenImmersion.isoOfRangeEq_hom_fac _ _ _⟩
  choose A a ha e he using data
  have hb (U : P.Opens) (hU : U ∈ B) : B[a U hU].map κ = B[a U hU].map κ' :=
    functor_map_eq_of_iso (schemeDerivedPullbackIsoRingedSpace (a U hU)) (h (a U hU) (ha U hU))
  refine (existsUnique_hom_of_derivedPullback_opens B
    (sSup_eq_top_of_affine_charts G hcov B (fun _ => Iff.rfl) hG)
    (fun U hU V _ => inf_eq_sSup_of_affine_charts G hG hres B (fun _ => Iff.rfl) U hU V)
    (K := K) (L := L)
    (fun U hU n hn => subsingleton_shiftedHom_of_chart_iso (e U hU) U.ι (a U hU) (he U hU) K L n
      (Stacks.DerivedGlueing.subsingleton_shiftedHom_of_iso
        ((schemeDerivedPullbackIsoRingedSpace (a U hU)).symm.app K)
        ((schemeDerivedPullbackIsoRingedSpace (a U hU)).symm.app L) n (hExt _ (ha U hU) n hn)))
    (fun U _ => B[U.ι].map κ') (fun U hU V hV hVU => by
      rw [resComp_eq, resComp_eq]
      exact ((schemeFactorHom_eq (P.homOfLE hVU) U.ι V.ι (P.homOfLE_ι hVU) K L _).symm.trans
        (schemeFactorHom_map _ _ _ _ K L κ')))).unique
      (fun U hU => derivedPullback_opens_map_eq κ κ' (a U hU) U (e U hU)
        (by rw [Iso.inv_comp_eq, he]) (hb U hU)) (fun U hU => rfl)

end HodgeAtoms
