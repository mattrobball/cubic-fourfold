module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».SchemeDerivedPushforwardBaseChange
public import HodgeAtoms.Nodes.«def».SchemeModuleDerivedPullbackComposition_public.derivedPullbackComp
public import Mathlib.CategoryTheory.Shift.ShiftedHom
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.scheme_derived_base_change_is_iso_of_stacks
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.derivedHomGlueRinged
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.derivedHomTransport

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open Scheme.Modules (derivedPushforwardBaseChange pullback pushforward)

namespace HodgeAtoms

universe u

attribute [local instance] HasDerivedCategory.standard

set_option quotPrecheck false in
local notation "L[" f "]" =>
  @Functor.totalLeftDerived _ _ _ _ _ _
    (Functor.mapHomologicalComplex (Scheme.Modules.pullback f) (ComplexShape.up ℤ) ⋙
      DerivedCategory.Q)
    DerivedCategory.Q
    (HomologicalComplex.quasiIso _ (ComplexShape.up ℤ))
    _
    (Scheme.Modules.hasAbsoluteLeftDerivedPullback f).choose
/-- A map and its restriction, read through isomorphic pullback functors. -/
theorem transport_chase {P X X' : Type*} [Category* P] [Category* X] [Category* X']
    {La Ba : P ⥤ X} {Lj Bj : X ⥤ X'} {Lb Bb : P ⥤ X'} (ea : La ≅ Ba) (ej : Lj ≅ Bj) (eb : Lb ≅ Bb)
    (cL : La ⋙ Lj ≅ Lb) (cB : Ba ⋙ Bj ≅ Bb)
    (hc : ∀ K, ej.hom.app (La.obj K) ≫ Bj.map (ea.hom.app K) ≫ cB.hom.app K =
      cL.hom.app K ≫ eb.hom.app K) {K L : P} (τ : La.obj K ⟶ La.obj L) (τ' : Lb.obj K ⟶ Lb.obj L)
    (hτ : Lj.map τ ≫ cL.hom.app L = cL.hom.app K ≫ τ') :
    cB.inv.app K ≫ Bj.map (ea.inv.app K ≫ τ ≫ ea.hom.app L) ≫ cB.hom.app L =
      eb.inv.app K ≫ τ' ≫ eb.hom.app L := by
  have h1 : cL.hom.app K ≫ eb.hom.app K ≫ cB.inv.app K =
      ej.hom.app (La.obj K) ≫ Bj.map (ea.hom.app K) := by
    rw [← reassoc_of% (hc K), Iso.hom_inv_id_app]
    simp
  apply (cancel_epi (eb.hom.app K)).mp
  apply (cancel_epi (cL.hom.app K)).mp
  rw [reassoc_of% h1, Iso.hom_inv_id_app_assoc, ← reassoc_of% hτ, ← hc L, ← Bj.map_comp_assoc,
    Iso.hom_inv_id_app_assoc, Bj.map_comp_assoc, ej.hom.naturality_assoc]

/-- A map whose image under a functor is known has a known image under an isomorphic functor. -/
theorem map_eq_of_conj {P X : Type*} [Category* P] [Category* X] {F F' : P ⥤ X} (e : F ≅ F') {K L : P}
    (κ : K ⟶ L) (t : F.obj K ⟶ F.obj L) (h : F'.map κ = e.inv.app K ≫ t ≫ e.hom.app L) :
    F.map κ = t := by
  apply (cancel_mono (e.hom.app L)).mp
  rw [e.hom.naturality, h, e.hom_inv_id_app_assoc]

/-- Maps in the derived category of a scheme that are given on affine opens and agree on smaller affine
opens come from one map on the scheme, when the negative `Ext` groups on these opens vanish. -/
theorem exists_derivedHom_of_affine_cover {P : Scheme.{u}} (K L : DerivedCategory P.Modules)
    (G : ∀ {A : CommRingCat.{u}}, (Spec A ⟶ P) → Prop)
    (hG : ∀ {A : CommRingCat.{u}} (a : Spec A ⟶ P), G a → IsOpenImmersion a)
    (hcov : ∀ p : P, ∃ (A : CommRingCat.{u}) (a : Spec A ⟶ P) (z : Spec A), G a ∧ a z = p)
    (hres : ∀ {A A' : CommRingCat.{u}} (a : Spec A ⟶ P) (j : Spec A' ⟶ Spec A) [IsOpenImmersion j],
      G a → G (j ≫ a))
    (hExt : ∀ {A : CommRingCat.{u}} (a : Spec A ⟶ P), G a → ∀ n : ℤ, n < 0 →
      Subsingleton (ShiftedHom (L[a].obj K) (L[a].obj L) n))
    (τ : ∀ {A : CommRingCat.{u}} (a : Spec A ⟶ P), G a → (L[a].obj K ⟶ L[a].obj L))
    (hτ : ∀ {A A' : CommRingCat.{u}} (a : Spec A ⟶ P) (j : Spec A' ⟶ Spec A) [IsOpenImmersion j]
      (h : G a), L[j].map (τ a h) ≫ (Scheme.Modules.derivedPullbackComp j a).hom.app L =
        (Scheme.Modules.derivedPullbackComp j a).hom.app K ≫ τ (j ≫ a) (hres a j h)) :
    ∃ κ : K ⟶ L, ∀ {A : CommRingCat.{u}} (a : Spec A ⟶ P) (h : G a), L[a].map κ = τ a h := by
  obtain ⟨κ, hκ⟩ := exists_derivedHom_of_affine_cover_ringedSpace K L G hG hcov hres
    (fun a h n hn => Stacks.DerivedGlueing.subsingleton_shiftedHom_of_iso
      ((schemeDerivedPullbackIsoRingedSpace a).symm.app K)
      ((schemeDerivedPullbackIsoRingedSpace a).symm.app L) n (hExt a h n hn))
    (fun a h => (schemeDerivedPullbackIsoRingedSpace a).inv.app K ≫ τ a h ≫
      (schemeDerivedPullbackIsoRingedSpace a).hom.app L)
    (fun a j _ h => (schemeFactorHom_eq j a (j ≫ a) rfl K L _).trans
      (transport_chase (schemeDerivedPullbackIsoRingedSpace a) (schemeDerivedPullbackIsoRingedSpace j)
        (schemeDerivedPullbackIsoRingedSpace (j ≫ a)) (Scheme.Modules.derivedPullbackComp j a)
        (Stacks.DerivedPullback.schemeFactorIso j a (j ≫ a) rfl)
        (fun K => (Category.assoc _ _ _).symm.trans
          (NatTrans.congr_app (schemeDerivedPullbackIsoRingedSpace_comp j a) K)) _ _ (hτ a j h)))
  exact ⟨κ, fun a h => map_eq_of_conj (schemeDerivedPullbackIsoRingedSpace a) κ _ (hκ a h)⟩

end HodgeAtoms
