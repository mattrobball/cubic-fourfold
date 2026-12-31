module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_trace_base_change_public.sectionResidue.composePieces.defs
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.is_scheme_affine_koszul_trace.etaTranspose
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_derived_pushforward_composition_iso.api
public import HodgeAtoms.Nodes.«def».SchemeModuleDerivedPullbackComposition_public.derivedPullbackComp.api
public import Mathlib.CategoryTheory.Adjunction.Mates
public import Mathlib.AlgebraicGeometry.Modules.Sheaf

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open _root_.AlgebraicGeometry.Scheme.Modules (pullback pushforward derivedPushforwardCompIso)

namespace HodgeAtoms

universe u

attribute [local instance] HasDerivedCategory.standard

set_option quotPrecheck false in
local notation "R[" f "]" => Stacks.Duality.derivedPushforward f
set_option quotPrecheck false in
local notation "L[" f "]" =>
  @Functor.totalLeftDerived _ _ _ _ _ _
    (Functor.mapHomologicalComplex (Scheme.Modules.pullback f) (ComplexShape.up ℤ) ⋙
      DerivedCategory.Q)
    DerivedCategory.Q
    (HomologicalComplex.quasiIso _ (ComplexShape.up ℤ))
    _
    (Scheme.Modules.hasAbsoluteLeftDerivedPullback f).choose
set_option quotPrecheck false in
local notation "α[" f "]" =>
  @Functor.totalLeftDerivedCounit _ _ _ _ _ _
    (Functor.mapHomologicalComplex (Scheme.Modules.pullback f) (ComplexShape.up ℤ) ⋙
      DerivedCategory.Q)
    DerivedCategory.Q
    (HomologicalComplex.quasiIso _ (ComplexShape.up ℤ))
    _
    (Scheme.Modules.hasAbsoluteLeftDerivedPullback f).choose
set_option quotPrecheck false in
local notation "β[" f "]" => Scheme.Modules.rightDerivedPushforwardUnit f
set_option quotPrecheck false in
local notation "P[" f "]" => (pushforward f).mapHomologicalComplex (ComplexShape.up ℤ)
set_option quotPrecheck false in
local notation "c[" f "]" =>
  ((Scheme.Modules.pullbackPushforwardAdjunction f).mapHomologicalComplex
    (ComplexShape.up ℤ)).counit
set_option quotPrecheck false in
local notation "γ[" f "]" => (Scheme.Modules.derivedAdjunction f).counit

/-- The cochain-level relation between the composition of underived pullback and pushforward
comparisons and the counits of the pullback-pushforward adjunctions. -/
theorem pullback_mapHomologicalComplex_pushforwardComp_inv_comp_counit
    {X Y Z : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) (K : CochainComplex X.Modules ℤ) :
    ((pullback (f ≫ g)).mapHomologicalComplex (ComplexShape.up ℤ)).map
        ((Functor.mapHomologicalComplexCompIso (Scheme.Modules.pushforwardComp f g)
          (ComplexShape.up ℤ)).inv.app K) ≫
      (Functor.mapHomologicalComplexCompIso (Scheme.Modules.pullbackComp f g)
        (ComplexShape.up ℤ)).inv.app
        (((pushforward g).mapHomologicalComplex (ComplexShape.up ℤ)).obj
          (((pushforward f).mapHomologicalComplex (ComplexShape.up ℤ)).obj K)) ≫
      ((pullback f).mapHomologicalComplex (ComplexShape.up ℤ)).map
        (((Scheme.Modules.pullbackPushforwardAdjunction g).mapHomologicalComplex
          (ComplexShape.up ℤ)).counit.app
          (((pushforward f).mapHomologicalComplex (ComplexShape.up ℤ)).obj K)) ≫
      c[f].app K =
    c[f ≫ g].app K := by
  apply HomologicalComplex.hom_ext
  intro n
  set d := K.X n
  have hc := CategoryTheory.conjugateEquiv_counit
    ((Scheme.Modules.pullbackPushforwardAdjunction g).comp
      (Scheme.Modules.pullbackPushforwardAdjunction f))
    (Scheme.Modules.pullbackPushforwardAdjunction (f ≫ g))
    (Scheme.Modules.pullbackComp f g).inv d
  rw [Scheme.Modules.conjugateEquiv_pullbackComp_inv] at hc
  simp only [CategoryTheory.Adjunction.comp_counit_app, CategoryTheory.Functor.comp_obj] at hc
  simp only [HomologicalComplex.comp_f, Functor.mapHomologicalComplex_map_f,
    CategoryTheory.Functor.mapHomologicalComplexCompIso_inv_app_f,
    CategoryTheory.Adjunction.mapHomologicalComplex_counit_app_f,
    CategoryTheory.Functor.mapHomologicalComplex_obj_X]
  change (pullback (f ≫ g)).map ((Scheme.Modules.pushforwardComp f g).inv.app d) ≫
      (Scheme.Modules.pullbackComp f g).inv.app ((pushforward g).obj ((pushforward f).obj d)) ≫
      (pullback f).map ((Scheme.Modules.pullbackPushforwardAdjunction g).counit.app
        ((pushforward f).obj d)) ≫
      (Scheme.Modules.pullbackPushforwardAdjunction f).counit.app d =
    (Scheme.Modules.pullbackPushforwardAdjunction (f ≫ g)).counit.app d
  rw [← hc]
  rw [← Category.assoc, ← CategoryTheory.Functor.map_comp, Iso.inv_hom_id_app]
  simp

/-- The derived direct-image unit of a composite of scheme morphisms is the composite of the
two units, the composition isomorphism, and the induced map on complexes. -/
theorem rightDerivedPushforwardUnit_comp
    {X Y Z : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) (h : X ⟶ Z) (e : f ≫ g = h)
    (K : CochainComplex X.Modules ℤ) :
    (Scheme.Modules.rightDerivedPushforwardUnit h).app K =
      DerivedCategory.Q.map
          ((CategoryTheory.NatIso.mapHomologicalComplex
              (Scheme.Modules.pushforwardCongr e) (ComplexShape.up ℤ)).inv.app K ≫
            (Functor.mapHomologicalComplexCompIso (Scheme.Modules.pushforwardComp f g)
              (ComplexShape.up ℤ)).inv.app K) ≫
        (Scheme.Modules.rightDerivedPushforwardUnit g).app
          (((pushforward f).mapHomologicalComplex (ComplexShape.up ℤ)).obj K) ≫
        (Stacks.Duality.derivedPushforward g).map
          ((Scheme.Modules.rightDerivedPushforwardUnit f).app K) ≫
        (Scheme.Modules.derivedPushforwardCompIso h f g e).inv.app
          (DerivedCategory.Q.obj K) := by
  subst h
  have hpush : (CategoryTheory.NatIso.mapHomologicalComplex (Scheme.Modules.pushforwardCongr (rfl : f ≫ g = f ≫ g))
        (ComplexShape.up ℤ)).inv.app K = 𝟙 _ := by
    apply HomologicalComplex.hom_ext
    intro n
    rw [CategoryTheory.NatIso.mapHomologicalComplex_inv_app_f]
    apply Scheme.Modules.hom_ext
    intro U
    simp only [Scheme.Modules.pushforward_obj_obj]
    rw [Scheme.Modules.pushforwardCongr_inv_app_app, HomologicalComplex.id_f,
      CategoryTheory.eqToHom_op, CategoryTheory.eqToHom_refl]
    simp only [CategoryTheory.Functor.map_id]
    change 𝟙 Γ(K.X n, (TopologicalSpace.Opens.map (f ≫ g).base).obj U) =
      Scheme.Modules.Hom.app (𝟙 ((pushforward (f ≫ g)).obj (K.X n))) U
    exact (Scheme.Modules.Hom.id_app ((pushforward (f ≫ g)).obj (K.X n))).symm
  simp only [hpush, Category.id_comp]
  have hmap : ∀ {A B : DerivedCategory Z.Modules} (u : A ⟶ B),
      L[f ≫ g].map u = (Scheme.Modules.derivedPullbackComp f g).inv.app A ≫ L[f].map (L[g].map u) ≫ (Scheme.Modules.derivedPullbackComp f g).hom.app B := by
    intro A B u
    have hn := (Scheme.Modules.derivedPullbackComp f g).hom.naturality u
    calc
      L[f ≫ g].map u = ((Scheme.Modules.derivedPullbackComp f g).inv.app A ≫ (Scheme.Modules.derivedPullbackComp f g).hom.app A) ≫ L[f ≫ g].map u := by
        rw [Iso.inv_hom_id_app, Category.id_comp]
      _ = (Scheme.Modules.derivedPullbackComp f g).inv.app A ≫ ((Scheme.Modules.derivedPullbackComp f g).hom.app A ≫ L[f ≫ g].map u) := Category.assoc _ _ _
      _ = (Scheme.Modules.derivedPullbackComp f g).inv.app A ≫ ((L[g] ⋙ L[f]).map u ≫ (Scheme.Modules.derivedPullbackComp f g).hom.app B) := by
        rw [← hn]
      _ = (Scheme.Modules.derivedPullbackComp f g).inv.app A ≫ L[f].map (L[g].map u) ≫ (Scheme.Modules.derivedPullbackComp f g).hom.app B := rfl
  have h1 : L[f ≫ g].map (β[g].app ((P[f]).obj K)) =
      (Scheme.Modules.derivedPullbackComp f g).inv.app (DerivedCategory.Q.obj ((P[g]).obj ((P[f]).obj K))) ≫
        L[f].map (L[g].map (β[g].app ((P[f]).obj K))) ≫
        (Scheme.Modules.derivedPullbackComp f g).hom.app (R[g].obj (DerivedCategory.Q.obj ((P[f]).obj K))) := by
    simpa only [CategoryTheory.Functor.comp_obj] using hmap (β[g].app ((P[f]).obj K))
  have h2 : L[f ≫ g].map (R[g].map (β[f].app K)) =
      (Scheme.Modules.derivedPullbackComp f g).inv.app (R[g].obj (DerivedCategory.Q.obj ((P[f]).obj K))) ≫
        L[f].map (L[g].map (R[g].map (β[f].app K))) ≫
        (Scheme.Modules.derivedPullbackComp f g).hom.app (R[g].obj (R[f].obj (DerivedCategory.Q.obj K))) := by
    simpa only [CategoryTheory.Functor.comp_obj] using hmap (R[g].map (β[f].app K))
  have h3 := Scheme.Modules.derivedPushforwardCompIso_inv_counit f g
    (DerivedCategory.Q.obj K)
  have hγ : L[g].map (R[g].map (β[f].app K)) ≫
      γ[g].app (R[f].obj (DerivedCategory.Q.obj K)) =
    γ[g].app (DerivedCategory.Q.obj ((P[f]).obj K)) ≫ β[f].app K := by
    simpa only [CategoryTheory.Functor.comp_map, CategoryTheory.Functor.comp_obj,
      CategoryTheory.Functor.id_map] using γ[g].naturality (β[f].app K)
  have hγ2 : L[g].map (β[g].app ((P[f]).obj K) ≫ R[g].map (β[f].app K)) ≫
      γ[g].app (R[f].obj (DerivedCategory.Q.obj K)) =
    L[g].map (β[g].app ((P[f]).obj K)) ≫
      γ[g].app (DerivedCategory.Q.obj ((P[f]).obj K)) ≫ β[f].app K := by
    rw [CategoryTheory.Functor.map_comp, Category.assoc, hγ]
  have hcomp := Scheme.Modules.derivedPullbackComp_hom_app_counit f g
    ((P[g]).obj ((P[f]).obj K))
  have hcomp' :
      L[f].map (α[g].app ((P[g]).obj ((P[f]).obj K))) ≫
        α[f].app (((pullback g).mapHomologicalComplex (ComplexShape.up ℤ)).obj
          ((P[g]).obj ((P[f]).obj K))) =
      (Scheme.Modules.derivedPullbackComp f g).hom.app (DerivedCategory.Q.obj ((P[g]).obj ((P[f]).obj K))) ≫
        α[f ≫ g].app ((P[g]).obj ((P[f]).obj K)) ≫
        DerivedCategory.Q.map ((Functor.mapHomologicalComplexCompIso (Scheme.Modules.pullbackComp f g) (ComplexShape.up ℤ)).inv.app ((P[g]).obj ((P[f]).obj K))) := by
    calc
      L[f].map (α[g].app ((P[g]).obj ((P[f]).obj K))) ≫
          α[f].app (((pullback g).mapHomologicalComplex (ComplexShape.up ℤ)).obj
            ((P[g]).obj ((P[f]).obj K)))
        = (L[f].map (α[g].app ((P[g]).obj ((P[f]).obj K))) ≫
            α[f].app (((pullback g).mapHomologicalComplex (ComplexShape.up ℤ)).obj
              ((P[g]).obj ((P[f]).obj K))) ≫
            DerivedCategory.Q.map ((Functor.mapHomologicalComplexCompIso (Scheme.Modules.pullbackComp f g) (ComplexShape.up ℤ)).hom.app ((P[g]).obj ((P[f]).obj K)))) ≫
          DerivedCategory.Q.map ((Functor.mapHomologicalComplexCompIso (Scheme.Modules.pullbackComp f g) (ComplexShape.up ℤ)).inv.app ((P[g]).obj ((P[f]).obj K))) := by
            rw [Category.assoc, Category.assoc, ← CategoryTheory.Functor.map_comp,
              Iso.hom_inv_id_app]
            simp
      _ = ((Scheme.Modules.derivedPullbackComp f g).hom.app (DerivedCategory.Q.obj ((P[g]).obj ((P[f]).obj K))) ≫
            α[f ≫ g].app ((P[g]).obj ((P[f]).obj K))) ≫
          DerivedCategory.Q.map ((Functor.mapHomologicalComplexCompIso (Scheme.Modules.pullbackComp f g) (ComplexShape.up ℤ)).inv.app ((P[g]).obj ((P[f]).obj K))) := by
            rw [← hcomp]
      _ = (Scheme.Modules.derivedPullbackComp f g).hom.app (DerivedCategory.Q.obj ((P[g]).obj ((P[f]).obj K))) ≫
            α[f ≫ g].app ((P[g]).obj ((P[f]).obj K)) ≫
            DerivedCategory.Q.map ((Functor.mapHomologicalComplexCompIso (Scheme.Modules.pullbackComp f g) (ComplexShape.up ℤ)).inv.app ((P[g]).obj ((P[f]).obj K))) :=
          Category.assoc _ _ _
  have hα : L[f ≫ g].map (DerivedCategory.Q.map
        ((Functor.mapHomologicalComplexCompIso (Scheme.Modules.pushforwardComp f g)
          (ComplexShape.up ℤ)).inv.app K)) ≫
      α[f ≫ g].app ((P[g]).obj ((P[f]).obj K)) =
    α[f ≫ g].app ((P[f ≫ g]).obj K) ≫
      DerivedCategory.Q.map (((pullback (f ≫ g)).mapHomologicalComplex
        (ComplexShape.up ℤ)).map
        ((Functor.mapHomologicalComplexCompIso (Scheme.Modules.pushforwardComp f g)
          (ComplexShape.up ℤ)).inv.app K)) := by
    simpa only [CategoryTheory.Functor.comp_map, CategoryTheory.Functor.comp_obj] using
      α[f ≫ g].naturality ((Functor.mapHomologicalComplexCompIso
        (Scheme.Modules.pushforwardComp f g) (ComplexShape.up ℤ)).inv.app K)
  have hdeg := pullback_mapHomologicalComplex_pushforwardComp_inv_comp_counit f g K
  have hnat : L[f].map (DerivedCategory.Q.map (c[g].app ((P[f]).obj K))) ≫
        α[f].app ((P[f]).obj K) =
      α[f].app (((pullback g).mapHomologicalComplex (ComplexShape.up ℤ)).obj
        ((P[g]).obj ((P[f]).obj K))) ≫
        DerivedCategory.Q.map
          (((pullback f).mapHomologicalComplex (ComplexShape.up ℤ)).map
            (c[g].app ((P[f]).obj K))) := by
    simpa only [CategoryTheory.Functor.comp_map, CategoryTheory.Functor.comp_obj,
      CategoryTheory.Functor.id_obj] using α[f].naturality (c[g].app ((P[f]).obj K))
  refine (Equiv.injective ((Scheme.Modules.derivedAdjunction (f ≫ g)).homEquiv
    (DerivedCategory.Q.obj ((P[f ≫ g]).obj K)) (DerivedCategory.Q.obj K)).symm) ?_
  simp only [Adjunction.homEquiv_symm_apply]
  rw [derivedAdjunction_counit_unit (f ≫ g) K]
  symm
  simp only [CategoryTheory.Functor.map_comp, Category.assoc]
  rw [h1, h2, h3]
  simp only [Category.assoc, Iso.hom_inv_id_app_assoc]
  simp only [← CategoryTheory.Functor.map_comp_assoc]
  have hdg : L[g].map (β[g].app ((P[f]).obj K)) ≫
      γ[g].app (DerivedCategory.Q.obj ((P[f]).obj K)) ≫ β[f].app K =
    α[g].app ((P[g]).obj ((P[f]).obj K)) ≫
      DerivedCategory.Q.map (c[g].app ((P[f]).obj K)) ≫ β[f].app K := by
    rw [← Category.assoc, derivedAdjunction_counit_unit g ((P[f]).obj K), Category.assoc]
  have hmapf : L[f].map (L[g].map (β[g].app ((P[f]).obj K)) ≫
      γ[g].app (DerivedCategory.Q.obj ((P[f]).obj K)) ≫ β[f].app K) =
    L[f].map (α[g].app ((P[g]).obj ((P[f]).obj K))) ≫
      L[f].map (DerivedCategory.Q.map (c[g].app ((P[f]).obj K))) ≫
      L[f].map (β[f].app K) := by
    rw [hdg]
    simp only [CategoryTheory.Functor.map_comp]
  rw [hγ2]
  rw [hmapf]
  simp only [Category.assoc]
  rw [derivedAdjunction_counit_unit f K]
  have hnat' : L[f].map (DerivedCategory.Q.map (c[g].app ((P[f]).obj K))) ≫
        α[f].app ((P[f]).obj K) ≫ DerivedCategory.Q.map (c[f].app K) =
      α[f].app (((pullback g).mapHomologicalComplex (ComplexShape.up ℤ)).obj
          ((P[g]).obj ((P[f]).obj K))) ≫
        DerivedCategory.Q.map
          (((pullback f).mapHomologicalComplex (ComplexShape.up ℤ)).map
            (c[g].app ((P[f]).obj K))) ≫
        DerivedCategory.Q.map (c[f].app K) := by
    rw [← Category.assoc, hnat, Category.assoc]
  rw [hnat']
  rw [← CategoryTheory.Functor.map_comp]
  have hcomp'' : L[f].map (α[g].app ((P[g]).obj ((P[f]).obj K))) ≫
        α[f].app (((pullback g).mapHomologicalComplex (ComplexShape.up ℤ)).obj
          ((P[g]).obj ((P[f]).obj K))) ≫
        DerivedCategory.Q.map (((pullback f).mapHomologicalComplex (ComplexShape.up ℤ)).map
          (c[g].app ((P[f]).obj K)) ≫ c[f].app K) =
      (Scheme.Modules.derivedPullbackComp f g).hom.app
          (DerivedCategory.Q.obj ((P[g]).obj ((P[f]).obj K))) ≫
        α[f ≫ g].app ((P[g]).obj ((P[f]).obj K)) ≫
        DerivedCategory.Q.map ((Functor.mapHomologicalComplexCompIso
            (Scheme.Modules.pullbackComp f g) (ComplexShape.up ℤ)).inv.app
          ((P[g]).obj ((P[f]).obj K))) ≫
        DerivedCategory.Q.map (((pullback f).mapHomologicalComplex (ComplexShape.up ℤ)).map
          (c[g].app ((P[f]).obj K)) ≫ c[f].app K) := by
    rw [← Category.assoc, hcomp']
    simp only [Category.assoc]
  rw [hcomp'']
  simp only [Iso.inv_hom_id_app_assoc]
  rw [← CategoryTheory.Functor.map_comp]
  have hα' : L[f ≫ g].map (DerivedCategory.Q.map ((Functor.mapHomologicalComplexCompIso
        (Scheme.Modules.pushforwardComp f g) (ComplexShape.up ℤ)).inv.app K)) ≫
      α[f ≫ g].app ((P[g]).obj ((P[f]).obj K)) ≫
      DerivedCategory.Q.map ((Functor.mapHomologicalComplexCompIso
          (Scheme.Modules.pullbackComp f g) (ComplexShape.up ℤ)).inv.app
        ((P[g]).obj ((P[f]).obj K)) ≫
        ((pullback f).mapHomologicalComplex (ComplexShape.up ℤ)).map
          (c[g].app ((P[f]).obj K)) ≫ c[f].app K) =
    α[f ≫ g].app ((P[f ≫ g]).obj K) ≫
      DerivedCategory.Q.map (((pullback (f ≫ g)).mapHomologicalComplex
          (ComplexShape.up ℤ)).map ((Functor.mapHomologicalComplexCompIso
            (Scheme.Modules.pushforwardComp f g) (ComplexShape.up ℤ)).inv.app K)) ≫
      DerivedCategory.Q.map ((Functor.mapHomologicalComplexCompIso
          (Scheme.Modules.pullbackComp f g) (ComplexShape.up ℤ)).inv.app
        ((P[g]).obj ((P[f]).obj K)) ≫
        ((pullback f).mapHomologicalComplex (ComplexShape.up ℤ)).map
          (c[g].app ((P[f]).obj K)) ≫ c[f].app K) := by
    rw [← Category.assoc, hα, Category.assoc]
  rw [hα']
  rw [← CategoryTheory.Functor.map_comp]
  rw [hdeg]
end HodgeAtoms
