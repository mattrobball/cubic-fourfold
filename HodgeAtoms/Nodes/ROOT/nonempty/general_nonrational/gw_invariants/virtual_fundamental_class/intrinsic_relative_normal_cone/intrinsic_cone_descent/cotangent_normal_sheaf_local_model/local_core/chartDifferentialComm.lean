module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.conormalSquareCommutesDegreeZero
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.chartDifferentialFixed
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.local_cone_closed_substack_chart_data.cone_translation

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_cotangent_model


public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.push.square
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.push.reduce
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.normal_sheaf_chart_transitions

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.coefficient
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.ambient_map_difference_homotopy.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.smooth_ambient_cone_geometry.conormal_square_commutes
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.conormal_differential_choose_law

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.coefficient.arrow
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.coefficient.api

public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite Limits MonoidalCategory Bicategory
open TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open TauCeti.SheafOfModules (ringCatSheaf)
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open Pseudofunctor.CoGrothendieck (mapCompIso map)
open scoped Pseudofunctor.StrongTrans MonObj CartesianMonoidalCategory

namespace HodgeAtoms.Stack
namespace CotangentLocal
universe u

set_option quotPrecheck false in
local notation "mapComp" =>
  (fun {V W Y : Scheme.{0}} (f : V ⟶ W) (g : W ⟶ Y) =>
    (eqToIso (congrArg (HodgeAtoms.Stack.ofPresheafHom) (CategoryTheory.yoneda.map_comp f g)) ≪≫
      CategoryTheory.Pseudofunctor.ofPresheafMapComp (CategoryTheory.yoneda.map f) (CategoryTheory.yoneda.map g) :
      (show (schemeStack V).toSchPseudofunctor ⟶ (schemeStack Y).toSchPseudofunctor
        from HodgeAtoms.schemeStackMap (f ≫ g)) ≅
        HodgeAtoms.schemeStackMap f ≫ HodgeAtoms.schemeStackMap g))
attribute [local irreducible] Sheaf.modulePullback SheafOfModules.pullback structureSheafCommRing inducedEtaleRingedToposMorphism presheafToSheaf SchemeEtaleZariski.etaleZariskiRingedToposMorphism
set_option cleanup.letToHave false in
/-- Any induced cotangent transition commutes with the chart differentials,
independently of the chosen representatives of the two coefficient modules. -/
theorem chartDifferential_comm {X S : StackInGroupoids.{0}} {p : StackInGroupoids.Hom X S}
    (hS : IsAlgebraicStack S) (a : SmoothAtlas S.toSchPseudofunctor)
    (u v : RelativeConeEmbeddingChart p)
    (kc : NormalSheafChartChange p mapComp v u)
    {Hu : QuasicoherentSheaf u.U} {Hv : QuasicoherentSheaf v.U}
    (du : @Scheme.Hom.conormal _ _ u.i
      (@IsImmersion.instOfIsClosedImmersion _ _ _ u.isClosedImmersion) ⟶ Hu)
    (dv : @Scheme.Hom.conormal _ _ v.i
      (@IsImmersion.instOfIsClosedImmersion _ _ _ v.isClosedImmersion) ⟶ Hv)
    (hdu : IsChartCotangentDifferential hS a u Hu.obj du.hom)
    (hdv : IsChartCotangentDifferential hS a v Hv.obj dv.hom)
    (dG : (Scheme.Modules.pullback kc.ambient.chartMap).obj Hu.obj ⟶ Hv.obj)
    (hG : IsInducedCotangentTransition hS a u.i v.i kc.ambient.chartMap kc.ambient.ambientMap
      u.toTarget v.toTarget u.smooth v.smooth kc.ambient.overTarget kc.ambient.commutingSquare
      Hu.obj Hv.obj dG)
    :
    letI h := kc.ambient.chartMap
    let dM := @conormalSquareMap _ _ _ _ u.i v.i h kc.ambient.ambientMap
      u.isClosedImmersion v.isClosedImmersion kc.ambient.commutingSquare
    (Scheme.Modules.pullback h).map du.hom ≫ dG = dM ≫ dv.hom := by
  let h := kc.ambient.chartMap
  let b := kc.ambient.ambientMap
  let := u.isClosedImmersion
  let := v.isClosedImmersion
  let hh : Etale h := kc.ambient.chartEtale
  let hb : Smooth b := kc.ambient.ambientSmooth
  let hP (c : RelativeConeEmbeddingChart p) := algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj c.P)
  let RP (c : RelativeConeEmbeddingChart p) :=
    ringCatSheaf (structureSheafCommRing (schemeStack c.P).toSchPseudofunctor)
  let locP (c : RelativeConeEmbeddingChart p) : HasDerivedCategory.{1} (SheafOfModules.{1} (RP c)) :=
    letI := derivedSheafLocallySmall (RP c)
    MorphismProperty.hasLocalizationOfLocallySmall
      (HomologicalComplex.quasiIso _ (ComplexShape.up ℤ))
      (@DerivedCategory.Q _ _ _ (HasDerivedCategory.standard (SheafOfModules.{1} (RP c))))
  let om (c : RelativeConeEmbeddingChart p) := @smoothSchemeCotangentDegreeZero S hS c.P c.toTarget
    (hP c) c.smooth (hS.diagonal c.P c.toTarget) a (locP c)
  refine (chartDifferential_fixed hS a u Hu.obj du.hom hdu).elim fun x hxe => ?_
  have hx := hxe.1
  have ex := hxe.2
  refine (chartDifferential_fixed hS a v Hv.obj dv.hom hdv).elim fun y hye => ?_
  have hy := hye.1
  have ey := hye.2
  refine hG.induced.elim fun z hz' => ?_
  have hz := hz'.1
  refine hz'.2.elim fun eu hrest => hrest.elim fun ev hG' => ?_


  have transport : ∀ {C : Type 1} [Category.{0} C] {A B D : C} (f : A ⟶ B) (g : A ⟶ D)
      (e : B = D), (⟨B,f⟩ : Σ X : C, A ⟶ X) = ⟨D,g⟩ → f ≫ eqToHom e = g := by
    rintro C _ A B _ f g rfl h
    obtain ⟨_, h'⟩ := Sigma.mk.inj h
    rw [eq_of_heq h', eqToHom_refl, Category.comp_id]
  have e₁ := transport du.hom x eu ex
  have e₂ := transport dv.hom y ev ey
  let muComp := @RelativeDmCotangentDescent (schemeStack u.P) S (schemeStack v.P) S (hP u) (hP v) hS hS
    u.toTarget v.toTarget (schemeStackMap b) (𝟙 S.toSchPseudofunctor)
    (kc.ambient.overTarget ≪≫ (Bicategory.rightUnitor (B := SchPseudofunctor.{0}) v.toTarget).symm)
    (RelativeDmCotangentPresentation.ofSmoothAtlas (f := u.toTarget) (hP u) hS a)
    (RelativeDmCotangentPresentation.ofSmoothAtlas (f := v.toTarget) (hP v) hS a) (locP u) (locP v)
  with_reducible_and_instances
    have key := @SmoothAmbientConeGeometry.conormalSquareCommutes_of_degreeZero S hS u.P v.P u.U v.U
      u.toTarget v.toTarget u.smooth v.smooth u.i v.i h b u.isClosedImmersion v.isClosedImmersion hh hb
      kc.ambient.overTarget kc.ambient.commutingSquare a (locP u) (locP v)
      (om u).choose (om v).choose (om u).choose_spec.1 (om v).choose_spec.1
      (om u).choose_spec.2.some (om v).choose_spec.2.some x y hx hy muComp.val (Eq.refl muComp.val) z hz

  have paste : ∀ {C D : Type 1} [Category.{0} C] [Category.{0} D] (F : C ⥤ D)
      {M H H₀ : C} {N K K₀ : D} (d : M ⟶ H) (d' : N ⟶ K) (m : F.obj M ⟶ N)
      (g : F.obj H ⟶ K) (g₀ : F.obj H₀ ⟶ K₀) (x : M ⟶ H₀) (y : N ⟶ K₀)
      (e : H = H₀) (e' : K = K₀)
      (_ : d ≫ eqToHom e = x) (_ : d' ≫ eqToHom e' = y)
      (_ : g = F.map (eqToHom e) ≫ g₀ ≫ eqToHom e'.symm)
      (_ : m ≫ y = F.map x ≫ g₀), F.map d ≫ g = m ≫ d' := by
    rintro C D _ _ F M H _ N K _ d d' m g g₀ x y rfl rfl rfl rfl rfl h
    simpa using h.symm
  exact paste (Scheme.Modules.pullback h) du.hom dv.hom
    (conormalSquareMap kc.ambient.commutingSquare) dG
    (pullbackAmbientDifferential u.i v.i h b kc.ambient.commutingSquare (om u).choose (om v).choose z)
    x y eu ev e₁ e₂ hG' key
end CotangentLocal
end HodgeAtoms.Stack
