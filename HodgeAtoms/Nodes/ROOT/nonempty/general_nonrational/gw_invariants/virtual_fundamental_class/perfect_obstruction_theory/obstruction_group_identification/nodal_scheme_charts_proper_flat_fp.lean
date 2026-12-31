module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Mathlib.AlgebraicGeometry.Morphisms.FinitePresentation
public import HodgeAtoms.Nodes.«def».stack_layer.deligne_mumford_stack
public import HodgeAtoms.Nodes.«def».stack_layer.proper_stack_hom
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.hasAffineNodalSchemeCharts
import HodgeAtoms.Nodes.«def».stack_layer.proper_stack_hom.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.hasAffineNodalSchemeCharts.api
import HodgeAtoms.Nodes.«def».stack_layer.space_representation_iso_over_point
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.algebraic_stack_local_on_base.space_rep_etale_descent
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_common_refinement
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.qcqs_algebraic_space_agreement
import HodgeAtoms.Nodes.«def».stack_layer.users.chow_quotient.normalization_from_coarse_affine_source_descent_cover_finite.space_rep_of_atlas.comp_scheme_map
import HodgeAtoms.Nodes.«def».stack_layer.users.chow_quotient.normalization_from_coarse_affine_source_descent_cover_finite.space_rep_of_atlas.unique
import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map.api
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points_public.objOf
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.universal_curve_evaluations_and_forgetting.forgetful_morphism
import HodgeAtoms.Nodes.«def».stack_layer.marked_curve_families.is_stack.fppf_recognition.etale_locally.fppf_prestable_isProperHom
import HodgeAtoms.Nodes.«def».stack_layer.marked_curve_families.is_stack.fppf_recognition.etale_locally.atlas_property_of_fppf_prestable_models
import HodgeAtoms.Nodes.«def».stack_layer.scheme_point.api.schemePoint_map
import HodgeAtoms.Nodes.«def».stack_layer.points.map
import Mathlib.AlgebraicGeometry.Sites.Fpqc
import StacksFrontier.AlgebraicGeometry.Descent.FppfLocalOnBase.Smoothness
import StacksFrontier.AlgebraicGeometry.Descent.FppfLocalOnBase.Finiteness

public noncomputable section

namespace HodgeAtoms.Stack

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans

universe u

/-- A morphism of Deligne-Mumford stacks that admits affine nodal scheme charts is proper,
representable by algebraic spaces, flat, and locally of finite presentation. -/
@[blueprint "nodal_scheme_charts_proper_flat_fp"]
theorem nodalSchemeCharts_proper_flat_fp
    {X S : StackInGroupoids.{u}} (f : StackInGroupoids.Hom X S)
    (_hX : IsDeligneMumford X) (_hS : IsDeligneMumford S)
    (_hc : hasAffineNodalSchemeCharts f) :
    IsProperStack f ∧
    IsRepresentableWith (HoldsViaSome (@Flat ⊓ @LocallyOfFinitePresentation)) f := by
  classical
  -- A nodal scheme chart represents the fibre product over its own base,
  -- with the family morphism as projection to the base.
  have hchartRep : ∀ (U : NodalSchemeChart f),
      ∃ (Rc : SpaceRep f U.toBase) (e : Rc.space ≅ yoneda.obj U.curve),
        Rc.toBase = e.hom ≫ yoneda.map U.family := by
    intro U
    have hcart : IsTwoCartesian U.toCurve (HodgeAtoms.schemeStackMap U.family) f U.toBase :=
      ⟨U.cartesian.square, U.cartesian.apex_eq, U.cartesian.fst_heq, U.cartesian.snd_heq⟩
    obtain ⟨cell, hequiv⟩ := hcart.exists_lift_isEquivalence
    let eLift := TauCeti.Stack.twoFiberProduct.lift.{u + 1, u} f U.toBase U.toCurve
      (HodgeAtoms.schemeStackMap U.family) cell
    let Rc : SpaceRep f U.toBase := {
      space := yoneda.obj U.curve
      isAlgebraicSpace := TauCeti.AlgebraicGeometry.Spaces.IsAlgebraicSpace.yoneda_obj U.curve
      equiv := fun b => (eLift.app ⟨b⟩).toFunctor
      isEquivalence := hequiv
      naturality := fun u => Cat.Hom.toNatIso (eLift.naturality u.toLoc) }
    have htoBase : Rc.toBase = yoneda.map U.family := by
      ext b x
      change Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj U.base) b (Rc.objOf x).snd =
        (yoneda.map U.family).app b x
      change Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj U.base) b
          (((HodgeAtoms.schemeStackMap U.family).app ⟨b⟩).toFunctor.obj
            (ULift.up (Discrete.mk x))) = (yoneda.map U.family).app b x
      rw [HodgeAtoms.schemeStackMap_def]
      rfl
    exact ⟨Rc, Iso.refl _, by simp [htoBase]⟩
  -- The single chart base-change square over a representation `R` of `f` over `T`:
  -- the family square is a pullback of presheaves over `r`.
  have hsquare : ∀ {T : Scheme.{u}} {a : StackInGroupoids.Hom (schemeStack T) S}
      (R : SpaceRep f a) (U : NodalSchemeChart f) (r : U.base ⟶ T)
      (cell : @Iso _ Pseudofunctor.StrongTrans.homCategory
        ((HodgeAtoms.schemeStackMap r).vcomp a) U.toBase),
      ∃ α : yoneda.obj U.curve ⟶ R.space,
        IsPullback α (yoneda.map U.family) R.toBase (yoneda.map r) := by
    intro T a R U r cell
    obtain ⟨Rc0, e0, he0⟩ := hchartRep U
    obtain ⟨Rc1, e1, he1⟩ := SpaceRep.iso_congr_point
      (P := fun {Z W} (q : Z ⟶ yoneda.obj W) =>
        ∃ e : Z ≅ yoneda.obj U.curve, HEq q (e.hom ≫ yoneda.map U.family))
      cell.symm Rc0 ⟨e0, he0 ▸ HEq.rfl⟩
    have he1' : Rc1.toBase = e1.hom ≫ yoneda.map U.family := eq_of_heq he1
    obtain ⟨Rc, eRc, heRc⟩ := spaceRep_comp_schemeStackMap f a R r
    obtain ⟨φ, hφ⟩ := spaceRep_space_iso Rc1 Rc
    let ψ : yoneda.obj U.curve ≅ pullback R.toBase (yoneda.map r) :=
      e1.symm ≪≫ φ ≪≫ eRc
    have hψsnd : ψ.hom ≫ pullback.snd R.toBase (yoneda.map r) = yoneda.map U.family := by
      have hstep : ψ.hom ≫ pullback.snd R.toBase (yoneda.map r) = e1.inv ≫ Rc1.toBase := by
        simp only [ψ, Iso.trans_hom, Iso.symm_hom, Category.assoc]
        rw [heRc, hφ]
      rw [hstep, he1', ← Category.assoc, Iso.inv_hom_id, Category.id_comp]
    refine ⟨ψ.hom ≫ pullback.fst R.toBase (yoneda.map r), ?_⟩
    refine IsPullback.of_iso_pullback ⟨?_⟩ ψ rfl hψsnd
    rw [Category.assoc, pullback.condition, ← Category.assoc, hψsnd]
  -- Key test: for every scheme test `a : h_T ⟶ S`, the representing algebraic space over `T`
  -- has proper projection, flat and locally finitely presented on the atlas below.
  have hkey : ∀ (T : Scheme.{u}) (a : StackInGroupoids.Hom (schemeStack T) S),
      ∃ R : SpaceRep f a, IsProperHom R.toBase ∧
        HoldsViaSome (@Flat ⊓ @LocallyOfFinitePresentation) R.toBase := by
    intro T a
    have hc' : ∀ (T : Scheme.{u}) (a : StackInGroupoids.Hom (schemeStack T) S) (x : T),
        ∃ (U : NodalSchemeChart f) (r : U.base ⟶ T),
          IsAffine U.base ∧ Etale r ∧ (∃ y : U.base, r y = x) ∧
          Nonempty (@Iso _ Pseudofunctor.StrongTrans.homCategory
            ((HodgeAtoms.schemeStackMap r).vcomp a) U.toBase) :=
      (hasAffineNodalSchemeCharts_iff f).mp _hc
    choose U r _hUaff hrEtale hpoint hcell using fun x : T => hc' T a x
    have hcellIso : ∀ x, @Iso _ Pseudofunctor.StrongTrans.homCategory
        ((HodgeAtoms.schemeStackMap (r x)).vcomp a) (U x).toBase :=
      fun x => Classical.choice (hcell x)
    have hlocal : ∀ x, Nonempty (SpaceRep f ((HodgeAtoms.schemeStackMap (r x)).vcomp a)) := by
      intro x
      obtain ⟨Rc0, -, -⟩ := hchartRep (U x)
      obtain ⟨Rc1, -⟩ := SpaceRep.iso_congr_point (P := fun {_ _} _ => True)
        (hcellIso x).symm Rc0 trivial
      exact ⟨Rc1⟩
    have hq_etale : ∀ x, IsRepresentableWith (HoldsViaSome @Etale)
        (HodgeAtoms.schemeStackMap (r x)) := fun x =>
      schemeMap_isRepresentableWith (r x) (hrEtale x)
    have hq_joint : ∀ (x : T), ∃ (i : T)
        (Rq : SpaceRep (HodgeAtoms.schemeStackMap (r i)) (Pseudofunctor.StrongTrans.id _))
        (y : Points Rq.space), Points.map Rq.toBase y = schemePoint T x := by
      intro x
      obtain ⟨v, hv⟩ := hpoint x
      have hr_hom : homOfStrongTrans (HodgeAtoms.schemeStackMap (r x)) = yoneda.map (r x) := by
        ext b z
        rfl
      have hid_hom : homOfStrongTrans
          (Pseudofunctor.StrongTrans.id (schemeStack T).toSchPseudofunctor) =
          yoneda.map (𝟙 T) := by
        rw [yoneda.map_id]
        ext b z
        rfl
      have hpull : IsPullback (yoneda.map (pullback.fst (r x) (𝟙 T)))
          (yoneda.map (pullback.snd (r x) (𝟙 T)))
          (homOfStrongTrans (HodgeAtoms.schemeStackMap (r x)))
          (homOfStrongTrans
            (Pseudofunctor.StrongTrans.id (schemeStack T).toSchPseudofunctor)) := by
        rw [hr_hom, hid_hom]
        exact (IsPullback.of_hasPullback (r x) (𝟙 T)).map yoneda
      obtain ⟨Rq, he, htoBase⟩ := exists_spaceRep_toBase_eq
        (X := AlgSpace.ofScheme.obj (U x).base) (Y := AlgSpace.ofScheme.obj T)
        (m := HodgeAtoms.schemeStackMap (r x))
        (t := Pseudofunctor.StrongTrans.id (schemeStack T).toSchPseudofunctor)
        (IsAlgebraicSpace.yoneda_obj (pullback (r x) (𝟙 T))) hpull
      refine ⟨x, Rq, ?_⟩
      let w := (pullback.lift (𝟙 (U x).base) (r x) (by simp) :
        (U x).base ⟶ pullback (r x) (𝟙 T)) v
      have hw_snd : pullback.snd (r x) (𝟙 T) w = x := by
        have hh : (pullback.lift (𝟙 (U x).base) (r x) (by simp) :
            (U x).base ⟶ pullback (r x) (𝟙 T)) ≫ pullback.snd (r x) (𝟙 T) = r x := by simp
        have happ := congrArg (fun (g : (U x).base ⟶ T) => g v) hh
        simp only [Scheme.Hom.comp_apply] at happ
        exact happ.trans hv
      let y : Points Rq.space :=
        Points.map (eqToIso he).inv (schemePoint (pullback (r x) (𝟙 T)) w)
      refine ⟨y, ?_⟩
      rw [← pointsMap_comp]
      have hcomp : (eqToIso he).inv ≫ Rq.toBase =
          yoneda.map (pullback.snd (r x) (𝟙 T)) := by
        rw [htoBase]
        simp
      have hmap := congrArg
        (fun φa => Points.map φa (schemePoint (pullback (r x) (𝟙 T)) w)) hcomp
      exact hmap.trans (by rw [schemePoint_map, hw_snd])
    obtain ⟨R⟩ := spaceRep_descends_etale_local f a (fun x => (U x).base)
      (fun x => HodgeAtoms.schemeStackMap (r x)) hq_etale hq_joint hlocal
    -- The chart bases form an fppf covering family of `T`.
    have hcover : Sieve.ofArrows (fun x => (U x).base) (fun x => r x) ∈
        Scheme.fppfTopology T := by
      let E : PreZeroHypercover T := ⟨T, fun x => (U x).base, fun x => r x⟩
      have hpre : Presieve.ofArrows (fun x => (U x).base) (fun x => r x) ∈
          Scheme.fppfPrecoverage T := by
        have h := (Scheme.presieve₀_mem_precoverage_iff
          (P := @Flat ⊓ @LocallyOfFinitePresentation) E).mpr ⟨fun x => by
          obtain ⟨y, hy⟩ := hpoint x
          exact ⟨x, y, hy⟩, fun x => by
          haveI := hrEtale x
          exact ⟨inferInstance, inferInstance⟩⟩
        exact h
      rw [Scheme.fppfTopology]
      exact Precoverage.generate_mem_toGrothendieck hpre
    -- The single-chart pullback squares over `R`, packaged as marked prestable models.
    choose α hα using fun x => hsquare R (U x) (r x) (hcellIso x)
    let Fmod : ∀ x, MarkedCurveFamily (U x).base 0 := fun x => by
      letI := (U x).prestable
      exact MarkedCurveFamily.ofPointed
        (PointedPrestableFamily.ofPrestableFamily (U x).family)
    have ha : ∀ x, IsPullback (α x) (Fmod x).space.hom.hom R.toBase
        (yoneda.map (r x)) := by
      intro x
      exact hα x
    have hproper : IsProperHom R.toBase :=
      fppf_prestable_isProperHom r hcover R.space R.isAlgebraicSpace R.toBase Fmod α ha
    obtain ⟨A, a₀, ha₀⟩ := R.isAlgebraicSpace.exists_etaleAtlas
    let ρ : A ⟶ T := yoneda.preimage (a₀ ≫ R.toBase)
    have hρ : a₀ ≫ R.toBase = yoneda.map ρ := (yoneda.map_preimage _).symm
    have hflat : Flat ρ := by
      refine atlas_property_of_fppf_prestable_models (Q := @Flat) ?_
        r hcover R.space R.toBase Fmod α ha a₀ ha₀ ρ hρ
      intro S n P Y c hc
      haveI : Etale c := hc
      haveI : PrestableFamily P.toBase := P.prestableFamily
      infer_instance
    have hlfp : LocallyOfFinitePresentation ρ := by
      refine atlas_property_of_fppf_prestable_models (Q := @LocallyOfFinitePresentation) ?_
        r hcover R.space R.toBase Fmod α ha a₀ ha₀ ρ hρ
      intro S n P Y c hc
      haveI : Etale c := hc
      haveI : PrestableFamily P.toBase := P.prestableFamily
      infer_instance
    exact ⟨R, hproper, ⟨⟨A, a₀, ha₀⟩, ⟨hflat, hlfp⟩⟩⟩
  refine ⟨?_, ?_⟩
  · rw [IsProperStack.iff_representable]
    exact ⟨X.isGroupoid, S.isGroupoid,
      fun T a => match hkey T a with | ⟨R, h1, _⟩ => ⟨R, h1⟩⟩
  · exact ⟨X.isGroupoid, S.isGroupoid,
      fun T a => match hkey T a with | ⟨R, _, h2⟩ => ⟨R, h2⟩⟩

end HodgeAtoms.Stack
