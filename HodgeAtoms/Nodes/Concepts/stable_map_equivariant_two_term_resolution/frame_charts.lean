module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.deligne_mumford_stack
public import HodgeAtoms.Nodes.«def».stack_layer.representable_with
public import HodgeAtoms.Nodes.«def».stack_layer.holds_via_some_etale_presentation
public import HodgeAtoms.Nodes.«def».stack_layer.scheme_point
public import HodgeAtoms.Nodes.«def».stack_layer.representation_projection
public import HodgeAtoms.Nodes.«def».stack_layer.points.map
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.scheme_stack_map_representable_etale
import HodgeAtoms.Nodes.«def».stack_layer.scheme_point.api.schemePoint_map
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.hom_eq
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.represented_common_open_geometry
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map.api

public import HodgeAtoms.Nodes.def.stack_layer.smooth_atlas
import HodgeAtoms.Nodes.def.stack_layer.representation_source_projection
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.gw_nodal_grr.stack_finite_locally_free_of_affine_chart_sections_finite_projective
import StacksFrontier.AlgebraicGeometry.DeRham.RelativePoincareDuality.TopDifferentialEtaleSection
import HodgeAtoms.Nodes.def.stack_layer.users.relative_duality.etale_precoverage_stable_base_change.points_lift_of_presheaf_isPullback
import HodgeAtoms.Nodes.def.stack_layer.smooth_atlas.atlas_pullback_smooth_surj

public noncomputable section

open CategoryTheory Opposite Limits AlgebraicGeometry
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms

universe u

set_option backward.isDefEq.respectTransparency false in
/-- Every smooth atlas of a Deligne–Mumford stack admits lifts, up to isomorphism, on a jointly surjective family of affine étale charts. -/
theorem frameSplitEtaleCharts {X : StackInGroupoids.{u}} (hX : IsDeligneMumford X)
    (q : SmoothAtlas X.toSchPseudofunctor) :
    ∃ (J : Type u) (V : J → Scheme.{u})
      (v : ∀ j, StackInGroupoids.Hom (schemeStack (V j)) X),
      (∀ j, IsAffine (V j)) ∧
      (∀ j, IsRepresentableWith (HoldsViaSome @Etale) (v j)) ∧
      (∀ j, ∃ s : V j ⟶ q.U, Nonempty
        (((q.map.app ⟨op (V j)⟩).toFunctor.obj (ULift.up (Discrete.mk s))) ≅
         (((v j).app ⟨op (V j)⟩).toFunctor.obj (ULift.up (Discrete.mk (𝟙 (V j))))))) ∧
      ∀ (T : Scheme.{u}) (t : StackInGroupoids.Hom (schemeStack T) X) (x : T),
        ∃ j, ∃ sp : SpaceRep (v j) t, ∃ y : Points sp.space,
          Points.map sp.toBase y = schemePoint T x := by
  classical
  obtain ⟨U, p, hpEt, hpSurj⟩ := hX.exists_etale_atlas
  obtain ⟨R, ρ, hs, ht⟩ := SmoothAtlas.atlasPullback_smooth_surj_etale_presentation X q p
  let f := yoneda.preimage (ρ.a ≫ R.toBase)
  haveI : Smooth f := hs
  choose B e he σ hσ hcov using fun z : U =>
    Stacks.AlgebraicGeometry.exists_affine_etale_section_of_smooth f z (ht.surj z)
  have huEt : ∀ z : U, IsRepresentableWith (HoldsViaSome @Etale)
      ((HodgeAtoms.schemeStackMap (e z)).vcomp p) := by
    intro z
    rw [HodgeAtoms.schemeStackMap_def]
    exact isRepresentableWith_etale_ofPresheafHom_vcomp (e z) p hpEt
  refine ⟨U, fun z => Spec (B z), fun z => (HodgeAtoms.schemeStackMap (e z)).vcomp p,
    fun z => inferInstance, huEt, ?_, ?_⟩
  · intro z
    let A := Spec (B z)
    let c := (R.equiv (op A)).obj
      (show ULift.{u + 1} (Discrete (R.space.obj (op A))) from
        ⟨⟨ρ.a.app (op A) (σ z)⟩⟩)
    refine ⟨pt (yoneda.obj q.U) c.fst, ⟨c.iso ≪≫ eqToIso ?_⟩⟩
    apply congrArg (p.app ⟨op A⟩).toFunctor.obj
    apply pt_injective (P := yoneda.obj U)
    change (ρ.a ≫ R.toBase).app (op A) (σ z) = 𝟙 A ≫ e z
    rw [Category.id_comp, ← hσ z]
    exact ConcreteCategory.congr_hom (NatTrans.congr_app
      (yoneda.map_preimage (ρ.a ≫ R.toBase)).symm (op A)) (σ z)
  intro T t x
  obtain ⟨Rp, hRp⟩ := hpSurj.2.2 T t
  obtain ⟨π, hπsurj⟩ := hRp
  let w : π.U ⟶ T := yoneda.preimage (π.a ≫ Rp.toBase)
  have hw : Surjective w := hπsurj
  obtain ⟨w₀, hw₀⟩ := hw.surj x
  let yR : Points Rp.space := Points.map π.a (schemePoint π.U w₀)
  have hyR : Points.map Rp.toBase yR = schemePoint T x := by
    calc Points.map Rp.toBase yR
        = Points.map (π.a ≫ Rp.toBase) (schemePoint π.U w₀) :=
          (pointsMap_comp π.a Rp.toBase _).symm
      _ = Points.map (yoneda.map w) (schemePoint π.U w₀) := by
          rw [yoneda.map_preimage]
      _ = schemePoint T (w w₀) := schemePoint_map w w₀
      _ = schemePoint T x := by rw [hw₀]
  obtain ⟨z, hz⟩ := exists_schemePoint_eq U (Points.map Rp.toSource yR)
  obtain ⟨a, ha⟩ := hcov z
  have hh : Points.map Rp.toSource yR = Points.map (yoneda.map (e z)) (schemePoint _ a) := by
    rw [schemePoint_map, ha, hz]
  obtain ⟨y, hy⟩ := points_lift_of_presheaf_isPullback
    (IsPullback.of_hasPullback Rp.toSource (yoneda.map (e z))) _ _ hh
  obtain ⟨a₀, ha₀⟩ := Points.exists_rep y
  let l := pullback.fst Rp.toSource (yoneda.map (e z))
  let r := pullback.snd Rp.toSource (yoneda.map (e z))
  let b := l.app (op a₀.S) a₀.x
  let gV := r.app (op a₀.S) a₀.x
  let cRp := (Rp.equiv (op a₀.S)).obj
    (show ULift.{u + 1} (Discrete (Rp.space.obj (op a₀.S))) from ⟨⟨b⟩⟩)
  have hgV : gV ≫ e z = pt (yoneda.obj U) cRp.fst :=
    ConcreteCategory.congr_hom (NatTrans.congr_app
      (pullback.condition (f := Rp.toSource) (g := yoneda.map (e z))).symm (op a₀.S)) a₀.x
  obtain ⟨Rc, _hRc⟩ := (huEt z).2.2 T t
  refine ⟨z, Rc, ?_⟩
  haveI := Rc.isEquivalence (op a₀.S)
  let fstObj : (schemeStack (Spec (B z))).toSchPseudofunctor.obj ⟨op a₀.S⟩ :=
    ULift.up (Discrete.mk gV)
  have hfst : ((HodgeAtoms.schemeStackMap (e z)).app ⟨op a₀.S⟩).toFunctor.obj
        fstObj =
      cRp.fst := by
    apply pt_injective (P := yoneda.obj U)
    show pt (yoneda.obj U)
      (((HodgeAtoms.schemeStackMap (e z)).app ⟨op a₀.S⟩).toFunctor.obj
      (ULift.up (Discrete.mk gV))) = pt (yoneda.obj U) cRp.fst
    exact hgV
  let catObj : CategoricalPullback
      (((HodgeAtoms.schemeStackMap (e z)).vcomp p).app ⟨op a₀.S⟩).toFunctor
      (t.app ⟨op a₀.S⟩).toFunctor :=
    ⟨fstObj, cRp.snd,
      eqToIso (congrArg (p.app ⟨op a₀.S⟩).toFunctor.obj hfst) ≪≫ cRp.iso⟩
  refine ⟨Points.mk ⟨a₀.S, a₀.isSpecOfField,
    pt Rc.space ((Rc.equiv (op a₀.S)).objPreimage catObj)⟩, ?_⟩
  have h1 : Rc.toBase.app (op a₀.S)
        (pt Rc.space ((Rc.equiv (op a₀.S)).objPreimage catObj))
      = pt (yoneda.obj T) cRp.snd := by
    have hSnd : pt (yoneda.obj T)
          ((Rc.equiv (op a₀.S)).obj ((Rc.equiv (op a₀.S)).objPreimage catObj)).snd
        = pt (yoneda.obj T) catObj.snd :=
      hom_eq (yoneda.obj T) (((Rc.equiv (op a₀.S)).objObjPreimageIso catObj).hom.snd)
    have hEq1 : Rc.toBase.app (op a₀.S)
          (pt Rc.space ((Rc.equiv (op a₀.S)).objPreimage catObj))
        = pt (yoneda.obj T)
          ((Rc.equiv (op a₀.S)).obj ((Rc.equiv (op a₀.S)).objPreimage catObj)).snd := rfl
    exact hEq1.trans hSnd
  have h2 : Rp.toBase.app (op a₀.S) b = pt (yoneda.obj T) cRp.snd := rfl
  rw [Points.map_mk, ← hyR, ← hy, ← ha₀, Points.map_mk, Points.map_mk, h1]
  exact congrArg (fun k => Points.mk ⟨a₀.S, a₀.isSpecOfField, k⟩) h2.symm

end HodgeAtoms
