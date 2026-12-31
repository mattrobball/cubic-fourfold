module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.representable_with
public import HodgeAtoms.Nodes.«def».stack_layer.holds_via_some_etale_presentation
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.algebraic_stack_local_on_base.space_rep_etale_descent
import HodgeAtoms.Nodes.«def».stack_layer.users.chow_quotient.normalization_from_coarse_affine_source_descent_cover_finite.space_rep_of_atlas.comp_scheme_map
import HodgeAtoms.Nodes.«def».stack_layer.users.chow_quotient.normalization_from_coarse_affine_source_descent_cover_finite.space_rep_of_atlas.unique
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.space_rep_of_modification
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.point_trans_modification_of_hom
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.pointTrans_schemeStackMap_modification
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.qcqs_algebraic_space_agreement
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.homOfEq
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.hom_eq
import HodgeAtoms.Nodes.«def».stack_layer.scheme_point.api.schemePoint_map
import HodgeAtoms.Nodes.«def».stack_layer.representation_projection.toBase_app
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points_public.objOf
import Mathlib.AlgebraicGeometry.Morphisms.Etale
import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.Cat

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Opposite Limits
open TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- A morphism of stacks `ν : S ⟶ W` whose base change along one representable étale surjective
`p : h_U ⟶ W` is represented by an algebraic space has an algebraic-space representation over
every scheme test `t : h_T ⟶ W` (Stacks Project, Tag 04ZP, descent of algebraic spaces along an
étale covering, Tag 04SK). -/
@[blueprint "def.stack_layer.users.chow_quotient.normalization_from_coarse_affine_source_descent_cover_finite.space_rep_of_atlas"]
theorem nonempty_spaceRep_of_etale_atlas {S W : StackInGroupoids.{u}}
    (ν : StackInGroupoids.Hom S W) {U : Scheme.{u}}
    (p : StackInGroupoids.Hom (schemeStack U) W)
    (hpEt : IsRepresentableWith (HoldsViaSome @Etale) p)
    (hpSurj : IsRepresentableWith (HoldsViaSome @Surjective) p)
    (R : SpaceRep ν p) (T : Scheme.{u}) (t : StackInGroupoids.Hom (schemeStack T) W) :
    Nonempty (SpaceRep ν t) := by
  classical
  obtain ⟨Rt, π, hEt_g⟩ := hpEt.2.2 T t
  obtain ⟨R2, π2, hSurj_g2⟩ := hpSurj.2.2 T t
  let g : π.U ⟶ T := yoneda.preimage (π.a ≫ Rt.toBase)
  have hg_etale : Etale g := hEt_g
  let g2 : π2.U ⟶ T := yoneda.preimage (π2.a ≫ R2.toBase)
  have hg2_surj : Surjective g2 := hSurj_g2
  obtain ⟨φ, hφ⟩ := spaceRep_space_iso Rt R2
  have hg_surj : Surjective g := by
    let r' : yoneda.obj π2.U ⟶ Rt.space := π2.a ≫ φ.inv
    have hr'_comp : r' ≫ Rt.toBase = yoneda.map g2 := by
      have hinv : φ.inv ≫ Rt.toBase = R2.toBase := by
        calc φ.inv ≫ Rt.toBase = φ.inv ≫ (φ.hom ≫ R2.toBase) := by rw [hφ]
          _ = R2.toBase := by rw [← Category.assoc, Iso.inv_hom_id, Category.id_comp]
      calc r' ≫ Rt.toBase = π2.a ≫ (φ.inv ≫ Rt.toBase) := Category.assoc _ _ _
        _ = π2.a ≫ R2.toBase := by rw [hinv]
        _ = yoneda.map g2 := (yoneda.map_preimage _).symm
    let hr := π.isEtaleAtlas.relativelyRepresentable
    have hs_surj : Surjective (hr.snd r') := π.isEtaleAtlas.surjective_snd r'
    let fstHom : hr.pullback r' ⟶ π.U := yoneda.preimage (hr.fst r')
    have hcomm : fstHom ≫ g = hr.snd r' ≫ g2 := by
      apply yoneda.map_injective
      rw [Functor.map_comp, Functor.map_comp, yoneda.map_preimage, yoneda.map_preimage,
        ← Category.assoc, hr.w r', Category.assoc, hr'_comp]
    constructor
    intro z
    obtain ⟨w2, hw2⟩ := hg2_surj.surj z
    obtain ⟨q, hq⟩ := hs_surj.surj w2
    refine ⟨fstHom q, ?_⟩
    have hq' : g (fstHom q) = g2 w2 := by
      have hcc := congrArg (fun (f : hr.pullback r' ⟶ T) => f q) hcomm
      simpa [Scheme.Hom.comp_apply, hq] using hcc
    exact hq'.trans hw2
  have hRepEt : IsRepresentableWith (HoldsViaSome @Etale) (HodgeAtoms.schemeStackMap g) := by
    haveI : Etale g := hg_etale
    have hgpd : ∀ W' : Scheme.{u}, IsGroupoidValued (schemeStack W').toSchPseudofunctor :=
      fun W' T' => isGroupoid (yoneda.obj W') T'
    refine ⟨hgpd π.U, hgpd T, fun T' t' => ?_⟩
    let g' : T' ⟶ T := yoneda.preimage (homOfStrongTrans t')
    have hg' : yoneda.map g' = homOfStrongTrans t' := yoneda.map_preimage _
    have hr_hom : homOfStrongTrans (HodgeAtoms.schemeStackMap g) = yoneda.map g := by
      ext b x
      rfl
    have hp : IsPullback (yoneda.map (Limits.pullback.fst g g'))
        (yoneda.map (Limits.pullback.snd g g'))
        (homOfStrongTrans (HodgeAtoms.schemeStackMap g)) (homOfStrongTrans t') := by
      rw [hr_hom, ← hg']
      exact (IsPullback.of_hasPullback g g').map yoneda
    obtain ⟨Rg, he, htoBase⟩ := exists_spaceRep_toBase_eq
      (X := AlgSpace.ofScheme.obj π.U) (Y := AlgSpace.ofScheme.obj T)
      (m := HodgeAtoms.schemeStackMap g) (t := t')
      (IsAlgebraicSpace.yoneda_obj (Limits.pullback g g')) hp
    let e : yoneda.obj (Limits.pullback g g') ≅ Rg.space := (eqToIso he).symm
    let ρ : EtalePresentation Rg.space :=
      ⟨Limits.pullback g g', e.hom, (EtaleAtlas.of_isIso (𝟙 _)).comp_iso e⟩
    refine ⟨Rg, ρ, ?_⟩
    have hcomp : ρ.a ≫ Rg.toBase = yoneda.map (Limits.pullback.snd g g') := by
      rw [htoBase]
      simp [ρ, e]
    change Etale (yoneda.preimage (ρ.a ≫ Rg.toBase))
    rw [hcomp, yoneda.preimage_map]
    infer_instance
  have hlocal : ∀ _i : PUnit.{u + 1},
      Nonempty (SpaceRep ν ((HodgeAtoms.schemeStackMap g).vcomp t)) := by
    intro _
    let x0 : Rt.space.obj (op π.U) := π.a.app (op π.U) (𝟙 π.U)
    let c0 := Rt.objOf x0
    let h : π.U ⟶ U := pt (yoneda.obj U) c0.fst
    have hc0fst : c0.fst = ULift.up (Discrete.mk h) := pt_injective rfl
    have hE : ∀ {S' : Scheme.{u}} {b : Scheme.{u}ᵒᵖ}
        (M : ((schemeStack S').toSchPseudofunctor.obj ⟨b⟩)),
        Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj S') b M =
          pt (yoneda.obj S') M :=
      fun M => rfl
    have hc0snd_pt : pt (yoneda.obj T) c0.snd = g := by
      have hpre : yoneda.map g = π.a ≫ Rt.toBase := yoneda.map_preimage _
      have happ := congrArg (fun (φa : yoneda.obj π.U ⟶ yoneda.obj T) =>
        φa.app (op π.U) (𝟙 π.U)) hpre
      simpa [SpaceRep.toBase, hE, c0, SpaceRep.objOf, x0] using happ.symm
    have hc0snd : c0.snd = ULift.up (Discrete.mk g) := pt_injective hc0snd_pt
    obtain ⟨Rc, -, -⟩ := spaceRep_comp_schemeStackMap ν p R h
    obtain ⟨mA⟩ := pointTrans_schemeStackMap_modification U π.U h p
    obtain ⟨mB⟩ := pointTrans_schemeStackMap_modification T π.U g t
    rw [← hc0fst] at mA
    rw [← hc0snd] at mB
    obtain ⟨mC⟩ := exists_pointTrans_modification W.toSchPseudofunctor π.U c0.iso.hom
    have mod_symm : ∀ {η₁ η₂ :
        (schemeStack π.U).toSchPseudofunctor.StrongTrans W.toSchPseudofunctor},
        Nonempty (Pseudofunctor.StrongTrans.Modification η₁ η₂) →
        Nonempty (Pseudofunctor.StrongTrans.Modification η₂ η₁) := by
      intro η₁ η₂ hh
      obtain ⟨Γ⟩ := hh
      haveI hIso : ∀ a, IsIso (Γ.app a) := fun a => by
        let _ : IsGroupoid (W.toSchPseudofunctor.obj a) := W.isGroupoid a.as.unop
        exact Cat.Hom₂.isIso_of_isIso_app (Γ.app a)
      refine ⟨{
        app := fun a => inv (Γ.app a)
        naturality := fun {a b} f => by
          have _ := hIso a
          have _ := hIso b
          apply (cancel_epi ((schemeStack π.U).toSchPseudofunctor.map f ◁ Γ.app b)).1
          apply (cancel_mono (Γ.app a ▷ W.toSchPseudofunctor.map f)).1
          simp only [Category.assoc]
          rw [← Bicategory.whiskerLeft_comp_assoc, IsIso.hom_inv_id,
            Bicategory.whiskerLeft_id, Category.id_comp, ← Bicategory.comp_whiskerRight,
            IsIso.inv_hom_id, Bicategory.id_whiskerRight, Category.comp_id]
          exact (Γ.naturality f).symm }⟩
    obtain ⟨mBinv⟩ := mod_symm ⟨mB⟩
    obtain ⟨mCinv⟩ := mod_symm ⟨mC⟩
    let m := (mBinv.vcomp mCinv).vcomp mA
    obtain ⟨R', -⟩ := spaceRep_of_modification (fun T' => W.isGroupoid T') m Rc
    exact ⟨R'⟩
  have hq_joint : ∀ x : T, ∃ (_i : PUnit.{u + 1})
      (Rq : SpaceRep (HodgeAtoms.schemeStackMap g) (Pseudofunctor.StrongTrans.id _))
      (y : Points Rq.space), Points.map Rq.toBase y = schemePoint T x := by
    intro x
    obtain ⟨v, hv⟩ := hg_surj.surj x
    have hr_hom : homOfStrongTrans (HodgeAtoms.schemeStackMap g) = yoneda.map g := by
      ext b z
      rfl
    have hid_hom : homOfStrongTrans
        (Pseudofunctor.StrongTrans.id (schemeStack T).toSchPseudofunctor) =
        yoneda.map (𝟙 T) := by
      rw [yoneda.map_id]
      ext b z
      rfl
    have hpull : IsPullback (yoneda.map (Limits.pullback.fst g (𝟙 T)))
        (yoneda.map (Limits.pullback.snd g (𝟙 T)))
        (homOfStrongTrans (HodgeAtoms.schemeStackMap g))
        (homOfStrongTrans
          (Pseudofunctor.StrongTrans.id (schemeStack T).toSchPseudofunctor)) := by
      rw [hr_hom, hid_hom]
      exact (IsPullback.of_hasPullback g (𝟙 T)).map yoneda
    obtain ⟨Rq, he, htoBase⟩ := exists_spaceRep_toBase_eq
      (X := AlgSpace.ofScheme.obj π.U) (Y := AlgSpace.ofScheme.obj T)
      (m := HodgeAtoms.schemeStackMap g)
      (t := Pseudofunctor.StrongTrans.id (schemeStack T).toSchPseudofunctor)
      (IsAlgebraicSpace.yoneda_obj (Limits.pullback g (𝟙 T))) hpull
    refine ⟨PUnit.unit, Rq, ?_⟩
    let w :=
      (Limits.pullback.lift (𝟙 π.U) g (by simp) : π.U ⟶ Limits.pullback g (𝟙 T)) v
    have hw_snd : Limits.pullback.snd g (𝟙 T) w = x := by
      have hh : (Limits.pullback.lift (𝟙 π.U) g (by simp) :
          π.U ⟶ Limits.pullback g (𝟙 T)) ≫ Limits.pullback.snd g (𝟙 T) = g := by simp
      have happ := congrArg (fun f : π.U ⟶ T => f v) hh
      simp only [Scheme.Hom.comp_apply] at happ
      exact happ.trans hv
    let y : Points Rq.space :=
      Points.map (eqToIso he).inv (schemePoint (Limits.pullback g (𝟙 T)) w)
    refine ⟨y, ?_⟩
    rw [← pointsMap_comp]
    have hcomp : (eqToIso he).inv ≫ Rq.toBase =
        yoneda.map (Limits.pullback.snd g (𝟙 T)) := by
      rw [htoBase]
      simp
    have hmap := congrArg
      (fun φa => Points.map φa (schemePoint (Limits.pullback g (𝟙 T)) w)) hcomp
    exact hmap.trans (by rw [schemePoint_map, hw_snd])
  exact spaceRep_descends_etale_local ν t (fun _ => π.U)
    (fun _ => HodgeAtoms.schemeStackMap g) (fun _ => hRepEt) hq_joint hlocal

end HodgeAtoms.Stack
