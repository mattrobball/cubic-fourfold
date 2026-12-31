module

public import HodgeAtoms.Nodes.«def».chow.stack_deformation_space
public import HodgeAtoms.Nodes.«def».chow.principal_cartier_chow_intersection
public import HodgeAtoms.Nodes.«def».stack_layer.separated_space_hom

import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.api
import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.atlas_cover
import HodgeAtoms.Nodes.«def».chow.stack_deformation_base_change.centre_ideal
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.etale_quotient_chart.affine_atlas
import HodgeAtoms.Nodes.«def».chow.deformation_space.affine_chart
import HodgeAtoms.Nodes.«def».stack_layer.representation_projection.toBase_app
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points.api
import HodgeAtoms.Nodes.«def».chow.eg_triple_chow_pullbacks.scheme_quotient_open_yoneda
import HodgeAtoms.Nodes.«def».stack_layer.users.chow_quotient.normalization_from_coarse_affine_source_descent_cover_finite.space_rep_of_atlas
import HodgeAtoms.Nodes.«def».stack_layer.users.chow_quotient.normalization_from_coarse_affine_source_descent_cover_finite.space_rep_of_atlas.unique
import HodgeAtoms.Nodes.«def».stack_layer.users.chow_quotient.normalization_from_coarse_affine_source_descent_cover_finite.space_rep_scheme_base_change
import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.separated_descent_cover_proper_descent_separated
import HodgeAtoms.Nodes.«def».stack_layer.space_representation_iso_over_point
import HodgeAtoms.Nodes.«def».chow.virtual_localization.stack_conormal_surjection.scheme_point_object
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.stack_div_eq_nfc_of_anchor.separated_hom_of_presheaf_is_separated
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map.api
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic

public section

open CategoryTheory Limits AlgebraicGeometry TauCeti.AlgebraicGeometry Opposite
open scoped Bicategory Pseudofunctor.StrongTrans

universe u

namespace HodgeAtoms.Stack

private theorem sepOfIso {T : Scheme.{u}} {A₁ A₂ : SchemePresheaf.{u}}
    {q₁ : A₁ ⟶ yoneda.obj T} {q₂ : A₂ ⟶ yoneda.obj T} (e : A₁ ≅ A₂)
    (he : e.hom ≫ q₂ = q₁) (h2 : IsSeparatedHom q₂) :
    IsSeparatedHom q₁ := by
  unfold IsSeparatedHom at *
  let pbIso : pullback q₁ q₁ ≅ pullback q₂ q₂ := asIso
    (pullback.map q₁ q₁ q₂ q₂ e.hom e.hom (𝟙 _) (by simpa using he.symm)
      (by simpa using he.symm))
  have hdiag : e.hom ≫ pullback.diagonal q₂ = pullback.diagonal q₁ ≫ pbIso.hom := by
    apply pullback.hom_ext <;> simp [pbIso, pullback.map]
  have : (MorphismProperty.presheaf @AlgebraicGeometry.IsClosedImmersion.{u}).RespectsIso :=
    MorphismProperty.relative_respectsIso
      (P := @AlgebraicGeometry.IsClosedImmersion.{u}) (F := CategoryTheory.yoneda)
  exact (MorphismProperty.arrow_mk_iso_iff
    (P := MorphismProperty.presheaf @AlgebraicGeometry.IsClosedImmersion.{u})
    (Arrow.isoMk e pbIso hdiag)).mpr h2

private theorem sepYoneda {V T : Scheme.{u}} (g : V ⟶ T)
    [AlgebraicGeometry.IsSeparated g] : IsSeparatedHom (yoneda.map g) := by
  apply isSeparatedHom_of_presheaf_isSeparated
  exact (CategoryTheory.MorphismProperty.relative_map_iff
    (P := @AlgebraicGeometry.IsSeparated.{u}) (F := yoneda)).2 ‹_›

private theorem spOfCart {D Z : StackInGroupoids.{u}} {T V : Scheme.{u}}
    (f : StackInGroupoids.Hom D Z) (t : StackInGroupoids.Hom (schemeStack T) Z)
    (a : StackInGroupoids.Hom (schemeStack V) D) (g : V ⟶ T)
    (ha : IsTwoCartesian a (schemeStackMap g) f t) :
    ∃ (R : SpaceRep f t) (e : R.space ≅ yoneda.obj V),
      e.hom ≫ yoneda.map g = R.toBase := by
  obtain ⟨cell, hcell⟩ := ha.exists_lift_isEquivalence
  let L := TauCeti.Stack.twoFiberProduct.lift.{u + 1, u}
    f t a (schemeStackMap g) cell
  let R : SpaceRep f t :=
    { space := yoneda.obj V
      isAlgebraicSpace := TauCeti.AlgebraicGeometry.Spaces.IsAlgebraicSpace.yoneda_obj V
      equiv := fun b => (L.app ⟨b⟩).toFunctor
      isEquivalence := fun b => hcell b
      naturality := fun {b b'} u =>
        CategoryTheory.Cat.Hom.toNatIso (L.naturality u.toLoc) }
  let e : R.space ≅ yoneda.obj V := Iso.refl (yoneda.obj V)
  have hbase : ∀ (b : Scheme.{u}ᵒᵖ) (x : R.space.obj b),
      R.toBase.app b x = (yoneda.map g).app b (e.hom.app b x) := by
    intro b x
    rw [show (R.toBase.app b) x = Pseudofunctor.ofPresheaf.objEquiv
      (P := yoneda.obj T) b (R.objOf x).snd from SpaceRep.toBase_app R b x]
    let k : (schemeStack V).toSchPseudofunctor.obj ⟨b⟩ :=
      show ULift.{u + 1} (Discrete ((yoneda.obj V).obj b)) from ⟨⟨e.hom.app b x⟩⟩
    have hsnd : (((L.app ⟨b⟩).toFunctor.obj k)).snd =
        ((schemeStackMap g).app ⟨b⟩).toFunctor.obj k := by
      change ((TauCeti.Stack.twoFiberProduct.liftApp.{u + 1, u}
        f t a (schemeStackMap g) cell ⟨b⟩).obj k).snd = _
      exact TauCeti.Stack.twoFiberProduct.liftApp_obj_snd.{u + 1, u}
        f t a (schemeStackMap g) cell ⟨b⟩ k
    have hx : (show ULift.{u + 1} (Discrete (R.space.obj b)) from ⟨⟨x⟩⟩) = k := rfl
    rw [SpaceRep.objOf_eq]
    change Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj T) b
      (((R.equiv b).obj (show ULift.{u + 1} (Discrete (R.space.obj b)) from ⟨⟨x⟩⟩)).snd) = _
    rw [hx, hsnd]
    rw [schemeStackMap_def]
    exact Pseudofunctor.ofPresheaf.objEquiv_ofPresheafMap_app_toFunctor_obj
      (P := yoneda.obj V) (Q := yoneda.obj T) (yoneda.map g) k
  refine ⟨R, e, ?_⟩
  ext b x
  exact (hbase b x).symm

private theorem defAffine {X : Scheme.{u}} [IsAffine X] (I : X.IdealSheafData) :
    IsAffineHom ((Scheme.IdealSheafData.deformationSpace I).hom ≫
      (𝔸(PUnit.{u + 1}; X) ↘ X)) := by
  let U : X.affineOpens := ⟨⊤, isAffineOpen_top X⟩
  haveI : IsIso U.2.fromSpec := by
    rw [IsAffineOpen.fromSpec_top]
    infer_instance
  obtain ⟨c, hc, -⟩ := Scheme.IdealSheafData.exists_deformationSpace_chart I U
  haveI : IsIso c := hc.isIso_fst_of_isIso
  have hgc : (Scheme.IdealSheafData.deformationSpace I).hom ≫
      (𝔸(PUnit.{u + 1}; X) ↘ X) =
      inv c ≫ Spec.map (CommRingCat.ofHom (algebraMap Γ(X, ⊤)
        (I.ideal U).extendedReesAlgebra)) ≫ U.2.fromSpec :=
    (IsIso.eq_inv_comp c).mpr hc.w
  rw [hgc]
  infer_instance

private theorem strongIsoLocal {B : Scheme.{u}} {Z : SchPseudofunctor.{u}}
    (f g : (schemeStack B).toSchPseudofunctor ⟶ Z)
    (hα : Nonempty ((f.app ⟨op B⟩).toFunctor.obj ⟨⟨𝟙 B⟩⟩ ≅
      (g.app ⟨op B⟩).toFunctor.obj ⟨⟨𝟙 B⟩⟩)) :
    Nonempty (f ≅ g) := by
  obtain ⟨α⟩ := hα
  refine ⟨strongTrans_iso_of_discrete
    (P := (schemeStack B).toSchPseudofunctor) (Z := Z)
    ⟨⟨𝟙 B⟩⟩ (fun U a => a.down.as) ?_ ?_ ?_ ?_ f g α⟩
  · intro U a
    cases a with | up a => cases a with | mk a => rfl
  · intro U V u a
    cases a with | up a => cases a with | mk a => rfl
  · intro U a b φ
    exact ULift.ext (Discrete.ext (CategoryTheory.Pseudofunctor.ofPresheaf.eq_of_hom φ))
  · intro U a b
    constructor
    intro f g
    have hss : a = b := ULift.ext (Discrete.ext (Pseudofunctor.ofPresheaf.eq_of_hom f))
    subst hss
    exact Discrete.hom_eq

private theorem sepOverIso {T : Scheme.{u}} {A B : SchemePresheaf.{u}}
    {qA : A ⟶ yoneda.obj T} {qB : B ⟶ yoneda.obj T}
    (e : Over.mk qA ≅ Over.mk qB) (h : IsSeparatedHom qB) :
    IsSeparatedHom qA := by
  let e' : A ≅ B := (Over.forget (yoneda.obj T)).mapIso e
  have he' : e'.hom ≫ qB = qA := by
    change e.hom.left ≫ qB = qA
    exact Over.w e.hom
  exact sepOfIso e' he' h

private theorem sepPullbackSnd {V T T' : Scheme.{u}}
    {Rspace : SchemePresheaf.{u}} {qA : Rspace ⟶ yoneda.obj T}
    (g : V ⟶ T) (q : T' ⟶ T) [AlgebraicGeometry.IsAffineHom g]
    (e0 : Rspace ≅ yoneda.obj V) (hR0 : e0.hom ≫ yoneda.map g = qA) :
    IsSeparatedHom (pullback.snd qA (yoneda.map q)) := by
  have hg_sep : AlgebraicGeometry.IsSeparated g :=
    AlgebraicGeometry.IsSeparated.of_isAffineHom g
  have hpb : AlgebraicGeometry.IsSeparated (pullback.snd g q) := inferInstance
  let pbIso : pullback qA (yoneda.map q) ≅
      pullback (yoneda.map g) (yoneda.map q) :=
    asIso (pullback.map qA (yoneda.map q) (yoneda.map g) (yoneda.map q)
      e0.hom (𝟙 _) (𝟙 _) (by simp [hR0]) (by simp))
  have hpb_snd : pbIso.hom ≫ pullback.snd (yoneda.map g) (yoneda.map q) =
      pullback.snd qA (yoneda.map q) := by
    simp [pbIso, pullback.map]
  let e : pullback qA (yoneda.map q) ≅ yoneda.obj (pullback g q) :=
    pbIso.trans (CategoryTheory.Limits.PreservesPullback.iso yoneda g q).symm
  have he : e.hom ≫ yoneda.map (pullback.snd g q) =
      pullback.snd qA (yoneda.map q) := by
    rw [Iso.trans_hom, Category.assoc, Iso.symm_hom,
      CategoryTheory.Limits.PreservesPullback.iso_inv_snd]
    exact hpb_snd
  exact sepOfIso e he (sepYoneda (pullback.snd g q))

private theorem strongIsoArrows {T T' : Scheme.{u}} {Z : StackInGroupoids.{u}}
    (t : (schemeStack T').toSchPseudofunctor ⟶ Z.toSchPseudofunctor)
    (p : (schemeStack T).toSchPseudofunctor ⟶ Z.toSchPseudofunctor)
    (x' : Z.toSchPseudofunctor.CoGrothendieck)
    (α : x' ⟶ schemePointObject t) (κ : x' ⟶ schemePointObject p) :
    Nonempty ((show (schemeStack x'.base).toSchPseudofunctor ⟶
        Z.toSchPseudofunctor from (schemeStackMap α.base).vcomp t) ≅
      (show (schemeStack x'.base).toSchPseudofunctor ⟶
        Z.toSchPseudofunctor from (schemeStackMap κ.base).vcomp p)) := by
  let B := x'.base
  let f : (schemeStack B).toSchPseudofunctor ⟶ Z.toSchPseudofunctor :=
    (schemeStackMap α.base).vcomp t
  let g : (schemeStack B).toSchPseudofunctor ⟶ Z.toSchPseudofunctor :=
    (schemeStackMap κ.base).vcomp p
  haveI : IsGroupoid (Z.toSchPseudofunctor.obj ⟨op B⟩) := Z.isGroupoid B
  have hα : (f.app ⟨op B⟩).toFunctor.obj ⟨⟨𝟙 B⟩⟩ ≅
      (Z.toSchPseudofunctor.map α.base.op.toLoc).toFunctor.obj
        ((t.app ⟨op T'⟩).toFunctor.obj ⟨⟨𝟙 T'⟩⟩) := by
    dsimp only [f]
    exact (CategoryTheory.Cat.Hom.toNatIso (t.naturality α.base.op.toLoc)).app ⟨⟨𝟙 T'⟩⟩
  have hκ : (g.app ⟨op B⟩).toFunctor.obj ⟨⟨𝟙 B⟩⟩ ≅
      (Z.toSchPseudofunctor.map κ.base.op.toLoc).toFunctor.obj
        ((p.app ⟨op T⟩).toFunctor.obj ⟨⟨𝟙 T⟩⟩) := by
    dsimp only [g]
    exact (CategoryTheory.Cat.Hom.toNatIso (p.naturality κ.base.op.toLoc)).app ⟨⟨𝟙 T⟩⟩
  have hαfiber : (Z.toSchPseudofunctor.map α.base.op.toLoc).toFunctor.obj
      ((t.app ⟨op T'⟩).toFunctor.obj ⟨⟨𝟙 T'⟩⟩) ≅ x'.fiber := by
    let hx : x'.fiber ⟶
        (Z.toSchPseudofunctor.map α.base.op.toLoc).toFunctor.obj
          ((schemePointObject t).fiber) := α.fiber
    rw [show (schemePointObject t).fiber =
      (t.app ⟨op T'⟩).toFunctor.obj ⟨⟨𝟙 T'⟩⟩ from rfl] at hx
    exact (asIso hx).symm
  have hκfiber : (Z.toSchPseudofunctor.map κ.base.op.toLoc).toFunctor.obj
      ((p.app ⟨op T⟩).toFunctor.obj ⟨⟨𝟙 T⟩⟩) ≅ x'.fiber := by
    let hx : x'.fiber ⟶
        (Z.toSchPseudofunctor.map κ.base.op.toLoc).toFunctor.obj
          ((schemePointObject p).fiber) := κ.fiber
    rw [show (schemePointObject p).fiber =
      (p.app ⟨op T⟩).toFunctor.obj ⟨⟨𝟙 T⟩⟩ from rfl] at hx
    exact (asIso hx).symm
  have hval : (f.app ⟨op B⟩).toFunctor.obj ⟨⟨𝟙 B⟩⟩ ≅
      (g.app ⟨op B⟩).toFunctor.obj ⟨⟨𝟙 B⟩⟩ :=
    (hα.trans hαfiber).trans (hκfiber.symm.trans hκ.symm)
  exact strongIsoLocal f g ⟨hval⟩

theorem StackDeformationSpace.isRepresentableWith_isSeparatedHom_projection {k : Type u} [Field k]
    {W Z : StackOver (Spec (CommRingCat.of k))} {w : StackOver.Hom W Z}
    (D : StackDeformationSpace w) (hZ : IsSeparatedDMFiniteType Z) :
    IsRepresentableWith IsSeparatedHom D.projection.left := by
  classical
  obtain ⟨T, p, hAff, hlft, hEt, hSurj⟩ :=
    exists_affine_etale_atlas Z hZ.1 hZ.2.2
  obtain ⟨U, i, j, hi, hcart⟩ := exists_scheme_closed_chart w.left D.centreClosed p.left
  letI : AlgebraicGeometry.IsClosedImmersion i := hi
  obtain ⟨a, ha, haParam⟩ := D.chart T p hEt U i j hcart
  let d := Scheme.IdealSheafData.deformationSpace i.ker
  let V := d.left
  let g : V ⟶ T.left := d.hom ≫ (𝔸(PUnit.{u + 1}; T.left) ↘ T.left)
  have hha : IsTwoCartesian a (schemeStackMap g) D.projection.left p.left := ha
  haveI hAffT : IsAffine T.left := hAff
  have hg_aff : IsAffineHom g := defAffine i.ker
  haveI hg_sep : AlgebraicGeometry.IsSeparated g :=
    AlgebraicGeometry.IsSeparated.of_isAffineHom g
  obtain ⟨R0, e0, hR0⟩ := spOfCart D.projection.left p.left a g hha
  have hR0sep : IsSeparatedHom R0.toBase :=
    sepOfIso e0 hR0 (sepYoneda g)
  refine ⟨D.total.X.isGroupoid, Z.X.isGroupoid, fun T' t => ?_⟩
  obtain ⟨RT⟩ :=
    nonempty_spaceRep_of_etale_atlas D.projection.left p.left hEt hSurj R0 T' t
  refine ⟨RT, ?_⟩
  obtain ⟨x', e_cov, het_e, hsurj_e, hκ⟩ :=
    exists_etale_cover_to_atlas p.left hEt hSurj (schemePointObject t)
  obtain ⟨κ⟩ := hκ
  let α : x' ⟶ schemePointObject t := e_cov
  let e : x'.base ⟶ T' := e_cov.base
  let q : x'.base ⟶ T.left := κ.base
  obtain ⟨htiso⟩ := strongIsoArrows t p.left x' α κ
  have htsym := htiso.symm
  obtain ⟨Rq, hRqOver⟩ :=
    exists_spaceRep_schemeStackMap_vcomp D.projection.left p.left R0 q
  have hRqsep : IsSeparatedHom Rq.toBase := by
    obtain ⟨eOver⟩ := hRqOver
    exact sepOverIso eOver (sepPullbackSnd g q e0 hR0)
  obtain ⟨Rsep, hRsep⟩ :=
    SpaceRep.iso_congr_point (P := IsSeparatedHom) htsym Rq hRqsep
  obtain ⟨Re, hReOver⟩ :=
    exists_spaceRep_schemeStackMap_vcomp D.projection.left t RT e
  obtain ⟨φ, hφ⟩ := spaceRep_space_iso Rsep Re
  have hφ' : φ.symm.hom ≫ Rsep.toBase = Re.toBase := by
    calc φ.symm.hom ≫ Rsep.toBase
        = φ.symm.hom ≫ (φ.hom ≫ Re.toBase) :=
            congrArg (fun m => φ.symm.hom ≫ m) hφ.symm
      _ = (φ.symm.hom ≫ φ.hom) ≫ Re.toBase := (Category.assoc _ _ _).symm
      _ = Re.toBase := by
        have : φ.symm.hom ≫ φ.hom = 𝟙 Re.space := by
          simpa using φ.inv_hom_id
        rw [this, Category.id_comp]
  have hResep : IsSeparatedHom Re.toBase :=
    sepOfIso φ.symm hφ' hRsep
  have hPull : IsSeparatedHom (pullback.snd RT.toBase (yoneda.map e)) := by
    obtain ⟨eOver⟩ := hReOver
    exact sepOverIso eOver.symm hResep
  exact isSeparatedHom_of_pullback_snd_etale_surjective
    (RT.isAlgebraicSpace.representableDiagonal) e het_e hsurj_e hPull

end HodgeAtoms.Stack
