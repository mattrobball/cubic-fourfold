module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.api.realization_bundle
public import HodgeAtoms.Nodes.«def».stack_layer.smooth_atlas
public import HodgeAtoms.Nodes.«def».stack_layer.discrete_hom
import HodgeAtoms.Nodes.«def».stack_layer.discrete_hom_composition.homOfStrongTrans_app
import HodgeAtoms.Nodes.«def».chow.stack_point_of_scheme.api
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Pseudofunctor.StrongTrans Bicategory

namespace HodgeAtoms.Stack

universe u

/-- Joint lifting of a scheme point through a representable surjective
atlas: for `p : h_U ⟶ W` representable by algebraic spaces with
surjective projections, a morphism `sndW : W ⟶ h_T` to a scheme stack, a
morphism `τ : h_L ⟶ W`, a scheme map `θ : L ⟶ T` inducing `τ` followed by
`sndW`, and points `s₀` of `L`, `ξ` of `T` with `θ s₀ = ξ`, there is a
point `u` of `U` whose point of `W` through `p` is the point given by `τ`
at `s₀` and which lies over `ξ` for the scheme map `U ⟶ T` underlying `p`
followed by `sndW`. Step of `dm_stack_base_change_atlas_point`. -/
@[blueprint "atlas_joint_point_lift"]
theorem atlas_joint_point_lift {W : StackInGroupoids.{u}} {U : Scheme.{u}}
    (p : StackInGroupoids.Hom (schemeStack U) W)
    (hpS : IsRepresentableWith (HoldsViaSome @Surjective) p)
    {T : Scheme.{u}} (sndW : StackInGroupoids.Hom W (schemeStack T))
    {L : Scheme.{u}} (τ : StackInGroupoids.Hom (schemeStack L) W) {θ : L ⟶ T} (s₀ : L) (ξ : T)
    (hτθ : homOfStrongTrans (τ.vcomp sndW) = yoneda.map θ) (hθ : θ s₀ = ξ) :
    ∃ u : U, dmFiniteTypeProperStacks.pointOfScheme W U p u =
        dmFiniteTypeProperStacks.pointOfScheme W L τ s₀ ∧
      (yoneda.preimage (homOfStrongTrans (p.vcomp sndW))) u = ξ := by
  classical
  obtain ⟨R, π, hsurj⟩ := hpS.2.2 L τ
  let gπ : π.U ⟶ L := yoneda.preimage (π.a ≫ R.toBase)
  have hgπ : Surjective gπ := hsurj
  obtain ⟨w, hw⟩ := hgπ.surj s₀
  let fU : π.U ⟶ U := yoneda.preimage (π.a ≫ R.toSource)
  let gU : U ⟶ T := yoneda.preimage (homOfStrongTrans (p.vcomp sndW))
  let cw : Spec (π.U.residueField w) ⟶ π.U := π.U.fromSpecResidueField w
  let z : R.space.obj (op (Spec (π.U.residueField w))) :=
    (π.a.app (op (Spec (π.U.residueField w)))) cw
  let P := (R.equiv (op (Spec (π.U.residueField w)))).obj
    (show ULift.{u + 1} (Discrete (R.space.obj (op (Spec (π.U.residueField w)))))
      from ⟨⟨z⟩⟩)
  have hPfst : ((schemeStack U).toSchPseudofunctor.map (cw ≫ fU).op.toLoc).toFunctor.obj
        (show ULift.{u + 1} (Discrete (U ⟶ U)) from ⟨⟨𝟙 U⟩⟩) = P.fst := by
    have h1 : pt (yoneda.obj U)
        (((schemeStack U).toSchPseudofunctor.map (cw ≫ fU).op.toLoc).toFunctor.obj
          (show ULift.{u + 1} (Discrete (U ⟶ U)) from ⟨⟨𝟙 U⟩⟩)) = cw ≫ fU :=
      (pt_map (yoneda.obj U) (cw ≫ fU) _).trans (Category.comp_id (cw ≫ fU))
    have h2 : pt (yoneda.obj U) P.fst = cw ≫ fU := by
      change (R.toSource.app (op (Spec (π.U.residueField w))))
          ((π.a.app (op (Spec (π.U.residueField w)))) cw) = cw ≫ fU
      have hcomp : ((π.a ≫ R.toSource).app (op (Spec (π.U.residueField w)))) cw =
          ((yoneda.map fU).app (op (Spec (π.U.residueField w)))) cw := by
        rw [yoneda.map_preimage]
      simpa using hcomp
    cases hP : P.fst with
    | up d =>
      cases d with
      | mk m =>
        cases hQ : ((schemeStack U).toSchPseudofunctor.map (cw ≫ fU).op.toLoc).toFunctor.obj
            (show ULift.{u + 1} (Discrete (U ⟶ U)) from ⟨⟨𝟙 U⟩⟩) with
        | up d' =>
          cases d' with
          | mk m' =>
            have hm : m' = m := by
              rw [hQ] at h1
              rw [hP] at h2
              exact h1.trans h2.symm
            subst hm
            rfl
  have hPsnd : pt (yoneda.obj L) P.snd = cw ≫ gπ := by
    change (R.toBase.app (op (Spec (π.U.residueField w))))
        ((π.a.app (op (Spec (π.U.residueField w)))) cw) = cw ≫ gπ
    have hcomp : ((π.a ≫ R.toBase).app (op (Spec (π.U.residueField w)))) cw =
        ((yoneda.map gπ).app (op (Spec (π.U.residueField w)))) cw := by
      rw [yoneda.map_preimage]
    simpa using hcomp
  have hPsnd' : ((schemeStack L).toSchPseudofunctor.map (cw ≫ gπ).op.toLoc).toFunctor.obj
        (show ULift.{u + 1} (Discrete (L ⟶ L)) from ⟨⟨𝟙 L⟩⟩) = P.snd := by
    have h1 : pt (yoneda.obj L)
        (((schemeStack L).toSchPseudofunctor.map (cw ≫ gπ).op.toLoc).toFunctor.obj
          (show ULift.{u + 1} (Discrete (L ⟶ L)) from ⟨⟨𝟙 L⟩⟩)) = cw ≫ gπ :=
      (pt_map (yoneda.obj L) (cw ≫ gπ) _).trans (Category.comp_id (cw ≫ gπ))
    cases hP : P.snd with
    | up d =>
      cases d with
      | mk m =>
        cases hQ : ((schemeStack L).toSchPseudofunctor.map (cw ≫ gπ).op.toLoc).toFunctor.obj
            (show ULift.{u + 1} (Discrete (L ⟶ L)) from ⟨⟨𝟙 L⟩⟩) with
        | up d' =>
          cases d' with
          | mk m' =>
            have hm : m' = m := by
              rw [hQ] at h1
              rw [hP] at hPsnd
              exact h1.trans hPsnd.symm
            subst hm
            rfl
  have hvU : (U.fromSpecResidueField (fU w)).op.toLoc ≫
        (Spec.map (fU.residueFieldMap w)).op.toLoc = (cw ≫ fU).op.toLoc := by
    change (U.fromSpecResidueField (fU w)).op.toLoc ≫
        (Spec.map (fU.residueFieldMap w)).op.toLoc = (cw ≫ fU).op.toLoc
    rw [← Quiver.Hom.comp_toLoc, ← op_comp, fU.SpecMap_residueFieldMap_fromSpecResidueField]
  have hvL : (L.fromSpecResidueField (gπ w)).op.toLoc ≫
        (Spec.map (gπ.residueFieldMap w)).op.toLoc = (cw ≫ gπ).op.toLoc := by
    change (L.fromSpecResidueField (gπ w)).op.toLoc ≫
        (Spec.map (gπ.residueFieldMap w)).op.toLoc = (cw ≫ gπ).op.toLoc
    rw [← Quiver.Hom.comp_toLoc, ← op_comp, gπ.SpecMap_residueFieldMap_fromSpecResidueField]
  refine ⟨fU w, ?_, ?_⟩
  · rw [dmFiniteTypeProperStacks_pointOfScheme, dmFiniteTypeProperStacks_pointOfScheme, ← hw]
    have hmkp : StackPoints.ofScheme p (fU w) = StackPoints.mk
        ⟨Spec (U.residueField (fU w)), ⟨U.residueField (fU w), Field.toIsField _, ⟨Iso.refl _⟩⟩,
          (W.toSchPseudofunctor.map (U.fromSpecResidueField (fU w)).op.toLoc).toFunctor.obj
            ((p.app (.mk (op U))).toFunctor.obj
              (show ULift.{u + 1} (Discrete (U ⟶ U)) from ⟨⟨𝟙 U⟩⟩))⟩ := rfl
    have hmkτ : StackPoints.ofScheme τ (gπ w) = StackPoints.mk
        ⟨Spec (L.residueField (gπ w)), ⟨L.residueField (gπ w), Field.toIsField _, ⟨Iso.refl _⟩⟩,
          (W.toSchPseudofunctor.map (L.fromSpecResidueField (gπ w)).op.toLoc).toFunctor.obj
            ((τ.app (.mk (op L))).toFunctor.obj
              (show ULift.{u + 1} (Discrete (L ⟶ L)) from ⟨⟨𝟙 L⟩⟩))⟩ := rfl
    rw [hmkp, hmkτ]
    apply StackPoints.sound
    apply StackPoints.rel_iff.mpr
    refine ⟨Spec (π.U.residueField w), ⟨π.U.residueField w, Field.toIsField _, ⟨Iso.refl _⟩⟩,
      Spec.map (fU.residueFieldMap w), Spec.map (gπ.residueFieldMap w), ⟨?_⟩⟩
    let idU : (schemeStack U).toSchPseudofunctor.obj (.mk (op U)) :=
      show ULift.{u + 1} (Discrete (U ⟶ U)) from ⟨⟨𝟙 U⟩⟩
    let yP : W.toSchPseudofunctor.obj (.mk (op U)) := (p.app (.mk (op U))).toFunctor.obj idU
    let yτ : W.toSchPseudofunctor.obj (.mk (op L)) :=
      (τ.app (.mk (op L))).toFunctor.obj
        (show ULift.{u + 1} (Discrete (L ⟶ L)) from ⟨⟨𝟙 L⟩⟩)
    exact
      ((Cat.Hom.toNatIso (W.toSchPseudofunctor.mapComp (U.fromSpecResidueField (fU w)).op.toLoc
        (Spec.map (fU.residueFieldMap w)).op.toLoc)).symm.app yP) ≪≫
      eqToIso (congrArg (fun u => (W.toSchPseudofunctor.map u).toFunctor.obj yP) hvU) ≪≫
      ((Cat.Hom.toNatIso (p.naturality (cw ≫ fU).op.toLoc)).symm.app idU) ≪≫
      eqToIso (congrArg (p.app (.mk (op (Spec (π.U.residueField w))))).toFunctor.obj hPfst) ≪≫
      P.iso ≪≫
      eqToIso (congrArg (τ.app (.mk (op (Spec (π.U.residueField w))))).toFunctor.obj
        hPsnd').symm ≪≫
      ((Cat.Hom.toNatIso (τ.naturality (cw ≫ gπ).op.toLoc)).app
        (show ULift.{u + 1} (Discrete (L ⟶ L)) from ⟨⟨𝟙 L⟩⟩)) ≪≫
      (eqToIso (congrArg (fun u => (W.toSchPseudofunctor.map u).toFunctor.obj yτ) hvL)).symm ≪≫
      ((Cat.Hom.toNatIso (W.toSchPseudofunctor.mapComp (L.fromSpecResidueField (gπ w)).op.toLoc
        (Spec.map (gπ.residueFieldMap w)).op.toLoc)).app yτ)
  · show gU (fU w) = ξ
    let z1 : R.space.obj (op π.U) :=
      (π.a.app (op π.U)) (𝟙 π.U)
    let P1 := (R.equiv (op π.U)).obj
      (show ULift.{u + 1} (Discrete (R.space.obj (op π.U))) from ⟨⟨z1⟩⟩)
    have hP1fst : P1.fst =
        (show ULift.{u + 1} (Discrete (π.U ⟶ U)) from ⟨⟨fU⟩⟩) := by
      have h2 : pt (yoneda.obj U) P1.fst = fU := by
        change (R.toSource.app (op π.U))
            ((π.a.app (op π.U)) (𝟙 π.U)) =
          fU
        have hcomp : ((π.a ≫ R.toSource).app (op π.U))
              (𝟙 π.U) =
            ((yoneda.map fU).app (op π.U))
              (𝟙 π.U) := by
          rw [yoneda.map_preimage]
        simpa using hcomp
      cases hP : P1.fst with
      | up d =>
        cases d with
        | mk m =>
          rw [hP] at h2
          have hm : m = fU := h2
          rw [hm]
    have hP1snd : P1.snd =
        (show ULift.{u + 1} (Discrete (π.U ⟶ L)) from ⟨⟨gπ⟩⟩) := by
      have h2 : pt (yoneda.obj L) P1.snd = gπ := by
        change (R.toBase.app (op π.U))
            ((π.a.app (op π.U)) (𝟙 π.U)) =
          gπ
        have hcomp : ((π.a ≫ R.toBase).app (op π.U))
              (𝟙 π.U) =
            ((yoneda.map gπ).app (op π.U))
              (𝟙 π.U) := by
          rw [yoneda.map_preimage]
        simpa using hcomp
      cases hP : P1.snd with
      | up d =>
        cases d with
        | mk m =>
          rw [hP] at h2
          have hm : m = gπ := h2
          rw [hm]
    have hcomp_eq : fU ≫ gU = gπ ≫ θ := by
      have hiso := (sndW.app (.mk (op π.U))).toFunctor.mapIso P1.iso
      rw [hP1fst, hP1snd] at hiso
      have heq := CategoryTheory.Pseudofunctor.ofPresheaf.eq_of_hom hiso.hom
      have hL : CategoryTheory.Pseudofunctor.ofPresheaf.objEquiv (op π.U)
            ((sndW.app (.mk (op π.U))).toFunctor.obj
              ((p.app (.mk (op π.U))).toFunctor.obj
                (show ULift.{u + 1} (Discrete (π.U ⟶ U)) from ⟨⟨fU⟩⟩))) = fU ≫ gU := by
        have h1 := (homOfStrongTrans_app (p.vcomp sndW) (op π.U) fU).symm
        rw [← yoneda.map_preimage (homOfStrongTrans (p.vcomp sndW))] at h1
        exact h1
      have hR : CategoryTheory.Pseudofunctor.ofPresheaf.objEquiv (op π.U)
            ((sndW.app (.mk (op π.U))).toFunctor.obj
              ((τ.app (.mk (op π.U))).toFunctor.obj
                (show ULift.{u + 1} (Discrete (π.U ⟶ L)) from ⟨⟨gπ⟩⟩))) = gπ ≫ θ := by
        have h1 := (homOfStrongTrans_app (τ.vcomp sndW) (op π.U) gπ).symm
        rw [hτθ] at h1
        exact h1
      rw [hL, hR] at heq
      exact heq
    calc gU (fU w) = (fU ≫ gU) w := rfl
      _ = (gπ ≫ θ) w := by rw [hcomp_eq]
      _ = θ (gπ w) := rfl
      _ = θ s₀ := by rw [hw]
      _ = ξ := hθ

end HodgeAtoms.Stack
