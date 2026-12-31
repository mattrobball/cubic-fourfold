module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.representable_projection_descent.dm_derived_flat_base_change_iso.affine_scheme_base.affine_representable_base
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.finite_scheme_cover.isom_pointwise_space_rep
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.rigid_atlas.finite_diagonal
import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.separated_descent_cover_isom_pointwise
import Mathlib.AlgebraicGeometry.Limits
import Mathlib.AlgebraicGeometry.Morphisms.Affine
import Mathlib.AlgebraicGeometry.Morphisms.Finite

/-!
# Affine charts into the stable-map stack are representable by affine morphisms
-/

public section

open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms

/-- Any morphism from an affine scheme into `stableMapDMRealization Y n β` is representable by
affine morphisms of schemes, because the stable-map stack has finite diagonal. -/
theorem stableMap_affine_chart_affineOverTest
    (Y : SmoothProjectiveComplexVariety) (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
    (U : Scheme.{0}) [IsAffine U]
    (w : StackInGroupoids.Hom (schemeStack U) (stableMapDMRealization Y n β).X) :
    IsRepresentableWith affineOverTest.{0} w := by
  let M := stableMapDMRealization Y n β
  have hFin_raw :=
    stableMapComponent_finiteDiagonal.{0} Y n β
      (HilbertGraph.homologicalDegreeComponent_isGroupoid.{0} Y n β)
      (HilbertGraph.homologicalDegreeComponent_isStack.{0} Y n β)
  have hFin : ∀ (P : Scheme.{0})
      (a b : (schemeStack P).toSchPseudofunctor.StrongTrans M.X.toSchPseudofunctor),
      ∃ (Q : SpaceRep a b), MorphismProperty.presheaf @IsFinite Q.isomToBase := by
    intro P a b
    exact hFin_raw P a b
  refine ⟨(schemeStack U).isGroupoid, M.X.isGroupoid, fun T t => ?_⟩
  let P : Scheme.{0} := U ⨯ T
  let gU : P ⟶ U := Limits.prod.fst
  let gT : P ⟶ T := Limits.prod.snd
  have hgT_aff : IsAffineHom gT := by
    have hterm : IsAffineHom (terminal.from U) :=
      AlgebraicGeometry.isAffineHom_of_isAffine (terminal.from U)
    have hpb : IsPullback gU gT (terminal.from U) (terminal.from T) :=
      IsPullback.of_hasBinaryProduct' U T
    exact MorphismProperty.of_isPullback hpb hterm
  let a : (schemeStack P).toSchPseudofunctor ⟶ M.X.toSchPseudofunctor :=
    ofPresheafHom (yoneda.map gU) ≫ w
  let b : (schemeStack P).toSchPseudofunctor ⟶ M.X.toSchPseudofunctor :=
    ofPresheafHom (yoneda.map gT) ≫ t
  obtain ⟨Q, hQ⟩ := hFin P a b
  obtain ⟨isoQ, hisoQ, -⟩ := StacksBridge.isomSpace_iso_isomPointwise Q
  have hisoQ_base : isoQ.hom ≫ StacksBridge.isomPointwiseToBase a b = Q.isomToBase := by
    ext Z r
    obtain ⟨i, hi⟩ := hisoQ Z r
    change (StacksBridge.isomPointwiseToBase a b).app Z (isoQ.hom.app Z r) =
      Q.isomToBase.app Z r
    rw [hi, StacksBridge.isomPointwiseToBase_app]
  let idP := 𝟙 (yoneda.obj P)
  let V : Scheme.{0} := hQ.rep.pullback idP
  let f : V ⟶ P := hQ.rep.snd idP
  have hfFin : IsFinite f := hQ.property_snd idP
  have hfAff : IsAffineHom f := hfFin.toIsAffineHom
  have hfstIso : IsIso (hQ.rep.fst idP) := (hQ.rep.isPullback idP).isIso_fst_of_isIso
  let eQ : yoneda.obj V ≅ Q.isomSpace := asIso (hQ.rep.fst idP)
  have heQ : eQ.hom ≫ Q.isomToBase = yoneda.map f := by
    simpa [eQ, f, idP] using hQ.rep.w idP
  have hAlg : IsAlgebraicSpace (StacksBridge.isomPointwise a b) :=
    IsAlgebraicSpace.of_iso (eQ ≪≫ isoQ) (IsAlgebraicSpace.yoneda_obj V)
  obtain ⟨R, e, he⟩ := spaceRep_of_isomPointwise gU gT w t
    (fun r r' h₁ h₂ => Limits.prod.hom_ext h₁ h₂)
    (fun n q _ => ⟨Limits.prod.lift n q, Limits.prod.lift_fst n q, Limits.prod.lift_snd n q⟩)
    hAlg
  let i : yoneda.obj V ≅ R.space := eQ ≪≫ isoQ ≪≫ e.symm
  have hi_base : i.hom ≫ R.toBase = yoneda.map (f ≫ gT) := by
    dsimp only [i]
    rw [he]
    change (eQ ≪≫ isoQ ≪≫ e.symm).hom ≫
        (e.hom ≫ StacksBridge.isomPointwiseToBase a b ≫ yoneda.map gT) =
      yoneda.map (f ≫ gT)
    have hhom : (eQ ≪≫ isoQ ≪≫ e.symm).hom = eQ.hom ≫ isoQ.hom ≫ e.inv := rfl
    calc
      (eQ ≪≫ isoQ ≪≫ e.symm).hom ≫
          (e.hom ≫ StacksBridge.isomPointwiseToBase a b ≫ yoneda.map gT)
        = (eQ.hom ≫ isoQ.hom ≫ e.inv) ≫
            (e.hom ≫ StacksBridge.isomPointwiseToBase a b ≫ yoneda.map gT) := by
          rw [hhom]
      _ = eQ.hom ≫
            ((isoQ.hom ≫ e.inv) ≫
              (e.hom ≫ StacksBridge.isomPointwiseToBase a b ≫ yoneda.map gT)) :=
          Category.assoc eQ.hom (isoQ.hom ≫ e.inv)
            (e.hom ≫ StacksBridge.isomPointwiseToBase a b ≫ yoneda.map gT)
      _ = eQ.hom ≫
            (isoQ.hom ≫
              (e.inv ≫
                (e.hom ≫ StacksBridge.isomPointwiseToBase a b ≫ yoneda.map gT))) := by
          rw [Category.assoc isoQ.hom e.inv
            (e.hom ≫ StacksBridge.isomPointwiseToBase a b ≫ yoneda.map gT)]
      _ = eQ.hom ≫
            (isoQ.hom ≫
              (StacksBridge.isomPointwiseToBase a b ≫ yoneda.map gT)) := by
          exact congrArg
            (fun z => eQ.hom ≫ (isoQ.hom ≫ z))
            (Iso.inv_hom_id_assoc e
              (StacksBridge.isomPointwiseToBase a b ≫ yoneda.map gT))
      _ = eQ.hom ≫
            ((isoQ.hom ≫ StacksBridge.isomPointwiseToBase a b) ≫
              yoneda.map gT) := by
          exact congrArg
            (fun z : Q.isomSpace ⟶ yoneda.obj T => eQ.hom ≫ z)
            (Category.assoc isoQ.hom
              (StacksBridge.isomPointwiseToBase a b) (yoneda.map gT)).symm
      _ = eQ.hom ≫ (Q.isomToBase ≫ yoneda.map gT) := by
          exact congrArg (fun z : Q.isomSpace ⟶ yoneda.obj T => eQ.hom ≫ z)
            (congrArg
              (fun w : Q.isomSpace ⟶ yoneda.obj P => w ≫ yoneda.map gT)
              hisoQ_base)
      _ = (eQ.hom ≫ Q.isomToBase) ≫ yoneda.map gT :=
          (Category.assoc eQ.hom Q.isomToBase (yoneda.map gT)).symm
      _ = yoneda.map f ≫ yoneda.map gT := by
          exact congrArg
            (fun z : yoneda.obj V ⟶ yoneda.obj P => z ≫ yoneda.map gT) heQ
      _ = yoneda.map (f ≫ gT) := by
          rw [← Functor.map_comp]
  have hpre : yoneda.preimage (i.hom ≫ R.toBase) = f ≫ gT := by
    apply yoneda.map_injective
    rw [yoneda.map_preimage, hi_base]
  refine ⟨R, V, i, ?_⟩
  rw [hpre]
  haveI : IsAffineHom gT := hgT_aff
  exact (AlgebraicGeometry.IsAffineHom.comp_iff (f := f) (g := gT)).2 hfAff

end HodgeAtoms
