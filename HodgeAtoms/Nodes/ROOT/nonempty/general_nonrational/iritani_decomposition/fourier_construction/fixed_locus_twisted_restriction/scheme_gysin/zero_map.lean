module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.stacks_chow_homotopy_bridge
public import StacksFrontier.AlgebraicGeometry.WeilCohomology.Concrete.DimensionClassCodimension
public import StacksFrontier.AlgebraicGeometry.WeilCohomology.Concrete.CodimensionGysinFunctoriality
public import HodgeAtoms.Nodes.«def».chow.refined_gysin
public import HodgeAtoms.Nodes.«def».chow.stack_chow_scheme_hom
public import HodgeAtoms.Nodes.«def».chow.stack_rational_pushforward

public import HodgeAtoms.Nodes.«def».chow.principal_cartier_chow_intersection_public.principalCartierChowIntersection_existsUnique

import HodgeAtoms.Nodes.change.localized_trivial_action_betti_pure_dim
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.primary_correlator.proper_dm_stack_hom_is_proper_closed.scheme_stack_hom_representation
import HodgeAtoms.Nodes.«def».stack_layer.scheme_stack.hom_schemeStack_eq_of_iso
import HodgeAtoms.Nodes.«def».chow.principal_cartier_chow_intersection_public.delta_closed_substack.flat_atlas
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.behrend_fantechi_zero_section_class.point_zero_obstruction_and_cone.equivalence_representable
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.schemeStackMap_comp_eq
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_self_intersection.strict_transform_closed_substack
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.stack_two_fibre_products_public.twoFibreProductComm

import HodgeAtoms.Nodes.Concepts.strongTrans_vcomp_assoc
public section
open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms
open Stack
local notation "SC" => Spec (CommRingCat.of ℂ)

private theorem bigJFixed_chart_flat {C : StackInGroupoids.{0}} {V X : Scheme.{0}}
    (q : StackInGroupoids.Hom (schemeStack V) C) (he : q.IsFiberwiseEquiv)
    (χ : StackInGroupoids.Hom C (schemeStack X)) (hf : IsFlatMorphismDMStacks χ)
    (d : ℕ) (hr : IsPureRelativeDimensionDMStacks χ d) (v : V ⟶ X) [LocallyOfFiniteType v]
    (hv : q.vcomp χ = schemeStackMap v) : Flat v ∧ PureRelativeDimension d v := by
    have hqE := isRepresentableWith_holdsViaSome_of_app_isEquivalence
      (schemeStack V).isGroupoid C.isGroupoid q
      (fun b => (StackInGroupoids.Hom.isFiberwiseEquiv_iff q).mp he b.unop)
      @Etale (fun _ => by infer_instance)
    have hqS := isRepresentableWith_holdsViaSome_of_app_isEquivalence
      (schemeStack V).isGroupoid C.isGroupoid q
      (fun b => (StackInGroupoids.Hom.isFiberwiseEquiv_iff q).mp he b.unop)
      @Surjective (fun _ => by infer_instance)
    refine ⟨flat_of_isFlatMorphismDMStacks χ hf q hqE hqS v hv, ?_⟩
    obtain ⟨e,eE,eS,ee⟩ := exists_atlas_twoFiberProduct χ q hqE hqS v hv (𝟙 X)
    have hs : PureRelativeDimension (d) (Limits.pullback.snd v (𝟙 X)) :=
      ee ▸ (hr X (schemeStackMap (𝟙 X))).2 _ e eE eS
    apply pureRelativeDimension_of_etale_surjective_comp (Limits.pullback.fst v (𝟙 X)) v
      (by infer_instance)
    rw [Limits.pullback.condition, Category.comp_id]
    exact hs

/-- The centre projection read in a scheme chart of the zero fibre commutes
with the maps to the ambient scheme and has the prescribed relative dimension. -/
theorem bigJFixed_zero_map (X X' : Over SC) [LocallyOfFiniteType X.hom]
    (f : X ⟶ X') (d : ℕ)
    (hX : IsSeparatedDMFiniteType (schemeOverStack X))
    (hY : IsSeparatedDMFiniteType (schemeOverStack X'))
    (i : StackOver.Hom (schemeOverStack X) (schemeOverStack X'))
    (hi : i.left = schemeStackMap f.left) :
    let t : StackOver.Hom (schemeOverStack X') (schemeOverStack X') := 𝟙 (schemeOverStack X').toOver
    let hW := twoFibreProduct_dmFiniteType hX hY hY i t
    ∀ (F : RefinedGysinGeometry i t d hW)
      (χ : StackOver.Hom (F.deformation.zero.toStackOver F.deformation.total) (schemeOverStack X))
      (hχ : χ.left = F.embed.left.vcomp ((bundleProj hW.1 F.bundle).left.vcomp
        (StackOver.twoFibreProductSnd t i).left))
      (hf : IsFlatMorphismDMStacks χ.left)
      (hr : IsPureRelativeDimensionDMStacks χ.left (0 + d + 0))
      (T V : Over SC) [LocallyOfFiniteType V.hom] (j : V.left ⟶ T.left)
      (p : StackOver.Hom (schemeOverStack T) F.deformation.total)
      (u : T ⟶ X')
      (hu : p.left.vcomp F.deformation.projection.left = schemeStackMap u.left)
      (q : StackOver.Hom (schemeOverStack V) (F.deformation.zero.toStackOver F.deformation.total))
      (he : q.left.IsFiberwiseEquiv)
      (hq : q.left.vcomp (F.deformation.zero.inclusionOver F.deformation.total).left =
        (schemeStackMap j).vcomp p.left),
    ∃ v : V ⟶ X, q.left.vcomp χ.left = schemeStackMap v.left ∧
      v.left ≫ f.left = j ≫ u.left ∧ LocallyOfFiniteType v.left ∧ Flat v.left ∧
        PureRelativeDimension (0 + d + 0) v.left := by
  intro t hW F χ hχ hf hr T V hV j p u hu q he hq
  let D := F.deformation
  let C := D.zero.toStackOver D.total
  obtain ⟨v,hv,-⟩ := schemeStackHom_representation (T := V.left) (B := X.left) (q.left.vcomp χ.left)
  have hw : v ≫ X.hom = V.hom := by
    apply strictTransform_schemeStackMap_injective
    change schemeStackMap _ = schemeStackMap _
    rw [schemeStackMap_comp_eq, ← hv]
    change (q.left ≫ χ.left) ≫ (schemeOverStack X).toBase = (schemeOverStack V).toBase
    exact Over.w (q ≫ χ)
  have hvft : LocallyOfFiniteType v := by
    have : LocallyOfFiniteType (v ≫ X.hom) := hw.symm ▸ hV
    exact locallyOfFiniteType_of_comp v X.hom
  refine ⟨Over.homMk v hw, hv, ?_, hvft, ?_⟩
  · change v ≫ f.left = j ≫ u.left
    let w : (StackOver.twoFibreProduct t i).X.toSchPseudofunctor ⟶ (schemeStack X'.left).toSchPseudofunctor := (StackOver.twoFibreProductFst t i).left
    let r := (StackOver.twoFibreProductSnd t i).left
    have hwi : w = r.vcomp i.left := by
      apply hom_schemeStack_eq_of_iso (X := (StackOver.twoFibreProduct t i).X) (S := X'.left)
      exact twoFibreProductComm.{0,1} t.left i.left
    have hcent : (F.embed.left.vcomp (bundleProj hW.1 F.bundle).left).vcomp w =
        D.zeroProjection.left.vcomp w := by
      apply hom_schemeStack_eq_of_iso (X := C.X) (S := X'.left)
      exact Bicategory.whiskerRightIso F.embedOverCentre.some w
    have hzero : D.zeroProjection.left.vcomp w =
        (D.zero.inclusionOver D.total).left.vcomp D.projection.left :=
      hom_schemeStack_eq_of_iso (X := C.X) (S := X'.left) D.zeroProjection_comm.some
    have hcomm : χ.left.vcomp i.left =
        (D.zero.inclusionOver D.total).left.vcomp D.projection.left := by
      rw [← hzero, ← hcent, hwi, hχ]
      simp only [r, strongTrans_vcomp_assoc]
      exact (strongTrans_vcomp_assoc F.embed.left (bundleProj hW.1 F.bundle).left
        (r.vcomp i.left)).symm
    apply strictTransform_schemeStackMap_injective
    change schemeStackMap _ = schemeStackMap _
    rw [schemeStackMap_comp_eq, schemeStackMap_comp_eq, ← hv, ← hi, ← hu]
    have hh := congrArg (fun l => Pseudofunctor.StrongTrans.vcomp l D.projection.left) hq
    refine (strongTrans_vcomp_assoc q.left χ.left i.left).trans ?_
    refine (congrArg (fun l => q.left.vcomp l) hcomm).trans ?_
    refine (strongTrans_vcomp_assoc q.left (D.zero.inclusionOver D.total).left
      D.projection.left).symm.trans ?_
    exact hh.trans (strongTrans_vcomp_assoc (schemeStackMap j) p.left D.projection.left)
  · exact bigJFixed_chart_flat (C := C.X) q.left he χ.left hf _ hr v hv

end HodgeAtoms
