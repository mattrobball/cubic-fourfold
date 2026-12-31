module
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.generator_atlas
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.ambient_refinement
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.centre_range
import HodgeAtoms.Nodes.«def».chow.stack_deformation_base_change.centre_ideal
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composition_representable_etale
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.scheme_stack_map_representable_etale
import HodgeAtoms.Nodes.«def».chow.stack_point_of_scheme.api.ofScheme_precomp
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.stack_points_of_scheme_eq_of_modification
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.schemeStackMap_comp_eq
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.divisor_transfer.regular_flat

public section
open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack

set_option backward.isDefEq.respectTransparency false in
/-- Keep the centre point while passing to affine coordinates on the target. -/
theorem regularSpecialization_targetRefinement {K : Type} [Field K]
    {Y' Y : StackOver (Spec (.of K))} {c : ℕ} (hY : IsSeparatedDMFiniteType Y)
    (i : StackOver.Hom Y' Y) (hi : IsStackRegularClosedImmersionOfCodimension c i.left)
    (P : Over (Spec (.of K))) [IsAffine P.left] [LocallyOfFiniteType P.hom]
    (g : StackOver.Hom (schemeOverStack P) Y) (x : P.left)
    (hx : StackPoints.ofScheme g.left x ∈ Set.range (stackPointsMap i.left)) :
    ∃ (T : Over (Spec (.of K))) (t : StackOver.Hom (schemeOverStack T) Y)
      (U : Scheme.{0}) (k : U ⟶ T.left) (j : StackInGroupoids.Hom (schemeStack U) Y'.X)
      (H : Scheme.{0}) (l : H ⟶ P.left) (r : H ⟶ T.left),
      Etale l ∧ x ∈ Set.range l ∧
      Nonempty (@Iso _ Pseudofunctor.StrongTrans.homCategory
        ((schemeStackMap r).vcomp t.left) ((schemeStackMap l).vcomp g.left)) ∧
      IsRepresentableWith (HoldsViaSome @Etale) t.left ∧
      AlgebraicGeometry.IsClosedImmersion k ∧ IsTwoCartesian j (schemeStackMap k) i.left t.left ∧
      ∃ hT : IsAffine T.left, ∃ v : Fin c → Γ(T.left, ⊤),
        k.ker.ideal ⟨⊤, @isAffineOpen_top T.left hT⟩ = Ideal.span (Set.range v) := by
  obtain ⟨T, t, P', l, r, _, _, ht, hs, _, _, hl, sl, -, -, ⟨e⟩⟩ :=
    regularSpecialization_ambientRefinement hY P g
  obtain ⟨y, hy⟩ := sl.surj x
  obtain ⟨U,k,j,hk,sq⟩ := exists_scheme_closed_chart i.left
    ((isStackRegularClosedImmersionOfCodimension_iff c i.left).mp hi).1 t.left
  have he : StackPoints.ofScheme t.left (r y) = StackPoints.ofScheme g.left x := by
    rw [← hy, ← StackPoints.ofScheme_precomp t.left r,
      ← StackPoints.ofScheme_precomp g.left l, ← schemeStackMap_def, ← schemeStackMap_def]
    exact StackPoints.ofScheme_eq_of_modification e.hom.as y
  obtain ⟨z, hz⟩ := (regularSpecialization_centreRange k sq (r y)).mp (he.symm ▸ hx)
  obtain ⟨V, hv, hV, cart, v, gen⟩ := regularSpecialization_generatorAtlas i.left hi k j t.left
    (isRepresentableWith_smooth_of_etale ht) hs sq z
  let T' : Over (Spec (.of K)) := Over.mk (V.ι ≫ T.hom)
  let t' : StackOver.Hom (schemeOverStack T') Y :=
    Over.homMk ((schemeStackMap V.ι).vcomp t.left) (by
      have hw : t.left ≫ Y.toBase = schemeStackMap T.hom := Over.w t
      change (schemeStackMap V.ι ≫ t.left) ≫ Y.toBase = schemeStackMap (V.ι ≫ T.hom)
      rw [Category.assoc, hw, schemeStackMap_comp_eq]
      rfl)
  let W := r ⁻¹ᵁ V
  have ey : y ∈ W := show r y ∈ V from hz ▸ hv
  refine ⟨T', t', _, _, _, W.toScheme, W.ι ≫ l, r ∣_ V, inferInstance, ⟨⟨y,ey⟩, hy⟩,
    ?_, compositionRepresentableEtale _ _ (schemeStackMap_representableEtale V.ι) ht,
    inferInstance, cart, hV, v, gen⟩
  have E : (schemeStackMap (r ∣_ V)).vcomp (schemeStackMap V.ι) = (schemeStackMap W.ι).vcomp (schemeStackMap r) := by
    rw [← schemeStackMap_comp_eq, ← schemeStackMap_comp_eq, (isPullback_morphismRestrict r V).w]
  exact ⟨(Pseudofunctor.StrongTrans.associator (schemeStackMap (r ∣_ V)) (schemeStackMap V.ι) t.left).symm ≪≫ Bicategory.whiskerRightIso (B := SchPseudofunctor.{0}) (eqToIso E) t.left ≪≫
    Pseudofunctor.StrongTrans.associator _ _ _ ≪≫ Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) (schemeStackMap W.ι) e ≪≫ (Pseudofunctor.StrongTrans.associator _ _ _).symm ≪≫
    Bicategory.whiskerRightIso (B := SchPseudofunctor.{0}) (eqToIso (schemeStackMap_comp_eq W.ι l).symm) g.left⟩
end HodgeAtoms.Stack
