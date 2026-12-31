module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.stack_cotangent_transitivity_for_composite
import HodgeAtoms.Nodes.Concepts.smooth_atlas_lift_public.IsSmoothAtlasLift.api
import TauCeti.CategoryTheory.Bicategory.Functor.TwoFiberProduct
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.two_fibre_product_deligne_mumford
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.proper_composition.composition_representable_etale_smooth
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composition_representable_surjective
import HodgeAtoms.Nodes.«def».stack_layer.space_rep_first_projection.two_fibre_product_fst_is_representable_with
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.obstruction_theory_cone_embedding.dual_picard_chart_section
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.representability_for_artin_clauses_transport
import HodgeAtoms.Nodes.«def».stack_layer.representable_with.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_qcoh_derived_category
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.artin_stack_public.algebraicSpace_isDeligneMumford
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.repEtale_to_repSmooth
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_presentation_public.ofEtaleAtlas.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.flat_matching.same_base
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.transport.lift.api

public noncomputable section
open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack
universe u
set_option backward.isDefEq.respectTransparency false
local notation "SchemeMap" k:arg => HodgeAtoms.Stack.ofPresheafHom (yoneda.map k)

/-- Pull back the target atlas and take an étale atlas of the resulting DM stack. -/
theorem verticalSmoothAtlasLift {B S : StackInGroupoids.{u}}
    (hB : IsAlgebraicStack B) (hS : IsAlgebraicStack S) (h : StackInGroupoids.Hom B S)
    (hh : IsRepresentableWith (fun _ _ _ => True) h) (a : SmoothAtlas S.toSchPseudofunctor) :
    ∃ (b : SmoothAtlas B.toSchPseudofunctor) (k : b.U ⟶ a.U)
      (e : SchemeMap k ≫ a.map ≅ b.map ≫ h), IsSmoothAtlasLift h a b k e := by
  have dm := twoFibreProductStack_isDeligneMumford (M := schemeStack a.U) a.map h
    (algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj a.U)) hS hB hh
  obtain ⟨U,v,hv,hvs⟩ := dm.exists_etale_atlas
  let s := TauCeti.Stack.twoFiberProduct.swap.{u+1,u} a.map h
  letI : ∀ W, (s.app W).toFunctor.IsEquivalence :=
    fun W => TauCeti.Stack.twoFiberProduct.isEquivalence_swap_app _ _ W
  let r := v ≫ s
  have hr : IsRepresentableWith (HoldsViaSome @Etale) r :=
    (isRepresentableWith_vcomp_equivalence_hom_iff _ s.equivalenceOfIsEquivalence v).mp hv
  have hrs : IsRepresentableWith (HoldsViaSome @Surjective) r :=
    (isRepresentableWith_vcomp_equivalence_hom_iff _ s.equivalenceOfIsEquivalence v).mp hvs
  let p := TauCeti.Stack.twoFiberProduct.fst.{u+1,u} h a.map
  let b : SmoothAtlas B.toSchPseudofunctor :=
    ⟨U, r ≫ p, compositionRepresentableEtaleSmooth r p hr
      (twoFiberProductFst_isRepresentableWith_gen h a.map B.isGroupoid
        (schemeStack a.U).isGroupoid a.isSmooth),
      compositionRepresentableSurjective r p hr hrs
      (twoFiberProductFst_isRepresentableWith_gen h a.map B.isGroupoid
        (schemeStack a.U).isGroupoid a.isSurjective)⟩
  obtain ⟨k, ⟨ek⟩⟩ := exists_schemeStackMap_iso (U := U) (S := a.U)
    (r ≫ TauCeti.Stack.twoFiberProduct.snd.{u+1,u} h a.map)
  refine ⟨b,k,smoothAtlasLiftCell h a b k r (Iso.refl _) ek, ?_⟩
  exact (isSmoothAtlasLift_iff _ _ _ _ _).mpr
    ⟨r, Iso.refl _, ek, rfl, repEtale_to_repSmooth r hr, hrs⟩

/-- Choose the two presentations over compatible base atlases and refine the source only. -/
theorem verticalCotangentTransitivity {X B S : StackInGroupoids.{u}}
    (hX : IsDeligneMumford X) (hB : IsAlgebraicStack B) (hS : IsAlgebraicStack S)
    (g : StackInGroupoids.Hom X B) (h : StackInGroupoids.Hom B S)
    (hh : IsRepresentableWith (fun _ _ _ => True) h) (a : SmoothAtlas S.toSchPseudofunctor) :
    ∃ (G : RelativeDmCotangentPresentation g) (F : RelativeDmCotangentPresentation (g.vcomp h)),
      Nonempty (StackCotangentTransitivityForComposite g h hX hB hS G F) := by
  obtain ⟨U,v,hv,hvs⟩ := hX.exists_etale_atlas
  let F := RelativeDmCotangentPresentation.ofEtaleAtlas (f := g.vcomp h) hS a v hv hvs
  obtain ⟨b,k,e,he⟩ := verticalSmoothAtlasLift hB hS h hh F.base
  have hex : ∃ G : RelativeDmCotangentPresentation g, G.base = b :=
    ⟨RelativeDmCotangentPresentation.ofEtaleAtlas hB b v hv hvs,
     RelativeDmCotangentPresentation.ofEtaleAtlas_base hB b v hv hvs⟩
  obtain ⟨G,hG⟩ := hex
  subst b
  obtain ⟨G',P,hb,hk,hc⟩ := relativeDmCotangentCommonRefinement_fixedBase F G
    (𝟙 X.toSchPseudofunctor) h (Bicategory.leftUnitor (B := SchPseudofunctor.{u}) (g.vcomp h)) k e
  refine ⟨G',F,stackCotangentTransitivity_of_lift hX hB hS G' F P ?_⟩
  suffices ∀ (d : SmoothAtlas B.toSchPseudofunctor) (hb : d = G.base)
      (l : d.U ⟶ F.base.U) (w : SchemeMap l ≫ F.base.map ≅ d.map ≫ h),
      l = eqToHom (congrArg SmoothAtlas.U hb) ≫ k → HEq w e →
        IsSmoothAtlasLift h F.base d l w from this G'.base hb _ _ hk hc
  rintro d rfl l w hl hw
  simp only [eqToHom_refl, Category.id_comp] at hl
  subst l
  cases eq_of_heq hw
  exact he

end HodgeAtoms.Stack
