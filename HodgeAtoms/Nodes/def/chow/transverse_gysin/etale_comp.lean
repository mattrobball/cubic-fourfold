module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.stack_rational_flat_pullback
public import HodgeAtoms.Nodes.«def».stack_layer.representable_with
public import HodgeAtoms.Nodes.«def».stack_layer.separated_space_hom
public import HodgeAtoms.Nodes.«def».stack_layer.holds_via_some_etale_presentation
public import HodgeAtoms.Nodes.«def».stack_layer.users.concepts.representable_open_immersion
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.fibre_product_lift_etale
import HodgeAtoms.Nodes.Concepts.stack_two_fibre_product_cartesian_cell
import HodgeAtoms.Nodes.change.localized_trivial_action_betti_pure_dim
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_restriction_bijective.rank_one.cartesian_finite
import HodgeAtoms.Nodes.«def».chow.is_two_cartesian_swap
import HodgeAtoms.Nodes.«def».chow.principal_cartier_chow_intersection_public.delta_flat
import HodgeAtoms.Nodes.«def».chow.transverse_gysin.etale_flat
import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.is_representable_with_fst
import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.dm_conormal_base_change_iso.chart_map_flat
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composition_representable_etale
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composition_representable_smooth
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composition_representable_surjective
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.gw_nodal_grr.virtual_nodal_grr.section_gysin_theta
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.divisor_transfer.squares
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.pure_comp_of_flat
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.proper_composition.is_proper_stack_comp_sep.comp_space
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.proper_composition.is_proper_stack_comp_sep.separated_comp
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part2.dm_comp_flat_pure_steps
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.affine_obstruction_realization.diagonal_of_scheme
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.schemeStackMap_comp_eq
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.divisor_transfer.regular_flat
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.scheme_map_smooth_of_is_representable_smooth

public section
open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Opposite
open TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack
set_option backward.isDefEq.respectTransparency false

set_option quotPrecheck false
local notation "Iso(" A "," B ";" f "," g ")" => @Iso
  (StackInGroupoids.toSchPseudofunctor A ⟶ StackInGroupoids.toSchPseudofunctor B)
  Pseudofunctor.StrongTrans.homCategory f g

/-- A representable open immersion of stacks is separated. -/
theorem isRepresentableWith_isSeparatedHom_of_openImmersion {F G : SchPseudofunctor.{0}} {f : F.StrongTrans G}
    (hf : representableOpenImmersion G F f) : IsRepresentableWith IsSeparatedHom f := by
  refine ⟨hf.1, hf.2.1, fun T t => ?_⟩
  obtain ⟨R, V, e, hV⟩ := hf.2.2 T t
  refine ⟨R, ?_⟩
  have h : R.toBase = e.hom ≫ yoneda.map (yoneda.preimage (e.inv ≫ R.toBase)) := by
    rw [yoneda.map_preimage, Iso.hom_inv_id_assoc]
  have : Mono R.toBase := by
    rw [h]
    infer_instance
  exact isSeparatedHom_of_mono_presheaf _

/-- The composite of two representable separated maps of stacks is separated. -/
theorem isRepresentableWith_isSeparatedHom_vcomp {X Y Z : StackInGroupoids.{0}} (f : StackInGroupoids.Hom X Y)
    (g : StackInGroupoids.Hom Y Z) (hf : IsRepresentableWith IsSeparatedHom f)
    (hg : IsRepresentableWith IsSeparatedHom g) : IsRepresentableWith IsSeparatedHom (f.vcomp g) := by
  refine ⟨hf.1, hg.2.1, fun T t => ?_⟩
  obtain ⟨R, hR⟩ := hg.2.2 T t
  obtain ⟨Q, φ, hfac, hpb⟩ := spaceRep_vcomp_of_representable f g t hf R
  refine ⟨Q, ?_⟩
  rw [hfac]
  exact isSeparatedHom_comp_of_pullbacks φ R.toBase hpb hR

/-- An étale map followed by a smooth map of pure relative dimension `l` has pure relative dimension `l`. -/
theorem isPureRelativeDimensionDMStacks_vcomp_of_etale {X Y Z : StackInGroupoids.{0}}
    (f : StackInGroupoids.Hom X Y) (g : StackInGroupoids.Hom Y Z)
    (hf : IsRepresentableWith (HoldsViaSome @Etale) f) (hg : IsRepresentableWith (HoldsViaSome @Smooth) g)
    {l : ℕ} (hl : IsPureRelativeDimensionDMStacks g l) : IsPureRelativeDimensionDMStacks (f.vcomp g) l := by
  have hf₀ := (flat_pure_zero_of_representableEtale f hf).2
  have hfs : IsRepresentableWith (HoldsViaSome @Smooth) f := isRepresentableWith_smooth_of_etale hf
  intro T t
  refine ⟨dmStacks_comp_exists_atlas f g (fun b => inferInstance) hf₀ hl T t, fun U p hpE hpS => ?_⟩
  obtain ⟨V, q, hqE, hqS⟩ := (hl T t).1
  let G := twoFibreProductStack g t
  let s₁ : StackInGroupoids.Hom (twoFibreProductStack (f.vcomp g) t) (schemeStack T) :=
    TauCeti.Stack.twoFiberProduct.snd.{1, 0} (f.vcomp g) t
  let s₂ : StackInGroupoids.Hom G (schemeStack T) := TauCeti.Stack.twoFiberProduct.snd.{1, 0} g t
  have c₁ := stackTwoFibreProductCartesianCell_isTwoCartesian (f.vcomp g) t
  have c₂ := stackTwoFibreProductCartesianCell_isTwoCartesian g t
  have s₁s : IsRepresentableWith (HoldsViaSome @Smooth) s₁ :=
    isRepresentableWith_fst_of_isTwoCartesian (isTwoCartesian_swap c₁) (compositionRepresentableSmooth f g hfs hg)
  have s₂s : IsRepresentableWith (HoldsViaSome @Smooth) s₂ :=
    isRepresentableWith_fst_of_isTwoCartesian (isTwoCartesian_swap c₂) hg
  obtain ⟨φ, hφ, ⟨eφ⟩⟩ := exists_isTwoCartesian_of_paste (isTwoCartesian_swap c₂) (Iso.refl _)
    (isTwoCartesian_swap c₁)
  let r : StackInGroupoids.Hom (schemeStack U) G := p.vcomp φ
  have hr : IsRepresentableWith (HoldsViaSome @Etale) r :=
    compositionRepresentableEtale p φ hpE (isRepresentableWith_fst_of_isTwoCartesian hφ hf)
  obtain ⟨W, a, haE, haS⟩ := ((flat_pure_zero_of_representableEtale (Y := G) q hqE).2 U r).1
  have cr := stackTwoFibreProductCartesianCell_isTwoCartesian (Y := G) (X := schemeStack V) q r
  obtain ⟨er⟩ := nonempty_iso_of_isTwoCartesian cr
  let k₁ : StackInGroupoids.Hom (schemeStack W) (schemeStack V) :=
    a.vcomp (TauCeti.Stack.twoFiberProduct.fst.{1, 0} q r)
  let k₂ : StackInGroupoids.Hom (schemeStack W) (schemeStack U) :=
    a.vcomp (TauCeti.Stack.twoFiberProduct.snd.{1, 0} q r)
  have k₁E : IsRepresentableWith (HoldsViaSome @Etale) k₁ :=
    compositionRepresentableEtale a _ haE (isRepresentableWith_fst_of_isTwoCartesian cr hr)
  have k₂E : IsRepresentableWith (HoldsViaSome @Etale) k₂ := compositionRepresentableEtale a _ haE
    (isRepresentableWith_fst_of_isTwoCartesian (isTwoCartesian_swap cr) hqE)
  have k₂S : IsRepresentableWith (HoldsViaSome @Surjective) k₂ := compositionRepresentableSurjective a _ haE haS
    (isRepresentableWith_fst_of_isTwoCartesian (isTwoCartesian_swap cr) hqS)
  -- the maps of schemes
  have qs : IsRepresentableWith (HoldsViaSome @Smooth) (q.vcomp s₂) := compositionRepresentableSmooth q s₂
    (isRepresentableWith_smooth_of_etale hqE) s₂s
  have ps : IsRepresentableWith (HoldsViaSome @Smooth) (p.vcomp s₁) := compositionRepresentableSmooth p s₁
    (isRepresentableWith_smooth_of_etale hpE) s₁s
  have hv := (hl T t).2 V q hqE hqS
  change PureRelativeDimension l (yoneda.preimage (homOfStrongTrans (X := yoneda.obj V) (Y := yoneda.obj T)
    (q.vcomp s₂))) at hv
  change PureRelativeDimension l (yoneda.preimage (homOfStrongTrans (X := yoneda.obj U) (Y := yoneda.obj T)
    (p.vcomp s₁)))
  have g₁E := etale_of_representableEtale_schemeStack k₁ k₁E
  have g₂E := etale_of_representableEtale_schemeStack k₂ k₂E
  have ek₁ := delta_flat_strongTrans_eq_schemeStackMap k₁
  have ek₂ := delta_flat_strongTrans_eq_schemeStackMap k₂
  have eq₁ := delta_flat_strongTrans_eq_schemeStackMap (q.vcomp s₂)
  have eq₂ := delta_flat_strongTrans_eq_schemeStackMap (p.vcomp s₁)
  generalize yoneda.preimage (homOfStrongTrans (X := yoneda.obj V) (Y := yoneda.obj T) (q.vcomp s₂)) = v
    at hv eq₁
  generalize yoneda.preimage (homOfStrongTrans (X := yoneda.obj U) (Y := yoneda.obj T) (p.vcomp s₁)) = μ
    at eq₂ ⊢
  generalize yoneda.preimage (homOfStrongTrans (X := yoneda.obj W) (Y := yoneda.obj V) k₁) = g₁ at g₁E ek₁
  generalize yoneda.preimage (homOfStrongTrans (X := yoneda.obj W) (Y := yoneda.obj U) k₂) = g₂ at g₂E ek₂
  have g₂S : Surjective g₂ := surjective_of_isRepresentableWith_schemeStackMap g₂ (ek₂ ▸ k₂S)
  have vs : Smooth v := schemeMap_smooth_of_isRepresentableSmooth v (by rw [eq₁] at qs; exact qs)
  have μs : Smooth μ := schemeMap_smooth_of_isRepresentableSmooth μ (by rw [eq₂] at ps; exact ps)
  have cell : Iso(schemeStack W, schemeStack T; k₁.vcomp (q.vcomp s₂), k₂.vcomp (p.vcomp s₁)) :=
    (Bicategory.associator (B := SchPseudofunctor.{0}) k₁ q s₂).symm ≪≫
      Bicategory.whiskerRightIso (B := SchPseudofunctor.{0})
        (Bicategory.associator (B := SchPseudofunctor.{0}) a _ q ≪≫
          Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) a er ≪≫
          (Bicategory.associator (B := SchPseudofunctor.{0}) a _ r).symm) s₂ ≪≫
      Bicategory.associator (B := SchPseudofunctor.{0}) k₂ r s₂ ≪≫
      Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) k₂
        (Bicategory.associator (B := SchPseudofunctor.{0}) p φ s₂ ≪≫
          Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) p eφ)
  have comp : g₁ ≫ v = g₂ ≫ μ := by
    rw [ek₁, ek₂, eq₁, eq₂, ← schemeStackMap_comp_eq, ← schemeStackMap_comp_eq] at cell
    exact (delta_flat_preimage_eq_of_iso _ _ (Iso.refl _)).symm.trans (delta_flat_preimage_eq_of_iso _ _ cell)
  have hW : PureRelativeDimension l (g₂ ≫ μ) := by
    rw [← comp]
    exact pureRelativeDimension_comp_of_flat g₁ v 0 l inferInstance inferInstance inferInstance
      (PureRelativeDimension.of_locallyQuasiFinite _) hv
  exact pureRelativeDimension_of_etale_surjective_comp g₂ μ g₂S hW

end HodgeAtoms.Stack
