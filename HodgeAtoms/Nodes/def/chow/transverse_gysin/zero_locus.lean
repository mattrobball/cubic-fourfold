module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chern_operations_dm_stacks
public import HodgeAtoms.Nodes.«def».algebraic_vector_bundle_total_space_zero_section
public import HodgeAtoms.Nodes.«def».chow.stack_rational_pushforward
public import HodgeAtoms.Nodes.«def».chow.stack_regular_closed_immersion_codimension
public import HodgeAtoms.Nodes.«def».chow.principal_cartier_chow_intersection
public import HodgeAtoms.Nodes.«def».stack_layer.dimension_at_geometric_point
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.behrend_fantechi_zero_section_class.closed_substack_fundamental_chow_class
public import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.stack_top_is_closed_substack.top
public import Mathlib.Basic.Complex.Basic
import HodgeAtoms.Nodes.«def».chow.transverse_gysin.two_sections
import HodgeAtoms.Nodes.«def».chow.transverse_gysin.section_agreement
import HodgeAtoms.Nodes.«def».chow.virtual_localization.induced_normal_cone_embedding_exists.section_of_charts
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.obstruction_bundle_summand.zero_section_cone.points
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.obstruction_bundle_summand.zero_section_cone.standard_section
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_self_intersection.compl_nowhere_vanishing
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_self_intersection.zero_section_closed_immersion
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_self_intersection.section_closed_stack
import HodgeAtoms.Nodes.«def».chow.eg_pair_pullbacks_bijective.bundle_over_field
import HodgeAtoms.Nodes.«def».chow.eg_pair_pullbacks_bijective.bundle_proj_flat_over_field
import HodgeAtoms.Nodes.«def».vector_bundle_projective_completion_chart_package_public.vectorBundleZeroSectionOver.api
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.proper_morphism_dm_stacks.of_closed_immersion
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.bundle_projection_smooth
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.bundle_projection_representable_affine
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.stack_div_eq_nfc_of_anchor.separated_hom_of_presheaf_is_separated
import HodgeAtoms.Nodes.«def».stack_layer.representable_with.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.behrend_fantechi_zero_section_class.cone_zero_section_presentation_independence.assembly_helpers
import HodgeAtoms.Nodes.«def».chow.deformation_specialization_exists_public.rationalChowReindex
import HodgeAtoms.Nodes.«def».chow.stack_regular_closed_immersion_codimension.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.forgetting.forgetting_section_divisors_proper

public section
open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Opposite
open Pseudofunctor.CoGrothendieck
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack
set_option autoImplicit false
set_option quotPrecheck false
local notation "S₀" => Spec (CommRingCat.of ℂ)
/-- The value of a map of stacks at an object. -/
local notation "val(" f "," T "," x ")" => (Pseudofunctor.StrongTrans.app f ⟨op T⟩).toFunctor.obj x
/-- The global sections of a bundle on a stack. -/
local notation "Γ(" E ")" => Functor.sections (PresheafOfModules.presheaf (SheafOfModules.val
  (StackFiniteLocallyFreeModule.carrier E)) ⋙ CategoryTheory.forget AddCommGrpCat)

/-- **A section as a map to the total space.** A global section of a bundle gives a section of a total space, and
the two sections agree at a point exactly when the given section vanishes there. -/
theorem exists_bundle_section_map (X : StackInGroupoids.{0}) (hX : IsDeligneMumford X) (r : ℕ)
    (E : StackFiniteLocallyFreeModule X)
    (hE : ∀ (x : X.toSchPseudofunctor.CoGrothendieck) (t : x.base), (E.pullback x).rank t = r) (s : Γ(E)) :
    ∃ (V : AlgebraicVectorBundleTotalSpaceZeroSection X hX r E) (τ : StackInGroupoids.Hom X V.total),
      τ.vcomp V.proj = 𝟙 X.toSchPseudofunctor ∧
      ∀ (T : Scheme.{0}) (x : X.toSchPseudofunctor.obj ⟨op T⟩),
        s.1 (op ⟨T, x⟩) = (0 : E.carrier.val.obj (op ⟨T, x⟩)) ↔ Nonempty (val(V.zero,T,x) ≅ val(τ,T,x)) := by
  obtain ⟨V, hV⟩ := exists_bundle_with_maps_of_sections X hX r E hE
  let I : X.toSchPseudofunctor.CoGrothendieck ⥤ X.toSchPseudofunctor.CoGrothendieck :=
    map (𝟙 X.toSchPseudofunctor)
  obtain ⟨τ, hτ, hs⟩ := hV (Y := X) (𝟙 X.toSchPseudofunctor) ⟨fun y => s.1 (I.op.obj y), fun f => s.2 (I.op.map f)⟩
  refine ⟨V, τ, hτ, fun T x => ?_⟩
  let y : X.toSchPseudofunctor.CoGrothendieck := ⟨T, x⟩
  have hI : I.obj y = y := Functor.congr_obj (map_id_eq X.toSchPseudofunctor) y
  obtain ⟨h, hy⟩ := hs y
  have zero_transport : ∀ {a b : X.toSchPseudofunctor.CoGrothendieck} (k : a = b),
      (s.1 (op b) = (0 : E.carrier.val.obj (op b)) ↔
        (E.carrier.val.presheaf ⋙ CategoryTheory.forget AddCommGrpCat).map (eqToHom k).op (s.1 (op b)) =
          (0 : E.carrier.val.obj (op a))) := by
    rintro a _ rfl
    have hk : (E.carrier.val.presheaf ⋙ CategoryTheory.forget AddCommGrpCat).map (eqToHom (rfl : a = a)).op
        (s.1 (op a)) = s.1 (op a) :=
      ConcreteCategory.congr_hom
        ((E.carrier.val.presheaf ⋙ CategoryTheory.forget AddCommGrpCat).map_id (op a)) (s.1 (op a))
    exact iff_of_eq (congrArg (fun t : E.carrier.val.obj (op a) => t = 0) hk.symm)
  have h0 : s.1 (op y) = (0 : E.carrier.val.obj (op y)) ↔ s.1 (op (I.obj y)) = (0 : E.carrier.val.obj (op (I.obj y))) := by
    rw [hI]
  have h1 : s.1 (op y) = (0 : E.carrier.val.obj (op y)) ↔
      V.universal.1 (op ((map τ).obj y)) = (0 : E.carrier.val.obj (op ((map V.proj).obj ((map τ).obj y)))) :=
    h0.trans ((zero_transport h).trans (iff_of_eq
      (congrArg (fun t : E.carrier.val.obj (op ((map V.proj).obj ((map τ).obj y))) => t = 0) hy.symm)))
  have hp : Nonempty (val(V.proj,T,val(τ,T,x)) ≅ x) :=
    nonempty_value_iso (f := τ.vcomp V.proj) (g := 𝟙 X.toSchPseudofunctor) ⟨eqToIso hτ⟩ T x
  refine h1.trans ⟨fun k => ?_, fun ⟨k⟩ => universal_eq_zero_of_iso V x _ k.symm⟩
  obtain ⟨l⟩ := nonempty_iso_zero_of_universal_eq_zero V (val(τ,T,x)) k
  obtain ⟨p⟩ := hp
  exact ⟨(V.zero.app ⟨op T⟩).toFunctor.mapIso p.symm ≪≫ l⟩

/-- **The top Chern class is the class of the zero locus.** Let `E` be a bundle of rank `r` on a stack `X` of pure
dimension `n`, `s` a section of `E`, and `v : S ⟶ X` a regular closed immersion of codimension `r` onto the zero
locus of `s`. Then the top Chern class of `E` capped with the fundamental class of `X` is the image of the
fundamental class of `S`. -/
theorem chernOperations_eq_push_of_zeroLocus {X S : StackOver S₀} (hX : IsSeparatedDMFiniteType X)
    (hS : IsSeparatedDMFiniteType S) (r : ℕ) (E : StackFiniteLocallyFreeModule X.X)
    (hE : ∀ (x : X.X.toSchPseudofunctor.CoGrothendieck) (t : x.base), (E.pullback x).rank t = r) (s : Γ(E))
    (v : StackOver.Hom S X) (hv : IsStackRegularClosedImmersionOfCodimension r v.left)
    (hs : ∀ (T : Scheme.{0}) (x : X.X.toSchPseudofunctor.obj ⟨op T⟩),
      (∃ y : S.X.toSchPseudofunctor.obj ⟨op T⟩, Nonempty (val(v.left,T,y) ≅ x)) ↔
        s.1 (op ⟨T, x⟩) = (0 : E.carrier.val.obj (op ⟨T, x⟩)))
    (n : ℤ) (hn : 0 ≤ n) (hdim : ∀ x : GeometricPoint X.X, HasDimensionAt X x n)
    (hp : IsProperMorphismDMStacks hS hX v) :
    chernOperationsDMStacks X hX E r hE r n (closedSubstackFundamentalChowClass X hX (ClosedSubstack.top _) n) =
      chowProperPushforward ℂ (n - (r : ℤ)) hS hX v hp
        (closedSubstackFundamentalChowClass S hS (ClosedSubstack.top _) (n - (r : ℤ))) := by
  obtain ⟨V, τ, hτ, hz⟩ := exists_bundle_section_map X.X hX.1 r E hE s
  let P := bundleTotalSpace hX.1 V
  let f : StackOver.Hom P X := bundleProj hX.1 V
  have hP : IsSeparatedDMFiniteType P := bundleTotalSpace_isSeparatedDMFiniteType_overBase X hX r E V
  obtain ⟨hfl, hr⟩ := bundleProjection_flatPureRelativeDimension_overBase X hX r E V
  have hfs : IsRepresentableWith (HoldsViaSome @Smooth) f.left := bundleProjection_smooth X hX r E V
  let z : StackOver.Hom X P := vectorBundleZeroSectionOver X hX.1 E V
  have hzl : z.left = V.zero := vectorBundleZeroSectionOver_left X hX.1 E V
  have hzc : IsClosedImmersion z.left := vectorBundleZeroSectionOver_isClosedImmersion X hX.1 r E V
  have hzp : IsProperMorphismDMStacks hX hP z := isProperMorphismDMStacks_of_isClosedImmersion hX hP z hzc
  let t : StackOver.Hom X P := Over.homMk τ (by
    change τ.vcomp (V.proj.vcomp X.toBase) = X.toBase
    exact (stackInGroupoidsCategory.assoc τ V.proj X.toBase).symm.trans
      ((congrArg (fun k : StackInGroupoids.Hom X.X X.X => k.vcomp X.toBase) hτ).trans
        (stackInGroupoidsCategory.id_comp X.toBase)))
  have hsep : IsRepresentableWith IsSeparatedHom f.left := by
    have ha := bundleProjection_representableAffine X hX r E V
    obtain ⟨h₁, h₂, h₃⟩ := (isRepresentableWith_iff V.proj).mp ha
    refine (isRepresentableWith_iff V.proj).mpr ⟨h₁, h₂, fun T t => ?_⟩
    obtain ⟨R, hR⟩ := h₃ T t
    refine ⟨R, isSeparatedHom_of_presheaf_isSeparated _ ⟨hR.rep, fun a b g fst snd sq => ?_⟩⟩
    have : IsAffineHom snd := hR.property g fst snd sq
    infer_instance
  have htc : IsClosedImmersion t.left := isClosedImmersion_of_isSeparated_section_stack
    (@eqToIso (X.X.toSchPseudofunctor ⟶ X.X.toSchPseudofunctor) Pseudofunctor.StrongTrans.homCategory _ _ hτ) hsep
  have ez : Nonempty (@Iso (X.X.toSchPseudofunctor ⟶ X.X.toSchPseudofunctor)
      Pseudofunctor.StrongTrans.homCategory (z.left.vcomp f.left) (𝟙 X.X.toSchPseudofunctor)) := by
    rw [hzl]; exact ⟨eqToIso V.proj_zero⟩
  have sq := isTwoCartesian_of_sections_agree f z t htc ez ⟨eqToIso hτ⟩ v
    ((isStackRegularClosedImmersionOfCodimension_iff r _).mp hv).1
    (fun T x => (hs T x).trans ((hz T x).trans (by rw [hzl]; exact Iff.rfl)))
  have hc := zeroSection_selfIntersection_eq_topChern X hX r E V hP hfl hr hzp n
    (closedSubstackFundamentalChowClass X hX (ClosedSubstack.top _) n)
  refine (hc.symm).trans ?_
  exact eq_push_of_two_sections hP hX hS f hfs hfl hr z t htc ez ⟨eqToIso hτ⟩ v sq hv n hn hdim hzp hp _ (by omega)
    (rationalChowFlatPullback_rationalChowZeroSectionGysin X hX r E V hP hfl hr (n - (r : ℤ)) _)

end HodgeAtoms.Stack
