module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.structure_sheaf_comparison
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_finite_locally_free_to_etale_map
public import HodgeAtoms.Nodes.def.locally_free_section_zero_substack.stack_tautological_line_subbundle.stackFiniteLocallyFree_pullback
import HodgeAtoms.Nodes.«def».vector_bundle_projective_completion_chart_package.stack_module_direct_sum_public.stackFiniteLocallyFree_pullbackMap
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.big_flat_to_small_etale_canonical
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_symmetric_monoidal.child1
public import Mathlib.Algebra.Category.Grp.Ulift
import HodgeAtoms.Nodes.Concepts.relative_behrend_fantechi_cone_presentation_public.slice_model.realized_cone.dual_sections
import HodgeAtoms.Nodes.Concepts.bf_marked_cone_common_bundle.linear_marking
import HodgeAtoms.Nodes.def.stack_layer.cogrothendieck_precomp.is_equivalence
import HodgeAtoms.Nodes.Concepts.relative_behrend_fantechi_cone_presentation_public.slice_model.realized_cone.site_match
import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.Cat

public import HodgeAtoms.Nodes.Concepts.bf_marked_cone_common_bundle.class_assembly
import HodgeAtoms.Nodes.Concepts.bf_marked_cone_common_bundle.sections
import HodgeAtoms.Nodes.Concepts.bf_marked_cone_common_bundle.slice_adjunction
import HodgeAtoms.Nodes.Concepts.bf_marked_cone_common_bundle.marked_adjunction
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_open_restriction_cone_witness.geometry
public import HodgeAtoms.Nodes.Concepts.bf_marked_cone_common_bundle.flat_assembly
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.marked_epi
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.marked_flat_epi
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.marked_derived_epi
import HodgeAtoms.Nodes.Concepts.bf_marked_cone_common_bundle.flat_assembly.api
public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

variable {S : Scheme.{0}} (F : Pseudofunctor (LocallyDiscrete (Over S)ᵒᵖ) Cat.{0, 1})
  (hF : ∀ U : (Over S)ᵒᵖ, IsGroupoid (F.obj ⟨U⟩))
  (hStk : F.IsStack (Scheme.fppfTopology.over S))
  (site : @StackBigFlatSite S F (fun T => hF (op T)))

set_option quotPrecheck false
local notation "Msl" => (StackOver.ofSlice F hF hStk).X
local notation "Rfl" => site.structureSheafAsSmall.{0, 1, 1}
local notation "Rsl" => structureSheafCommRing (sliceExtension F)
local notation "basePts" => sliceExtensionTotalComparison F ⋙ (AsSmall.up : _ ⥤ AsSmall.{1} F.CoGrothendieck)
local notation "comm(" X ")" => SheafOfModules.restrictScalars (structureSheafComparison X).hom

local notation "FlatMod" => SheafOfModules.{1} (ringCatSheaf Rfl)
local notation "pts(" e ")" => Pseudofunctor.CoGrothendieck.map (Bicategory.Equivalence.inv e) ⋙ basePts
attribute [local instance] smallEtaleHasDerivedCategory CategoryTheory.uliftCategory

set_option backward.isDefEq.respectTransparency false in
theorem markedConeSectionEpiExtension_of_flat_markings {k : Type} [Field k]
    {X B B₂ : StackOver (Spec (CommRingCat.of k))} {b b₂ : ℤ}
    (hX : IsSeparatedDMFiniteType X) (hB : SmoothAlgebraicStackOfDimension B b)
    (p : StackOver.Hom X B) (E : RelativePerfectObstructionTheory p.left hX.1 hB.1)
    (hB₂ : SmoothAlgebraicStackOfDimension B₂ b₂) (p₂ : StackOver.Hom X B₂)
    (E₂ : RelativePerfectObstructionTheory p₂.left hX.1 hB₂.1)
    {r₁ r₀ s₁ s₀ : ℕ} (G : BehrendFantechiConeWitness hX hB p E r₁ r₀)
    (H : BehrendFantechiConeWitness hX hB₂ p₂ E₂ s₁ s₀)
    (hM : IsDeligneMumford Msl)
    (v : Sheaf.RingedToposMorphism Rsl Rfl)
    (hv : IsCanonicalBigFlatToSmallEtaleRingedTopos F hF hStk site hM v)
    (u : Bicategory.Equivalence (Msl).toSchPseudofunctor X.X.toSchPseudofunctor)
    [HasDerivedCategory.{1} (FlatMod)]
    (C D : CochainComplex (FlatMod) ℤ) [C.IsStrictlyGE 0] [C.IsStrictlyLE 1]
    [D.IsStrictlyGE 0] [D.IsStrictlyLE 1] (e : DerivedCategory.Q.obj C ⟶ DerivedCategory.Q.obj D)
    [Epi ((DerivedCategory.homologyFunctor (FlatMod) 1).map e)]
    (M : StackFiniteLocallyFreeModule X.X)
    (hm : EtaleModuleHasRank (stackFiniteLocallyFree_toEtale M) s₀)
    (sD0 : M.carrier.val.presheaf ⋙ AddCommGrpCat.uliftFunctor.{1} ≅ (pts(u)).op ⋙ (D.X 0).val.presheaf)
    (hsD0 : IsLinearFlatMarking F hF hStk site u M (D.X 0) sD0)
    (sC1 : G.M₁.carrier.val.presheaf ⋙ AddCommGrpCat.uliftFunctor.{1} ≅ (pts(u)).op ⋙ (C.X 1).val.presheaf)
    (hsC1 : IsLinearFlatMarking F hF hStk site u G.M₁ (C.X 1) sC1)
    (sD1 : H.M₁.carrier.val.presheaf ⋙ AddCommGrpCat.uliftFunctor.{1} ≅ (pts(u)).op ⋙ (D.X 1).val.presheaf)
    (hsD1 : IsLinearFlatMarking F hF hStk site u H.M₁ (D.X 1) sD1)
    (P : ∀ x : X.X.toSchPseudofunctor.CoGrothendieck,
      ((DerivedCategory.homologyFunctor (FlatMod) 1).obj
        (DerivedCategory.Q.obj D)).val.obj (op ((pts(u)).obj x)) → Prop) :
    let a := derivedCycleClass C (𝟙 (C.X 1))
      ((C.isZero_of_isStrictlyLE 1 2 (by decide)).eq_of_tgt _ _) ≫
        (DerivedCategory.homologyFunctor (FlatMod) 1).map e
    let b' := derivedCycleClass D (𝟙 (D.X 1))
      ((D.isZero_of_isStrictlyLE 1 2 (by decide)).eq_of_tgt _ _)
    (∀ z : G.V₁.total.toSchPseudofunctor.CoGrothendieck,
      let x := (Pseudofunctor.CoGrothendieck.map G.V₁.proj).obj z
      (G.presentation.cone.subcone.inverseImage (G.bundleEq ▸ G.presentation.quotient).left).objects.prop
        ⟨op z.base⟩ z.fiber ↔ P x (a.val.app (op ((pts(u)).obj x)) (sC1.hom.app (op x) (ULift.up (G.V₁.universal.1 (op z)))))) →
    (∀ z : H.V₁.total.toSchPseudofunctor.CoGrothendieck,
      let x := (Pseudofunctor.CoGrothendieck.map H.V₁.proj).obj z
      (H.presentation.cone.subcone.inverseImage (H.bundleEq ▸ H.presentation.quotient).left).objects.prop
        ⟨op z.base⟩ z.fiber ↔ P x (b'.val.app (op ((pts(u)).obj x)) (sD1.hom.app (op x) (ULift.up (H.V₁.universal.1 (op z)))))) →
    ∃ (N : StackFiniteLocallyFreeModule X.X)
      (π : N.carrier ⟶ G.M₁.carrier) (ρ : N.carrier ⟶ H.M₁.carrier),
      (∀ x t, (N.pullback x).rank t = r₁ + s₀) ∧
      Epi (stackFiniteLocallyFree_toEtaleMap π) ∧ Epi (stackFiniteLocallyFree_toEtaleMap ρ) ∧
      ∀ (U : StackOver (Spec (CommRingCat.of k)))
        (g₀ : StackOver.Hom U ⟨G.V₁.total, G.V₁.proj.vcomp X.toBase⟩)
        (h₀ : StackOver.Hom U ⟨H.V₁.total, H.V₁.proj.vcomp X.toBase⟩)
        (g : StackOver.Hom U G.presentation.bundle) (h : StackOver.Hom U H.presentation.bundle),
        g = G.bundleEq.symm ▸ g₀ → h = H.bundleEq.symm ▸ h₀ →
        ∀ (y : U.X.toSchPseudofunctor.CoGrothendieck)
          (x : X.X.toSchPseudofunctor.CoGrothendieck) (s : N.carrier.val.obj (op x)),
          (∃ e : (Pseudofunctor.CoGrothendieck.map G.V₁.proj).obj
              ((Pseudofunctor.CoGrothendieck.map g₀.left).obj y) =
              x,
            G.V₁.universal.1 (op ((Pseudofunctor.CoGrothendieck.map g₀.left).obj y)) =
              (G.M₁.carrier.val.presheaf ⋙ CategoryTheory.forget AddCommGrpCat).map
                (eqToHom e).op (π.val.app _ s)) →
          (∃ e : (Pseudofunctor.CoGrothendieck.map H.V₁.proj).obj
              ((Pseudofunctor.CoGrothendieck.map h₀.left).obj y) =
              x,
            H.V₁.universal.1 (op ((Pseudofunctor.CoGrothendieck.map h₀.left).obj y)) =
              (H.M₁.carrier.val.presheaf ⋙ CategoryTheory.forget AddCommGrpCat).map
                (eqToHom e).op (ρ.val.app _ s)) →
          (((G.presentation.cone.subcone.inverseImage G.presentation.quotient.left).inverseImage
            g.left).objects.prop ⟨op y.base⟩ y.fiber ↔
          ((H.presentation.cone.subcone.inverseImage H.presentation.quotient.left).inverseImage
            h.left).objects.prop ⟨op y.base⟩ y.fiber) := by
  intro a b' testG testH
  let L := comm(X.X) ⋙ Sheaf.modulePullback (structureSheafCommRing X.X.toSchPseudofunctor)
      Rsl (inducedEtaleRingedToposMorphism u.hom hX.1 hM) ⋙ Sheaf.modulePullback Rsl Rfl v
  obtain ⟨R, hR, adj, unit, ex⟩ := markedSliceAdjunction F hF hStk site hX.1 hM v hv u
  obtain ⟨c, nat, lin⟩ := exists_markedFlatSections F hF hStk site hX.1 hM v hv u
  have lift := fun (Y : StackFiniteLocallyFreeModule X.X) (Z : FlatMod) s =>
    markedFlatIso F hF hStk site u Y (L.obj (stackFiniteLocallyFree_toEtale Y)) Z (c Y) s
      ((IsLinearFlatMarking.iff F hF hStk site u Y _ (c Y)).mpr (lin Y))
  obtain ⟨i, hi⟩ := lift G.M₁ _ sC1 hsC1
  obtain ⟨j, hj⟩ := lift H.M₁ _ sD1 hsD1
  obtain ⟨j₀, -⟩ := lift M _ sD0 hsD0
  have := unit M
  have := unit G.M₁
  have := unit H.M₁
  obtain ⟨d, hd⟩ := markedAdjunctionIso L R adj _ _ j₀
  have : R.IsRightAdjoint := adj.isRightAdjoint
  have : L.IsLeftAdjoint := adj.isLeftAdjoint
  have : R.Additive := Functor.additive_of_preserves_binary_products _
  have : Limits.PreservesBinaryBiproducts L := Limits.preservesBinaryBiproducts_of_preservesBinaryCoproducts L
  have : L.Additive := Functor.additive_of_preservesBinaryBiproducts L
  have hD : IsIso (adj.counit.app (D.X 0)) := by
    have : IsIso (L.map d.inv ≫ adj.counit.app (D.X 0)) := hd.symm ▸ j₀.isIso_hom
    exact IsIso.of_isIso_comp_left (L.map d.inv) _
  obtain ⟨N, π, ρ, hn, hπ, hρ, eq⟩ := realizeMarkedDerivedEpiExtension X hX.1
    G.M₁ H.M₁ G.V₁.rank_eq H.V₁.rank_eq C D e R (etaleModuleHasRank_of_iso d.symm hm)
    L adj hD i j (fun _ _ _ h => ex _ h M sD0)
  have hu : (Pseudofunctor.CoGrothendieck.map u.inv).IsEquivalence :=
    coGrothendieckMap_isEquivalence u.inv (fun a => by
      rw [← u.appEquivalence_inverse a]
      infer_instance)
  let K := (AsSmall.down : AsSmall.{1} F.CoGrothendieck ⥤ _).inducedTopology site.siteTopology
  let J := (Pseudofunctor.CoGrothendieck.forget X.X.toSchPseudofunctor).restrictedTopology
    Scheme.fppfTopology
  have : (pts(u)).IsDenseSubsite J K := pointsToBigFlat_isDenseSubsite F hF site u.inv hu
  have : Epi ρ := epi_of_markedFlatSections K (pts(u))
    (L.map (stackFiniteLocallyFree_toEtaleMap ρ)) ρ (c N) (c H.M₁) (nat N H.M₁ ρ)
  refine ⟨N, π, ρ, hn, hπ, stackFiniteLocallyFree_toEtaleMap_epi hX.1 ρ, ?_⟩
  intro U g₀ h₀ g h hg hh y x z hz ht
  have eg := markedConeMembership_of_universal G
    (fun t m => P t (a.val.app (op ((pts(u)).obj t)) (sC1.hom.app (op t) (ULift.up m))))
    testG g₀ g hg y x (π.val.app _ z) hz
  have eh := markedConeMembership_of_universal H
    (fun t m => P t (b'.val.app (op ((pts(u)).obj t)) (sD1.hom.app (op t) (ULift.up m))))
    testH h₀ h hh y x (ρ.val.app _ z) ht
  refine eg.trans (Iff.trans (iff_of_eq (congrArg (P x) ?_)) eh.symm)
  change L.map (stackFiniteLocallyFree_toEtaleMap π) ≫ i.hom ≫ a =
    L.map (stackFiniteLocallyFree_toEtaleMap ρ) ≫ j.hom ≫ b' at eq
  have he := congrArg (fun f => f.val.app (op ((pts(u)).obj x))
    ((c N).hom.app (op x) (ULift.up z))) eq
  change a.val.app _ (i.hom.val.app _ ((L.map (stackFiniteLocallyFree_toEtaleMap π)).val.app _
      ((c N).hom.app (op x) (ULift.up z)))) =
    b'.val.app _ (j.hom.val.app _ ((L.map (stackFiniteLocallyFree_toEtaleMap ρ)).val.app _
      ((c N).hom.app (op x) (ULift.up z)))) at he
  erw [nat N G.M₁ π x z, nat N H.M₁ ρ x z, hi, hj] at he
  exact he

end HodgeAtoms.Stack
