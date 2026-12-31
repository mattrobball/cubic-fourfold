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

def IsLinearFlatMarking {X : StackInGroupoids.{0}}
    (e : Bicategory.Equivalence (Msl).toSchPseudofunctor X.toSchPseudofunctor)
    (N : StackFiniteLocallyFreeModule X) (D : FlatMod)
    (s : N.carrier.val.presheaf ⋙ AddCommGrpCat.uliftFunctor.{1} ≅ (pts(e)).op ⋙ D.val.presheaf) : Prop :=
    let b := pts(e)
    ∀ x : X.toSchPseudofunctor.CoGrothendieck,
        ∃ h : (site.structureSheafAsSmall.{0, 1, 1}).obj.obj (op (b.obj x)) =
            CommRingCat.of (ULift.{1} (Scheme.Γ.obj (op x.base))),
          ∀ (a : (ringCatSheaf (StackBigFlatSite.structureSheaf X.toSchPseudofunctor
              X.isGroupoid)).obj.obj (op x)) (m : N.carrier.val.obj (op x)),
            s.hom.app (op x) (ULift.up (a • m)) =
              (show (ringCatSheaf site.structureSheafAsSmall.{0, 1, 1}).obj.obj
                  (op (b.obj x)) from eqToHom h.symm (ULift.up a)) •
                (show D.val.obj (op (b.obj x)) from s.hom.app (op x) (ULift.up m))

set_option backward.isDefEq.respectTransparency false in
theorem markedFlatIso {X : StackInGroupoids.{0}}
    (e : Bicategory.Equivalence (Msl).toSchPseudofunctor X.toSchPseudofunctor)
    (N : StackFiniteLocallyFreeModule X) (B D : FlatMod)
    (c : N.carrier.val.presheaf ⋙ AddCommGrpCat.uliftFunctor.{1} ≅ (pts(e)).op ⋙ B.val.presheaf)
    (s : N.carrier.val.presheaf ⋙ AddCommGrpCat.uliftFunctor.{1} ≅ (pts(e)).op ⋙ D.val.presheaf)
    (hc : IsLinearFlatMarking F hF hStk site e N B c)
    (hs : IsLinearFlatMarking F hF hStk site e N D s) :
    let b := pts(e)
      ∃ i : B ≅ D, ∀ (x : X.toSchPseudofunctor.CoGrothendieck)
          (m : N.carrier.val.obj (op x)),
        i.hom.val.app (op (b.obj x)) (c.hom.app (op x) (ULift.up m)) =
          (show D.val.obj (op (b.obj x)) from s.hom.app (op x) (ULift.up m)) := by
  intro b
  let L := N.carrier.val.presheaf ⋙ AddCommGrpCat.uliftFunctor.{1}
  have : (Pseudofunctor.CoGrothendieck.map e.inv).IsEquivalence :=
    coGrothendieckMap_isEquivalence e.inv (fun a => by
      rw [← e.appEquivalence_inverse a]
      infer_instance)
  have : b.IsEquivalence := pointsToBigFlat_isEquivalence F (X := X) e.inv
    (by infer_instance)
  suffices H : ∃ i : B ≅ D, ∀ (z : X.toSchPseudofunctor.CoGrothendieckᵒᵖ) (m : L.obj z),
      i.hom.val.app (b.op.obj z) (c.hom.app z m) =
        (show D.val.obj (b.op.obj z) from s.hom.app z m) by
    obtain ⟨i, hi⟩ := H
    exact ⟨i, fun x m => hi (op x) (ULift.up m)⟩
  apply exists_iso_of_linear_sections_on_equivalence b L B D c s
  intro z a m
  obtain ⟨h, h₁⟩ := hc z.unop
  obtain ⟨hD, h₂⟩ := hs z.unop
  obtain ⟨u, hu⟩ := (ConcreteCategory.bijective_of_isIso
    (eqToHom h.symm : CommRingCat.of (ULift.{1} (Scheme.Γ.obj (op z.unop.base))) ⟶ _)).2 a
  let r : (ringCatSheaf (StackBigFlatSite.structureSheaf X.toSchPseudofunctor
    X.isGroupoid)).obj.obj z := u.down
  let n : N.carrier.val.obj z := m.down
  refine ⟨ULift.up (r • n), ?_, ?_⟩
  · exact (h₁ r n).trans (congrArg (fun y : (ringCatSheaf site.structureSheafAsSmall.{0, 1, 1}).obj.obj
      (b.op.obj z) => y • (show B.val.obj (b.op.obj z) from c.hom.app z m)) hu)
  · exact (h₂ r n).trans (congrArg (fun y : (ringCatSheaf site.structureSheafAsSmall.{0, 1, 1}).obj.obj
      (b.op.obj z) => y • (show D.val.obj (b.op.obj z) from s.hom.app z m)) hu)

theorem markedConeSectionExtension_of_flat_markings {k : Type} [Field k]
    {X B : StackOver (Spec (CommRingCat.of k))} {b : ℤ}
    (hX : IsSeparatedDMFiniteType X) (hB : SmoothAlgebraicStackOfDimension B b)
    (p : StackOver.Hom X B) (E E₂ : RelativePerfectObstructionTheory p.left hX.1 hB.1)
    {r₁ r₀ s₁ s₀ : ℕ} (G : BehrendFantechiConeWitness hX hB p E r₁ r₀)
    (H : BehrendFantechiConeWitness hX hB p E₂ s₁ s₀)
    (hM : IsDeligneMumford Msl)
    (v : Sheaf.RingedToposMorphism Rsl Rfl)
    (hv : IsCanonicalBigFlatToSmallEtaleRingedTopos F hF hStk site hM v)
    (u : Bicategory.Equivalence (Msl).toSchPseudofunctor X.X.toSchPseudofunctor)
    [HasDerivedCategory.{1} (FlatMod)]
    (C D : CochainComplex (FlatMod) ℤ) [C.IsStrictlyGE 0] [C.IsStrictlyLE 1]
    [D.IsStrictlyGE 0] [D.IsStrictlyLE 1] (e : DerivedCategory.Q.obj C ≅ DerivedCategory.Q.obj D)
    (N M : StackFiniteLocallyFreeModule X.X)
    (hn : EtaleModuleHasRank (stackFiniteLocallyFree_toEtale N) r₀)
    (hm : EtaleModuleHasRank (stackFiniteLocallyFree_toEtale M) s₀)
    (sC0 : N.carrier.val.presheaf ⋙ AddCommGrpCat.uliftFunctor.{1} ≅ (pts(u)).op ⋙ (C.X 0).val.presheaf)
    (hsC0 : IsLinearFlatMarking F hF hStk site u N (C.X 0) sC0)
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
        (DerivedCategory.homologyFunctor (FlatMod) 1).map e.hom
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
      (∀ x t, (N.pullback x).rank t = s₁ + r₀) ∧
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
    markedFlatIso F hF hStk site u Y (L.obj (stackFiniteLocallyFree_toEtale Y)) Z (c Y) s (lin Y)
  obtain ⟨i, hi⟩ := lift G.M₁ _ sC1 hsC1
  obtain ⟨j, hj⟩ := lift H.M₁ _ sD1 hsD1
  obtain ⟨i₀, -⟩ := lift N _ sC0 hsC0
  obtain ⟨j₀, -⟩ := lift M _ sD0 hsD0
  have := unit N
  have := unit M
  have := unit G.M₁
  have := unit H.M₁
  obtain ⟨r, -⟩ := markedAdjunctionIso L R adj _ _ i₀
  obtain ⟨s, -⟩ := markedAdjunctionIso L R adj _ _ j₀
  let ev (x : X.X.toSchPseudofunctor.CoGrothendieck) : (FlatMod) ⥤ Type 1 :=
    SheafOfModules.toSheaf (ringCatSheaf Rfl) ⋙ sheafToPresheaf _ _ ⋙
      (CategoryTheory.evaluation _ _).obj (op ((pts(u)).obj x)) ⋙ forget AddCommGrpCat
  refine markedConeSectionExtension_of_classes hX hB p E E₂ G H C D e R
    (etaleModuleHasRank_of_iso r.symm hn) (etaleModuleHasRank_of_iso s.symm hm)
    L adj i j (fun _ _ _ h => ex _ h M sD0) (fun _ _ _ h => ex _ h N sC0) ev
    (fun x Y m => (c Y).hom.app (op x) (ULift.up m)) (fun x Y Z f m => nat Y Z f x m) P ?_ ?_
  · intro z
    let x := (Pseudofunctor.CoGrothendieck.map G.V₁.proj).obj z
    exact (testG z).trans (iff_of_eq (congrArg (fun t => P x (a.val.app _ t))
      (hi x (G.V₁.universal.1 (op z))).symm))
  intro z
  let x := (Pseudofunctor.CoGrothendieck.map H.V₁.proj).obj z
  exact (testH z).trans (iff_of_eq (congrArg (fun t => P x (b'.val.app _ t))
    (hj x (H.V₁.universal.1 (op z))).symm))

end HodgeAtoms.Stack
