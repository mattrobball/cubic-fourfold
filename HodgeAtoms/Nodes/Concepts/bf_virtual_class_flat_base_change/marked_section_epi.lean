module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.dm_cotangent_identity_square_iso
public import HodgeAtoms.Nodes.Concepts.relative_behrend_fantechi_cone_presentation_public.BehrendFantechiConeWitness
public import HodgeAtoms.Nodes.def.locally_free_section_zero_substack.stack_finite_locally_free_to_etale_map

import HodgeAtoms.Nodes.Concepts.bf_marked_cone_common_bundle.marked_transport
import HodgeAtoms.Nodes.Concepts.bf_marked_cone_common_bundle.marked_reindex
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.big_flat_to_small_etale_canonical.api

public import HodgeAtoms.Nodes.Concepts.bf_marked_cone_common_bundle.marked_criterion
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.marked_flat_assembly
public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Opposite
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

attribute [local instance] smallEtaleHasDerivedCategory CategoryTheory.uliftCategory
  MarkedConeSlice.hFl MarkedConeSlice.hAb

set_option quotPrecheck false
local notation "sl(" Z ")" => StackOver.ofSlice (MarkedConeSlice.F Z) (MarkedConeSlice.hF Z)
  (MarkedConeSlice.hStk Z)
local notation "ringF(" Z ")" => @StackBigFlatSite.structureSheafAsSmall.{0,1,1} _ (MarkedConeSlice.F Z) (fun T => (MarkedConeSlice.hF Z) (op T)) (MarkedConeSlice.site Z)
local notation "mods(" Z ")" => SheafOfModules.{1} (ringCatSheaf ringF(Z))
local notation "pt(" Z ")" => Pseudofunctor.CoGrothendieck.map (MarkedConeSlice.e Z).inv ⋙
  sliceExtensionTotalComparison (MarkedConeSlice.F Z) ⋙
  (AsSmall.up : _ ⥤ AsSmall.{1} (MarkedConeSlice.F Z).CoGrothendieck)
local notation "topos(" Z ")" => bigFlatToSmallEtaleRingedTopos (MarkedConeSlice.F Z)
  (MarkedConeSlice.hF Z) (MarkedConeSlice.hStk Z) (MarkedConeSlice.site Z) (MarkedConeSlice.hM Z).1
local notation "ob(" Z "," h "," E ")" => (dmStackDerivedPullback (MarkedConeSlice.e Z).hom
  (h).1 (MarkedConeSlice.hM Z).1).obj
  (DerivedCategory.Q.obj (RelativePerfectObstructionTheory.resolution E))
local notation "dualF(" Z "," h "," E ")" => (DmStackDualComplex (MarkedConeSlice.F Z)
  (MarkedConeSlice.hF Z) (MarkedConeSlice.hStk Z) (MarkedConeSlice.site Z) (MarkedConeSlice.hM Z).1
  topos(Z) (HodgeAtoms.derivedSheafMonoidalClosedData ringF(Z))).obj (op ob(Z,h,E))
local notation "hOne(" Z ")" => DerivedCategory.homologyFunctor (mods(Z)) 1

set_option backward.isDefEq.respectTransparency false in
theorem exists_markedConeSectionEpiExtension {k : Type} [Field k]
    {X B B₂ : StackOver (Spec (CommRingCat.of k))} {b b₂ : ℤ}
    (hX : IsSeparatedDMFiniteType X) (hB : SmoothAlgebraicStackOfDimension B b)
    (p : StackOver.Hom X B) (E : RelativePerfectObstructionTheory p.left hX.1 hB.1)
    (hB₂ : SmoothAlgebraicStackOfDimension B₂ b₂) (p₂ : StackOver.Hom X B₂)
    (F : RelativePerfectObstructionTheory p₂.left hX.1 hB₂.1)
    {r₁ r₀ s₁ s₀ : ℕ} (G : BehrendFantechiConeWitness hX hB p E r₁ r₀)
    (H : BehrendFantechiConeWitness hX hB₂ p₂ F s₁ s₀)
    (transport : ∀ (Z W : MarkedConeSlice X) (P Q),
      IsMarkedImage hX hB p E Z P → IsMarkedImage hX hB₂ p₂ F W Q →
    ∃ (L : mods(Z) ⥤ mods(W)) (_ : L.IsEquivalence) (_ : L.Additive)
      (t : ∀ M : mods(Z), (pt(Z)).op ⋙ M.val.presheaf ≅ (pt(W)).op ⋙ (L.obj M).val.presheaf),
      (∀ (M N : mods(Z)) (f : M ⟶ N) (x : X.X.toSchPseudofunctor.CoGrothendieck)
          (m : M.val.obj (op ((pt(Z)).obj x))),
        (L.map f).val.app (op ((pt(W)).obj x)) ((t M).hom.app (op x) m) =
          (t N).hom.app (op x) (f.val.app (op ((pt(Z)).obj x)) m)) ∧
      (∀ (N : StackFiniteLocallyFreeModule X.X) (M : mods(Z)) s,
        IsLinearFlatMarking Z.F Z.hF Z.hStk Z.site Z.e N M s →
          IsLinearFlatMarking W.F W.hF W.hStk W.site W.e N (L.obj M) (s ≪≫ t M)) ∧
      ∃ (i : L.mapDerivedCategory.obj dualF(Z,hX,E) ≅ dualF(W,hX,E))
        (q : dualF(W,hX,E) ⟶ dualF(W,hX,F)),
        Epi ((hOne(W)).map q) ∧
        ∃ R : ∀ x : X.X.toSchPseudofunctor.CoGrothendieck,
            ((hOne(W)).obj dualF(W,hX,F)).val.obj (op ((pt(W)).obj x)) → Prop,
          (∀ (d : MarkedDoubleChart Z G.M₁ r₀ dualF(Z,hX,E)) x s,
            let m := markedClassOfSection d x s
            P x m ↔ R x (((L.mapDerivedCategoryCompHomologyFunctorIso 1).inv.app dualF(Z,hX,E) ≫
              (hOne(W)).map i.hom ≫ (hOne(W)).map q).val.app (op ((pt(W)).obj x))
              ((t ((hOne(Z)).obj dualF(Z,hX,E))).hom.app (op x) m))) ∧
          ∀ (d : MarkedDoubleChart W H.M₁ s₀ dualF(W,hX,F)) x s,
            Q x (markedClassOfSection d x s) ↔ R x (markedClassOfSection d x s)) :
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
  obtain ⟨Z, ⟨I⟩⟩ := markedConeSliceOfWitness G
  obtain ⟨W, ⟨J⟩⟩ := markedConeSliceOfWitness H
  obtain ⟨d, P, hP, g⟩ := markedCone_classCriterion hX hB p E G Z I
  obtain ⟨D, Q, hQ, h⟩ := markedCone_classCriterion hX hB₂ p₂ F H W J
  obtain ⟨L, hL, hA, t, nat, lin, i, q, hq, R, hi, hj⟩ := transport Z W P Q hP hQ
  obtain ⟨C, hc⟩ := markedDoubleChart_reindex Z W L t nat lin i d
  let := C.ge
  let := C.le
  let := D.ge
  let := D.le
  let e := C.i.hom ≫ q ≫ D.i.inv
  have : Epi ((hOne(W)).map e) := by
    dsimp only [e]
    rw [Functor.map_comp, Functor.map_comp]
    infer_instance
  refine markedConeSectionEpiExtension_of_flat_markings W.F W.hF W.hStk W.site hX hB p E hB₂ p₂ F G H
    W.hM.1 topos(W)
    (isCanonicalBigFlatToSmallEtaleRingedTopos_bigFlatToSmallEtaleRingedTopos W.F W.hF W.hStk W.site W.hM.1)
    W.e C.C D.C e D.N D.rank D.s₀ D.lin₀
    C.s₁ C.lin₁ D.s₁ D.lin₁
    (fun x m => R x (((hOne(W)).map D.i.hom).val.app (op ((pt(W)).obj x)) m)) ?_ ?_
  · intro z
    let x := (Pseudofunctor.CoGrothendieck.map G.V₁.proj).obj z
    let s := G.V₁.universal.1 (op z)
    refine ((g z).trans (hi d x s)).trans ?_
    have ee := congrArg (fun y => ((hOne(W)).map q).val.app (op ((pt(W)).obj x)) y)
      ((hc x s).symm.trans (markedClassOfSection_eq C x s))
    refine (iff_of_eq (congrArg (R x) ee)).trans ?_
    have eq : (hOne(W)).map e ≫ (hOne(W)).map D.i.hom =
        (hOne(W)).map C.i.hom ≫ (hOne(W)).map q := by
      dsimp only [e]
      rw [Functor.map_comp, Functor.map_comp, Category.assoc, Category.assoc,
        ← Functor.map_comp _ D.i.inv, Iso.inv_hom_id, CategoryTheory.Functor.map_id, Category.comp_id]
    let a := derivedCycleClass C.C (𝟙 (C.C.X 1))
      ((C.C.isZero_of_isStrictlyLE 1 2 (by decide)).eq_of_tgt _ _)
    have eqa : (a ≫ (hOne(W)).map C.i.hom) ≫ (hOne(W)).map q =
        (a ≫ (hOne(W)).map e) ≫ (hOne(W)).map D.i.hom := by
      rw [Category.assoc, Category.assoc, eq]
    exact iff_of_eq (congrArg (fun f : C.C.X 1 ⟶ (hOne(W)).obj dualF(W,hX,F) =>
      R x (f.val.app (op ((pt(W)).obj x)) (C.s₁.hom.app (op x) (ULift.up s)))) eqa)
  intro z
  let x := (Pseudofunctor.CoGrothendieck.map H.V₁.proj).obj z
  let s := H.V₁.universal.1 (op z)
  exact ((h z).trans (hj D x s)).trans (iff_of_eq (congrArg (R x) (markedClassOfSection_eq D x s)))

end HodgeAtoms.Stack
