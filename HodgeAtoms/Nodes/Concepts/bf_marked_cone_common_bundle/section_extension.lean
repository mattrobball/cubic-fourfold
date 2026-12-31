module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.dm_cotangent_identity_square_iso
public import HodgeAtoms.Nodes.Concepts.relative_behrend_fantechi_cone_presentation_public.BehrendFantechiConeWitness
public import HodgeAtoms.Nodes.def.locally_free_section_zero_substack.stack_finite_locally_free_to_etale_map

import HodgeAtoms.Nodes.Concepts.bf_marked_cone_common_bundle.marked_transport
import HodgeAtoms.Nodes.Concepts.bf_marked_cone_common_bundle.marked_reindex
import HodgeAtoms.Nodes.Concepts.bf_marked_cone_common_bundle.marked_criterion
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.big_flat_to_small_etale_canonical.api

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

/-- For two marked cone witnesses with isomorphic full obstruction arrows over the identity,
there is a finite locally free module of ranks r₁ + s₀ and s₁ + r₀ mapping
epimorphically on the small étale site to both degree-one carriers. On every
test scheme, two bundle points obtained from the same section by these maps
agree on membership in the respective inverse images of the marked cones. -/
theorem exists_markedConeSectionExtension {k : Type} [Field k]
    {X B : StackOver (Spec (CommRingCat.of k))} {b : ℤ}
    (hX : IsSeparatedDMFiniteType X) (hB : SmoothAlgebraicStackOfDimension B b)
    (p : StackOver.Hom X B) (E F : RelativePerfectObstructionTheory p.left hX.1 hB.1)
    {r₁ r₀ s₁ s₀ : ℕ} (G : BehrendFantechiConeWitness hX hB p E r₁ r₀)
    (H : BehrendFantechiConeWitness hX hB p F s₁ s₀)
    (j : DerivedCategory.Q.obj E.resolution ≅ DerivedCategory.Q.obj F.resolution)
    (square : j.hom ≫ F.morphism = E.morphism ≫
      (dmCotangentIdentitySquareIso hX.1 hB.1 p.left E.presentation F.presentation).hom) :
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
  obtain ⟨Z, ⟨I⟩⟩ := markedConeSliceOfWitness G
  obtain ⟨W, ⟨J⟩⟩ := markedConeSliceOfWitness H
  obtain ⟨d, P, hP, g⟩ := markedCone_classCriterion hX hB p E G Z I
  obtain ⟨D, Q, hQ, h⟩ := markedCone_classCriterion hX hB p F H W J
  obtain ⟨L, hL, hA, t, nat, lin, i, hi⟩ := markedCone_classTransport hX hB p E F j square Z W P Q hP hQ
  obtain ⟨C, hc⟩ := markedDoubleChart_reindex Z W L t nat lin i d
  let := C.ge
  let := C.le
  let := D.ge
  let := D.le
  refine markedConeSectionExtension_of_flat_markings W.F W.hF W.hStk W.site hX hB p E F G H
    W.hM.1 topos(W)
    (isCanonicalBigFlatToSmallEtaleRingedTopos_bigFlatToSmallEtaleRingedTopos W.F W.hF W.hStk W.site W.hM.1)
    W.e C.C D.C (C.i ≪≫ D.i.symm) C.N D.N C.rank D.rank C.s₀ C.lin₀ D.s₀ D.lin₀
    C.s₁ C.lin₁ D.s₁ D.lin₁
    (fun x m => Q x (((hOne(W)).map D.i.hom).val.app (op ((pt(W)).obj x)) m)) ?_ ?_
  · intro z
    let x := (Pseudofunctor.CoGrothendieck.map G.V₁.proj).obj z
    let s := G.V₁.universal.1 (op z)
    refine ((g z).trans (hi x _)).trans ?_
    refine (iff_of_eq (congrArg (Q x) ((hc x s).symm.trans (markedClassOfSection_eq C x s)))).trans ?_
    have eq : (hOne(W)).map (C.i ≪≫ D.i.symm).hom ≫ (hOne(W)).map D.i.hom =
        (hOne(W)).map C.i.hom := by
      rw [← Functor.map_comp, Iso.trans_hom, Iso.symm_hom, Category.assoc, Iso.inv_hom_id, Category.comp_id]
    let a := derivedCycleClass C.C (𝟙 (C.C.X 1))
      ((C.C.isZero_of_isStrictlyLE 1 2 (by decide)).eq_of_tgt _ _)
    have eqa : a ≫ (hOne(W)).map C.i.hom =
        (a ≫ (hOne(W)).map (C.i ≪≫ D.i.symm).hom) ≫ (hOne(W)).map D.i.hom := by
      rw [Category.assoc, eq]
    exact iff_of_eq (congrArg (fun f : C.C.X 1 ⟶ (hOne(W)).obj dualF(W,hX,F) =>
      Q x (f.val.app (op ((pt(W)).obj x)) (C.s₁.hom.app (op x) (ULift.up s)))) eqa)
  intro z
  let x := (Pseudofunctor.CoGrothendieck.map H.V₁.proj).obj z
  exact (h z).trans (iff_of_eq (congrArg (Q x) (markedClassOfSection_eq D x (H.V₁.universal.1 (op z)))))

end HodgeAtoms.Stack
