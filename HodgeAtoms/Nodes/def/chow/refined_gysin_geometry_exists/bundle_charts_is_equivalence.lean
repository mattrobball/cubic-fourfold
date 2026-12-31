module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.refined_gysin_geometry_public.bundleChartMorphism
public import HodgeAtoms.Nodes.«def».chow.refined_gysin_geometry_public.bundleChartSection
public import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.Hom
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import Mathlib.CategoryTheory.Limits.Shapes.IsTerminal
public import Mathlib.CategoryTheory.Comma.StructuredArrow.Basic
import HodgeAtoms.Nodes.«def».chow.virtual_localization.induced_normal_cone_embedding_exists.bundle_charts_closed_immersion
import HodgeAtoms.Nodes.«def».chow.virtual_localization.induced_normal_cone_embedding_exists.bundle_embedding_chart
import HodgeAtoms.Nodes.«def».stack_layer.scheme_stack.hom_schemeStack_eq_of_iso
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.base_change_comparison_closed_immersion.closed_immersion_fibrewise_fully_faithful
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.structure_presheaf_is_sheaf
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.ring_lift_extension.affine_etale_thickening
import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.Cat
import TauCeti.CategoryTheory.Sites.Descent.RelativeGerbe

/-!
# Chartwise isomorphisms into a vector bundle total space give stack equivalences

If a morphism `e : D₀ ⟶ V.total` into the total space of an algebraic vector bundle on a
Deligne–Mumford stack `X` is given on charts covering `X` by scheme isomorphisms into the total
spaces of the restricted bundle, then `e` is a fibrewise equivalence of stacks. Consequently, its
quasi-inverse `f : V.total ⟶ D₀` over the base scheme sits in a 2-Cartesian square over the
identity of `X`.
-/

public section

open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open Pseudofunctor.CoGrothendieck
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

set_option backward.isDefEq.respectTransparency false

/-- A morphism into the total space of a bundle which is given by scheme isomorphisms on charts
covering the base stack is a fibrewise equivalence of stacks. -/
theorem isEquivalence_of_bundle_charts {X : StackInGroupoids.{u}} {hX : IsDeligneMumford X}
    {r : ℕ} {E : StackFiniteLocallyFreeModule X}
    (V : AlgebraicVectorBundleTotalSpaceZeroSection X hX r E)
    {D₀ : StackInGroupoids.{u}} (e : StackInGroupoids.Hom D₀ V.total)
    (hcov : ∀ x : X.toSchPseudofunctor.CoGrothendieck,
      ∃ (x' : X.toSchPseudofunctor.CoGrothendieck) (p : x' ⟶ x), Etale p.base ∧
        Surjective p.base ∧ ∃ (u : X.toSchPseudofunctor.CoGrothendieck) (_ : x' ⟶ u)
          (y : D₀.toSchPseudofunctor.CoGrothendieck)
          (m : (map (e.vcomp V.proj)).obj y ⟶ u), Nonempty (IsTerminal (CostructuredArrow.mk m)) ∧
          ∃ φ : Over.mk m.base ⟶ (MorphismProperty.Over.forget _ _ u.base).obj
              ((totalSpaceScheme u.base).obj (E.pullback u)),
            IsIso φ.left ∧
              V.universal.1 (op ((map e).obj y)) = bundleChartSection E m φ) :
    ∀ U : Scheme.{u}, (e.app ⟨op U⟩).toFunctor.IsEquivalence := by
  have he_cl : Stack.IsClosedImmersion e := by
    refine isClosedImmersion_of_bundle_charts V e fun x => ?_
    obtain ⟨x', p, hp, hs, u, a, y, m, hm, φ, hφ, hU⟩ := hcov x
    have : IsIso φ.left := hφ
    exact ⟨x', p, hp, hs, u, a, y, m, hm, φ, inferInstance, hU⟩
  have hff : ∀ U : Scheme.{u}, (e.app ⟨op U⟩).toFunctor.FullyFaithful := fun U =>
    have := (isClosedImmersion_fibrewise_fullyFaithful e he_cl U).1
    have := (isClosedImmersion_fibrewise_fullyFaithful e he_cl U).2
    Functor.FullyFaithful.ofFullyFaithful _
  have : D₀.toSchPseudofunctor.IsStack Scheme.fppfTopology := D₀.isStack
  have : V.total.toSchPseudofunctor.IsStack Scheme.fppfTopology := V.total.isStack
  have : V.total.toSchPseudofunctor.IsPrestack Scheme.fppfTopology :=
    Pseudofunctor.IsStack.toIsPrestack
  have hloc : e.IsLocallyEssSurj Scheme.fppfTopology := ⟨fun {U} y => by
    let τ : V.total.toSchPseudofunctor.CoGrothendieck := ⟨U, y⟩
    obtain ⟨x', p, hp, hs, u, a, y₀, m, hm, φ, hφ, hU⟩ := hcov ((map V.proj).obj τ)
    let pBase : x'.base ⟶ U := p.base
    refine ⟨Sieve.ofArrows (fun _ : PUnit.{u + 1} => x'.base) (fun _ => pBase),
      HodgeAtoms.ofArrows_mem_fppfTopology_of_etale (I := PUnit.{u + 1})
        (U := fun _ => x'.base) (fun _ => pBase)
        (fun _ => hp) (fun z => ⟨PUnit.unit, hs.surj z⟩), ?_⟩
    intro W f hf
    obtain ⟨_, g, _, ⟨⟨⟩⟩, hgf⟩ := hf
    -- Lift `pBase` to a cartesian arrow `π : τ' ⟶ τ` in `V.total`.
    let τ' : V.total.toSchPseudofunctor.CoGrothendieck :=
      Pseudofunctor.CoGrothendieck.domainCartesianLift y pBase
    let π : τ' ⟶ τ := Pseudofunctor.CoGrothendieck.cartesianLift y pBase
    obtain ⟨b, -, -⟩ := StackBigFlatSite.factor_over X.toSchPseudofunctor X.isGroupoid
      (W := (map V.proj).obj τ') (Y := x') ((map V.proj).map π) p (𝟙 x'.base)
      (Category.id_comp _)
    obtain ⟨d, g₀, h, hpb, c, hc, -⟩ :=
      exists_terminal_arrow_of_bundle_chart V e m hm φ hU (τ := τ') (b ≫ a)
    have : IsIso φ.left := hφ
    have hh_iso : IsIso h := IsPullback.isIso_snd_of_isIso hpb
    let w : W ⟶ d.base := g ≫ inv h
    have hwc : w ≫ c.base = g := by
      rw [hc]
      exact (Category.assoc g (inv h) h).trans ((congrArg (g ≫ ·) (IsIso.inv_hom_id h)).trans
        (Category.comp_id g))
    have hwf : (w ≫ c.base) ≫ pBase = f := (congrArg (· ≫ pBase) hwc).trans hgf
    let x : D₀.toSchPseudofunctor.obj ⟨op W⟩ :=
      (D₀.toSchPseudofunctor.map w.op.toLoc).toFunctor.obj d.fiber
    have := V.total.isGroupoid d.base
    let isoC : (e.app ⟨op d.base⟩).toFunctor.obj d.fiber ≅
        (V.total.toSchPseudofunctor.map c.base.op.toLoc).toFunctor.obj τ'.fiber :=
      asIso c.fiber
    let iso1 : (e.app ⟨op W⟩).toFunctor.obj x ≅
        (V.total.toSchPseudofunctor.map w.op.toLoc).toFunctor.obj
          ((e.app ⟨op d.base⟩).toFunctor.obj d.fiber) :=
      (Cat.Hom.toNatIso (e.naturality w.op.toLoc)).app d.fiber
    let iso2 : (V.total.toSchPseudofunctor.map w.op.toLoc).toFunctor.obj
          ((e.app ⟨op d.base⟩).toFunctor.obj d.fiber) ≅
        (V.total.toSchPseudofunctor.map w.op.toLoc).toFunctor.obj
          ((V.total.toSchPseudofunctor.map c.base.op.toLoc).toFunctor.obj τ'.fiber) :=
      (V.total.toSchPseudofunctor.map w.op.toLoc).toFunctor.mapIso isoC
    let iso3 : (V.total.toSchPseudofunctor.map w.op.toLoc).toFunctor.obj
          ((V.total.toSchPseudofunctor.map c.base.op.toLoc).toFunctor.obj τ'.fiber) ≅
        (V.total.toSchPseudofunctor.map (w ≫ c.base).op.toLoc).toFunctor.obj τ'.fiber :=
      (Cat.Hom.toNatIso (V.total.toSchPseudofunctor.mapComp c.base.op.toLoc w.op.toLoc)).symm.app τ'.fiber
    let iso4 : (V.total.toSchPseudofunctor.map (w ≫ c.base).op.toLoc).toFunctor.obj
          ((V.total.toSchPseudofunctor.map pBase.op.toLoc).toFunctor.obj y) ≅
        (V.total.toSchPseudofunctor.map ((w ≫ c.base) ≫ pBase).op.toLoc).toFunctor.obj y :=
      (Cat.Hom.toNatIso (V.total.toSchPseudofunctor.mapComp pBase.op.toLoc
        (w ≫ c.base).op.toLoc)).symm.app y
    let iso5 : (V.total.toSchPseudofunctor.map ((w ≫ c.base) ≫ pBase).op.toLoc).toFunctor.obj y ≅
        (V.total.toSchPseudofunctor.map f.op.toLoc).toFunctor.obj y :=
      eqToIso (congrArg (fun k : W ⟶ U =>
        (V.total.toSchPseudofunctor.map k.op.toLoc).toFunctor.obj y) hwf)
    exact ⟨x, ⟨iso1 ≪≫ iso2 ≪≫ iso3 ≪≫ iso4 ≪≫ iso5⟩⟩⟩
  have := hloc
  intro U
  exact Pseudofunctor.StrongTrans.isEquivalence_of_isLocallyEssSurj (J := Scheme.fppfTopology)
    e hff U

/-- A fibrewise equivalence `e : C ⟶ N` over a stack `Y'` over `B` has a quasi-inverse
`f : N ⟶ C` over `B` fitting into a 2-Cartesian square with the projections to `Y'` and the
identity of `Y'`. -/
theorem exists_quasiInverse_over_isTwoCartesian {B : Scheme.{u}} {C N Y' : StackOver B}
    (πC : StackOver.Hom C Y') (πN : StackOver.Hom N Y')
    (e : StackOver.Hom C N) (he : e.left.vcomp πN.left = πC.left)
    (hEq : ∀ U : Scheme.{u}, (e.left.app ⟨op U⟩).toFunctor.IsEquivalence) :
    ∃ f : StackOver.Hom N C,
      Nonempty (@Iso (C.X.toSchPseudofunctor ⟶ C.X.toSchPseudofunctor)
        Pseudofunctor.StrongTrans.homCategory
        (e.left.vcomp f.left) (Pseudofunctor.StrongTrans.id C.X.toSchPseudofunctor)) ∧
      Nonempty (@Iso (N.X.toSchPseudofunctor ⟶ N.X.toSchPseudofunctor)
        Pseudofunctor.StrongTrans.homCategory
        (f.left.vcomp e.left) (Pseudofunctor.StrongTrans.id N.X.toSchPseudofunctor)) ∧
      IsTwoCartesian f.left πN.left πC.left (Pseudofunctor.StrongTrans.id Y'.X.toSchPseudofunctor) := by
  have : ∀ a : LocallyDiscrete Scheme.{u}ᵒᵖ, (e.left.app a).toFunctor.IsEquivalence := fun a =>
    hEq a.as.unop
  let e₀ : C.X.toSchPseudofunctor ⟶ N.X.toSchPseudofunctor := e.left
  let bC : C.X.toSchPseudofunctor ⟶ (schemeStack B).toSchPseudofunctor := C.toBase
  let bN : N.X.toSchPseudofunctor ⟶ (schemeStack B).toSchPseudofunctor := N.toBase
  let pC : C.X.toSchPseudofunctor ⟶ Y'.X.toSchPseudofunctor := πC.left
  let pN : N.X.toSchPseudofunctor ⟶ Y'.X.toSchPseudofunctor := πN.left
  let eqv := e₀.equivalenceOfIsEquivalence
  let f₀ : N.X.toSchPseudofunctor ⟶ C.X.toSchPseudofunctor := eqv.inv
  let hfe : f₀ ≫ e₀ ≅ 𝟙 N.X.toSchPseudofunctor := eqv.counit
  let hef : e₀ ≫ f₀ ≅ 𝟙 C.X.toSchPseudofunctor := eqv.unit.symm
  have hbase_iso : f₀ ≫ bC ≅ bN :=
    Bicategory.whiskerLeftIso f₀ (eqToIso (show e₀ ≫ bN = bC from Over.w e)).symm ≪≫
      (α_ f₀ e₀ bN).symm ≪≫
      Bicategory.whiskerRightIso hfe bN ≪≫
      λ_ bN
  have hf_over : f₀.vcomp C.toBase = N.toBase := hom_schemeStack_eq_of_iso hbase_iso
  let f : StackOver.Hom N C := Over.homMk f₀ hf_over
  let hcomm : f₀ ≫ pC ≅ pN ≫ Pseudofunctor.StrongTrans.id Y'.X.toSchPseudofunctor :=
    Bicategory.whiskerLeftIso f₀ (eqToIso (show e₀ ≫ pN = pC from he)).symm ≪≫
      (α_ f₀ e₀ pN).symm ≪≫
      Bicategory.whiskerRightIso hfe pN ≪≫
      λ_ pN ≪≫ (ρ_ pN).symm
  have : ∀ a : LocallyDiscrete Scheme.{u}ᵒᵖ, (f₀.app a).toFunctor.IsEquivalence := fun a => by
    change ((e.left.app a).toFunctor.asEquivalence.inverse).IsEquivalence
    infer_instance
  refine ⟨f, ⟨hef⟩, ⟨hfe⟩, ⟨{
    isGroupoidValued_source := C.X.isGroupoid
    isGroupoidValued_target := Y'.X.isGroupoid
    isGroupoidValued_base := Y'.X.isGroupoid
    apex := N.X.toSchPseudofunctor
    fst := f₀
    snd := πN.left
    comm := hcomm
    isEquivalence := fun s => ?_ }, rfl, HEq.rfl, HEq.rfl⟩⟩
  let b : LocallyDiscrete Scheme.{u}ᵒᵖ := ⟨s⟩
  let F := (πC.left.app b).toFunctor
  let G := (f₀.app b).toFunctor
  let H := (πN.left.app b).toFunctor
  let α : G ⋙ F ≅ H :=
    Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp hcomm b)
  let L := (Limits.CategoricalPullback.CatCommSqOver.toFunctorToCategoricalPullback F
    ((Pseudofunctor.StrongTrans.id Y'.X.toSchPseudofunctor).app b).toFunctor
    (N.X.toSchPseudofunctor.obj b)).obj { fst := G, snd := H, iso := α }
  have : G.IsEquivalence := inferInstance
  change L.IsEquivalence
  have : L.Full :=
    { map_surjective := fun {n₁ n₂} m => by
        obtain ⟨u, hu⟩ := G.map_surjective m.fst
        refine ⟨u, Limits.CategoricalPullback.Hom.ext hu ?_⟩
        have hnat : F.map (G.map u) ≫ α.hom.app n₂ = α.hom.app n₁ ≫ H.map u :=
          α.hom.naturality u
        have hw : F.map (G.map u) ≫ α.hom.app n₂ = α.hom.app n₁ ≫ m.snd := by
          rw [hu]
          exact m.w
        exact (cancel_epi (α.hom.app n₁)).1 (hnat.symm.trans hw) }
  have : L.Faithful :=
    { map_injective := fun {n₁ n₂} {u₁ u₂} h =>
        G.map_injective (congrArg Limits.CategoricalPullback.Hom.fst h) }
  have : L.EssSurj :=
    { mem_essImage := fun p => by
        refine ⟨G.objPreimage p.fst, ⟨?_⟩⟩
        let e1 : G.obj (G.objPreimage p.fst) ≅ p.fst := G.objObjPreimageIso p.fst
        let e2 : H.obj (G.objPreimage p.fst) ≅ p.snd :=
          (α.app (G.objPreimage p.fst)).symm ≪≫ F.mapIso e1 ≪≫ p.iso
        exact
          { hom :=
              { fst := e1.hom
                snd := e2.hom
                w := by
                  change F.map e1.hom ≫ p.iso.hom = α.hom.app (G.objPreimage p.fst) ≫ e2.hom
                  simp [e2] }
            inv :=
              { fst := e1.inv
                snd := e2.inv
                w := by
                  change F.map e1.inv ≫ α.hom.app (G.objPreimage p.fst) = p.iso.hom ≫ e2.inv
                  simp [e2, Category.assoc] }
            hom_inv_id := Limits.CategoricalPullback.Hom.ext e1.hom_inv_id e2.hom_inv_id
            inv_hom_id := Limits.CategoricalPullback.Hom.ext e1.inv_hom_id e2.inv_hom_id } }
  exact { }

end HodgeAtoms.Stack
