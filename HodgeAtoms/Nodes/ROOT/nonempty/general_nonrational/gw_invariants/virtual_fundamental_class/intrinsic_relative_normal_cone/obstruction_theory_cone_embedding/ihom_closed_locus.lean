module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.InternalHom.Basic
public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Generators
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.stack_big_flat_site
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.big_flat_structure_sheaf_as_small
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.obstruction_theory_cone_embedding.dual_picard_closed_immersion_criterion_vanishing_locus
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.obstruction_theory_cone_embedding.local_generators_over
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.flat_slice_ringed_scheme_site

public section

universe w

open CategoryTheory MonoidalCategory MonoidalClosed Opposite AlgebraicGeometry
open HodgeAtoms.Stack
open TauCeti.SheafOfModules (ringCatSheaf)
namespace HodgeAtoms

/-- Test the vanishing of a restricted internal Hom section on all further sections. -/
theorem ihom_restrict_zero_iff
    {C : Type w} [SmallCategory C] {J : GrothendieckTopology C}
    [J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
    [HasWeakSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
    {R : Sheaf J CommRingCat.{w}} (M N : SheafOfModules.{w} (ringCatSheaf R))
    {U V : C} (s : ((ihom M).obj N).val.obj (op U)) (g : V ⟶ U) :
    ((ihom M).obj N).val.map g.op s = 0 ↔
      ∀ (W : C) (h : W ⟶ V) (x : M.val.obj (op W)),
        (M.ihomObjEquiv N U s).val.app (op (Over.mk (h ≫ g))) x = 0 := by
  have hz (W : C) (h : W ⟶ V) (x : M.val.obj (op W)) :
      (M.ihomObjEquiv N V 0).val.app (op (Over.mk h)) x = 0 := by
    have ha := M.ihomObjEquiv_add_app N V 0 0 h x
    rw [zero_add] at ha
    exact add_left_cancel (ha.symm.trans (add_zero _).symm)
  constructor
  · intro he W h x
    rw [← M.ihomObjEquiv_map_app N s g h x, he]
    exact hz W h x
  · intro he
    apply (M.ihomObjEquiv N V).injective
    refine SheafOfModules.Hom.ext (PresheafOfModules.hom_ext fun W =>
      ConcreteCategory.hom_ext _ _ fun x => ?_)
    exact (M.ihomObjEquiv_map_app N s g W.unop.hom x).trans
      ((he _ W.unop.hom x).trans (hz _ W.unop.hom x).symm)

/-- For a locally generated module on the big flat site the zero locus of a
section of its dual over a test scheme is represented by a closed subscheme. -/
theorem bigFlat_dual_section_zero_locus
    {S : Scheme.{0}} (F : Pseudofunctor (LocallyDiscrete (Over S)ᵒᵖ) Cat.{0, 1})
    [∀ T : Over S, IsGroupoid (F.obj ⟨op T⟩)]
    (site : StackBigFlatSite S F) (U : AsSmall.{1} F.CoGrothendieck)
    [((AsSmall.down : AsSmall.{1} F.CoGrothendieck ⥤ _).inducedTopology
      site.siteTopology).HasSheafCompose (forget₂ CommRingCat.{1} RingCat.{1})]
    (M : SheafOfModules.{1} (ringCatSheaf (site.structureSheafAsSmall.{0, 1, 1})))
    (d : SheafOfModules.LocalGeneratorsData.{1} M)
    (s : ((ihom M).obj (𝟙_ _)).val.obj (op U)) :
    ∃ (Z : Scheme.{0}) (ζ : Z ⟶ (AsSmall.down.obj U).base.left), IsClosedImmersion ζ ∧
      ∀ (V : AsSmall.{1} F.CoGrothendieck) (g : V ⟶ U),
        ((ihom M).obj (𝟙_ _)).val.map g.op s = 0 ↔
        ∃ b : (AsSmall.down.obj V).base.left ⟶ Z, b ≫ ζ = (AsSmall.down.map g).base.left := by
  let q := (AsSmall.down : AsSmall.{1} F.CoGrothendieck ⥤ _)
  let p : Over U ⥤ Over ((q.obj U).base.left) :=
    Over.post q ⋙ Over.post (Pseudofunctor.CoGrothendieck.forget F) ⋙
      Over.iteratedSliceForward (q.obj U).base
  have : q.IsEquivalence := AsSmall.equiv.isEquivalence_inverse
  have hp : p.IsEquivalence := by
    have h0 := (flatSlice_ringedSchemeSite F site (q.obj U)).1
    exact Functor.isEquivalence_trans (Over.post q)
      (Over.post (Pseudofunctor.CoGrothendieck.forget F) ⋙ Over.iteratedSliceForward (q.obj U).base)
  obtain ⟨dU⟩ := localGeneratorsData_over M d U
  let φ := M.ihomObjEquiv (𝟙_ _) U s
  obtain ⟨Z, ζ, hζ, ht⟩ := exists_isClosedImmersion_vanishing_on_bigFlatSlice F site U
    (M.over U) dU φ
  refine ⟨Z, ζ, hζ, fun V g => ?_⟩
  rw [ihom_restrict_zero_iff, ← ht]
  constructor
  · intro he W a ha x
    let t : p.obj W ⟶ p.obj (Over.mk g) := Over.homMk a ha
    let l : W ⟶ Over.mk g := p.preimage t
    have hl : l.left ≫ g = W.hom := Over.w l
    have hh : Over.mk (l.left ≫ g) = W := by rw [hl]; rfl
    have hx : ∀ m : (M.over U).val.obj (op (Over.mk (l.left ≫ g))),
        φ.val.app (op (Over.mk (l.left ≫ g))) m = 0 := he W.left l.left
    rw [hh] at hx
    exact hx x
  · intro he W h x
    exact he (Over.mk (h ≫ g)) (q.map h).base.left
      (by change _ = (q.map (h ≫ g)).base.left; rw [q.map_comp]; rfl) x

end HodgeAtoms
