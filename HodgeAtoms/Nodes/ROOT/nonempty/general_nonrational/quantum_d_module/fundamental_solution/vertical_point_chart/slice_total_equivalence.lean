module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution.vertical_point_chart.slice_total
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution.vertical_point_chart.slice_total.equivalence.api
import HodgeAtoms.Nodes.«def».stack_layer.cogrothendieck_precomp.is_equivalence
import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.fiber_core
import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.fiber_core_public.comp_val
import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.is_prestack_public.isoP_hom_fac
import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.is_prestack_public.map_comp_cartesianLift
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.slice_extension_total_comparison_is_equivalence

/-! # Slice inclusions and equivalences of total categories -/

public noncomputable section
open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open HodgeAtoms.Nodes.def.stack_layer.slice_extension
open HodgeAtoms.Nodes.def.stack_layer.slice_extension.SliceExtension
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack
set_option backward.isDefEq.respectTransparency false

universe w

/-- The total functor of a slice inclusion is an equivalence onto the total category of the
extension. -/
theorem sliceInclusion_precomp_isEquivalence {C : Type 1} [Category.{0} C] {S : C}
    {F : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{w, 1}}
    {i : F ⟶ (Over.forget S).op.toPseudofunctor.comp (sliceExtension F)}
    (hi : IsSliceInclusion.{1, 0, w, 1} F i) :
    (Pseudofunctor.CoGrothendieck.map i ⋙
      coGrothendieckPrecomp (Over.forget S) (sliceExtension F)).IsEquivalence := by
  obtain ⟨hi1, hi2⟩ := hi
  rcases i with ⟨app, nat, h1, h2, h3⟩
  obtain rfl : app = fun t : LocallyDiscrete (Over S)ᵒᵖ =>
      (show F.obj t ⟶ ((Over.forget S).op.toPseudofunctor.comp (sliceExtension F)).obj t from
        (inclFibre (F := F) t.as.unop.left t.as.unop.hom).toCatHom) := by
    funext t
    exact Cat.Hom.ext (hi1 t.as.unop)
  let K := Pseudofunctor.CoGrothendieck.map (⟨_, nat, h1, h2, h3⟩ :
    F ⟶ (Over.forget S).op.toPseudofunctor.comp (sliceExtension F)) ⋙
      coGrothendieckPrecomp (Over.forget S) (sliceExtension F)
  let τ : K ⋙ sliceExtensionTotalComparison F ≅ 𝟭 F.CoGrothendieck := by
    refine NatIso.ofComponents (fun x => Iso.refl x) ?_
    intro x y φ
    have h := hi2 (c := y.base.hom) (c' := x.base.hom) φ.base y.fiber
    have h' : (nat φ.base.op.toLoc).hom.toNatTrans.app y.fiber = (isoP φ.base y.fiber).hom := by
      refine h.trans ?_
      erw [eqToHom_refl, Category.id_comp, eqToHom_refl, CategoryTheory.Functor.map_id,
        Category.comp_id]
    refine (Category.comp_id _).trans (Eq.trans ?_ (Category.id_comp _).symm)
    change ((inclFibre (F := F) x.base.left x.base.hom).map φ.fiber ≫
      (nat φ.base.op.toLoc).hom.toNatTrans.app y.fiber).1 ≫ _ = φ
    rw [h']
    refine (Category.assoc _ _ _).trans ?_
    exact (congrArg ((Pseudofunctor.CoGrothendieck.ι F x.base).map φ.fiber ≫ ·)
      (isoP_hom_fac φ.base y.fiber)).trans (ι_map_comp_cartesianLift φ.base φ.fiber)
  have := sliceExtensionTotalComparison_isEquivalence F
  have : (K ⋙ sliceExtensionTotalComparison F).IsEquivalence :=
    Functor.isEquivalence_of_iso τ.symm
  exact Functor.isEquivalence_of_comp_right K (sliceExtensionTotalComparison F)

/-- Forgetting the map to the slice base commutes with a map of pseudofunctors on all objects. -/
def mapWhiskerPrecompIso {C : Type 1} [Category.{0} C] {S : C}
    {F : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{w, 1}} {G H : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{w, 1}}
    (i : F ⟶ (Over.forget S).op.toPseudofunctor.comp G) (L : G ⟶ H) :
    Pseudofunctor.CoGrothendieck.map (i ≫ (Over.forget S).op.toPseudofunctor.whiskerLeft L) ⋙
        coGrothendieckPrecomp (Over.forget S) H ≅
      (Pseudofunctor.CoGrothendieck.map i ⋙ coGrothendieckPrecomp (Over.forget S) G) ⋙
        Pseudofunctor.CoGrothendieck.map L :=
  NatIso.ofComponents (fun x => Iso.refl _) (by
    intro x y φ
    refine (Category.comp_id _).trans (Eq.trans ?_ (Category.id_comp _).symm)
    refine Pseudofunctor.CoGrothendieck.Hom.ext _ _ rfl ?_
    change ((i ≫ (Over.forget S).op.toPseudofunctor.whiskerLeft L).app _).toFunctor.map φ.fiber ≫
        ((i ≫ (Over.forget S).op.toPseudofunctor.whiskerLeft L).naturality
          φ.base.op.toLoc).hom.toNatTrans.app y.fiber =
      ((L.app ⟨op x.base.left⟩).toFunctor.map ((i.app ⟨op x.base⟩).toFunctor.map φ.fiber ≫
          (i.naturality φ.base.op.toLoc).hom.toNatTrans.app y.fiber) ≫
        (L.naturality φ.base.left.op.toLoc).hom.toNatTrans.app _) ≫ 𝟙 _
    rw [Pseudofunctor.StrongTrans.comp_naturality_hom_app]
    exact ((Category.comp_id _).trans
      ((congrArg (· ≫ _) (CategoryTheory.Functor.map_comp
        (L.app ⟨op x.base.left⟩).toFunctor _ _)).trans (Category.assoc _ _ _))).symm)

variable {S : Scheme.{0}}

/-- The inclusion of the slice pseudofunctor into its extension to all schemes is an equivalence
of total categories. -/
theorem sliceTotalDown_isEquivalence {F : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{0, 1}}
    {i : F ⟶ (Over.forget S).op.toPseudofunctor.comp (sliceExtension F)}
    (hi : IsSliceInclusion.{1, 0, 0, 1} F i) :
    (sliceTotalDown (X := sliceExtension F) i).IsEquivalence := by
  have := sliceInclusion_precomp_isEquivalence hi
  have := coGrothendieckDownULift_isEquivalence F
  rw [sliceTotalDown_eq]
  exact Functor.isEquivalence_trans _ _

/-- A slice inclusion followed by a fibrewise equivalence is an equivalence of total categories. -/
theorem sliceTotal_isEquivalence_of_equivalence {F : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{1, 1}}
    {i : F ⟶ (Over.forget S).op.toPseudofunctor.comp (sliceExtension F)}
    (hi : IsSliceInclusion.{1, 0, 1, 1} F i) {X : SchPseudofunctor.{0}}
    (e : sliceExtension F ⟶ X.comp catULift.{1})
    (he : ∀ T : Scheme.{0}, (e.app ⟨op T⟩).toFunctor.IsEquivalence) :
    (sliceTotal (i ≫ (Over.forget S).op.toPseudofunctor.whiskerLeft e)).IsEquivalence := by
  have := sliceInclusion_precomp_isEquivalence hi
  have := coGrothendieckMap_isEquivalence e (fun a => he a.as.unop)
  have := coGrothendieckDownULift_isEquivalence X
  have := Functor.isEquivalence_of_iso (mapWhiskerPrecompIso i e).symm
  rw [sliceTotal_eq, ← Functor.assoc]
  exact Functor.isEquivalence_trans _ _

end HodgeAtoms.Stack
