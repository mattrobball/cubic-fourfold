module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.dual_evaluation.dual_realization.chart
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.picard_roof_public.isGoodTruncationComparison.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.sheaf_cochain_dual.api
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.good_truncation_arrow.two_term_class

/-!
# The dual of a map into a two-term complex, in degree one
-/

public section

set_option autoImplicit false
set_option synthInstance.maxSize 512

open CategoryTheory CategoryTheory.Limits MonoidalCategory MonoidalClosed Opposite
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms.Stack

universe w

/-- The signed dual of a map `g` of complexes is, in degree one, the dual of `g` in degree minus one. -/
theorem sheafCochainDual_map_one {D : Type w} [SmallCategory D] {K : GrothendieckTopology D}
    [K.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [HasWeakSheafify K AddCommGrpCat.{w}] [K.WEqualsLocallyBijective AddCommGrpCat.{w}]
    (S : Sheaf K CommRingCat.{w}) {X Y : CochainComplex (SheafOfModules.{w} (ringCatSheaf S)) ℤ}
    (g : X ⟶ Y) :
    let dual := MonoidalClosed.internalHom.flip.obj (𝟙_ (SheafOfModules.{w} (ringCatSheaf S)))
    let s (P : CochainComplex (SheafOfModules.{w} (ringCatSheaf S)) ℤ) :
        ((sheafCochainDual S).obj (op P)).X 1 ≅ dual.obj (op (P.X (-1))) :=
      CochainComplex.scaleDifferentialXIso _ (fun j ↦ (j + 1).negOnePow) 1
    ((sheafCochainDual S).map g.op).f 1 ≫ (s X).hom = (s Y).hom ≫ dual.map (g.f (-1)).op := by
  intro dual s
  have hs (P : CochainComplex (SheafOfModules.{w} (ringCatSheaf S)) ℤ) :
      (s P ≪≫ (dual.mapIso (Iso.refl (P.X (-1))).op).symm).hom = (s P).hom := by
    rw [Iso.trans_hom, Iso.symm_hom, Functor.mapIso_inv, Iso.op_inv, Iso.refl_inv, op_id,
      CategoryTheory.Functor.map_id, Category.comp_id]
  have h := sheafCochainDual_map_degree S g (-1)
  exact (congrArg (((sheafCochainDual S).map g.op).f 1 ≫ ·) (hs X).symm).trans
    (h.trans (congrArg (· ≫ dual.map (g.f (-1)).op) (hs Y)))

/-- If the first map of a composite is, on the inclusion `j` of an object, up to a sign the inverse of a
composite of invertible maps, then the composite is computed by the map which it induces. -/
private theorem comp_eq_neg {A : Type*} [Category* A] [Preadditive A] {a b c c' x y : A}
    (j : b ⟶ x) (e : y ≅ x) (s : y ≅ c) (d : c ≅ b) (hd : e.hom = -(s.hom ≫ d.hom ≫ j))
    (g : y ⟶ a) (t : a ⟶ c') (g' : c ⟶ c') (hg : g ≫ t = s.hom ≫ g') :
    j ≫ e.inv ≫ g ≫ t = -(d.inv ≫ g') := by
  have h : j ≫ e.inv = -(d.inv ≫ s.inv) := by
    rw [Iso.comp_inv_eq, hd, Preadditive.neg_comp_neg, Category.assoc, Iso.inv_hom_id_assoc,
      Iso.inv_hom_id_assoc]
  rw [reassoc_of% h, hg, Preadditive.neg_comp, Category.assoc, Iso.inv_hom_id_assoc]

set_option backward.isDefEq.respectTransparency false in
/-- Let `g` be a map from a complex to the two-term complex of a map `d : M ⟶ G`, in degrees minus one
and zero. The signed dual of `g`, on the dual of `M` in degree one, is minus the dual of `g` in degree
minus one. -/
theorem TwoTermDualData.comp_dual_map_one
    {C D : Type w} [SmallCategory C] [SmallCategory D]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D}
    [J.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [K.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [HasWeakSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
    [HasWeakSheafify K AddCommGrpCat.{w}] [K.WEqualsLocallyBijective AddCommGrpCat.{w}]
    {R : Sheaf J CommRingCat.{w}} {S : Sheaf K CommRingCat.{w}} {v : Sheaf.RingedToposMorphism R S}
    [(Sheaf.modulePullback R S v).Additive]
    {M G : SheafOfModules.{w} (ringCatSheaf S)} {d : M ⟶ G} (Ξ : TwoTermDualData R S v d)
    {X : CochainComplex (SheafOfModules.{w} (ringCatSheaf S)) ℤ}
    (g : X ⟶ (cochainDoubleFunctor (SheafOfModules.{w} (ringCatSheaf S)) (-1)).obj (Arrow.mk d)) :
    let dual := MonoidalClosed.internalHom.flip.obj (𝟙_ (SheafOfModules.{w} (ringCatSheaf S)))
    let s : ((sheafCochainDual S).obj (op X)).X 1 ≅ dual.obj (op (X.X (-1))) :=
      CochainComplex.scaleDifferentialXIso _ (fun j ↦ (j + 1).negOnePow) 1
    doubleInclusion (Arrow.mk (dual.map d.op)) ≫ Ξ.dualIso.inv.f 1 ≫
        ((sheafCochainDual S).map g.op).f 1 ≫ s.hom =
      -dual.map (g.f (-1) ≫ (HomologicalComplex.doubleXIso₀ d
        (show (ComplexShape.up ℤ).Rel (-1) 0 from rfl)).hom).op := by
  intro dual s
  let P := (cochainDoubleFunctor (SheafOfModules.{w} (ringCatSheaf S)) (-1)).obj (Arrow.mk d)
  let i₀ : P.X (-1) ≅ M :=
    HomologicalComplex.doubleXIso₀ d (show (ComplexShape.up ℤ).Rel (-1) 0 from rfl)
  let sP : ((sheafCochainDual S).obj (op P)).X 1 ≅ dual.obj (op (P.X (-1))) :=
    CochainComplex.scaleDifferentialXIso _ (fun j ↦ (j + 1).negOnePow) 1
  have h := comp_eq_neg (doubleInclusion (Arrow.mk (dual.map d.op)))
    ((HomologicalComplex.eval _ (ComplexShape.up ℤ) 1).mapIso Ξ.dualIso) sP
    (dual.mapIso i₀.symm.op) (by rw [doubleInclusion_eq]; exact Ξ.dualIso_one)
    (((sheafCochainDual S).map g.op).f 1) s.hom (dual.map (g.f (-1)).op) (sheafCochainDual_map_one S g)
  refine h.trans (congrArg Neg.neg ?_)
  exact (dual.map_comp i₀.hom.op (g.f (-1)).op).symm

end HodgeAtoms.Stack
