module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.forwardLinear
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.forwardLinear
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.normal_sheaf_action_model_comparison.scalar_compatibility_comp
import all HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.picard_stack_additive_morphism_public.id
import all HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.picard_stack_additive_morphism_public.comp
import all HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.picard_stack_additive_morphism_public.IsIsomorphic

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_picard_restricted
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.obstruction_theory_cone_embedding.dual_picard_chart_presentation.linear_chart.slice.api
public section
open CategoryTheory Opposite Bicategory
open scoped Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack.CotangentLocal
universe v u v' u' w

set_option backward.isDefEq.respectTransparency false in
theorem chartLinearCancel
    {C : Type u} [Category.{v} C] {J : GrothendieckTopology C} {O : Sheaf J CommRingCat.{w}}
    {P Q R : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{v',u'}}
    (L : StructureSheafLinearPicardStack J O P)
    (M : StructureSheafLinearPicardStack J O Q)
    (N : StructureSheafLinearPicardStack J O R)
    (G : PicardStackMorphism Q R
      (fun z => M.monoidal z.as.unop) (fun z => N.monoidal z.as.unop)
      (fun z => M.symmetric z.as.unop) (fun z => N.symmetric z.as.unop)
      (fun f => M.restrictionMonoidal f) (fun f => N.restrictionMonoidal f))
    (g : PicardStackScalarCompatibility M N G)
    (he : ∀ x : C, (G.toStrongTrans.app ⟨op x⟩).toFunctor.IsEquivalence)
    (F : PicardStackMorphism P R
      (fun z => L.monoidal z.as.unop) (fun z => N.monoidal z.as.unop)
      (fun z => L.symmetric z.as.unop) (fun z => N.symmetric z.as.unop)
      (fun f => L.restrictionMonoidal f) (fun f => N.restrictionMonoidal f))
    (f : PicardStackScalarCompatibility L N F)
    (c : P ⟶ Q) (α : c ≫ G.toStrongTrans ≅ F.toStrongTrans) :
    ∃ H : PicardStackMorphism P Q
      (fun z => L.monoidal z.as.unop) (fun z => M.monoidal z.as.unop)
      (fun z => L.symmetric z.as.unop) (fun z => M.symmetric z.as.unop)
      (fun f => L.restrictionMonoidal f) (fun f => M.restrictionMonoidal f),
      Nonempty (PicardStackScalarCompatibility L M H) ∧ Nonempty (c ≅ H.toStrongTrans) := by
  obtain ⟨I, i, h, _⟩ := PicardStackScalarCompatibility.exists_inverse M N G g he
  obtain ⟨e, he', _⟩ := h
  let β : G.toStrongTrans ≫ I.toStrongTrans ≅ 𝟙 Q :=
    Pseudofunctor.StrongTrans.isoMk (fun x => asIso (e.app x)) (fun k => e.naturality k)
  exact ⟨F.comp I, ⟨PicardStackScalarCompatibility.comp L N M F I f i⟩,
    ⟨(ρ_ c).symm ≪≫ whiskerLeftIso c β.symm ≪≫ (α_ c _ _).symm ≪≫ whiskerRightIso α I.toStrongTrans⟩⟩

open TauCeti.SheafOfModules (ringCatSheaf)
attribute [-instance] CategoryTheory.GrothendieckTopology.wEqualsLocallyBijective_type_max
set_option backward.isDefEq.respectTransparency false in
theorem chartForwardSliceLinear {C : Type 1} [SmallCategory C]
    {J : GrothendieckTopology C} (O : Sheaf J CommRingCat.{1}) (q : C)
    [J.HasSheafCompose (forget₂ CommRingCat.{1} RingCat.{1})]
    [(J.over q).HasSheafCompose (forget₂ CommRingCat.{1} RingCat.{1})]
    [∀ W : C, HasWeakSheafify (J.over W) (Type 1)]
    [∀ W : C, (J.over W).WEqualsLocallyBijective (Type 1)]
    [∀ W : Over q, HasWeakSheafify ((J.over q).over W) (Type 1)]
    [∀ W : Over q, ((J.over q).over W).WEqualsLocallyBijective (Type 1)]
    (d : Arrow (SheafOfModules.{1} (ringCatSheaf O)))
    (a : Arrow (SheafOfModules.{1} (ringCatSheaf (O.over q)))) :
    let t := (SheafOfModules.toSheaf (ringCatSheaf O)).mapArrow.obj d
    let v := (SheafOfModules.toSheaf (ringCatSheaf (O.over q))).mapArrow.obj a
    let Q := abelianQuotientStack J t.left t.right t.hom
    let K := abelianQuotientStack (J.over q) v.left v.right v.hom
    let M := (moduleQuotient_linearPicard (O.over q) a.hom).choose
    let N := chartPicardRestrictedLinear q Q (moduleQuotient_linearPicard O d.hom).choose
    ∀ c : K ⟶ (Over.forget q).op.toPseudofunctor.comp Q, IsLinearQuotientSlice O q d a c →
      ∃ H : PicardStackMorphism K (Q.over q)
        (fun W => M.monoidal W.as.unop) (fun W => N.monoidal W.as.unop)
        (fun W => M.symmetric W.as.unop) (fun W => N.symmetric W.as.unop)
        (fun f => M.restrictionMonoidal f) (fun f => N.restrictionMonoidal f),
        Nonempty (PicardStackScalarCompatibility M N H) ∧ Nonempty (c ≅ H.toStrongTrans) := by
  intro t v Q K M N c hc
  obtain ⟨F, ⟨f⟩, ⟨α⟩⟩ := hc
  obtain ⟨G, he, ⟨g⟩, eq⟩ := quotientPicard_sliceScalarCompatibility_canonical O q d
  refine chartLinearCancel M N _ G g he F f c ?_
  have hr : G.toStrongTrans = abelianQuotientStackSliceRestriction J t.left t.right t.hom q :=
    eq_of_heq eq
  rw [hr]
  exact α

end HodgeAtoms.Stack.CotangentLocal
