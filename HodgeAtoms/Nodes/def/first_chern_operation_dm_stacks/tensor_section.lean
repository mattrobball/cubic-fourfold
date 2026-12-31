module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.rational_section_representative
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.rational_section_representative.api
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.rational_section_germ_relation
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.rational_section.api
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.structure_sheaf_comparison
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.TensorProduct.Monoidal
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.TensorProduct.Basic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_symmetric_monoidal.child2_bilinear

public section

noncomputable section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry MonoidalCategory

namespace HodgeAtoms.Stack

universe u v

variable {C : Type u} [SmallCategory C] {J : GrothendieckTopology C}
  [J.HasSheafCompose (forget₂ CommRingCat RingCat.{u})]
  [HasWeakSheafify J AddCommGrpCat.{u}] [J.WEqualsLocallyBijective AddCommGrpCat.{u}]

/-- The pure tensor of two section values in the sheaf tensor product. -/
def tensorSectionValue (R : Sheaf J CommRingCat.{u})
    (M N : SheafOfModules.{u} (TauCeti.SheafOfModules.ringCatSheaf R))
    (U : Cᵒᵖ) (m : M.val.obj U) (n : N.val.obj U) :
    (TauCeti.SheafOfModules.tensorProduct R M N).val.obj U :=
  ((SheafOfModules.tensorUnderlyingIso M N ≪≫
    (TauCeti.SheafOfModules.tensorProductIso R M N).symm).hom.val.app U)
      ((CategoryTheory.Sheaf.moduleTensorBilinearSheafMap R M N).hom.app U (m, n))

lemma tensorSectionValue_natural (R : Sheaf J CommRingCat.{u})
    (M N : SheafOfModules.{u} (TauCeti.SheafOfModules.ringCatSheaf R))
    {U V : Cᵒᵖ} (f : U ⟶ V) (m : M.val.obj U) (n : N.val.obj U) :
    (TauCeti.SheafOfModules.tensorProduct R M N).val.map f
        (tensorSectionValue R M N U m n) =
      tensorSectionValue R M N V (M.val.map f m) (N.val.map f n) := by
  let e := SheafOfModules.tensorUnderlyingIso M N ≪≫
    (TauCeti.SheafOfModules.tensorProductIso R M N).symm
  let p := CategoryTheory.Sheaf.moduleTensorBilinearSheafMap R M N
  have hp : p.hom.app V (M.val.map f m, N.val.map f n) =
      (M ⊗ N).val.map f (p.hom.app U (m, n)) := by
    have h := congrArg (fun (g : (↑(M.val.obj U) × ↑(N.val.obj U)) ⟶
        ↑((M ⊗ N).val.obj V)) => g (m, n)) (p.hom.naturality f)
    exact h
  have he := PresheafOfModules.naturality_apply e.hom.val f (p.hom.app U (m, n))
  exact he.symm.trans (congrArg (e.hom.val.app V) hp.symm)


/-- Tensor product of two representatives of rational sections, on the intersection of their
domains. -/
def tensorRepresentative {X : StackInGroupoids.{u}}
    (hX : IsDeligneMumford X)
    (A B : SheafOfModules.{u + 1} (TauCeti.SheafOfModules.ringCatSheaf
      (structureSheafCommRing X.toSchPseudofunctor)))
    (r : rationalSectionRepresentative X
      ((SheafOfModules.restrictScalars.{u + 1}
        (structureSheafComparison X).inv).obj A))
    (s : rationalSectionRepresentative X
      ((SheafOfModules.restrictScalars.{u +  1}
        (structureSheafComparison X).inv).obj B)) :
    rationalSectionRepresentative X
      ((SheafOfModules.restrictScalars.{u + 1}
        (structureSheafComparison X).inv).obj
        (TauCeti.SheafOfModules.tensorProduct
          (structureSheafCommRing X.toSchPseudofunctor) A B)) := by
  let C : {s : Set (dmFiniteTypeProperStacks.points X) //
      @IsOpen _ (dmFiniteTypeProperStacks.pointsTopology X) s ∧
        @Dense _ (dmFiniteTypeProperStacks.pointsTopology X) s} :=
    ⟨r.denseOpen.1 ∩ s.denseOpen.1,
      @IsOpen.inter _ (dmFiniteTypeProperStacks.pointsTopology X) _ _
        r.denseOpen.2.1 s.denseOpen.2.1,
      @Dense.inter_of_isOpen_right _ (dmFiniteTypeProperStacks.pointsTopology X) _ _
        r.denseOpen.2.2 s.denseOpen.2.2 s.denseOpen.2.1⟩
  letI : Category (denseOpenEtaleSubcategory X C) :=
    ObjectProperty.FullSubcategory.category _
  letI : Category (denseOpenEtaleSubcategory X r.denseOpen) :=
    ObjectProperty.FullSubcategory.category _
  letI : Category (denseOpenEtaleSubcategory X s.denseOpen) :=
    ObjectProperty.FullSubcategory.category _
  let liftR : denseOpenEtaleSubcategory X C →
      denseOpenEtaleSubcategory X r.denseOpen :=
    fun W => ⟨W.obj, fun T g t => Set.inter_subset_left (W.property T g t)⟩
  let liftS : denseOpenEtaleSubcategory X C →
      denseOpenEtaleSubcategory X s.denseOpen :=
    fun W => ⟨W.obj, fun T g t => Set.inter_subset_right (W.property T g t)⟩
  refine ⟨C, ⟨fun W => tensorSectionValue
    (structureSheafCommRing X.toSchPseudofunctor) A B _
      (r.sectionData.val (op (liftR W.unop)))
      (s.sectionData.val (op (liftS W.unop))), ?_⟩⟩
  intro W W' g
  let f0 : op W.unop.obj ⟶ op W'.unop.obj := Quiver.Hom.op g.unop.hom
  let gR : liftR W'.unop ⟶ liftR W.unop :=
    ObjectProperty.homMk (X := liftR W'.unop) (Y := liftR W.unop) g.unop.hom
  let gS : liftS W'.unop ⟶ liftS W.unop :=
    ObjectProperty.homMk (X := liftS W'.unop) (Y := liftS W.unop) g.unop.hom
  have hr := Functor.sections_property r.sectionData (Quiver.Hom.op gR)
  have hs := Functor.sections_property s.sectionData (Quiver.Hom.op gS)
  change A.val.map f0 (r.sectionData.val (op (liftR W.unop))) =
    r.sectionData.val (op (liftR W'.unop)) at hr
  change B.val.map f0 (s.sectionData.val (op (liftS W.unop))) =
    s.sectionData.val (op (liftS W'.unop)) at hs
  change (TauCeti.SheafOfModules.tensorProduct
    (structureSheafCommRing X.toSchPseudofunctor) A B).val.map f0
      (tensorSectionValue _ A B _
        (r.sectionData.val (op (liftR W.unop)))
        (s.sectionData.val (op (liftS W.unop)))) = _
  exact (tensorSectionValue_natural _ A B f0 _ _).trans
    (congrArg₂ (tensorSectionValue _ A B _) hr hs)

/-- Tensoring preserves dense-open agreement in the first factor. -/
lemma tensorRepresentative_germ_left {X : StackInGroupoids.{u}}
    (hX : IsDeligneMumford X)
    (A B : SheafOfModules.{u + 1} (TauCeti.SheafOfModules.ringCatSheaf
      (structureSheafCommRing X.toSchPseudofunctor)))
    (r r' : rationalSectionRepresentative X
      ((SheafOfModules.restrictScalars.{u + 1} (structureSheafComparison X).inv).obj A))
    (s : rationalSectionRepresentative X
      ((SheafOfModules.restrictScalars.{u + 1} (structureSheafComparison X).inv).obj B))
    (h : rationalSectionGermRelation X _ r r') :
    rationalSectionGermRelation X _ (tensorRepresentative hX A B r s)
      (tensorRepresentative hX A B r' s) := by
  letI : TopologicalSpace (dmFiniteTypeProperStacks.points X) :=
    dmFiniteTypeProperStacks.pointsTopology X
  obtain ⟨D, hD, hagree⟩ := h
  let E : {t : Set (dmFiniteTypeProperStacks.points X) //
      @IsOpen _ (dmFiniteTypeProperStacks.pointsTopology X) t ∧
        @Dense _ (dmFiniteTypeProperStacks.pointsTopology X) t} :=
    ⟨D.val ∩ s.denseOpen.val, D.property.1.inter s.denseOpen.property.1,
      D.property.2.inter_of_isOpen_right s.denseOpen.property.2 s.denseOpen.property.1⟩
  refine ⟨E, ?_, ?_⟩
  · intro x hx
    exact ⟨⟨(hD hx.1).1, hx.2⟩, ⟨(hD hx.1).2, hx.2⟩⟩
  · intro V
    have hval := hagree (op ⟨V.unop.obj, fun T g t => (V.unop.property T g t).1⟩)
    exact congrArg (fun z => tensorSectionValue _ A B _ z _) hval

/-- Tensoring preserves dense-open agreement in the second factor. -/
lemma tensorRepresentative_germ_right {X : StackInGroupoids.{u}}
    (hX : IsDeligneMumford X)
    (A B : SheafOfModules.{u + 1} (TauCeti.SheafOfModules.ringCatSheaf
      (structureSheafCommRing X.toSchPseudofunctor)))
    (r : rationalSectionRepresentative X
      ((SheafOfModules.restrictScalars.{u + 1} (structureSheafComparison X).inv).obj A))
    (s s' : rationalSectionRepresentative X
      ((SheafOfModules.restrictScalars.{u + 1} (structureSheafComparison X).inv).obj B))
    (h : rationalSectionGermRelation X _ s s') :
    rationalSectionGermRelation X _ (tensorRepresentative hX A B r s)
      (tensorRepresentative hX A B r s') := by
  letI : TopologicalSpace (dmFiniteTypeProperStacks.points X) :=
    dmFiniteTypeProperStacks.pointsTopology X
  obtain ⟨D, hD, hagree⟩ := h
  let E : {t : Set (dmFiniteTypeProperStacks.points X) //
      @IsOpen _ (dmFiniteTypeProperStacks.pointsTopology X) t ∧
        @Dense _ (dmFiniteTypeProperStacks.pointsTopology X) t} :=
    ⟨r.denseOpen.val ∩ D.val, r.denseOpen.property.1.inter D.property.1,
      r.denseOpen.property.2.inter_of_isOpen_right D.property.2 D.property.1⟩
  refine ⟨E, ?_, ?_⟩
  · intro x hx
    exact ⟨⟨hx.1, (hD hx.2).1⟩, ⟨hx.1, (hD hx.2).2⟩⟩
  · intro V
    have hval := hagree (op ⟨V.unop.obj, fun T g t => (V.unop.property T g t).2⟩)
    exact congrArg (tensorSectionValue _ A B _ _) hval

/-- The product of rational sections of two sheaves of modules. -/
def tensorRationalSection {X : StackInGroupoids.{u}} (hX : IsDeligneMumford X)
    (A B : SheafOfModules.{u + 1} (TauCeti.SheafOfModules.ringCatSheaf
      (structureSheafCommRing X.toSchPseudofunctor))) :
    rationalSection X ((SheafOfModules.restrictScalars.{u + 1}
      (structureSheafComparison X).inv).obj A) →
    rationalSection X ((SheafOfModules.restrictScalars.{u + 1}
      (structureSheafComparison X).inv).obj B) →
    rationalSection X ((SheafOfModules.restrictScalars.{u + 1}
      (structureSheafComparison X).inv).obj (TauCeti.SheafOfModules.tensorProduct
        (structureSheafCommRing X.toSchPseudofunctor) A B)) :=
  rationalSection.lift
    (fun r => rationalSection.lift
      (fun s => rationalSection.mk (tensorRepresentative hX A B r s))
      (fun s s' h => rationalSection.sound (tensorRepresentative_germ_right hX A B r s s' h)))
    (fun r r' h => by
      funext t
      refine rationalSection.inductionOn t fun s => ?_
      simp only [rationalSection.lift_mk]
      exact rationalSection.sound (tensorRepresentative_germ_left hX A B r r' s h))

end HodgeAtoms.Stack