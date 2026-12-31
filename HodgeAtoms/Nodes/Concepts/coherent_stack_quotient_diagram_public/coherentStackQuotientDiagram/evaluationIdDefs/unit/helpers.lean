module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.coherent_stack_quotient_diagram_public.coherentStackQuotientAtlas
public import HodgeAtoms.Nodes.«def».stack_layer.strict_cogrothendieck_lift
public import HodgeAtoms.Nodes.«def».stack_layer.trivial_torsor_functor
public import HodgeAtoms.Nodes.«def».stack_layer.action_section_functor
public import HodgeAtoms.Nodes.«def».stack_layer.pointed_torsor_family_evaluation
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_total_public.stackActionQuotientProjection
public import HodgeAtoms.Nodes.«def».stack_layer.grothendieck_precomp
public import HodgeAtoms.Nodes.«def».stack_layer.trivial_coherent_action_restrict_group
public import HodgeAtoms.Nodes.Concepts.coherent_stack_quotient_diagram_public.coherentStackQuotientDiagram.evaluationIdHelpers
public import HodgeAtoms.Nodes.Concepts.coherent_stack_quotient_diagram_public.coherentStackQuotientDiagram.evaluationIdPrecompHelpers
import HodgeAtoms.Nodes.«def».stack_layer.equivariant_unit_functor
import HodgeAtoms.Nodes.«def».stack_layer.pointed_torsor_family_evaluation.marked.api
import HodgeAtoms.Nodes.«def».stack_layer.grothendieck_section_functor
import HodgeAtoms.Nodes.«def».stack_layer.grothendieck_cancel
import HodgeAtoms.Nodes.«def».stack_layer.action_section_functor.api
import HodgeAtoms.Nodes.«def».stack_layer.action_section_functor.forget_labels.api
import HodgeAtoms.Nodes.«def».stack_layer.strict_cogrothendieck_lift.map_eq.api
import HodgeAtoms.Nodes.Concepts.torsor_section_is_initial_labelled_point
import HodgeAtoms.Nodes.Concepts.coherent_equivariant_map_fibre_groupoid
import StacksFrontier.CategoryTheory.Bicategory.CoGrothendieckInverseImage
import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.Cat

public section

open CategoryTheory Opposite AlgebraicGeometry
open scoped MonObj Bicategory Pseudofunctor.StrongTrans

set_option backward.isDefEq.respectTransparency false

namespace HodgeAtoms.Stack

universe u u₁ v₁

/-- Reverse a morphism of the CoGrothendieck construction of a groupoid-valued pseudofunctor into
a morphism of its Grothendieck construction. -/
noncomputable def coGrothRevHom {C : Type u₁} [Category.{v₁} C]
    {Z : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{u, u + 1}}
    (hZ : ∀ U : Cᵒᵖ, IsGroupoid (Z.obj ⟨U⟩))
    {a b : Z.CoGrothendieck} (m : a ⟶ b) :
    (⟨op b.base, b.fiber⟩ : Z.Grothendieck) ⟶ ⟨op a.base, a.fiber⟩ :=
  ⟨m.base.op, groupoidInv (hZ (op a.base)) m.fiber⟩

/-- Unreverse a morphism of the Grothendieck construction of a groupoid-valued pseudofunctor back
into its CoGrothendieck construction. -/
noncomputable def coGrothUnrevHom {C : Type u₁} [Category.{v₁} C]
    {Z : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{u, u + 1}}
    (hZ : ∀ U : Cᵒᵖ, IsGroupoid (Z.obj ⟨U⟩))
    {a b : Z.CoGrothendieck}
    (ψ : (⟨op b.base, b.fiber⟩ : Z.Grothendieck) ⟶ ⟨op a.base, a.fiber⟩) : a ⟶ b :=
  ⟨ψ.base.unop, groupoidInv (hZ (op a.base)) ψ.fiber⟩

/-- Explicit component formula for `coGrothRevHom`. -/
theorem coGrothRevHom_eq_mk {C : Type u₁} [Category.{v₁} C]
    {Z : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{u, u + 1}}
    (hZ : ∀ U : Cᵒᵖ, IsGroupoid (Z.obj ⟨U⟩))
    {a b : Z.CoGrothendieck} (m : a ⟶ b) :
    coGrothRevHom hZ m = ⟨m.base.op, groupoidInv (hZ (op a.base)) m.fiber⟩ := by
  rfl

/-- Unreversing a morphism of `Z.Grothendieck` has base `ψ.base.unop`. -/
theorem coGrothUnrevHom_base {C : Type u₁} [Category.{v₁} C]
    {Z : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{u, u + 1}}
    (hZ : ∀ U : Cᵒᵖ, IsGroupoid (Z.obj ⟨U⟩))
    {a b : Z.CoGrothendieck}
    (ψ : (⟨op b.base, b.fiber⟩ : Z.Grothendieck) ⟶ ⟨op a.base, a.fiber⟩) :
    (coGrothUnrevHom hZ ψ).base = ψ.base.unop := by
  rfl

/-- Reversing after unreversing is the identity on Grothendieck morphisms. -/
theorem coGrothRevHom_unrev {C : Type u₁} [Category.{v₁} C]
    {Z : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{u, u + 1}}
    (hZ : ∀ U : Cᵒᵖ, IsGroupoid (Z.obj ⟨U⟩))
    {a b : Z.CoGrothendieck}
    (ψ : (⟨op b.base, b.fiber⟩ : Z.Grothendieck) ⟶ ⟨op a.base, a.fiber⟩) :
    coGrothRevHom hZ (coGrothUnrevHom hZ ψ) = ψ := by
  refine grothHom_ext rfl ?_
  dsimp only [coGrothRevHom, coGrothUnrevHom]
  have : IsGroupoid (Z.obj ⟨op a.base⟩) := hZ (op a.base)
  exact heq_of_eq (IsIso.inv_inv (f := ψ.fiber))

/-- Reversing morphisms in a CoGrothendieck construction is contravariant on composition. -/
theorem coGrothRevHom_comp {C : Type u₁} [Category.{v₁} C]
    {Z : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{u, u + 1}}
    (hZ : ∀ U : Cᵒᵖ, IsGroupoid (Z.obj ⟨U⟩))
    {a b c : Z.CoGrothendieck} (f : a ⟶ b) (g : b ⟶ c) :
    coGrothRevHom hZ (f ≫ g) = coGrothRevHom hZ g ≫ coGrothRevHom hZ f := by
  refine grothHom_ext rfl ?_
  dsimp only [coGrothRevHom]
  rw [Pseudofunctor.CoGrothendieck.categoryStruct_comp_fiber,
    Pseudofunctor.Grothendieck.categoryStruct_comp_fiber]
  dsimp only
  refine heq_of_eq ?_
  have hinv :
      groupoidInv (hZ (op a.base))
        ((Z.mapComp g.base.op.toLoc f.base.op.toLoc).inv.toNatTrans.app c.fiber) =
      (Z.mapComp g.base.op.toLoc f.base.op.toLoc).hom.toNatTrans.app c.fiber :=
    @IsIso.inv_eq_of_hom_inv_id _ _ _ _ _ ((hZ (op a.base)).all_isIso _) _
      (Cat.Hom.inv_hom_id_toNatTrans_app (Z.mapComp g.base.op.toLoc f.base.op.toLoc) c.fiber)
  rw [groupoidInv_comp, groupoidInv_comp, groupoidInv_map (hZ (op b.base)) (hZ (op a.base)),
    hinv, Category.assoc]

/-- Reversing morphisms in a CoGrothendieck construction is injective. -/
theorem coGrothRevHom_injective {C : Type u₁} [Category.{v₁} C]
    {Z : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{u, u + 1}}
    (hZ : ∀ U : Cᵒᵖ, IsGroupoid (Z.obj ⟨U⟩))
    {a b : Z.CoGrothendieck} {f g : a ⟶ b}
    (h : coGrothRevHom hZ f = coGrothRevHom hZ g) : f = g := by
  have hb : f.base = g.base := Quiver.Hom.op_inj (congrArg Pseudofunctor.Grothendieck.Hom.base h)
  cases f with | mk fb ff =>
  cases g with | mk gb gf =>
  dsimp only at hb
  subst hb
  have hf : groupoidInv (hZ (op a.base)) ff = groupoidInv (hZ (op a.base)) gf :=
    eq_of_heq (Pseudofunctor.Grothendieck.Hom.mk.inj h).2
  have : IsGroupoid (Z.obj ⟨op a.base⟩) := hZ (op a.base)
  have hf' : ff = gf := by
    simpa only [groupoidInv, IsIso.inv_inv] using congrArg (groupoidInv (hZ (op a.base))) hf
  subst hf'
  rfl

/-- Applying a cocone `q` and forgetting labels to `actionSectionFunctor` is vertically
isomorphic to the reversed CoGrothendieck map of the identity-label restriction `j`, naturally
in morphisms of `F.CoGrothendieck`. -/
theorem eval_actionSectionFunctor_iso {S : Scheme.{u}} (G : Grp (Over S))
    {F Z : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1}}
    (hF : ∀ U : (Over S)ᵒᵖ, IsGroupoid (F.obj ⟨U⟩))
    (hZ : ∀ U : (Over S)ᵒᵖ, IsGroupoid (Z.obj ⟨U⟩))
    (A : CoherentGroupPresheafAction (yonedaGrp.obj G) F)
    (q : A.action ⟶ (HodgeAtoms.trivialCoherentAction (yonedaGrp.obj G) Z).action) :
    let K := CategoryTheory.Grothendieck.forget (HodgeAtoms.deloopedPresheaf (yonedaGrp.obj G))
    let Fq := Pseudofunctor.Grothendieck.map q ⋙ grothendieckPrecomp K Z
    let j : F ⟶ Z := Eq.mp
      (congrArg₂ (fun C D : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1} => C ⟶ D)
        A.restrict (identityLabelProjection G Z))
      ((yonedaGrp.obj G).singleObjSection.toFunctor.toPseudofunctor.whiskerLeft q)
    ∃ eSec : ∀ z : F.CoGrothendieck,
        Fq.obj ((actionSectionFunctor A hF).obj (op z)) ≅
        ⟨op ((Pseudofunctor.CoGrothendieck.map j).obj z).base,
          ((Pseudofunctor.CoGrothendieck.map j).obj z).fiber⟩,
      (∀ z : F.CoGrothendieck, ∃ h, (eSec z).hom.base = eqToHom h) ∧
      (∀ {z z' : F.CoGrothendieck} (f : z ⟶ z'),
        Fq.map ((actionSectionFunctor A hF).map f.op) ≫ (eSec z).hom =
        (eSec z').hom ≫ coGrothRevHom hZ ((Pseudofunctor.CoGrothendieck.map j).map f)) := by
  let K := CategoryTheory.Grothendieck.forget (HodgeAtoms.deloopedPresheaf (yonedaGrp.obj G))
  let T := HodgeAtoms.trivialCoherentAction (yonedaGrp.obj G) Z
  let j : F ⟶ Z := Eq.mp
    (congrArg₂ (fun C D : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1} => C ⟶ D)
      A.restrict (identityLabelProjection G Z))
    ((yonedaGrp.obj G).singleObjSection.toFunctor.toPseudofunctor.whiskerLeft q)
  have hj_eq : (show F ⟶ Z from A.restrict ▸ T.restrict ▸
      (yonedaGrp.obj G).singleObjSection.toFunctor.toPseudofunctor.whiskerLeft q) = j := by
    have haux : ∀ {C₁ C₂ D₁ D₂ : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1}}
        (hC : C₁ = C₂) (hD₁ hD₂ : D₁ = D₂) (u : C₁ ⟶ D₁),
        (show C₂ ⟶ D₂ from hC ▸ hD₁ ▸ u) =
          Eq.mp (congrArg₂ (fun C D : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1} => C ⟶ D)
            hC hD₂) u := by
      rintro C₁ _ D₁ _ rfl rfl hD₂ u
      rfl
    exact haux A.restrict T.restrict (identityLabelProjection G Z) _
  obtain ⟨e₁, he₁⟩ := actionSectionFunctor_naturality A T hF hZ q
  obtain ⟨hTriv, hTriv_map⟩ := actionSectionFunctor_trivial_forgetLabels (yonedaGrp.obj G) Z hZ
  have hobj_eq : ∀ z : F.CoGrothendieck,
      (grothendieckPrecomp K Z).obj ((actionSectionFunctor T hZ).obj
        (op ((Pseudofunctor.CoGrothendieck.map (show F ⟶ Z from A.restrict ▸ T.restrict ▸
          (yonedaGrp.obj G).singleObjSection.toFunctor.toPseudofunctor.whiskerLeft q)).obj z))) =
      ⟨op ((Pseudofunctor.CoGrothendieck.map j).obj z).base,
        ((Pseudofunctor.CoGrothendieck.map j).obj z).fiber⟩ := fun z => by
    rw [hTriv, hj_eq]
  let eSec (z : F.CoGrothendieck) :
      (grothendieckPrecomp K Z).obj ((Pseudofunctor.Grothendieck.map q).obj
        ((actionSectionFunctor A hF).obj (op z))) ≅
      ⟨op ((Pseudofunctor.CoGrothendieck.map j).obj z).base,
        ((Pseudofunctor.CoGrothendieck.map j).obj z).fiber⟩ :=
    (grothendieckPrecomp K Z).mapIso (e₁.app (op z)) ≪≫ eqToIso (hobj_eq z)
  refine ⟨eSec, ?_, ?_⟩
  · intro z
    have := he₁ (op z)
    let hbase₁ := (IsHomLift.domain_eq (Pseudofunctor.Grothendieck.forget T.action)
        (𝟙 ((yonedaGrp.obj G).singleObjSection.toFunctor.obj (op z.base))) (e₁.hom.app (op z))).trans
      (IsHomLift.codomain_eq (Pseudofunctor.Grothendieck.forget T.action)
        (𝟙 ((yonedaGrp.obj G).singleObjSection.toFunctor.obj (op z.base))) (e₁.hom.app (op z))).symm
    have hfac := IsHomLift.fac' (Pseudofunctor.Grothendieck.forget T.action)
      (𝟙 ((yonedaGrp.obj G).singleObjSection.toFunctor.obj (op z.base))) (e₁.hom.app (op z))
    rw [Category.id_comp, eqToHom_trans] at hfac
    have h1 : ((grothendieckPrecomp K Z).map (e₁.hom.app (op z))).base =
        eqToHom (congrArg K.obj hbase₁) :=
      (congrArg K.map hfac).trans (eqToHom_map K hbase₁)
    have h2 : ∀ {a b : Z.Grothendieck} (e : a = b),
        (eqToHom e).base = eqToHom (congrArg Pseudofunctor.Grothendieck.base e) := by
      rintro a _ rfl; rfl
    refine ⟨(congrArg K.obj hbase₁).trans (congrArg Pseudofunctor.Grothendieck.base (hobj_eq z)), ?_⟩
    change ((grothendieckPrecomp K Z).map (e₁.hom.app (op z)) ≫ eqToHom (hobj_eq z)).base = _
    rw [Pseudofunctor.Grothendieck.categoryStruct_comp_base, h1, h2, eqToHom_trans]
  · intro z z' f
    let j₁ : F ⟶ Z := A.restrict ▸ T.restrict ▸
      (yonedaGrp.obj G).singleObjSection.toFunctor.toPseudofunctor.whiskerLeft q
    have hnat1 :
        (grothendieckPrecomp K Z).map ((Pseudofunctor.Grothendieck.map q).map
          ((actionSectionFunctor A hF).map f.op)) ≫
          (grothendieckPrecomp K Z).map (e₁.hom.app (op z)) =
        (grothendieckPrecomp K Z).map (e₁.hom.app (op z')) ≫
          (grothendieckPrecomp K Z).map ((actionSectionFunctor T hZ).map
            ((Pseudofunctor.CoGrothendieck.map j₁).map f).op) := by
      rw [← Functor.map_comp, ← Functor.map_comp]
      exact congrArg (grothendieckPrecomp K Z).map (e₁.hom.naturality f.op)
    have htriv :
        (grothendieckPrecomp K Z).map ((actionSectionFunctor T hZ).map
          ((Pseudofunctor.CoGrothendieck.map j).map f).op) ≫
          eqToHom (hTriv ((Pseudofunctor.CoGrothendieck.map j).obj z)) =
        eqToHom (hTriv ((Pseudofunctor.CoGrothendieck.map j).obj z')) ≫
          coGrothRevHom hZ ((Pseudofunctor.CoGrothendieck.map j).map f) := by
      have : IsGroupoid (Z.obj ⟨op z.base⟩) := hZ (op z.base)
      have hm := hTriv_map ((Pseudofunctor.CoGrothendieck.map j).map f)
      have h' := congrArg (eqToHom (hTriv ((Pseudofunctor.CoGrothendieck.map j).obj z')) ≫ ·) hm
      let arr : (⟨op ((Pseudofunctor.CoGrothendieck.map j).obj z').base,
            ((Pseudofunctor.CoGrothendieck.map j).obj z').fiber⟩ : Z.Grothendieck) ⟶
          ⟨op ((Pseudofunctor.CoGrothendieck.map j).obj z).base,
            ((Pseudofunctor.CoGrothendieck.map j).obj z).fiber⟩ :=
        ⟨((Pseudofunctor.CoGrothendieck.map j).map f).base.op,
          inv ((Pseudofunctor.CoGrothendieck.map j).map f).fiber⟩
      have h'' : (grothendieckPrecomp K Z).map ((actionSectionFunctor T hZ).map
          ((Pseudofunctor.CoGrothendieck.map j).map f).op) ≫
          eqToHom (hTriv ((Pseudofunctor.CoGrothendieck.map j).obj z)) =
        eqToHom (hTriv ((Pseudofunctor.CoGrothendieck.map j).obj z')) ≫ arr := by
        simpa only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp] using h'
      have hrev : arr = coGrothRevHom hZ ((Pseudofunctor.CoGrothendieck.map j).map f) := by
        refine grothHom_ext rfl (heq_of_eq ?_)
        exact (IsIso.inv_eq_of_hom_inv_id (groupoidInv_hom_inv_id (hZ (op z.base)) _)).symm
      exact h''.trans
        (congrArg (eqToHom (hTriv ((Pseudofunctor.CoGrothendieck.map j).obj z')) ≫ ·) hrev)
    have htriv' :
        (grothendieckPrecomp K Z).map ((actionSectionFunctor T hZ).map
          ((Pseudofunctor.CoGrothendieck.map j₁).map f).op) ≫
          eqToHom (hobj_eq z) =
        eqToHom (hobj_eq z') ≫ coGrothRevHom hZ ((Pseudofunctor.CoGrothendieck.map j).map f) := by
      have aux : ∀ {u₁ u₂ : F ⟶ Z} (hu : u₁ = u₂)
          (e₀ : (grothendieckPrecomp K Z).obj ((actionSectionFunctor T hZ).obj
            (op ((Pseudofunctor.CoGrothendieck.map u₁).obj z))) =
            ⟨op ((Pseudofunctor.CoGrothendieck.map u₂).obj z).base,
              ((Pseudofunctor.CoGrothendieck.map u₂).obj z).fiber⟩)
          (e₁' : (grothendieckPrecomp K Z).obj ((actionSectionFunctor T hZ).obj
            (op ((Pseudofunctor.CoGrothendieck.map u₁).obj z'))) =
            ⟨op ((Pseudofunctor.CoGrothendieck.map u₂).obj z').base,
              ((Pseudofunctor.CoGrothendieck.map u₂).obj z').fiber⟩)
          (ht : (grothendieckPrecomp K Z).map ((actionSectionFunctor T hZ).map
              ((Pseudofunctor.CoGrothendieck.map u₂).map f).op) ≫
              eqToHom (hTriv ((Pseudofunctor.CoGrothendieck.map u₂).obj z)) =
            eqToHom (hTriv ((Pseudofunctor.CoGrothendieck.map u₂).obj z')) ≫
              coGrothRevHom hZ ((Pseudofunctor.CoGrothendieck.map u₂).map f)),
          (grothendieckPrecomp K Z).map ((actionSectionFunctor T hZ).map
              ((Pseudofunctor.CoGrothendieck.map u₁).map f).op) ≫ eqToHom e₀ =
            eqToHom e₁' ≫ coGrothRevHom hZ ((Pseudofunctor.CoGrothendieck.map u₂).map f) := by
        rintro u₁ _ rfl e₀ e₁' ht
        exact ht
      exact aux hj_eq (hobj_eq z) (hobj_eq z') htriv
    calc
      (grothendieckPrecomp K Z).map ((Pseudofunctor.Grothendieck.map q).map
          ((actionSectionFunctor A hF).map f.op)) ≫ (eSec z).hom
          = ((grothendieckPrecomp K Z).map ((Pseudofunctor.Grothendieck.map q).map
              ((actionSectionFunctor A hF).map f.op)) ≫
              (grothendieckPrecomp K Z).map (e₁.hom.app (op z))) ≫ eqToHom (hobj_eq z) := by
                change _ ≫ ((grothendieckPrecomp K Z).map (e₁.hom.app (op z)) ≫ eqToHom (hobj_eq z)) = _
                rw [Category.assoc]
      _ = ((grothendieckPrecomp K Z).map (e₁.hom.app (op z')) ≫
            (grothendieckPrecomp K Z).map ((actionSectionFunctor T hZ).map
              ((Pseudofunctor.CoGrothendieck.map j₁).map f).op)) ≫ eqToHom (hobj_eq z) := by
                rw [hnat1]
      _ = (grothendieckPrecomp K Z).map (e₁.hom.app (op z')) ≫
            ((grothendieckPrecomp K Z).map ((actionSectionFunctor T hZ).map
              ((Pseudofunctor.CoGrothendieck.map j₁).map f).op) ≫ eqToHom (hobj_eq z)) := by
                rw [Category.assoc]
      _ = (grothendieckPrecomp K Z).map (e₁.hom.app (op z')) ≫
            (eqToHom (hobj_eq z') ≫ coGrothRevHom hZ ((Pseudofunctor.CoGrothendieck.map j).map f)) := by
                rw [htriv']
      _ = (eSec z').hom ≫ coGrothRevHom hZ ((Pseudofunctor.CoGrothendieck.map j).map f) := by
                rw [← Category.assoc]
                rfl

/-- Abstract algebraic naturality step comparing the reversed presentation arrow with the reversed
unit arrow via the `χ` label and morphism laws and the marked evaluation square. -/
theorem unit_nat_step {C D : Type*} [Category* C] [Category* D] (Fq : C ⥤ D)
    {z z' y₀ y₁ : D} {a₀ a₁ b₀ b₁ c₀ c₁ c₁' d₀ d₁ : C}
    (revM : z' ⟶ z) (revJ : y₁ ⟶ y₀)
    (e₀ : Fq.obj d₀ ⟶ y₀) (e₁ : Fq.obj d₁ ⟶ y₁)
    (χ₀ : z ⟶ Fq.obj b₀) (χ₁ : z' ⟶ Fq.obj b₁) (χm : z' ⟶ Fq.obj c₁) (χm' : z' ⟶ Fq.obj c₁')
    (hc : c₁ = c₁') (hχm : HEq χm χm')
    (v₀ : a₀ ⟶ b₀) [IsIso v₀] (v₁ : a₁ ⟶ b₁) [IsIso v₁]
    (gm : b₀ ⟶ c₁) [IsIso gm]
    (w : a₀ ⟶ c₀) (v₁mid : c₀ ⟶ c₁')
    (μ_map : a₁ ⟶ c₀) (a_map : b₁ ⟶ c₁')
    (mk₀ : a₀ ≅ d₀) (mk₁ : a₁ ≅ d₁)
    (tMap : d₁ ⟶ d₀)
    (heSec : Fq.map tMap ≫ e₀ = e₁ ≫ revJ)
    (hLabel : χ₁ ≫ Fq.map a_map = χm')
    (hMorph : revM ≫ χ₀ ≫ Fq.map gm = χm)
    (hSq : HEq (w ≫ v₁mid) (v₀ ≫ gm))
    (hNat : μ_map ≫ v₁mid = v₁ ≫ a_map)
    (hMark : mk₁.hom ≫ tMap ≫ mk₀.inv ≫ w = μ_map) :
    revM ≫ (χ₀ ≫ Fq.map (inv v₀) ≫ Fq.map mk₀.hom ≫ e₀) =
      (χ₁ ≫ Fq.map (inv v₁) ≫ Fq.map mk₁.hom ≫ e₁) ≫ revJ := by
  subst hc
  cases eq_of_heq hχm
  have hSq' : w ≫ v₁mid = v₀ ≫ gm := eq_of_heq hSq
  have hcore1 : mk₁.hom ≫ tMap ≫ mk₀.inv ≫ v₀ ≫ gm = v₁ ≫ a_map := by
    calc
      mk₁.hom ≫ tMap ≫ mk₀.inv ≫ v₀ ≫ gm
          = mk₁.hom ≫ tMap ≫ mk₀.inv ≫ w ≫ v₁mid := by rw [← hSq']
      _ = (mk₁.hom ≫ tMap ≫ mk₀.inv ≫ w) ≫ v₁mid := by simp only [Category.assoc]
      _ = μ_map ≫ v₁mid := by rw [hMark]
      _ = v₁ ≫ a_map := hNat
  have hcore2 : inv v₁ ≫ mk₁.hom ≫ tMap = a_map ≫ inv gm ≫ inv v₀ ≫ mk₀.hom := by
    rw [IsIso.inv_comp_eq]
    calc
      mk₁.hom ≫ tMap
          = mk₁.hom ≫ tMap ≫ (mk₀.inv ≫ v₀ ≫ gm) ≫ inv gm ≫ inv v₀ ≫ mk₀.hom := by
              simp only [Category.assoc, IsIso.hom_inv_id_assoc, Iso.inv_hom_id, Category.comp_id]
      _ = (mk₁.hom ≫ tMap ≫ mk₀.inv ≫ v₀ ≫ gm) ≫ inv gm ≫ inv v₀ ≫ mk₀.hom := by
              simp only [Category.assoc]
      _ = v₁ ≫ a_map ≫ inv gm ≫ inv v₀ ≫ mk₀.hom := by rw [hcore1, Category.assoc]
  have hMorphInv : χm ≫ Fq.map (inv gm) = revM ≫ χ₀ := by
    rw [← hMorph, Category.assoc, Category.assoc, ← Fq.map_comp, IsIso.hom_inv_id, Fq.map_id,
      Category.comp_id]
  symm
  calc
    (χ₁ ≫ Fq.map (inv v₁) ≫ Fq.map mk₁.hom ≫ e₁) ≫ revJ
        = (χ₁ ≫ Fq.map (inv v₁) ≫ Fq.map mk₁.hom) ≫ (e₁ ≫ revJ) := by simp only [Category.assoc]
    _ = (χ₁ ≫ Fq.map (inv v₁) ≫ Fq.map mk₁.hom) ≫ (Fq.map tMap ≫ e₀) := by rw [← heSec]
    _ = (χ₁ ≫ Fq.map (inv v₁ ≫ mk₁.hom ≫ tMap)) ≫ e₀ := by
            simp only [Fq.map_comp, Category.assoc]
    _ = (χ₁ ≫ Fq.map (a_map ≫ inv gm ≫ inv v₀ ≫ mk₀.hom)) ≫ e₀ := by rw [hcore2]
    _ = ((χ₁ ≫ Fq.map a_map) ≫ Fq.map (inv gm) ≫ Fq.map (inv v₀) ≫ Fq.map mk₀.hom) ≫ e₀ := by
            simp only [Fq.map_comp, Category.assoc]
    _ = ((χm ≫ Fq.map (inv gm)) ≫ Fq.map (inv v₀) ≫ Fq.map mk₀.hom) ≫ e₀ := by
            rw [hLabel]
            simp only [Category.assoc]
    _ = revM ≫ (χ₀ ≫ Fq.map (inv v₀) ≫ Fq.map mk₀.hom ≫ e₀) := by
            rw [hMorphInv]
            simp only [Category.assoc]

/-- Base computation for a composite in `Grothendieck` where the trailing three factors are
vertical. -/
private theorem groth_comp_vertical_base {B : Type*} [Category* B]
    {P : LocallyDiscrete B ⥤ᵖ Cat.{u, u + 1}}
    {z a b c d : P.Grothendieck} (f : z ⟶ a) (g₁ : a ⟶ b) (g₂ : b ⟶ c) (g₃ : c ⟶ d)
    (hg₁ : ∃ h, g₁.base = eqToHom h) (hg₂ : ∃ h, g₂.base = eqToHom h)
    (hg₃ : ∃ h, g₃.base = eqToHom h)
    {t : B} (target : z.base ⟶ t) (hf : HEq f.base target) :
    HEq (f ≫ g₁ ≫ g₂ ≫ g₃).base target := by
  obtain ⟨h₁, hh₁⟩ := hg₁
  obtain ⟨h₂, hh₂⟩ := hg₂
  obtain ⟨h₃, hh₃⟩ := hg₃
  simp only [Pseudofunctor.Grothendieck.categoryStruct_comp_base]
  rw [hh₁, hh₂, hh₃, eqToHom_trans, eqToHom_trans]
  exact heq_comp_eqToHom _ hf

/-- Abstract cancellation for the marked evaluation relation. -/
private theorem marked_eval_cancel {C : Type*} [Category* C]
    {x x' p r y y' w v : C} (e₁ : x' = x) (i' : x' ⟶ p) (t : p ⟶ r) (iv : r ⟶ y')
    (e₂ : y' = y) (a : y ⟶ w) (b : x ⟶ w) (h₂ : w = v) (h₃ : w = v)
    (h : (i' ≫ t ≫ iv) ≫ eqToHom e₂ ≫ a ≫ eqToHom h₂ = eqToHom e₁ ≫ b ≫ eqToHom h₃) :
    (eqToHom e₁.symm ≫ i') ≫ t ≫ (iv ≫ eqToHom e₂) ≫ a = b := by
  subst e₁; subst e₂; subst h₂
  simpa only [eqToHom_refl, Category.id_comp, Category.comp_id, Category.assoc] using h

/-- Base computation for the pointwise unreversed arrow `u_hom` at a single point `x`, over an
abstract vertical-preserving functor `Fq`. -/
theorem unit_base_eq {S : Scheme.{u}} (G : Grp (Over S))
    [IsAffineHom G.X.hom] [Flat G.X.hom] [LocallyOfFinitePresentation G.X.hom]
    {F : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1}}
    (hF : ∀ U : (Over S)ᵒᵖ, IsGroupoid (F.obj ⟨U⟩))
    {A : CoherentGroupPresheafAction (yonedaGrp.obj G) F}
    {Pstack : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1}}
    (hP : ∀ U : (Over S)ᵒᵖ, IsGroupoid (Pstack.obj ⟨U⟩))
    (E : Pstack.CoGrothendieck ≌ StackActionQuotientTotal G A)
    (hE : E.functor ⋙ stackActionQuotientProjection G A = Pseudofunctor.CoGrothendieck.forget Pstack)
    (Fq : A.action.Grothendieck ⥤ Pstack.Grothendieck)
    (hFq_vert : ∀ {a b : A.action.Grothendieck} (g : a ⟶ b),
      (∃ h, g.base = eqToHom h) → ∃ h, (Fq.map g).base = eqToHom h)
    (jA : F ⟶ Pstack)
    (x : F.CoGrothendieck)
    (pt : CoherentEquivariantMaps G A ((torsorTotalSpace G).obj ((trivialTorsorFunctor G).obj x.base)))
    (t : Pstack.CoGrothendieck)
    (εinv : (⟨(trivialTorsorFunctor G).obj x.base, pt⟩ : StackActionQuotientTotal G A) ⟶
      E.functor.obj t) [IsIso εinv]
    (eSec : Fq.obj ((actionSectionFunctor A hF).obj (op x)) ≅
      ⟨op ((Pseudofunctor.CoGrothendieck.map jA).obj x).base,
        ((Pseudofunctor.CoGrothendieck.map jA).obj x).fiber⟩)
    (heSec : ∃ h, eSec.hom.base = eqToHom h)
    (mkIso : (((trivialTorsorPointedFamily G).evaluation A hF).ev x.base).obj pt ≅
      (actionSectionFunctor A hF).obj (op x))
    (hmkIso : (Pseudofunctor.Grothendieck.forget A.action).IsHomLift
      (𝟙 ((yonedaGrp.obj G).singleObjSection.toFunctor.obj (op x.base))) mkIso.hom)
    (χx : (⟨op t.base, t.fiber⟩ : Pstack.Grothendieck) ⟶
      Fq.obj ((E.functor.obj t).fiber.val.obj
        ((schemeActionLabelsMap G ((torsorTotalSpace G).map εinv.base)).obj
          (unitLabel ((trivialTorsorPointedFamily G).sec x.base)))))
    (hχb : HEq χx.base
      ((((schemeActionLabelsMap G ((torsorTotalSpace G).map εinv.base)).obj
          (unitLabel ((trivialTorsorPointedFamily G).sec x.base))).fiber.down.as) ≫
        (E.functor.obj t).base.fiber.π ≫ eqToHom (Functor.congr_obj hE t)).op)
    [IsIso (totalFiberApp G εinv (unitLabel ((trivialTorsorPointedFamily G).sec x.base)))] :
    let mk := eqToIso ((trivialTorsorPointedFamily G).evaluation_ev_obj A hF x.base pt).symm ≪≫ mkIso
    (coGrothUnrevHom hP (χx ≫ Fq.map (inv (totalFiberApp G εinv
        (unitLabel ((trivialTorsorPointedFamily G).sec x.base)))) ≫
      Fq.map mk.hom ≫ eSec.hom)).base =
      eqToHom (Functor.congr_obj (trivialTorsorFunctor_forget G) x.base).symm ≫
        εinv.base.base ≫ eqToHom (Functor.congr_obj hE t) := by
  intro mk
  have hmk_b : ∃ h, mk.hom.base = eqToHom h := by
    have hι_f := IsHomLift.fac' (Pseudofunctor.Grothendieck.forget A.action)
      (𝟙 ((yonedaGrp.obj G).singleObjSection.toFunctor.obj (op x.base))) mkIso.hom
    rw [Category.id_comp, eqToHom_trans] at hι_f
    change mkIso.hom.base = eqToHom _ at hι_f
    have hbase_eq : ∀ {a b : A.action.Grothendieck} (e : a = b),
        (eqToHom e).base = eqToHom (congrArg Pseudofunctor.Grothendieck.base e) := by
      rintro a _ rfl; rfl
    refine ⟨(congrArg Pseudofunctor.Grothendieck.base
        ((trivialTorsorPointedFamily G).evaluation_ev_obj A hF x.base pt).symm).trans
        ((IsHomLift.domain_eq (Pseudofunctor.Grothendieck.forget A.action)
            (𝟙 ((yonedaGrp.obj G).singleObjSection.toFunctor.obj (op x.base))) mkIso.hom).trans
          (IsHomLift.codomain_eq (Pseudofunctor.Grothendieck.forget A.action)
            (𝟙 ((yonedaGrp.obj G).singleObjSection.toFunctor.obj (op x.base))) mkIso.hom).symm), ?_⟩
    change (eqToHom ((trivialTorsorPointedFamily G).evaluation_ev_obj A hF x.base pt).symm ≫
      mkIso.hom).base = _
    rw [Pseudofunctor.Grothendieck.categoryStruct_comp_base, hbase_eq, hι_f, eqToHom_trans]
  have hsec : ((trivialTorsorPointedFamily G).sec x.base ≫ ((torsorTotalSpace G).map εinv.base).hom) ≫
        (E.functor.obj t).base.fiber.π ≫ eqToHom (Functor.congr_obj hE t) =
      εinv.base.base ≫ eqToHom (Functor.congr_obj hE t) := by
    rw [Category.assoc, ← Category.assoc ((torsorTotalSpace G).map εinv.base).hom,
      torsorTotalSpace_map_π, ← Category.assoc, ← Category.assoc,
      (trivialTorsorPointedFamily G).sec_π x.base, Category.id_comp]
  have hχb' : HEq χx.base
      (eqToHom (Functor.congr_obj (trivialTorsorFunctor_forget G) x.base).symm ≫
        εinv.base.base ≫ eqToHom (Functor.congr_obj hE t)).op := by
    have h2 : HEq χx.base (εinv.base.base ≫ eqToHom (Functor.congr_obj hE t)).op := by
      rw [← congrArg Quiver.Hom.op hsec]
      exact hχb
    have heq_op : ∀ {U V W : Over S} (e : U = V) (g : V ⟶ W),
        HEq g.op (eqToHom e ≫ g).op := by
      rintro U _ W rfl g
      simp only [eqToHom_refl, Category.id_comp]
      exact HEq.rfl
    exact h2.trans (heq_op (Functor.congr_obj (trivialTorsorFunctor_forget G) x.base).symm
      (εinv.base.base ≫ eqToHom (Functor.congr_obj hE t)))
  have hψ_base := groth_comp_vertical_base χx
    (Fq.map (inv (totalFiberApp G εinv (unitLabel ((trivialTorsorPointedFamily G).sec x.base)))))
    (Fq.map mk.hom) eSec.hom
    (hFq_vert _ (totalFiberApp_inv_base_eq G εinv (unitLabel ((trivialTorsorPointedFamily G).sec x.base))))
    (hFq_vert _ hmk_b) heSec
    (eqToHom (Functor.congr_obj (trivialTorsorFunctor_forget G) x.base).symm ≫
      εinv.base.base ≫ eqToHom (Functor.congr_obj hE t)).op hχb'
  exact Quiver.Hom.op_inj (eq_of_heq hψ_base)

/-- Marked evaluation relation for a single morphism `f : x ⟶ x'` of a strict lift `N`. -/
theorem unit_marked_eval_step {S : Scheme.{u}} (G : Grp (Over S))
    [IsAffineHom G.X.hom] [Flat G.X.hom] [LocallyOfFinitePresentation G.X.hom]
    {F : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1}}
    (hF : ∀ U : (Over S)ᵒᵖ, IsGroupoid (F.obj ⟨U⟩))
    {A : CoherentGroupPresheafAction (yonedaGrp.obj G) F}
    (htotal : ∀ {y₁ y₂ : StackActionQuotientTotal G A} (u : y₁ ⟶ y₂)
      (l : SchemeActionLabels G ((torsorTotalSpace G).obj y₁.base)),
      totalFiberApp G u l = (Functor.Fiber.fiberInclusion.map u.fiber).app l)
    (N : StrictLiftData ((torsorTotalSpace G).op ⋙ coherentEquivariantMapsFunctor G A)
      (Pseudofunctor.CoGrothendieck.forget F ⋙ trivialTorsorFunctor G))
    {x x' : F.CoGrothendieck} (f : x ⟶ x')
    (mkIso₀ : (((trivialTorsorPointedFamily G).evaluation A hF).ev x.base).obj (N.pt x) ≅
      (actionSectionFunctor A hF).obj (op x))
    (mkIso₁ : (((trivialTorsorPointedFamily G).evaluation A hF).ev x'.base).obj (N.pt x') ≅
      (actionSectionFunctor A hF).obj (op x'))
    (hNf : (mkIso₁.hom ≫ (actionSectionFunctor A hF).map f.op ≫ mkIso₀.inv) ≫
      (((trivialTorsorPointedFamily G).evaluation A hF).ev x.base).map (N.hom f) =
      ((trivialTorsorPointedFamily G).evaluation A hF).θ f.base (N.pt x'))
    (uArrow : unitLabel ((trivialTorsorPointedFamily G).sec x'.base) ⟶
      (schemeActionLabelsMap G ((torsorTotalSpace G).map
        ((Pseudofunctor.CoGrothendieck.forget F ⋙ trivialTorsorFunctor G).map f))).obj
        (unitLabel ((trivialTorsorPointedFamily G).sec x.base))) :
    let s₀ := trivialTorsorPointedFamily G
    let mk₀ := eqToIso (s₀.evaluation_ev_obj A hF x.base (N.pt x)).symm ≪≫ mkIso₀
    let mk₁ := eqToIso (s₀.evaluation_ev_obj A hF x'.base (N.pt x')).symm ≪≫ mkIso₁
    let w_mor : (⟨(Pseudofunctor.CoGrothendieck.forget F ⋙ trivialTorsorFunctor G).obj x, N.pt x⟩ :
        StackActionQuotientTotal G A) ⟶
        ⟨(Pseudofunctor.CoGrothendieck.forget F ⋙ trivialTorsorFunctor G).obj x', N.pt x'⟩ :=
      ⟨(Pseudofunctor.CoGrothendieck.forget F ⋙ trivialTorsorFunctor G).map f, N.hom f⟩
    mk₁.hom ≫ (actionSectionFunctor A hF).map f.op ≫ mk₀.inv ≫
      totalFiberApp G w_mor (unitLabel (s₀.sec x.base)) =
      (N.pt x').val.map uArrow := by
  intro s₀ mk₀ mk₁ w_mor
  rw [htotal w_mor (unitLabel (s₀.sec x.base))]
  have h1 := ((congrArg (fun u => (mkIso₁.hom ≫ (actionSectionFunctor A hF).map f.op ≫
      mkIso₀.inv) ≫ u) (s₀.evaluation_map_eq hF x.base (N.hom f))).symm.trans
    hNf).trans (s₀.evaluation_θ_eq hF f.base (N.pt x') uArrow)
  exact marked_eval_cancel
    (s₀.evaluation_ev_obj A hF x'.base (N.pt x'))
    mkIso₁.hom ((actionSectionFunctor A hF).map f.op) mkIso₀.inv
    (s₀.evaluation_ev_obj A hF x.base (N.pt x))
    ((Functor.Fiber.fiberInclusion.map (N.hom f)).app (unitLabel (s₀.sec x.base)))
    ((N.pt x').val.map uArrow)
    (s₀.evaluation_ev_obj A hF x.base
      ((coherentEquivariantMapsPrecomp G A ((torsorTotalSpace G).map
        ((trivialTorsorFunctor G).map f.base))).obj (N.pt x'))).symm
    (s₀.evaluation_obj_restrict hF f.base (N.pt x'))
    h1

/-- Abstract verticality of `E.functor.map u ≫ E.counitIso.hom.app y` under a projection `proj`. -/
theorem unit_proj_eq {C₁ C₂ B : Type*} [Category* C₁] [Category* C₂] [Category* B]
    (E : C₁ ≌ C₂) (proj : C₂ ⥤ B) (forg : C₁ ⥤ B) (hE : E.functor ⋙ proj = forg)
    {a : C₁} {y y₀ : C₂} (hy : y = y₀) (hb : forg.obj a = proj.obj y₀)
    (u : a ⟶ E.inverse.obj y)
    (hu : forg.map u = eqToHom hb ≫ proj.map (eqToHom hy.symm ≫ E.counitIso.inv.app y) ≫
      eqToHom (Functor.congr_obj hE (E.inverse.obj y))) :
    ∃ h, proj.map (E.functor.map u ≫ E.counitIso.hom.app y) = eqToHom h := by
  subst hy
  have h0 : proj.map (E.counitIso.inv.app y) ≫ proj.map (E.counitIso.hom.app y) = 𝟙 (proj.obj y) := by
    rw [← proj.map_comp, E.counitIso.inv_hom_id_app]
    exact proj.map_id y
  have hE_u : proj.map (E.functor.map u) =
      eqToHom (Functor.congr_obj hE a) ≫ forg.map u ≫
        eqToHom (Functor.congr_obj hE (E.inverse.obj y)).symm :=
    Functor.congr_hom hE u
  refine ⟨(Functor.congr_obj hE a).trans hb, ?_⟩
  rw [proj.map_comp, hE_u, hu]
  simp only [eqToHom_refl, Category.id_comp, Category.assoc, eqToHom_trans_assoc, h0, Category.comp_id]

/-- Abstract counit naturality square conjugated by endpoint equalities. -/
theorem unit_counit_nat {C₁ C₂ : Type*} [Category* C₁] [Category* C₂] (E : C₁ ≌ C₂)
    {y₀ y₀' y y' : C₂} (hy : y = y₀) (hy' : y' = y₀') (w : y₀ ⟶ y₀') (f : y ⟶ y')
    (hmap : f = eqToHom hy ≫ w ≫ eqToHom hy'.symm) :
    w ≫ (eqToHom hy'.symm ≫ E.counitIso.inv.app y') =
      (eqToHom hy.symm ≫ E.counitIso.inv.app y) ≫ E.functor.map (E.inverse.map f) := by
  subst hy; subst hy'; subst hmap
  simpa only [eqToHom_refl, Category.id_comp, Category.comp_id, Functor.id_map,
    Functor.comp_map] using (E.counitIso.inv.naturality w)

/-- Over an abstract `StrictLiftData`, `L.functor.map f` is heterogeneously equal to
`⟨β.map f, L.hom f⟩`. -/
theorem strictLift_map_heq {C : Type*} [Category* C] {K : Cᵒᵖ ⥤ Cat.{u + 1, u + 1}}
    {D : Type*} [Category* D] {β : D ⥤ C}
    (L : StrictLiftData K β) {a b : D} (f : a ⟶ b) :
    HEq (L.functor.map f)
      (⟨β.map f, L.hom f⟩ :
        (⟨β.obj a, L.pt a⟩ : (strictPseudofunctor K).CoGrothendieck) ⟶ ⟨β.obj b, L.pt b⟩) := by
  have aux : ∀ {x x₀ y y₀ : (strictPseudofunctor K).CoGrothendieck}
      (hx : x = x₀) (hy : y = y₀) (m : x ⟶ y) (w : x₀ ⟶ y₀),
      m = eqToHom hx ≫ w ≫ eqToHom hy.symm → HEq m w := by
    rintro x _ y _ rfl rfl m w hm
    simp only [eqToHom_refl, Category.id_comp, Category.comp_id] at hm
    exact heq_of_eq hm
  exact aux (L.functor_obj a) (L.functor_obj b) (L.functor.map f) ⟨β.map f, L.hom f⟩
    (L.functor_map_eq f)

/-- Transport the unit labelled point to an object `y` equal to `⟨(trivialTorsorFunctor G).obj x.base, pt⟩`. -/
noncomputable def unitLabelAt {S : Scheme.{u}} (G : Grp (Over S))
    [IsAffineHom G.X.hom] [Flat G.X.hom] [LocallyOfFinitePresentation G.X.hom]
    {F : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1}}
    {A : CoherentGroupPresheafAction (yonedaGrp.obj G) F}
    {x : F.CoGrothendieck}
    {pt : CoherentEquivariantMaps G A ((torsorTotalSpace G).obj ((trivialTorsorFunctor G).obj x.base))}
    {y : StackActionQuotientTotal G A}
    (hy : y = ⟨(trivialTorsorFunctor G).obj x.base, pt⟩) :
    SchemeActionLabels G ((torsorTotalSpace G).obj y.base) :=
  hy.symm ▸ unitLabel ((trivialTorsorPointedFamily G).sec x.base)

/-- Transport the marking isomorphism `mkIso` to an object `y` equal to `⟨(trivialTorsorFunctor G).obj x.base, pt⟩`. -/
noncomputable def unitMkAt {S : Scheme.{u}} (G : Grp (Over S))
    [IsAffineHom G.X.hom] [Flat G.X.hom] [LocallyOfFinitePresentation G.X.hom]
    {F : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1}}
    (hF : ∀ U : (Over S)ᵒᵖ, IsGroupoid (F.obj ⟨U⟩))
    {A : CoherentGroupPresheafAction (yonedaGrp.obj G) F}
    {x : F.CoGrothendieck}
    {pt : CoherentEquivariantMaps G A ((torsorTotalSpace G).obj ((trivialTorsorFunctor G).obj x.base))}
    {y : StackActionQuotientTotal G A}
    (hy : y = ⟨(trivialTorsorFunctor G).obj x.base, pt⟩)
    (mkIso : (((trivialTorsorPointedFamily G).evaluation A hF).ev x.base).obj pt ≅
      (actionSectionFunctor A hF).obj (op x)) :
    y.fiber.val.obj (unitLabelAt G hy) ≅ (actionSectionFunctor A hF).obj (op x) := by
  subst hy
  exact eqToIso ((trivialTorsorPointedFamily G).evaluation_ev_obj A hF x.base pt).symm ≪≫ mkIso

/-- Base-projection identity for `unitLabelAt` pushed forward along an isomorphism `ε : y ≅ y'`. -/
theorem unitLabelAt_pi {S : Scheme.{u}} (G : Grp (Over S))
    [IsAffineHom G.X.hom] [Flat G.X.hom] [LocallyOfFinitePresentation G.X.hom]
    {F : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1}}
    {A : CoherentGroupPresheafAction (yonedaGrp.obj G) F}
    {x : F.CoGrothendieck}
    {pt : CoherentEquivariantMaps G A ((torsorTotalSpace G).obj ((trivialTorsorFunctor G).obj x.base))}
    {y y' : StackActionQuotientTotal G A}
    (hy : y = ⟨(trivialTorsorFunctor G).obj x.base, pt⟩)
    (ε : y ≅ y') {U : Over S} (b : y'.base.base = U) :
    HEq ((((schemeActionLabelsMap G ((torsorTotalSpace G).map ε.hom.base)).obj
      (unitLabelAt G hy)).fiber.down.as) ≫ y'.base.fiber.π ≫ eqToHom b).op
      (ε.hom.base.base ≫ eqToHom b).op := by
  subst hy
  have hsec : ((trivialTorsorPointedFamily G).sec x.base ≫
        ((torsorTotalSpace G).map ε.hom.base).hom) ≫ y'.base.fiber.π ≫ eqToHom b =
      ε.hom.base.base ≫ eqToHom b := by
    rw [Category.assoc, ← Category.assoc ((torsorTotalSpace G).map ε.hom.base).hom,
      torsorTotalSpace_map_π, ← Category.assoc, ← Category.assoc,
      (trivialTorsorPointedFamily G).sec_π x.base, Category.id_comp]
  exact heq_of_eq (congrArg Quiver.Hom.op hsec)

/-- Verticality of `unitMkAt`. -/
theorem unitMkAt_base {S : Scheme.{u}} (G : Grp (Over S))
    [IsAffineHom G.X.hom] [Flat G.X.hom] [LocallyOfFinitePresentation G.X.hom]
    {F : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1}}
    (hF : ∀ U : (Over S)ᵒᵖ, IsGroupoid (F.obj ⟨U⟩))
    {A : CoherentGroupPresheafAction (yonedaGrp.obj G) F}
    {x : F.CoGrothendieck}
    {pt : CoherentEquivariantMaps G A ((torsorTotalSpace G).obj ((trivialTorsorFunctor G).obj x.base))}
    {y : StackActionQuotientTotal G A}
    (hy : y = ⟨(trivialTorsorFunctor G).obj x.base, pt⟩)
    (mkIso : (((trivialTorsorPointedFamily G).evaluation A hF).ev x.base).obj pt ≅
      (actionSectionFunctor A hF).obj (op x))
    (hmkIso : (Pseudofunctor.Grothendieck.forget A.action).IsHomLift
      (𝟙 ((yonedaGrp.obj G).singleObjSection.toFunctor.obj (op x.base))) mkIso.hom) :
    ∃ h, (unitMkAt G hF hy mkIso).hom.base = eqToHom h := by
  subst hy
  have hι_f := IsHomLift.fac' (Pseudofunctor.Grothendieck.forget A.action)
    (𝟙 ((yonedaGrp.obj G).singleObjSection.toFunctor.obj (op x.base))) mkIso.hom
  rw [Category.id_comp, eqToHom_trans] at hι_f
  change mkIso.hom.base = eqToHom _ at hι_f
  have hbase_eq : ∀ {a b : A.action.Grothendieck} (e : a = b),
      (eqToHom e).base = eqToHom (congrArg Pseudofunctor.Grothendieck.base e) := by
    rintro a _ rfl; rfl
  refine ⟨(congrArg Pseudofunctor.Grothendieck.base
      ((trivialTorsorPointedFamily G).evaluation_ev_obj A hF x.base pt).symm).trans
      ((IsHomLift.domain_eq (Pseudofunctor.Grothendieck.forget A.action)
          (𝟙 ((yonedaGrp.obj G).singleObjSection.toFunctor.obj (op x.base))) mkIso.hom).trans
        (IsHomLift.codomain_eq (Pseudofunctor.Grothendieck.forget A.action)
          (𝟙 ((yonedaGrp.obj G).singleObjSection.toFunctor.obj (op x.base))) mkIso.hom).symm), ?_⟩
  change (eqToHom ((trivialTorsorPointedFamily G).evaluation_ev_obj A hF x.base pt).symm ≫
    mkIso.hom).base = _
  rw [Pseudofunctor.Grothendieck.categoryStruct_comp_base, hbase_eq, hι_f, eqToHom_trans]

/-- Base computation transported along `hy : y = ⟨(trivialTorsorFunctor G).obj x.base, pt⟩`. -/
theorem unit_base_eq_at {S : Scheme.{u}} (G : Grp (Over S))
    [IsAffineHom G.X.hom] [Flat G.X.hom] [LocallyOfFinitePresentation G.X.hom]
    {F : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1}}
    (hF : ∀ U : (Over S)ᵒᵖ, IsGroupoid (F.obj ⟨U⟩))
    {A : CoherentGroupPresheafAction (yonedaGrp.obj G) F}
    {Pstack : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1}}
    (hP : ∀ U : (Over S)ᵒᵖ, IsGroupoid (Pstack.obj ⟨U⟩))
    (E : Pstack.CoGrothendieck ≌ StackActionQuotientTotal G A)
    (hE : E.functor ⋙ stackActionQuotientProjection G A = Pseudofunctor.CoGrothendieck.forget Pstack)
    (Fq : A.action.Grothendieck ⥤ Pstack.Grothendieck)
    (hFq_vert : ∀ {a b : A.action.Grothendieck} (g : a ⟶ b),
      (∃ h, g.base = eqToHom h) → ∃ h, (Fq.map g).base = eqToHom h)
    (jA : F ⟶ Pstack)
    (x : F.CoGrothendieck)
    (pt : CoherentEquivariantMaps G A ((torsorTotalSpace G).obj ((trivialTorsorFunctor G).obj x.base)))
    {y : StackActionQuotientTotal G A}
    (hy : y = ⟨(trivialTorsorFunctor G).obj x.base, pt⟩)
    (t : Pstack.CoGrothendieck)
    (εinv : y ⟶ E.functor.obj t) [IsIso εinv]
    (eSec : Fq.obj ((actionSectionFunctor A hF).obj (op x)) ≅
      ⟨op ((Pseudofunctor.CoGrothendieck.map jA).obj x).base,
        ((Pseudofunctor.CoGrothendieck.map jA).obj x).fiber⟩)
    (heSec : ∃ h, eSec.hom.base = eqToHom h)
    (mkIso : (((trivialTorsorPointedFamily G).evaluation A hF).ev x.base).obj pt ≅
      (actionSectionFunctor A hF).obj (op x))
    (hmkIso : (Pseudofunctor.Grothendieck.forget A.action).IsHomLift
      (𝟙 ((yonedaGrp.obj G).singleObjSection.toFunctor.obj (op x.base))) mkIso.hom)
    (χx : (⟨op t.base, t.fiber⟩ : Pstack.Grothendieck) ⟶
      Fq.obj ((E.functor.obj t).fiber.val.obj
        ((schemeActionLabelsMap G ((torsorTotalSpace G).map εinv.base)).obj (unitLabelAt G hy))))
    (hχb : HEq χx.base
      ((((schemeActionLabelsMap G ((torsorTotalSpace G).map εinv.base)).obj
          (unitLabelAt G hy)).fiber.down.as) ≫
        (E.functor.obj t).base.fiber.π ≫ eqToHom (Functor.congr_obj hE t)).op)
    [IsIso (totalFiberApp G εinv (unitLabelAt G hy))] :
    (coGrothUnrevHom hP (χx ≫ Fq.map (inv (totalFiberApp G εinv (unitLabelAt G hy))) ≫
      Fq.map (unitMkAt G hF hy mkIso).hom ≫ eSec.hom)).base =
      eqToHom ((Functor.congr_obj (trivialTorsorFunctor_forget G) x.base).symm.trans
        (congrArg (stackActionQuotientProjection G A).obj hy.symm)) ≫
        εinv.base.base ≫ eqToHom (Functor.congr_obj hE t) := by
  subst hy
  have := totalFiberApp_isIso G εinv (unitLabel ((trivialTorsorPointedFamily G).sec x.base))
  exact unit_base_eq G hF hP E hE Fq hFq_vert jA x pt t εinv eSec heSec mkIso hmkIso χx hχb

/-- Existence of the initial labelled-point arrow and marked evaluation relation for any
morphism `w_mor : y₀ ⟶ y₁` heterogeneously equal to `⟨(forget F ⋙ trivialTorsorFunctor G).map f, N.hom f⟩`. -/
theorem unit_marked_eval_step_at {S : Scheme.{u}} (G : Grp (Over S))
    [IsAffineHom G.X.hom] [Flat G.X.hom] [LocallyOfFinitePresentation G.X.hom]
    {F : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1}}
    (hF : ∀ U : (Over S)ᵒᵖ, IsGroupoid (F.obj ⟨U⟩))
    {A : CoherentGroupPresheafAction (yonedaGrp.obj G) F}
    (htotal : ∀ {y₁ y₂ : StackActionQuotientTotal G A} (u : y₁ ⟶ y₂)
      (l : SchemeActionLabels G ((torsorTotalSpace G).obj y₁.base)),
      totalFiberApp G u l = (Functor.Fiber.fiberInclusion.map u.fiber).app l)
    (N : StrictLiftData ((torsorTotalSpace G).op ⋙ coherentEquivariantMapsFunctor G A)
      (Pseudofunctor.CoGrothendieck.forget F ⋙ trivialTorsorFunctor G))
    {x x' : F.CoGrothendieck} (f : x ⟶ x')
    {y₀ y₁ : StackActionQuotientTotal G A}
    (hy₀ : y₀ = ⟨(trivialTorsorFunctor G).obj x.base, N.pt x⟩)
    (hy₁ : y₁ = ⟨(trivialTorsorFunctor G).obj x'.base, N.pt x'⟩)
    (w_mor : y₀ ⟶ y₁)
    (hw : HEq w_mor
      (⟨(Pseudofunctor.CoGrothendieck.forget F ⋙ trivialTorsorFunctor G).map f, N.hom f⟩ :
        (⟨(Pseudofunctor.CoGrothendieck.forget F ⋙ trivialTorsorFunctor G).obj x, N.pt x⟩ :
          StackActionQuotientTotal G A) ⟶
        ⟨(Pseudofunctor.CoGrothendieck.forget F ⋙ trivialTorsorFunctor G).obj x', N.pt x'⟩))
    (mkIso₀ : (((trivialTorsorPointedFamily G).evaluation A hF).ev x.base).obj (N.pt x) ≅
      (actionSectionFunctor A hF).obj (op x))
    (mkIso₁ : (((trivialTorsorPointedFamily G).evaluation A hF).ev x'.base).obj (N.pt x') ≅
      (actionSectionFunctor A hF).obj (op x'))
    (hNf : (mkIso₁.hom ≫ (actionSectionFunctor A hF).map f.op ≫ mkIso₀.inv) ≫
      (((trivialTorsorPointedFamily G).evaluation A hF).ev x.base).map (N.hom f) =
      ((trivialTorsorPointedFamily G).evaluation A hF).θ f.base (N.pt x')) :
    ∃ uArrow : unitLabelAt G hy₁ ⟶
        (schemeActionLabelsMap G ((torsorTotalSpace G).map w_mor.base)).obj (unitLabelAt G hy₀),
      (unitMkAt G hF hy₁ mkIso₁).hom ≫ (actionSectionFunctor A hF).map f.op ≫
        (unitMkAt G hF hy₀ mkIso₀).inv ≫ totalFiberApp G w_mor (unitLabelAt G hy₀) =
        y₁.fiber.val.map uArrow := by
  subst hy₀; subst hy₁
  cases eq_of_heq hw
  have : @IsFppfGTorsor S G.X ((trivialTorsorFunctor G).obj x'.base).base
      ((torsorTotalSpace G).obj ((trivialTorsorFunctor G).obj x'.base)).X _
      ((torsorTotalSpace G).obj ((trivialTorsorFunctor G).obj x'.base)).mod
      ((trivialTorsorFunctor G).obj x'.base).fiber.π :=
    ((trivialTorsorFunctor G).obj x'.base).fiber.isTorsor
  let uArrow : unitLabel ((trivialTorsorPointedFamily G).sec x'.base) ⟶
      (schemeActionLabelsMap G ((torsorTotalSpace G).map
        ((Pseudofunctor.CoGrothendieck.forget F ⋙ trivialTorsorFunctor G).map f))).obj
        (unitLabel ((trivialTorsorPointedFamily G).sec x.base)) :=
    (torsorSectionIsInitialLabelledPoint G
      ((torsorTotalSpace G).obj ((trivialTorsorFunctor G).obj x'.base))
      ((trivialTorsorFunctor G).obj x'.base).fiber.π
      ((trivialTorsorPointedFamily G).sec x'.base)
      ((trivialTorsorPointedFamily G).sec_π x'.base)).to _
  exact ⟨uArrow, unit_marked_eval_step G hF htotal N f mkIso₀ mkIso₁ hNf uArrow⟩

end HodgeAtoms.Stack
