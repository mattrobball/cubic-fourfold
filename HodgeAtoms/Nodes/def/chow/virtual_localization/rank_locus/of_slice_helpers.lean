module

public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_slice_public.ofSlice
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_slice_map
public import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.is_groupoid
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.slice_extension_total_comparison_is_equivalence

public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open scoped AlgebraicGeometry Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- CoGrothendieck.map is faithful when the strong transformation is fibrewise faithful. -/
lemma coGrothendieck_map_faithful {C : Type*} [Category C]
    {F H : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat} (α : F ⟶ H)
    (hα : ∀ U : Cᵒᵖ, (α.app ⟨U⟩).toFunctor.Faithful) :
    (Pseudofunctor.CoGrothendieck.map α).Faithful := by
  refine ⟨fun {A B} {φ₁ φ₂} h => ?_⟩
  obtain ⟨b₁, f₁⟩ := φ₁
  obtain ⟨b₂, f₂⟩ := φ₂
  have hb : b₁ = b₂ := congrArg (fun k => k.base) h
  subst hb
  have hfib : ((Pseudofunctor.CoGrothendieck.map α).map ⟨b₁, f₁⟩).fiber =
      ((Pseudofunctor.CoGrothendieck.map α).map ⟨b₁, f₂⟩).fiber ≫ eqToHom rfl :=
    Pseudofunctor.CoGrothendieck.Hom.congr h
  rw [eqToHom_refl, Category.comp_id] at hfib
  have : IsIso ((α.naturality b₁.op.toLoc).hom.toNatTrans.app B.fiber) :=
    ⟨(α.naturality b₁.op.toLoc).inv.toNatTrans.app B.fiber,
      by simp [← Cat.Hom₂.comp_app], by simp [← Cat.Hom₂.comp_app]⟩
  have hf : f₁ = f₂ := (hα (op A.base)).map_injective ((cancel_mono _).mp hfib)
  subst hf
  rfl

/-- CoGrothendieck.map is full when the strong transformation is fibrewise full. -/
lemma coGrothendieck_map_full {C : Type*} [Category C]
    {F H : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat} (α : F ⟶ H)
    (hα : ∀ U : Cᵒᵖ, (α.app ⟨U⟩).toFunctor.Full) :
    (Pseudofunctor.CoGrothendieck.map α).Full := by
  refine ⟨fun {A B} ψ => ?_⟩
  obtain ⟨f₀, hf₀⟩ := (hα (op A.base)).map_surjective
    (ψ.fiber ≫ (α.naturality ψ.base.op.toLoc).inv.toNatTrans.app B.fiber)
  refine ⟨⟨ψ.base, f₀⟩, Pseudofunctor.CoGrothendieck.Hom.ext _ _ rfl ?_⟩
  change (α.app ⟨op A.base⟩).toFunctor.map f₀ ≫
      (α.naturality ψ.base.op.toLoc).hom.toNatTrans.app B.fiber = ψ.fiber ≫ eqToHom rfl
  rw [hf₀, eqToHom_refl, Category.comp_id]
  have hinv : (α.naturality ψ.base.op.toLoc).inv.toNatTrans.app B.fiber ≫
      (α.naturality ψ.base.op.toLoc).hom.toNatTrans.app B.fiber = 𝟙 _ :=
    congrArg (fun τ => τ.toNatTrans.app B.fiber) (α.naturality ψ.base.op.toLoc).inv_hom_id
  exact (Category.assoc _ _ _).trans ((congrArg (ψ.fiber ≫ ·) hinv).trans (Category.comp_id _))

/-- Fibrewise faithfulness from faithfulness of CoGrothendieck.map. -/
lemma component_faithful_of_coGrothendieck_map_faithful {C : Type*} [Category C]
    {P Q : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat} (β : P ⟶ Q)
    (hβ : (Pseudofunctor.CoGrothendieck.map β).Faithful) (b : Cᵒᵖ) :
    (β.app ⟨b⟩).toFunctor.Faithful := by
  let T := b.unop
  refine ⟨fun {x y} {φ₁ φ₂} h => ?_⟩
  let ιP := Pseudofunctor.CoGrothendieck.ι P T
  have hmap : (Pseudofunctor.CoGrothendieck.map β).map (ιP.map φ₁) =
      (Pseudofunctor.CoGrothendieck.map β).map (ιP.map φ₂) := by
    refine Pseudofunctor.CoGrothendieck.Hom.ext _ _ rfl ?_
    change (β.app ⟨op T⟩).toFunctor.map (φ₁ ≫ (P.mapId ⟨op T⟩).inv.toNatTrans.app y) ≫
        (β.naturality (𝟙 T).op.toLoc).hom.toNatTrans.app y =
      ((β.app ⟨op T⟩).toFunctor.map (φ₂ ≫ (P.mapId ⟨op T⟩).inv.toNatTrans.app y) ≫
        (β.naturality (𝟙 T).op.toLoc).hom.toNatTrans.app y) ≫ eqToHom rfl
    rw [Functor.map_comp, Functor.map_comp, h, eqToHom_refl, Category.comp_id]
  have hι : ιP.map φ₁ = ιP.map φ₂ := hβ.map_injective hmap
  have hfeq : (ιP.map φ₁).fiber = (ιP.map φ₂).fiber ≫ eqToHom rfl :=
    Pseudofunctor.CoGrothendieck.Hom.congr hι
  rw [eqToHom_refl, Category.comp_id] at hfeq
  change φ₁ ≫ (P.mapId ⟨op T⟩).inv.toNatTrans.app y =
    φ₂ ≫ (P.mapId ⟨op T⟩).inv.toNatTrans.app y at hfeq
  have : IsIso ((P.mapId ⟨op T⟩).inv.toNatTrans.app y) :=
    ⟨(P.mapId ⟨op T⟩).hom.toNatTrans.app y,
      by simp [← Cat.Hom₂.comp_app], by simp [← Cat.Hom₂.comp_app]⟩
  exact (cancel_mono ((P.mapId ⟨op T⟩).inv.toNatTrans.app y)).mp hfeq

/-- Fibrewise fullness from fullness of CoGrothendieck.map. -/
lemma component_full_of_coGrothendieck_map_full {C : Type*} [Category C]
    {P Q : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat} (β : P ⟶ Q)
    (hβ : (Pseudofunctor.CoGrothendieck.map β).Full) (b : Cᵒᵖ) :
    (β.app ⟨b⟩).toFunctor.Full := by
  let T := b.unop
  let ιQ := Pseudofunctor.CoGrothendieck.ι Q T
  refine ⟨fun {x y} ψ => ?_⟩
  let m : (Pseudofunctor.CoGrothendieck.map β).obj ⟨T, x⟩ ⟶
      (Pseudofunctor.CoGrothendieck.map β).obj ⟨T, y⟩ := ιQ.map ψ
  let pre : (⟨T, x⟩ : P.CoGrothendieck) ⟶ ⟨T, y⟩ := (hβ.map_surjective m).choose
  have hpre : (Pseudofunctor.CoGrothendieck.map β).map pre = m :=
    (hβ.map_surjective m).choose_spec
  obtain ⟨pb, pf⟩ := pre
  have hbase : pb = 𝟙 T := congrArg (fun k => k.base) hpre
  subst hbase
  let φ : x ⟶ y := pf ≫ (P.mapId ⟨op T⟩).hom.toNatTrans.app y
  refine ⟨φ, ?_⟩
  have hfeq : (β.app ⟨op T⟩).toFunctor.map pf ≫
      (β.naturality (𝟙 T).op.toLoc).hom.toNatTrans.app y =
    ψ ≫ (Q.mapId ⟨op T⟩).inv.toNatTrans.app ((β.app ⟨op T⟩).toFunctor.obj y) := by
    have h0 := Pseudofunctor.CoGrothendieck.Hom.congr hpre
    refine h0.trans ?_
    change (ψ ≫ (Q.mapId ⟨op T⟩).inv.toNatTrans.app ((β.app ⟨op T⟩).toFunctor.obj y)) ≫ eqToHom rfl = _
    rw [eqToHom_refl, Category.comp_id]
  have : IsIso ((Q.mapId ⟨op T⟩).inv.toNatTrans.app ((β.app ⟨op T⟩).toFunctor.obj y)) :=
    ⟨(Q.mapId ⟨op T⟩).hom.toNatTrans.app ((β.app ⟨op T⟩).toFunctor.obj y),
      by simp [← Cat.Hom₂.comp_app], by simp [← Cat.Hom₂.comp_app]⟩
  have hnat : (β.app ⟨op T⟩).toFunctor.map ((P.mapId ⟨op T⟩).hom.toNatTrans.app y) ≫
      (Q.mapId ⟨op T⟩).inv.toNatTrans.app ((β.app ⟨op T⟩).toFunctor.obj y) =
      (β.naturality (𝟙 T).op.toLoc).hom.toNatTrans.app y := by
    simpa [op_id, Quiver.Hom.id_toLoc] using
      (Pseudofunctor.StrongTrans.naturality_id_hom_app β ⟨op T⟩ y).symm
  have h1 : (β.app ⟨op T⟩).toFunctor.map φ ≫
      (Q.mapId ⟨op T⟩).inv.toNatTrans.app ((β.app ⟨op T⟩).toFunctor.obj y) =
      ψ ≫ (Q.mapId ⟨op T⟩).inv.toNatTrans.app ((β.app ⟨op T⟩).toFunctor.obj y) :=
    ((congrArg (· ≫ (Q.mapId ⟨op T⟩).inv.toNatTrans.app ((β.app ⟨op T⟩).toFunctor.obj y))
      ((β.app ⟨op T⟩).toFunctor.map_comp pf ((P.mapId ⟨op T⟩).hom.toNatTrans.app y))).trans
      ((Category.assoc _ _ _).trans
        ((congrArg ((β.app ⟨op T⟩).toFunctor.map pf ≫ ·) hnat).trans hfeq)))
  exact (cancel_mono _).mp h1

/-- Fibrewise faithfulness of an extended map of slice stacks from fibrewise faithfulness on the slice. -/
lemma ofSlice_map_faithful {S : Scheme.{u}}
    {F H : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1}}
    (hFG : ∀ U : (Over S)ᵒᵖ, IsGroupoid (F.obj ⟨U⟩))
    (hHG : ∀ U : (Over S)ᵒᵖ, IsGroupoid (H.obj ⟨U⟩))
    (hFS : F.IsStack (Scheme.fppfTopology.over S))
    (hHS : H.IsStack (Scheme.fppfTopology.over S))
    (α : F ⟶ H) (hα : ∀ U : (Over S)ᵒᵖ, (α.app ⟨U⟩).toFunctor.Faithful)
    (f : StackOver.Hom (StackOver.ofSlice F hFG hFS) (StackOver.ofSlice H hHG hHS))
    (e : Pseudofunctor.CoGrothendieck.map f.left ⋙ sliceExtensionTotalComparison H ≅
      sliceExtensionTotalComparison F ⋙ Pseudofunctor.CoGrothendieck.map α)
    (b : Scheme.{u}ᵒᵖ) :
    (f.left.app ⟨b⟩).toFunctor.Faithful := by
  have hαF : (Pseudofunctor.CoGrothendieck.map α).Faithful := coGrothendieck_map_faithful α hα
  have hEqF := sliceExtensionTotalComparison_isEquivalence F
  have hEqH := sliceExtensionTotalComparison_isEquivalence H
  have hComp : (sliceExtensionTotalComparison F ⋙ Pseudofunctor.CoGrothendieck.map α).Faithful :=
    @Functor.Faithful.comp _ _ _ _ _ _ _ _ hEqF.faithful hαF
  have hLeftComp : (Pseudofunctor.CoGrothendieck.map f.left ⋙ sliceExtensionTotalComparison H).Faithful :=
    @Functor.Faithful.of_iso _ _ _ _ _ _ hComp e.symm
  have hLeft : (Pseudofunctor.CoGrothendieck.map f.left).Faithful :=
    @Functor.Faithful.of_comp _ _ _ _ _ _ _ _ hLeftComp
  exact component_faithful_of_coGrothendieck_map_faithful f.left hLeft b

/-- Fibrewise fullness of an extended map of slice stacks from fibrewise fullness on the slice. -/
lemma ofSlice_map_full {S : Scheme.{u}}
    {F H : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1}}
    (hFG : ∀ U : (Over S)ᵒᵖ, IsGroupoid (F.obj ⟨U⟩))
    (hHG : ∀ U : (Over S)ᵒᵖ, IsGroupoid (H.obj ⟨U⟩))
    (hFS : F.IsStack (Scheme.fppfTopology.over S))
    (hHS : H.IsStack (Scheme.fppfTopology.over S))
    (α : F ⟶ H)
    (hαFull : ∀ U : (Over S)ᵒᵖ, (α.app ⟨U⟩).toFunctor.Full)
    (f : StackOver.Hom (StackOver.ofSlice F hFG hFS) (StackOver.ofSlice H hHG hHS))
    (e : Pseudofunctor.CoGrothendieck.map f.left ⋙ sliceExtensionTotalComparison H ≅
      sliceExtensionTotalComparison F ⋙ Pseudofunctor.CoGrothendieck.map α)
    (b : Scheme.{u}ᵒᵖ) :
    (f.left.app ⟨b⟩).toFunctor.Full := by
  have hαFull' : (Pseudofunctor.CoGrothendieck.map α).Full := coGrothendieck_map_full α hαFull
  have hEqF := sliceExtensionTotalComparison_isEquivalence F
  have hEqH := sliceExtensionTotalComparison_isEquivalence H
  have hComp : (sliceExtensionTotalComparison F ⋙ Pseudofunctor.CoGrothendieck.map α).Full :=
    @Functor.Full.comp _ _ _ _ _ _ _ _ hEqF.full hαFull'
  have hLeftComp : (Pseudofunctor.CoGrothendieck.map f.left ⋙ sliceExtensionTotalComparison H).Full :=
    @Functor.Full.of_iso _ _ _ _ _ _ hComp e.symm
  have hLeft : (Pseudofunctor.CoGrothendieck.map f.left).Full :=
    @Functor.Full.of_comp_faithful _ _ _ _ _ _ _ _ hLeftComp hEqH.faithful
  exact component_full_of_coGrothendieck_map_full f.left hLeft b


private lemma coGrothendieck_fiber_iso_of_base_eq_id {C : Type*} [Category C]
    {P : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat} (hPG : ∀ U : Cᵒᵖ, IsGroupoid (P.obj ⟨U⟩))
    {T : C} {a b : P.obj ⟨op T⟩}
    (e : (⟨T, a⟩ : P.CoGrothendieck) ⟶ ⟨T, b⟩) (hbase : e.base = 𝟙 T) :
    Nonempty (a ≅ b) := by
  let fibHom : a ⟶ b :=
    e.fiber ≫
      eqToHom (congrArg (fun m => (P.map m.op.toLoc).toFunctor.obj b) hbase) ≫
      (P.mapId ⟨op T⟩).hom.toNatTrans.app b
  have : IsGroupoid (P.obj ⟨op T⟩) := hPG (op T)
  have : IsIso fibHom := IsGroupoid.all_isIso fibHom
  exact ⟨asIso fibHom⟩

open HodgeAtoms.Nodes.«def».stack_layer.slice_extension in
lemma ofSlice_iso_fiber_of_total_eq {S : Scheme.{u}}
    {F H : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1}}
    (hFG : ∀ U : (Over S)ᵒᵖ, IsGroupoid (F.obj ⟨U⟩))
    (hHG : ∀ U : (Over S)ᵒᵖ, IsGroupoid (H.obj ⟨U⟩))
    (hFS : F.IsStack (Scheme.fppfTopology.over S))
    (hHS : H.IsStack (Scheme.fppfTopology.over S))
    (α : F ⟶ H)
    (f : StackOver.Hom (StackOver.ofSlice F hFG hFS) (StackOver.ofSlice H hHG hHS))
    (e : Pseudofunctor.CoGrothendieck.map f.left ⋙ sliceExtensionTotalComparison H ≅
      sliceExtensionTotalComparison F ⋙ Pseudofunctor.CoGrothendieck.map α)
    (he : ∀ w, (Pseudofunctor.CoGrothendieck.forget H).IsHomLift
      (𝟙 ((sliceExtensionTotalComparison F).obj w).base) (e.hom.app w))
    {T : Scheme.{u}}
    (z : (StackOver.ofSlice F hFG hFS).X.toSchPseudofunctor.obj ⟨op T⟩)
    (g : T ⟶ S) (x : H.obj ⟨op (Over.mk g)⟩)
    (hObjEq : (Pseudofunctor.CoGrothendieck.map α).obj
        ((sliceExtensionTotalComparison F).obj ⟨T, z⟩) =
      (sliceExtensionTotalComparison H).obj ⟨T, SliceExtension.mk g x⟩) :
    Nonempty (((f.left.app ⟨op T⟩).toFunctor.obj z) ≅ SliceExtension.mk g x) := by
  let y : (StackOver.ofSlice H hHG hHS).X.toSchPseudofunctor.obj ⟨op T⟩ := SliceExtension.mk g x
  let A : (StackOver.ofSlice H hHG hHS).X.toSchPseudofunctor.CoGrothendieck :=
    (Pseudofunctor.CoGrothendieck.map f.left).obj ⟨T, z⟩
  let B : (StackOver.ofSlice H hHG hHS).X.toSchPseudofunctor.CoGrothendieck := ⟨T, y⟩
  let isoTot : (sliceExtensionTotalComparison H).obj A ≅ (sliceExtensionTotalComparison H).obj B :=
    e.app ⟨T, z⟩ ≪≫ eqToIso hObjEq
  have := sliceExtensionTotalComparison_isEquivalence H
  let eTot : A ≅ B := (sliceExtensionTotalComparison H).preimageIso isoTot
  have hMap : (sliceExtensionTotalComparison H).map eTot.hom = isoTot.hom :=
    (sliceExtensionTotalComparison H).map_preimage isoTot.hom
  have hbase : eTot.hom.base = 𝟙 T := by
    have hfiber : (totalProj H).IsHomLift (𝟙 T) eTot.hom.fiber.1 := eTot.hom.fiber.2
    have hfibMap := IsHomLift.fac' (totalProj H) (𝟙 T) eTot.hom.fiber.1
    have hCompMap : (totalProj H).map ((sliceExtensionTotalComparison H).map eTot.hom) =
        eqToHom A.fiber.2 ≫ eTot.hom.base := by
      change ((totalProj H).map eTot.hom.fiber.1) ≫ eTot.hom.base = _
      rw [hfibMap]
      simp only [Category.assoc, Category.id_comp, eqToHom_refl]
      rfl
    have hIsoLift : (Pseudofunctor.CoGrothendieck.forget H).IsHomLift
        (𝟙 ((sliceExtensionTotalComparison F).obj ⟨T, z⟩).base) (e.hom.app ⟨T, z⟩) := he ⟨T, z⟩
    have hTot : (totalProj H).map isoTot.hom = eqToHom A.fiber.2 ≫ 𝟙 T := by
      have h1 : (totalProj H).map (e.hom.app ⟨T, z⟩) =
          eqToHom (congrArg Over.left
            ((IsHomLift.domain_eq (Pseudofunctor.CoGrothendieck.forget H)
              (𝟙 ((sliceExtensionTotalComparison F).obj ⟨T, z⟩).base) (e.hom.app ⟨T, z⟩)).trans
            (IsHomLift.codomain_eq (Pseudofunctor.CoGrothendieck.forget H)
              (𝟙 ((sliceExtensionTotalComparison F).obj ⟨T, z⟩).base) (e.hom.app ⟨T, z⟩)).symm)) := by
        have hbaseEq := IsHomLift.fac' (Pseudofunctor.CoGrothendieck.forget H)
          (𝟙 ((sliceExtensionTotalComparison F).obj ⟨T, z⟩).base) (e.hom.app ⟨T, z⟩)
        exact (congrArg (Over.forget S).map hbaseEq).trans (by simp [Functor.map_comp, eqToHom_map])
      have h2 : (totalProj H).map (eqToIso hObjEq).hom =
          eqToHom (congrArg (totalProj H).obj hObjEq) :=
        eqToHom_map (totalProj H) hObjEq
      have h3 : (totalProj H).map isoTot.hom =
          (totalProj H).map (e.hom.app ⟨T, z⟩) ≫ (totalProj H).map (eqToIso hObjEq).hom :=
        (totalProj H).map_comp (e.hom.app ⟨T, z⟩) (eqToIso hObjEq).hom
      exact h3.trans ((congrArg₂ (· ≫ ·) h1 h2).trans
        ((eqToHom_trans _ _).trans (Category.comp_id _).symm))
    have hEq : eqToHom A.fiber.2 ≫ eTot.hom.base = eqToHom A.fiber.2 ≫ 𝟙 T := by
      rw [← hCompMap, hMap, hTot]
    exact (cancel_epi (eqToHom A.fiber.2)).mp hEq
  exact coGrothendieck_fiber_iso_of_base_eq_id
    (fun U => (StackOver.ofSlice H hHG hHS).X.isGroupoid U.unop) eTot.hom hbase


end HodgeAtoms.Stack
