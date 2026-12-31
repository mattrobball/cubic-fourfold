module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.forwardSourcePostcompose
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.global_transport.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.global_unit_mul.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.normal_sheaf_action_model_comparison.scaled_one
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.normal_sheaf_action_model_comparison.scaled_mul
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.normal_sheaf_action_model_comparison.scaled_zero
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.normal_sheaf_action_model_comparison.scaled_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.normal_sheaf_action_model_comparison.small_triangles_model
import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.effective_descent.cg_hom_comp_iota_map
import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.effective_descent.iota_map_comp_cg_hom

public noncomputable section
open CategoryTheory AlgebraicGeometry Opposite Limits MonoidalCategory Bicategory
open TauCeti.AlgebraicGeometry
open CategoryTheory.Pseudofunctor.CoGrothendieck (map ι)
open scoped Pseudofunctor.StrongTrans MonObj CartesianMonoidalCategory
namespace HodgeAtoms.Stack
namespace CotangentLocal

universe u

set_option backward.isDefEq.respectTransparency false in
/-- A scaled arrow only depends on the scalar values, transported by equality. -/
theorem scaledFrom_congr {D : Type*} [Category* D] {J : GrothendieckTopology D}
    {O : Sheaf J CommRingCat.{1}} {P : LocallyDiscrete Dᵒᵖ ⥤ᵖ Cat}
    (L : StructureSheafLinearPicardStack J O P) {x y : P.CoGrothendieck} (f : x ⟶ y)
    {s₁ s₂ : O.obj.obj (op y.base)} {t₁ t₂ : O.obj.obj (op x.base)}
    (hs : s₁ = s₂) (ht : t₁ = t₂)
    (h₁ : t₁ = O.obj.map f.base.op s₁) (h₂ : t₂ = O.obj.map f.base.op s₂) :
    normalPicardScaledArrowFrom L f s₁ t₁ h₁ =
      eqToHom (congrArg (fun a => (⟨x.base, (L.scalar x.base a).obj x.fiber⟩ :
        P.CoGrothendieck)) ht) ≫
        normalPicardScaledArrowFrom L f s₂ t₂ h₂ ≫
          eqToHom (congrArg (fun a => (⟨y.base, (L.scalar y.base a).obj y.fiber⟩ :
            P.CoGrothendieck)) hs).symm := by
  subst hs
  subst ht
  simp [eqToHom_refl]

variable {Base : Scheme.{u}} {Y W X : StackInGroupoids.{u}}
  {ρ : W.toSchPseudofunctor ⟶ Y.toSchPseudofunctor}
  {pY : Y.toSchPseudofunctor ⟶ (schemeStack Base).toSchPseudofunctor}
  (B : HodgeAtoms.Cones.PointedContractingA1Action Y W ρ pY)
  {C : Type*} [Category* C] {J : GrothendieckTopology C}
  {O : Sheaf J CommRingCat.{1}}
  {Pm : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat}
  (Lm : StructureSheafLinearPicardStack J O Pm)
  (V₁ V₂ : W.toSchPseudofunctor.CoGrothendieck ⥤ Pm.CoGrothendieck)
  (α : V₁ ≅ V₂)
  (r₁ : ∀ w : W.toSchPseudofunctor.CoGrothendieck, Γ(w.base, ⊤) →
    O.obj.obj (op (V₁.obj w).base))
  (r₂ : ∀ w : W.toSchPseudofunctor.CoGrothendieck, Γ(w.base, ⊤) →
    O.obj.obj (op (V₂.obj w).base))
  (hResα : ∀ (w : W.toSchPseudofunctor.CoGrothendieck) (t : Γ(w.base, ⊤)),
    r₁ w t = O.obj.map (α.hom.app w).base.op (r₂ w t))
  (d₂ : ∀ (w : W.toSchPseudofunctor.CoGrothendieck) (t : Γ(w.base, ⊤)),
    let y := V₂.obj w
    V₂.obj ⟨w.base, (B.m w.base t).obj w.fiber⟩ ≅
      ⟨y.base, (Lm.scalar y.base (r₂ w t)).obj y.fiber⟩)
  (d0₂ : ∀ w : W.toSchPseudofunctor.CoGrothendieck,
    let y := V₂.obj w
    letI := Lm.monoidal y.base
    V₂.obj ((map B.zeroSection).obj ((map ρ).obj w)) ≅ ⟨y.base, 𝟙_ (Pm.obj ⟨op y.base⟩)⟩)
  (h0₁ : ∀ w : W.toSchPseudofunctor.CoGrothendieck, r₁ w 0 = 0)
  (h0₂ : ∀ w : W.toSchPseudofunctor.CoGrothendieck, r₂ w 0 = 0)

set_option backward.isDefEq.respectTransparency false in
/-- The scalar comparison conjugated by an isomorphism of models. -/
noncomputable def conjugateCmp
    (w : W.toSchPseudofunctor.CoGrothendieck) (t : Γ(w.base, ⊤)) :
    V₁.obj ⟨w.base, (B.m w.base t).obj w.fiber⟩ ≅
      ⟨(V₁.obj w).base, (Lm.scalar (V₁.obj w).base (r₁ w t)).obj (V₁.obj w).fiber⟩ :=
  letI : IsIso (normalPicardScaledArrowFrom Lm (α.hom.app w) (r₂ w t) (r₁ w t) (hResα w t)) :=
    normalPicardScaledArrowFrom_isIso Lm (α.app w) (r₂ w t) (r₁ w t) (hResα w t)
  (α.app ⟨w.base, (B.m w.base t).obj w.fiber⟩) ≪≫ (d₂ w t) ≪≫
    (asIso (normalPicardScaledArrowFrom Lm (α.hom.app w) (r₂ w t) (r₁ w t) (hResα w t))).symm

set_option backward.isDefEq.respectTransparency false in
/-- The zero comparison conjugated by an isomorphism of models. -/
noncomputable def conjugateZeroCmp
    (w : W.toSchPseudofunctor.CoGrothendieck) :
    letI := Lm.monoidal (V₁.obj w).base
    V₁.obj ((map B.zeroSection).obj ((map ρ).obj w)) ≅
      ⟨(V₁.obj w).base, 𝟙_ (Pm.obj ⟨op (V₁.obj w).base⟩)⟩ :=
  letI := normalPicardScaledArrowFrom_isIso Lm (α.app w).symm (r₁ w 0) 0
    ((map_zero (O.obj.map ((α.app w).symm.hom).base.op).hom).symm.trans (congrArg (fun s => O.obj.map ((α.app w).symm.hom).base.op s) (h0₁ w).symm))
  (α.app ((map B.zeroSection).obj ((map ρ).obj w))) ≪≫ (d0₂ w) ≪≫
    (Pseudofunctor.CoGrothendieck.ι Pm (V₂.obj w).base).mapIso ((Lm.scalarZero (V₂.obj w).base).app (V₂.obj w).fiber).symm ≪≫
    asIso (normalPicardScaledArrowFrom Lm ((α.app w).symm.hom) (r₁ w 0) 0
      ((map_zero (O.obj.map ((α.app w).symm.hom).base.op).hom).symm.trans (congrArg (fun s => O.obj.map ((α.app w).symm.hom).base.op s) (h0₁ w).symm))) ≪≫
    eqToIso (congrArg (fun a => (⟨(V₁.obj w).base, (Lm.scalar (V₁.obj w).base a).obj
      (V₁.obj w).fiber⟩ : Pm.CoGrothendieck)) (h0₁ w)) ≪≫
    (Pseudofunctor.CoGrothendieck.ι Pm (V₁.obj w).base).mapIso ((Lm.scalarZero (V₁.obj w).base).app (V₁.obj w).fiber)

variable (u : Y.toSchPseudofunctor ⟶ X.toSchPseudofunctor)
  (E : X.toSchPseudofunctor.CoGrothendieck ⥤ C)
  (R_D : C ⥤ Pm.CoGrothendieck)
  (δ₂ : map B.zeroSection ⋙ V₂ ≅ map u ⋙ E ⋙ R_D)
  (b₂ : ∀ w : W.toSchPseudofunctor.CoGrothendieck,
    (V₂.obj w).base ≅ E.obj ((map u).obj ((map ρ).obj w)))
  (hb₂ : ∀ (w : W.toSchPseudofunctor.CoGrothendieck) (t : Γ(w.base, ⊤)),
    (d₂ w t).hom.base ≫ (b₂ w).hom =
      (b₂ ⟨w.base, (B.m w.base t).obj w.fiber⟩).hom ≫
        E.map ((Pseudofunctor.CoGrothendieck.ι X.toSchPseudofunctor w.base).map
          (((u.app ⟨op w.base⟩).toFunctor).map
            (HodgeAtoms.Cones.scalarOverAt ρ pY B.action B.action_over w.base t w.fiber))))
  (hb0₂ : ∀ w : W.toSchPseudofunctor.CoGrothendieck,
    (d0₂ w).hom.base ≫ (b₂ w).hom =
      (b₂ ((map B.zeroSection).obj ((map ρ).obj w))).hom ≫
        E.map ((Pseudofunctor.CoGrothendieck.ι X.toSchPseudofunctor w.base).map
          (((u.app ⟨op w.base⟩).toFunctor).map
            (((B.zeroSection_over.hom.as.app ⟨op w.base⟩).toNatTrans.app ((map ρ).obj w).fiber)))))

set_option backward.isDefEq.respectTransparency false in
/-- The base comparison conjugated by an isomorphism of models. -/
noncomputable def conjugateBaseIso (w : W.toSchPseudofunctor.CoGrothendieck) :
    (V₁.obj w).base ≅ E.obj ((map u).obj ((map ρ).obj w)) :=
  (Pseudofunctor.CoGrothendieck.forget Pm).mapIso (α.app w) ≪≫ b₂ w

set_option backward.isDefEq.respectTransparency false in
/-- The zero comparison conjugated by an isomorphism of models. -/
noncomputable def conjugateδ :
    map B.zeroSection ⋙ V₁ ≅ map u ⋙ E ⋙ R_D :=
  Functor.isoWhiskerLeft (map B.zeroSection) α ≪≫ δ₂

set_option backward.isDefEq.respectTransparency false in
/-- Conjugation preserves the zero and restriction coherence. -/
theorem conjugate_coherence
    (hcoh₂ : normalGlobalScalarCoherence B Lm V₂ r₂ d₂ d0₂) :
    normalGlobalScalarCoherence B Lm V₁ r₁
      (conjugateCmp B Lm V₁ V₂ α r₁ r₂ hResα d₂)
      (conjugateZeroCmp B Lm V₁ V₂ α r₁ d0₂ h0₁) := by
  rw [normalGlobalScalarCoherence_iff]
  have hcoh₂' := (normalGlobalScalarCoherence_iff B Lm V₂ r₂ d₂ d0₂).mp hcoh₂
  refine And.intro (fun z => ?_) (fun {z w} f s => ?_)
  · obtain ⟨h0₂z, heq₂⟩ := hcoh₂'.1 z
    refine ⟨h0₁ z, ?_⟩
    let := Lm.monoidal
    let := (Lm.restrictionMonoidal : ∀ {a b : LocallyDiscrete Cᵒᵖ} (g : a ⟶ b),
      (Pm.map g).toFunctor.Monoidal)
    have hg0 : (0 : O.obj.obj (op (V₁.obj z).base)) =
        O.obj.map (α.hom.app z).base.op 0 :=
      (map_zero (O.obj.map (α.hom.app z).base.op).hom).symm
    have hg0' : (0 : O.obj.obj (op (V₂.obj z).base)) =
        O.obj.map ((α.app z).symm.hom).base.op (r₁ z 0) :=
      (map_zero (O.obj.map ((α.app z).symm.hom).base.op).hom).symm.trans
        (congrArg (fun s => O.obj.map ((α.app z).symm.hom).base.op s) (h0₁ z).symm)
    let : IsIso (normalPicardScaledArrowFrom Lm (α.hom.app z) (r₂ z 0) (r₁ z 0) (hResα z 0)) :=
      normalPicardScaledArrowFrom_isIso Lm (α.app z) (r₂ z 0) (r₁ z 0) (hResα z 0)
    let : IsIso (normalPicardScaledArrowFrom Lm (α.hom.app z) 0 0 hg0) :=
      normalPicardScaledArrowFrom_isIso Lm (α.app z) 0 0 hg0
    have key : inv (normalPicardScaledArrowFrom Lm (α.hom.app z) (r₂ z 0) (r₁ z 0) (hResα z 0)) ≫
          eqToHom (congrArg (fun a => (⟨(V₁.obj z).base, (Lm.scalar (V₁.obj z).base a).obj
            (V₁.obj z).fiber⟩ : Pm.CoGrothendieck)) (h0₁ z)) ≫
          (Pseudofunctor.CoGrothendieck.ι Pm (V₁.obj z).base).map
            ((Lm.scalarZero (V₁.obj z).base).hom.app (V₁.obj z).fiber) =
        eqToHom (congrArg (fun a => (⟨(V₂.obj z).base, (Lm.scalar (V₂.obj z).base a).obj
            (V₂.obj z).fiber⟩ : Pm.CoGrothendieck)) h0₂z) ≫
          inv (normalPicardScaledArrowFrom Lm (α.hom.app z) 0 0 hg0) ≫
          (Pseudofunctor.CoGrothendieck.ι Pm (V₁.obj z).base).map
            ((Lm.scalarZero (V₁.obj z).base).hom.app (V₁.obj z).fiber) := by
      have hI : IsIso (normalPicardScaledArrowFrom Lm (α.hom.app z) 0 0 hg0) :=
        normalPicardScaledArrowFrom_isIso Lm (α.app z) 0 0 hg0
      rw [IsIso.inv_comp_eq, scaledFrom_congr Lm (α.hom.app z) h0₂z (h0₁ z) (hResα z 0) hg0]
      simp [Category.assoc]
    have hsz := normalPicardScaledArrowFrom_zero Lm (α.hom.app z)
    have hsz' := normalPicardScaledArrowFrom_zero Lm ((α.app z).symm.hom)
    set U : (Pseudofunctor.CoGrothendieck.ι Pm (V₁.obj z).base).obj (𝟙_ (Pm.obj ⟨op (V₁.obj z).base⟩)) ⟶
        (Pseudofunctor.CoGrothendieck.ι Pm (V₂.obj z).base).obj (𝟙_ (Pm.obj ⟨op (V₂.obj z).base⟩)) :=
      ⟨(α.hom.app z).base, Functor.LaxMonoidal.ε (Pm.map (α.hom.app z).base.op.toLoc).toFunctor⟩ with hUdef
    set U' : (Pseudofunctor.CoGrothendieck.ι Pm (V₂.obj z).base).obj (𝟙_ (Pm.obj ⟨op (V₂.obj z).base⟩)) ⟶
        (Pseudofunctor.CoGrothendieck.ι Pm (V₁.obj z).base).obj (𝟙_ (Pm.obj ⟨op (V₁.obj z).base⟩)) :=
      ⟨((α.app z).symm.hom).base,
        Functor.LaxMonoidal.ε (Pm.map ((α.app z).symm.hom).base.op.toLoc).toFunctor⟩ with hU'def
    have hcomp : U ≫ U' = 𝟙 _ := by
      apply (cancel_epi ((Pseudofunctor.CoGrothendieck.ι Pm (V₁.obj z).base).map
        ((Lm.scalarZero (V₁.obj z).base).hom.app (V₁.obj z).fiber))).mp
      calc (Pseudofunctor.CoGrothendieck.ι Pm (V₁.obj z).base).map
              ((Lm.scalarZero (V₁.obj z).base).hom.app (V₁.obj z).fiber) ≫ (U ≫ U')
          = ((Pseudofunctor.CoGrothendieck.ι Pm (V₁.obj z).base).map
              ((Lm.scalarZero (V₁.obj z).base).hom.app (V₁.obj z).fiber) ≫ U) ≫ U' :=
            (CategoryTheory.Category.assoc _ _ _).symm
        _ = (normalPicardScaledArrowFrom Lm (α.hom.app z) 0 0 hg0 ≫
              (Pseudofunctor.CoGrothendieck.ι Pm (V₂.obj z).base).map
                ((Lm.scalarZero (V₂.obj z).base).hom.app (V₂.obj z).fiber)) ≫ U' :=
            congrArg₂ (· ≫ ·) hsz.symm rfl
        _ = normalPicardScaledArrowFrom Lm (α.hom.app z) 0 0 hg0 ≫
              ((Pseudofunctor.CoGrothendieck.ι Pm (V₂.obj z).base).map
                  ((Lm.scalarZero (V₂.obj z).base).hom.app (V₂.obj z).fiber) ≫ U') :=
            CategoryTheory.Category.assoc _ _ _
        _ = normalPicardScaledArrowFrom Lm (α.hom.app z) 0 0 hg0 ≫
              (normalPicardScaledArrowFrom Lm ((α.app z).symm.hom) 0 0
                  (map_zero (O.obj.map ((α.app z).symm.hom).base.op).hom).symm ≫
                (Pseudofunctor.CoGrothendieck.ι Pm (V₁.obj z).base).map
                  ((Lm.scalarZero (V₁.obj z).base).hom.app (V₁.obj z).fiber)) :=
            congrArg₂ (· ≫ ·) rfl hsz'.symm
        _ = (Pseudofunctor.CoGrothendieck.ι Pm (V₁.obj z).base).map
              ((Lm.scalarZero (V₁.obj z).base).hom.app (V₁.obj z).fiber) := by
            rw [← CategoryTheory.Category.assoc, ← normalPicardScaledArrowFrom_comp Lm (α.hom.app z)
              ((α.app z).symm.hom) 0 0 0
              (map_zero (O.obj.map ((α.app z).symm.hom).base.op).hom).symm hg0
              (map_zero (O.obj.map ((α.hom.app z) ≫ ((α.app z).symm.hom)).base.op).hom).symm]
            have e1 : (α.hom.app z) ≫ ((α.app z).symm.hom) = 𝟙 (V₁.obj z) :=
              (α.app z).hom_inv_id
            rw [e1, normalPicardScaledArrowFrom_id, CategoryTheory.Category.id_comp]
        _ = (Pseudofunctor.CoGrothendieck.ι Pm (V₁.obj z).base).map
              ((Lm.scalarZero (V₁.obj z).base).hom.app (V₁.obj z).fiber) ≫ 𝟙 _ :=
            (CategoryTheory.Category.comp_id _).symm
    have hU : U =
        inv ((Pseudofunctor.CoGrothendieck.ι Pm (V₁.obj z).base).map
          ((Lm.scalarZero (V₁.obj z).base).hom.app (V₁.obj z).fiber)) ≫
          normalPicardScaledArrowFrom Lm (α.hom.app z) 0 0 hg0 ≫
          (Pseudofunctor.CoGrothendieck.ι Pm (V₂.obj z).base).map
            ((Lm.scalarZero (V₂.obj z).base).hom.app (V₂.obj z).fiber) := by
      rw [IsIso.eq_inv_comp]
      exact hsz.symm
    have : IsIso U := by
      rw [hU]
      infer_instance
    have hSI : inv (normalPicardScaledArrowFrom Lm (α.hom.app z) 0 0 hg0) ≫
          (Pseudofunctor.CoGrothendieck.ι Pm (V₁.obj z).base).map
            ((Lm.scalarZero (V₁.obj z).base).hom.app (V₁.obj z).fiber) =
        (Pseudofunctor.CoGrothendieck.ι Pm (V₂.obj z).base).map
            ((Lm.scalarZero (V₂.obj z).base).hom.app (V₂.obj z).fiber) ≫
          inv U := by
      rw [IsIso.inv_comp_eq, ← Category.assoc, hsz, Category.assoc, IsIso.hom_inv_id,
        CategoryTheory.Category.comp_id]
    have hU' : U' =
        (Pseudofunctor.CoGrothendieck.ι Pm (V₂.obj z).base).map
            ((Lm.scalarZero (V₂.obj z).base).inv.app (V₂.obj z).fiber) ≫
          normalPicardScaledArrowFrom Lm ((α.app z).symm.hom) 0 0
            (map_zero (O.obj.map ((α.app z).symm.hom).base.op).hom).symm ≫
          (Pseudofunctor.CoGrothendieck.ι Pm (V₁.obj z).base).map
            ((Lm.scalarZero (V₁.obj z).base).hom.app (V₁.obj z).fiber) := by
      calc U'
          = (Pseudofunctor.CoGrothendieck.ι Pm (V₂.obj z).base).map
                ((Lm.scalarZero (V₂.obj z).base).inv.app (V₂.obj z).fiber) ≫
              ((Pseudofunctor.CoGrothendieck.ι Pm (V₂.obj z).base).map
                  ((Lm.scalarZero (V₂.obj z).base).hom.app (V₂.obj z).fiber) ≫
                U') := by
            simp only [← Category.assoc, ← CategoryTheory.Functor.map_comp, Iso.inv_hom_id_app,
              CategoryTheory.Functor.map_id, CategoryTheory.Category.id_comp]
        _ = (Pseudofunctor.CoGrothendieck.ι Pm (V₂.obj z).base).map
              ((Lm.scalarZero (V₂.obj z).base).inv.app (V₂.obj z).fiber) ≫
            (normalPicardScaledArrowFrom Lm ((α.app z).symm.hom) 0 0
                (map_zero (O.obj.map ((α.app z).symm.hom).base.op).hom).symm ≫
              (Pseudofunctor.CoGrothendieck.ι Pm (V₁.obj z).base).map
                ((Lm.scalarZero (V₁.obj z).base).hom.app (V₁.obj z).fiber)) := by
            rw [hU'def, ← hsz']
        _ = (Pseudofunctor.CoGrothendieck.ι Pm (V₂.obj z).base).map
              ((Lm.scalarZero (V₂.obj z).base).inv.app (V₂.obj z).fiber) ≫
            normalPicardScaledArrowFrom Lm ((α.app z).symm.hom) 0 0
              (map_zero (O.obj.map ((α.app z).symm.hom).base.op).hom).symm ≫
            (Pseudofunctor.CoGrothendieck.ι Pm (V₁.obj z).base).map
              ((Lm.scalarZero (V₁.obj z).base).hom.app (V₁.obj z).fiber) := rfl
    have hsc' : normalPicardScaledArrowFrom Lm ((α.app z).symm.hom) 0 0
          (map_zero (O.obj.map ((α.app z).symm.hom).base.op).hom).symm =
        eqToHom ((congrArg (fun a => (⟨(V₂.obj z).base, (Lm.scalar (V₂.obj z).base a).obj
          (V₂.obj z).fiber⟩ : Pm.CoGrothendieck)) rfl).symm) ≫
          normalPicardScaledArrowFrom Lm ((α.app z).symm.hom) (r₁ z 0) 0 hg0' ≫
          eqToHom (congrArg (fun a => (⟨(V₁.obj z).base, (Lm.scalar (V₁.obj z).base a).obj
            (V₁.obj z).fiber⟩ : Pm.CoGrothendieck)) (h0₁ z)) := by
      rw [scaledFrom_congr Lm ((α.app z).symm.hom) (h0₁ z) rfl hg0'
        (map_zero (O.obj.map ((α.app z).symm.hom).base.op).hom).symm]
      simp [Category.assoc, eqToHom_trans]
    have key2 : (d0₂ z).hom ≫ inv U =
        (d0₂ z).hom ≫
          (Pseudofunctor.CoGrothendieck.ι Pm (V₂.obj z).base).map
              ((Lm.scalarZero (V₂.obj z).base).inv.app (V₂.obj z).fiber) ≫
            normalPicardScaledArrowFrom Lm ((α.app z).symm.hom) (r₁ z 0) 0 hg0' ≫
            eqToHom (congrArg (fun a => (⟨(V₁.obj z).base, (Lm.scalar (V₁.obj z).base a).obj
              (V₁.obj z).fiber⟩ : Pm.CoGrothendieck)) (h0₁ z)) ≫
            (Pseudofunctor.CoGrothendieck.ι Pm (V₁.obj z).base).map
              ((Lm.scalarZero (V₁.obj z).base).hom.app (V₁.obj z).fiber) := by
      calc (d0₂ z).hom ≫ inv U
          = (d0₂ z).hom ≫
            ((Pseudofunctor.CoGrothendieck.ι Pm (V₂.obj z).base).map
                ((Lm.scalarZero (V₂.obj z).base).inv.app (V₂.obj z).fiber) ≫
              normalPicardScaledArrowFrom Lm ((α.app z).symm.hom) 0 0
                (map_zero (O.obj.map ((α.app z).symm.hom).base.op).hom).symm ≫
              (Pseudofunctor.CoGrothendieck.ι Pm (V₁.obj z).base).map
                ((Lm.scalarZero (V₁.obj z).base).hom.app (V₁.obj z).fiber)) :=
            congrArg₂ (· ≫ ·) rfl ((IsIso.inv_eq_of_hom_inv_id hcomp).trans hU')
        _ = (d0₂ z).hom ≫
            (((Pseudofunctor.CoGrothendieck.ι Pm (V₂.obj z).base).map
                ((Lm.scalarZero (V₂.obj z).base).inv.app (V₂.obj z).fiber) ≫
              normalPicardScaledArrowFrom Lm ((α.app z).symm.hom) 0 0
                (map_zero (O.obj.map ((α.app z).symm.hom).base.op).hom).symm) ≫
              (Pseudofunctor.CoGrothendieck.ι Pm (V₁.obj z).base).map
                ((Lm.scalarZero (V₁.obj z).base).hom.app (V₁.obj z).fiber)) :=
            congrArg₂ (· ≫ ·) rfl (CategoryTheory.Category.assoc _ _ _).symm
        _ = (d0₂ z).hom ≫
            (((Pseudofunctor.CoGrothendieck.ι Pm (V₂.obj z).base).map
                ((Lm.scalarZero (V₂.obj z).base).inv.app (V₂.obj z).fiber) ≫
              (eqToHom ((congrArg (fun a => (⟨(V₂.obj z).base,
                    (Lm.scalar (V₂.obj z).base a).obj (V₂.obj z).fiber⟩ :
                    Pm.CoGrothendieck)) rfl).symm) ≫
                  normalPicardScaledArrowFrom Lm ((α.app z).symm.hom) (r₁ z 0) 0 hg0' ≫
                  eqToHom (congrArg (fun a => (⟨(V₁.obj z).base,
                    (Lm.scalar (V₁.obj z).base a).obj (V₁.obj z).fiber⟩ :
                    Pm.CoGrothendieck)) (h0₁ z)))) ≫
                (Pseudofunctor.CoGrothendieck.ι Pm (V₁.obj z).base).map
                  ((Lm.scalarZero (V₁.obj z).base).hom.app (V₁.obj z).fiber)) :=
            congrArg₂ (· ≫ ·) rfl (congrArg₂ (· ≫ ·) (congrArg₂ (· ≫ ·) rfl hsc') rfl)
        _ = (d0₂ z).hom ≫
              (Pseudofunctor.CoGrothendieck.ι Pm (V₂.obj z).base).map
                  ((Lm.scalarZero (V₂.obj z).base).inv.app (V₂.obj z).fiber) ≫
                normalPicardScaledArrowFrom Lm ((α.app z).symm.hom) (r₁ z 0) 0 hg0' ≫
                eqToHom (congrArg (fun a => (⟨(V₁.obj z).base,
                  (Lm.scalar (V₁.obj z).base a).obj (V₁.obj z).fiber⟩ :
                  Pm.CoGrothendieck)) (h0₁ z)) ≫
                (Pseudofunctor.CoGrothendieck.ι Pm (V₁.obj z).base).map
                  ((Lm.scalarZero (V₁.obj z).base).hom.app (V₁.obj z).fiber) := by
            simp [Category.assoc]
    calc (conjugateCmp B Lm V₁ V₂ α r₁ r₂ hResα d₂ z 0).hom ≫
          eqToHom (congrArg (fun a => (⟨(V₁.obj z).base, (Lm.scalar (V₁.obj z).base a).obj
            (V₁.obj z).fiber⟩ : Pm.CoGrothendieck)) (h0₁ z)) ≫
          (Pseudofunctor.CoGrothendieck.ι Pm (V₁.obj z).base).map
            ((Lm.scalarZero (V₁.obj z).base).hom.app (V₁.obj z).fiber)
        = (α.hom.app ⟨z.base, (B.m z.base 0).obj z.fiber⟩) ≫
            (((d₂ z 0).hom ≫
              eqToHom (congrArg (fun a => (⟨(V₂.obj z).base, (Lm.scalar (V₂.obj z).base a).obj
                (V₂.obj z).fiber⟩ : Pm.CoGrothendieck)) h0₂z) ≫
              (Pseudofunctor.CoGrothendieck.ι Pm (V₂.obj z).base).map
                ((Lm.scalarZero (V₂.obj z).base).hom.app (V₂.obj z).fiber)) ≫
              inv U) := by
          simp only [conjugateCmp, Iso.trans_hom, Iso.symm_hom, Category.assoc]
          erw [key, hSI]
          rfl
      _ = (α.hom.app ⟨z.base, (B.m z.base 0).obj z.fiber⟩) ≫
            ((V₂.map ((Pseudofunctor.CoGrothendieck.ι W.toSchPseudofunctor z.base).map
                ((B.zeroIso z.base).hom.app z.fiber)) ≫ (d0₂ z).hom) ≫
              inv U) :=
          congrArg (fun φ => (α.hom.app ⟨z.base, (B.m z.base 0).obj z.fiber⟩) ≫ φ ≫
            inv U) heq₂
      _ = ((α.hom.app ⟨z.base, (B.m z.base 0).obj z.fiber⟩) ≫
              (V₂.map ((Pseudofunctor.CoGrothendieck.ι W.toSchPseudofunctor z.base).map
                ((B.zeroIso z.base).hom.app z.fiber)))) ≫
            ((d0₂ z).hom ≫
              inv U) :=
          by simp only [CategoryTheory.Category.assoc]
      _ = ((V₁.map ((Pseudofunctor.CoGrothendieck.ι W.toSchPseudofunctor z.base).map
                ((B.zeroIso z.base).hom.app z.fiber)) ≫
              (α.hom.app ⟨z.base, (B.zeroSection.app ⟨op z.base⟩).toFunctor.obj
                ((ρ.app ⟨op z.base⟩).toFunctor.obj z.fiber)⟩)) ≫
            ((d0₂ z).hom ≫
              inv U)) :=
          congrArg₂ (· ≫ ·)
            (α.hom.naturality ((Pseudofunctor.CoGrothendieck.ι W.toSchPseudofunctor z.base).map
              ((B.zeroIso z.base).hom.app z.fiber))).symm rfl
      _ = V₁.map ((Pseudofunctor.CoGrothendieck.ι W.toSchPseudofunctor z.base).map
              ((B.zeroIso z.base).hom.app z.fiber)) ≫
            ((α.hom.app ⟨z.base, (B.zeroSection.app ⟨op z.base⟩).toFunctor.obj
                ((ρ.app ⟨op z.base⟩).toFunctor.obj z.fiber)⟩) ≫
              ((d0₂ z).hom ≫
                (Pseudofunctor.CoGrothendieck.ι Pm (V₂.obj z).base).map
                    ((Lm.scalarZero (V₂.obj z).base).inv.app (V₂.obj z).fiber) ≫
                  normalPicardScaledArrowFrom Lm ((α.app z).symm.hom) (r₁ z 0) 0 hg0' ≫
                  eqToHom (congrArg (fun a => (⟨(V₁.obj z).base,
                    (Lm.scalar (V₁.obj z).base a).obj (V₁.obj z).fiber⟩ :
                    Pm.CoGrothendieck)) (h0₁ z)) ≫
                  (Pseudofunctor.CoGrothendieck.ι Pm (V₁.obj z).base).map
                    ((Lm.scalarZero (V₁.obj z).base).hom.app (V₁.obj z).fiber))) :=
          (CategoryTheory.Category.assoc _ _ _).trans
            (congrArg₂ (· ≫ ·) rfl (congrArg₂ (· ≫ ·) rfl key2))
      _ = V₁.map ((Pseudofunctor.CoGrothendieck.ι W.toSchPseudofunctor z.base).map
              ((B.zeroIso z.base).hom.app z.fiber)) ≫
            (conjugateZeroCmp B Lm V₁ V₂ α r₁ d0₂ h0₁ z).hom := by
          simp only [conjugateZeroCmp, Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom]
          rfl

  · obtain ⟨hRes₂, heq₂⟩ := hcoh₂'.2 f s
    have hRes₁ : r₁ z (f.base.appTop s) =
        O.obj.map (V₁.map f).base.op (r₁ w s) := by
      rw [hResα z (f.base.appTop s), hRes₂, hResα w s]
      simp only [← O.obj.map_comp_apply]
      exact congrArg (fun b : (V₁.obj z).base ⟶ (V₂.obj w).base => O.obj.map b.op (r₂ w s))
        (congrArg (fun ψ => ψ.base) (α.hom.naturality f).symm)
    have hcomp1 : r₁ z (f.base.appTop s) =
        O.obj.map ((V₁.map f) ≫ (α.hom.app w)).base.op (r₂ w s) :=
      hRes₁.trans ((congrArg (fun s => O.obj.map (V₁.map f).base.op s) (hResα w s)).trans
        (O.obj.map_comp_apply ((α.hom.app w).base.op) ((V₁.map f).base.op) (r₂ w s)).symm)
    have hcomp2 : r₁ z (f.base.appTop s) =
        O.obj.map ((α.hom.app z) ≫ (V₂.map f)).base.op (r₂ w s) :=
      hcomp1.trans (congrArg (fun b : (V₁.obj z).base ⟶ (V₂.obj w).base => O.obj.map b.op (r₂ w s))
        (congrArg (fun ψ => ψ.base) (α.hom.naturality f)))
    have hconj : normalPicardScaledArrowFrom Lm (V₁.map f) (r₁ w s) (r₁ z (f.base.appTop s)) hRes₁ ≫
          normalPicardScaledArrowFrom Lm (α.hom.app w) (r₂ w s) (r₁ w s) (hResα w s) =
        normalPicardScaledArrowFrom Lm (α.hom.app z) (r₂ z (f.base.appTop s)) (r₁ z (f.base.appTop s))
            (hResα z (f.base.appTop s)) ≫
          normalPicardScaledArrowFrom Lm (V₂.map f) (r₂ w s) (r₂ z (f.base.appTop s)) hRes₂ := by
      calc normalPicardScaledArrowFrom Lm (V₁.map f) (r₁ w s) (r₁ z (f.base.appTop s)) hRes₁ ≫
            normalPicardScaledArrowFrom Lm (α.hom.app w) (r₂ w s) (r₁ w s) (hResα w s)
          = normalPicardScaledArrowFrom Lm ((V₁.map f) ≫ (α.hom.app w)) (r₂ w s)
              (r₁ z (f.base.appTop s)) hcomp1 :=
            (normalPicardScaledArrowFrom_comp Lm (V₁.map f) (α.hom.app w) (r₂ w s) (r₁ w s)
              (r₁ z (f.base.appTop s)) (hResα w s) hRes₁ hcomp1).symm
        _ = normalPicardScaledArrowFrom Lm ((α.hom.app z) ≫ (V₂.map f)) (r₂ w s)
              (r₁ z (f.base.appTop s)) hcomp2 := by
            congr 1
            exact α.hom.naturality f
        _ = normalPicardScaledArrowFrom Lm (α.hom.app z) (r₂ z (f.base.appTop s))
              (r₁ z (f.base.appTop s)) (hResα z (f.base.appTop s)) ≫
            normalPicardScaledArrowFrom Lm (V₂.map f) (r₂ w s) (r₂ z (f.base.appTop s)) hRes₂ :=
            normalPicardScaledArrowFrom_comp Lm (α.hom.app z) (V₂.map f) (r₂ w s)
              (r₂ z (f.base.appTop s)) (r₁ z (f.base.appTop s)) hRes₂ (hResα z (f.base.appTop s)) hcomp2
    let : IsIso (normalPicardScaledArrowFrom Lm (α.hom.app w) (r₂ w s) (r₁ w s) (hResα w s)) :=
      normalPicardScaledArrowFrom_isIso Lm (α.app w) (r₂ w s) (r₁ w s) (hResα w s)
    let : IsIso (normalPicardScaledArrowFrom Lm (α.hom.app z) (r₂ z (f.base.appTop s))
        (r₁ z (f.base.appTop s)) (hResα z (f.base.appTop s))) :=
      normalPicardScaledArrowFrom_isIso Lm (α.app z) (r₂ z (f.base.appTop s))
        (r₁ z (f.base.appTop s)) (hResα z (f.base.appTop s))
    have hsuff : inv (normalPicardScaledArrowFrom Lm (α.hom.app z) (r₂ z (f.base.appTop s))
          (r₁ z (f.base.appTop s)) (hResα z (f.base.appTop s))) ≫
          normalPicardScaledArrowFrom Lm (V₁.map f) (r₁ w s) (r₁ z (f.base.appTop s)) hRes₁ =
        normalPicardScaledArrowFrom Lm (V₂.map f) (r₂ w s) (r₂ z (f.base.appTop s)) hRes₂ ≫
          inv (normalPicardScaledArrowFrom Lm (α.hom.app w) (r₂ w s) (r₁ w s) (hResα w s)) := by
      rw [IsIso.inv_comp_eq]
      calc normalPicardScaledArrowFrom Lm (V₁.map f) (r₁ w s) (r₁ z (f.base.appTop s)) hRes₁
          = (normalPicardScaledArrowFrom Lm (V₁.map f) (r₁ w s) (r₁ z (f.base.appTop s)) hRes₁ ≫
              normalPicardScaledArrowFrom Lm (α.hom.app w) (r₂ w s) (r₁ w s) (hResα w s)) ≫
            inv (normalPicardScaledArrowFrom Lm (α.hom.app w) (r₂ w s) (r₁ w s) (hResα w s)) := by
            rw [CategoryTheory.Category.assoc, IsIso.hom_inv_id, CategoryTheory.Category.comp_id]
        _ = (normalPicardScaledArrowFrom Lm (α.hom.app z) (r₂ z (f.base.appTop s))
                (r₁ z (f.base.appTop s)) (hResα z (f.base.appTop s)) ≫
              normalPicardScaledArrowFrom Lm (V₂.map f) (r₂ w s) (r₂ z (f.base.appTop s)) hRes₂) ≫
            inv (normalPicardScaledArrowFrom Lm (α.hom.app w) (r₂ w s) (r₁ w s) (hResα w s)) :=
            congrArg₂ (· ≫ ·) hconj rfl
        _ = normalPicardScaledArrowFrom Lm (α.hom.app z) (r₂ z (f.base.appTop s))
              (r₁ z (f.base.appTop s)) (hResα z (f.base.appTop s)) ≫
            (normalPicardScaledArrowFrom Lm (V₂.map f) (r₂ w s) (r₂ z (f.base.appTop s)) hRes₂ ≫
              inv (normalPicardScaledArrowFrom Lm (α.hom.app w) (r₂ w s) (r₁ w s) (hResα w s))) :=
            CategoryTheory.Category.assoc _ _ _
    refine ⟨hRes₁, ?_⟩
    calc V₁.map (normalActionScaledArrow B f s) ≫
          (conjugateCmp B Lm V₁ V₂ α r₁ r₂ hResα d₂ w s).hom
        = (α.hom.app ⟨z.base, (B.m z.base (f.base.appTop s)).obj z.fiber⟩) ≫
            ((V₂.map (normalActionScaledArrow B f s) ≫ (d₂ w s).hom) ≫
              inv (normalPicardScaledArrowFrom Lm (α.hom.app w) (r₂ w s) (r₁ w s) (hResα w s))) := by
          simp only [conjugateCmp, Iso.trans_hom, Iso.symm_hom, CategoryTheory.Category.assoc]
          erw [← CategoryTheory.Category.assoc (α.hom.app ⟨z.base, (B.m z.base (f.base.appTop s)).obj z.fiber⟩)
            (V₂.map (normalActionScaledArrow B f s))
            ((d₂ w s).hom ≫ inv (normalPicardScaledArrowFrom Lm (α.hom.app w) (r₂ w s) (r₁ w s) (hResα w s))),
            ← α.hom.naturality (normalActionScaledArrow B f s)]
          simp only [CategoryTheory.Category.assoc]
          rfl
      _ = (α.hom.app ⟨z.base, (B.m z.base (f.base.appTop s)).obj z.fiber⟩) ≫
            (((d₂ z (f.base.appTop s)).hom ≫
              normalPicardScaledArrowFrom Lm (V₂.map f) (r₂ w s) (r₂ z (f.base.appTop s)) hRes₂) ≫
              inv (normalPicardScaledArrowFrom Lm (α.hom.app w) (r₂ w s) (r₁ w s) (hResα w s))) :=
          congrArg₂ (· ≫ ·) rfl (congrArg₂ (· ≫ ·) heq₂ rfl)
      _ = (α.hom.app ⟨z.base, (B.m z.base (f.base.appTop s)).obj z.fiber⟩) ≫
            ((d₂ z (f.base.appTop s)).hom ≫
              (normalPicardScaledArrowFrom Lm (V₂.map f) (r₂ w s) (r₂ z (f.base.appTop s)) hRes₂ ≫
                inv (normalPicardScaledArrowFrom Lm (α.hom.app w) (r₂ w s) (r₁ w s) (hResα w s)))) := by
          simp only [CategoryTheory.Category.assoc]
      _ = (α.hom.app ⟨z.base, (B.m z.base (f.base.appTop s)).obj z.fiber⟩) ≫
            ((d₂ z (f.base.appTop s)).hom ≫
              (inv (normalPicardScaledArrowFrom Lm (α.hom.app z) (r₂ z (f.base.appTop s))
                  (r₁ z (f.base.appTop s)) (hResα z (f.base.appTop s))) ≫
                normalPicardScaledArrowFrom Lm (V₁.map f) (r₁ w s) (r₁ z (f.base.appTop s)) hRes₁)) :=
          congrArg₂ (· ≫ ·) rfl (congrArg₂ (· ≫ ·) rfl hsuff.symm)
      _ = (conjugateCmp B Lm V₁ V₂ α r₁ r₂ hResα d₂ z (f.base.appTop s)).hom ≫
            normalPicardScaledArrowFrom Lm (V₁.map f) (r₁ w s) (r₁ z (f.base.appTop s)) hRes₁ := by
          simp only [conjugateCmp, Iso.trans_hom, Iso.symm_hom, CategoryTheory.Category.assoc]
          rfl


end CotangentLocal
end HodgeAtoms.Stack
