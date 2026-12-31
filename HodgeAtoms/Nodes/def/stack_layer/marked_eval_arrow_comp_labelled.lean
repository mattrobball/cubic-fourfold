module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.marked_eval_arrow
public import HodgeAtoms.Nodes.«def».stack_layer.trivial_action_translation_arrow
import HodgeAtoms.Nodes.«def».stack_layer.marked_eval_arrow_comp_core

/-! # Labelled-morphism compatibility of `markedEvalArrow`

Proves that translating a marked trivial torsor by the group label of `y.fiber.val.map a` and
precomposing with the `N`-lift of the reversed fiber morphism turns `markedEvalArrow y l₁` into
`markedEvalArrow y l₂`. -/

public noncomputable section

open CategoryTheory CategoryTheory.Functor Opposite AlgebraicGeometry
open CartesianMonoidalCategory MonoidalCategory
open scoped MonObj Bicategory Pseudofunctor.StrongTrans

set_option backward.isDefEq.respectTransparency false

universe u

namespace HodgeAtoms.Stack

variable {S : Scheme.{u}} (G : Grp (Over S))
  [IsAffineHom G.X.hom] [Flat G.X.hom] [LocallyOfFinitePresentation G.X.hom]
  {F : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1}}

set_option quotPrecheck false in
local notation "TotalMaps" =>
  (Pseudofunctor.CoGrothendieck
    (strictPseudofunctor (trivialMapsDiagram G F (torsorTotalSpace G))))

set_option quotPrecheck false in
local notation "unit" U:max =>
  (unitLabel (G := G) (Q := (torsorTotalSpace G).obj ((trivialTorsorFunctor G).obj U))
    ((trivialTorsorPointedFamily G).sec U))

/-- Labelled-morphism compatibility of `markedEvalArrow`: translating by `φ.base.fiber` and
precomposing by the `N`-lift of `k = ⟨φ.base.base.unop, inv φ.fiber⟩` turns `markedEvalArrow y l₁`
into `markedEvalArrow y l₂`. -/
theorem markedEvalArrow_comp_labelled
    (hF : ∀ V : (Over S)ᵒᵖ, IsGroupoid (F.obj ⟨V⟩))
    (N : StrictLiftData (trivialMapsDiagram G F (torsorTotalSpace G))
      (Pseudofunctor.CoGrothendieck.forget F ⋙ trivialTorsorFunctor G))
    (mk : ∀ z : F.CoGrothendieck,
      (Functor.Fiber.fiberInclusion.obj (markedPt G N z.base z.fiber)).obj (unit z.base) ≅
        (actionSectionFunctor (trivialCoherentAction (yonedaGrp.obj G) F) hF).obj (op z))
    (hvert : ∀ z, ∃ h, (mk z).hom.base = eqToHom h)
    (hrel : ∀ {z z' : F.CoGrothendieck} (f : z ⟶ z')
        (m : unit z'.base ⟶ imageLabel ((trivialTorsorFunctor G).map f.base) (unit z.base)),
      (mk z').hom ≫ (actionSectionFunctor (trivialCoherentAction (yonedaGrp.obj G) F) hF).map f.op ≫
        (mk z).inv ≫ (Functor.Fiber.fiberInclusion.map (N.hom f)).app (unit z.base) =
        (Functor.Fiber.fiberInclusion.obj (markedPt G N z'.base z'.fiber)).map m)
    (y : TotalMaps)
    {l₁ l₂ : SchemeActionLabels G ((torsorTotalSpace G).obj y.base)} (a : l₁ ⟶ l₂) :
    letI (U : (Over S)ᵒᵖ) : IsGroupoid (F.obj ⟨U⟩) := hF U
    let w₁ := y.fiber.val.obj l₁
    let w₂ := y.fiber.val.obj l₂
    let φ : w₁ ⟶ w₂ := y.fiber.val.map a
    let V₁ : Over S := w₁.base.base.unop
    let V₂ : Over S := w₂.base.base.unop
    let x₁ : F.obj ⟨op V₁⟩ := w₁.fiber
    let x₂ : F.obj ⟨op V₂⟩ := w₂.fiber
    let k : (⟨V₂, x₂⟩ : F.CoGrothendieck) ⟶ ⟨V₁, x₁⟩ :=
      ⟨φ.base.base.unop, CategoryTheory.inv φ.fiber⟩
    let hb₂ : ((trivialTorsorFunctor G).obj V₂).base = V₂ :=
      Functor.congr_obj (trivialTorsorFunctor_forget G) V₂
    let t₂ : (⟨(trivialTorsorFunctor G).obj V₂, markedPt G N V₂ x₂⟩ : TotalMaps) ⟶
        ⟨(trivialTorsorFunctor G).obj V₂, markedPt G N V₂ x₂⟩ :=
      translationArrow hF (markedPt G N V₂ x₂) (eqToHom hb₂ ≫ φ.base.fiber)
    let α_k : (⟨(trivialTorsorFunctor G).obj V₂, markedPt G N V₂ x₂⟩ : TotalMaps) ⟶
        ⟨(trivialTorsorFunctor G).obj V₁, markedPt G N V₁ x₁⟩ :=
      ⟨(trivialTorsorFunctor G).map k.base, N.hom k⟩
    t₂ ≫ α_k ≫ markedEvalArrow G hF N mk hvert y l₁ =
      markedEvalArrow G hF N mk hvert y l₂ := by
  have : IsGroupoid ((trivialCoherentAction (yonedaGrp.obj G) F).action.obj
      ⟨(y.fiber.val.obj l₂).base⟩) := hF (y.fiber.val.obj l₂).base.base
  intro w₁ w₂ φ V₁ V₂ x₁ x₂ k hb₂ t₂ α_k
  let α₁ := markedEvalArrow G hF N mk hvert y l₁
  let α₂ := markedEvalArrow G hF N mk hvert y l₂
  let hb₁ : ((trivialTorsorFunctor G).obj V₁).base = V₁ :=
    Functor.congr_obj (trivialTorsorFunctor_forget G) V₁
  let hV₁ : V₁ = l₁.base.base.unop :=
    congrArg (fun b => b.base.unop) (Functor.congr_obj y.fiber.property l₁)
  let hV₂ : V₂ = l₂.base.base.unop :=
    congrArg (fun b => b.base.unop) (Functor.congr_obj y.fiber.property l₂)
  have hφ_prop : φ.base = eqToHom (Functor.congr_obj y.fiber.property l₁) ≫ a.base ≫
      eqToHom (Functor.congr_obj y.fiber.property l₂).symm :=
    Functor.congr_hom y.fiber.property a
  have hk_base : k.base = eqToHom hV₂ ≫ a.base.base.unop ≫ eqToHom hV₁.symm :=
    delooped_eqToHom_conj_base G (Functor.congr_obj y.fiber.property l₁)
      (Functor.congr_obj y.fiber.property l₂) a.base φ.base hφ_prop
  have hg_fib : (show V₂ ⟶ G.X from φ.base.fiber) =
      eqToHom hV₂ ≫ (show l₂.base.base.unop ⟶ G.X from a.base.fiber) :=
    delooped_eqToHom_conj_fiber G (Functor.congr_obj y.fiber.property l₁)
      (Functor.congr_obj y.fiber.property l₂) a.base φ.base hφ_prop
  have hαk_base : α_k.base.base = eqToHom hb₂ ≫ k.base ≫ eqToHom hb₁.symm :=
    Functor.congr_hom (trivialTorsorFunctor_forget G) k.base
  have hf_comm : α_k.base.base ≫ (eqToHom hb₁ ≫ eqToHom hV₁) =
      (eqToHom hb₂ ≫ eqToHom hV₂) ≫ a.base.base.unop := by
    rw [hαk_base, hk_base]
    simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_trans, eqToHom_refl,
      Category.comp_id]
  have hbase : (t₂ ≫ α_k ≫ α₁).base = α₂.base := by
    refine trivialTorsor_hom_ext _ _ ?_
    change (trivialTorsorPointedFamily G).sec V₂ ≫
        ((torsorTotalSpace G).map (t₂.base ≫ α_k.base ≫ α₁.base)).hom =
      (trivialTorsorPointedFamily G).sec V₂ ≫ ((torsorTotalSpace G).map α₂.base).hom
    rw [(torsorTotalSpace G).map_comp, (torsorTotalSpace G).map_comp,
      Mod.comp_hom', Mod.comp_hom', ← Category.assoc, translationArrow_sec,
      IsModHom.map_smul, ← Category.assoc ((trivialTorsorPointedFamily G).sec V₂),
      show ((torsorTotalSpace G).map α_k.base).hom =
        ((torsorTotalSpace G).map ((trivialTorsorFunctor G).map k.base)).hom from rfl,
      (trivialTorsorPointedFamily G).sec_map k.base,
      Category.assoc, markedEvalArrow_sec, markedEvalArrow_sec]
    change (eqToHom hb₂ ≫ φ.base.fiber) •
        (α_k.base.base ≫ eqToHom hb₁ ≫ eqToHom hV₁ ≫ l₁.fiber.down.as) = _
    dsimp only at hg_fib
    rw [← Category.assoc α_k.base.base, ← Category.assoc (α_k.base.base ≫ eqToHom hb₁),
      Category.assoc α_k.base.base (eqToHom hb₁) (eqToHom hV₁), hf_comm,
      Category.assoc (eqToHom hb₂ ≫ eqToHom hV₂), hg_fib,
      ← Category.assoc (eqToHom hb₂) (eqToHom hV₂),
      comp_smul_section G (eqToHom hb₂ ≫ eqToHom hV₂)]
    have ha_fib : (show l₂.base.base.unop ⟶ G.X from a.base.fiber) •
        (a.base.base.unop ≫ l₁.fiber.down.as) = l₂.fiber.down.as :=
      Discrete.eq_of_hom a.fiber
    rw [ha_fib, Category.assoc]
  let KF := grothendieckPrecomp (Grothendieck.forget (deloopedPresheaf (yonedaGrp.obj G))) F
  let T := actionSectionFunctor (trivialCoherentAction (yonedaGrp.obj G) F) hF
  let hA := (actionSectionFunctor_trivial_forgetLabels (yonedaGrp.obj G) F hF).choose
  let f_L := KF.map (mk ⟨V₁, x₁⟩).hom ≫ KF.map (T.map k.op) ≫ KF.map (mk ⟨V₂, x₂⟩).inv
  let m : unit V₁ ⟶ imageLabel α_k.base (unit V₂) := (unitSectionInitialCanon G V₁).to _
  have hrel_k : f_L ≫ trivialPointMap G F (torsorTotalSpace G) α_k (unit V₂) =
      (trivialPointValues G F (torsorTotalSpace G)
        (d := (trivialTorsorFunctor G).obj V₁) (markedPt G N V₁ x₁)).map m := by
    have h := congrArg KF.map (hrel k m)
    rw [KF.map_comp, KF.map_comp, KF.map_comp] at h
    simp only [f_L, Category.assoc]
    exact h
  exact comp_triple_left_cancel_eq G hF t₂ α_k α₁ α₂ (α_k ≫ α₁) rfl (t₂ ≫ α_k ≫ α₁) rfl hbase
    a (eqToHom hb₁ ≫ eqToHom hV₁) (eqToHom hb₂ ≫ eqToHom hV₂) hf_comm
    (KF.map (mk ⟨V₁, x₁⟩).hom ≫ eqToHom (hA ⟨V₁, x₁⟩))
    (KF.map (mk ⟨V₂, x₂⟩).hom ≫ eqToHom (hA ⟨V₂, x₂⟩))
    f_L m (unit_to_image_base G k.base m) hrel_k
    (marked_section_conj_eq G hF N mk φ)
    (translationArrow_sendsUnit hF (markedPt G N V₂ x₂) (eqToHom hb₂ ≫ φ.base.fiber))
    (markedEvalArrow_sendsUnit G hF N mk hvert y l₁)
    (markedEvalArrow_sendsUnit G hF N mk hvert y l₂)

end HodgeAtoms.Stack
