module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.marked_eval_arrow
import HodgeAtoms.Nodes.«def».stack_layer.marked_eval_arrow_comp_core
import HodgeAtoms.Nodes.«def».stack_layer.pointed_torsor_family_evaluation

/-! # Total-map compatibility of `markedEvalArrow`

Proves that precomposing `markedEvalArrow y₁ l₁ ≫ Em` with the `N`-lift of the reversed fiber
morphism of `Em` at `l₁` recovers `markedEvalArrow y₂ (imageLabel Em.base l₁)`. -/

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

/-- Total-map compatibility of `markedEvalArrow`: precomposing `markedEvalArrow y₁ l₁ ≫ Em`
by the `N`-lift of the reversed fiber morphism of `Em` at `l₁` yields
`markedEvalArrow y₂ (imageLabel Em.base l₁)`. -/
theorem markedEvalArrow_comp_map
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
    {y₁ y₂ : TotalMaps} (Em : y₁ ⟶ y₂)
    (l₁ : SchemeActionLabels G ((torsorTotalSpace G).obj y₁.base)) :
    letI (U : (Over S)ᵒᵖ) : IsGroupoid (F.obj ⟨U⟩) := hF U
    let l₂ := imageLabel Em.base l₁
    let w₁ := y₁.fiber.val.obj l₁
    let w₂ := y₂.fiber.val.obj l₂
    let φ : w₁ ⟶ w₂ := (Functor.Fiber.fiberInclusion.map Em.fiber).app l₁
    let V₁ : Over S := w₁.base.base.unop
    let V₂ : Over S := w₂.base.base.unop
    let x₁ : F.obj ⟨op V₁⟩ := w₁.fiber
    let x₂ : F.obj ⟨op V₂⟩ := w₂.fiber
    let k : (⟨V₂, x₂⟩ : F.CoGrothendieck) ⟶ ⟨V₁, x₁⟩ :=
      ⟨φ.base.base.unop, CategoryTheory.inv φ.fiber⟩
    let α_k : (⟨(trivialTorsorFunctor G).obj V₂, markedPt G N V₂ x₂⟩ : TotalMaps) ⟶
        ⟨(trivialTorsorFunctor G).obj V₁, markedPt G N V₁ x₁⟩ :=
      ⟨(trivialTorsorFunctor G).map k.base, N.hom k⟩
    α_k ≫ markedEvalArrow G hF N mk hvert y₁ l₁ ≫ Em =
      markedEvalArrow G hF N mk hvert y₂ l₂ := by
  have : IsGroupoid ((trivialCoherentAction (yonedaGrp.obj G) F).action.obj
      ⟨(y₂.fiber.val.obj (imageLabel Em.base l₁)).base⟩) :=
    hF (y₂.fiber.val.obj (imageLabel Em.base l₁)).base.base
  intro l₂ w₁ w₂ φ V₁ V₂ x₁ x₂ k α_k
  let α₁ := markedEvalArrow G hF N mk hvert y₁ l₁
  let α₂ := markedEvalArrow G hF N mk hvert y₂ l₂
  let hb₁ : ((trivialTorsorFunctor G).obj V₁).base = V₁ :=
    Functor.congr_obj (trivialTorsorFunctor_forget G) V₁
  let hb₂ : ((trivialTorsorFunctor G).obj V₂).base = V₂ :=
    Functor.congr_obj (trivialTorsorFunctor_forget G) V₂
  let hV₁ : V₁ = l₁.base.base.unop :=
    congrArg (fun b => b.base.unop) (Functor.congr_obj y₁.fiber.property l₁)
  let hV₂ : V₂ = l₂.base.base.unop :=
    congrArg (fun b => b.base.unop) (Functor.congr_obj y₂.fiber.property l₂)
  have hφ_base : φ.base =
      eqToHom ((Functor.congr_obj y₁.fiber.property l₁).trans
        (Functor.congr_obj y₂.fiber.property l₂).symm) :=
    PointedTorsorFamily.hom_app_base (trivialCoherentAction (yonedaGrp.obj G) F)
      (x := y₁.fiber)
      (y := (coherentEquivariantMapsPrecomp G (trivialCoherentAction (yonedaGrp.obj G) F)
        ((torsorTotalSpace G).map Em.base)).obj y₂.fiber)
      Em.fiber l₁
      ((Functor.congr_obj y₁.fiber.property l₁).trans
        (Functor.congr_obj y₂.fiber.property l₂).symm)
  have hk_base : k.base = eqToHom hV₂ ≫ eqToHom hV₁.symm := by
    change φ.base.base.unop = _
    rw [hφ_base, delooped_eqToHom_base G, ← eqToHom_trans]
  have hαk_base : α_k.base.base = eqToHom hb₂ ≫ k.base ≫ eqToHom hb₁.symm :=
    Functor.congr_hom (trivialTorsorFunctor_forget G) k.base
  have hf_comm : α_k.base.base ≫ (eqToHom hb₁ ≫ eqToHom hV₁) =
      eqToHom hb₂ ≫ eqToHom hV₂ := by
    rw [hαk_base, hk_base]
    simp only [eqToHom_trans]
  have hbase : (α_k ≫ α₁ ≫ Em).base = α₂.base := by
    refine trivialTorsor_hom_ext _ _ ?_
    change (trivialTorsorPointedFamily G).sec V₂ ≫
        ((torsorTotalSpace G).map (α_k.base ≫ α₁.base ≫ Em.base)).hom =
      (trivialTorsorPointedFamily G).sec V₂ ≫ ((torsorTotalSpace G).map α₂.base).hom
    rw [(torsorTotalSpace G).map_comp, (torsorTotalSpace G).map_comp,
      Mod.comp_hom', Mod.comp_hom', ← Category.assoc,
      show ((torsorTotalSpace G).map α_k.base).hom =
        ((torsorTotalSpace G).map ((trivialTorsorFunctor G).map k.base)).hom from rfl,
      (trivialTorsorPointedFamily G).sec_map k.base,
      Category.assoc, ← Category.assoc ((trivialTorsorPointedFamily G).sec V₁),
      markedEvalArrow_sec, markedEvalArrow_sec]
    have h_img_sec : l₁.fiber.down.as ≫ ((torsorTotalSpace G).map Em.base).hom =
        l₂.fiber.down.as := rfl
    simp only [Category.assoc, h_img_sec]
    rw [← Category.assoc α_k.base.base, ← Category.assoc (α_k.base.base ≫ eqToHom hb₁),
      Category.assoc α_k.base.base (eqToHom hb₁) (eqToHom hV₁), hf_comm, Category.assoc]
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
  exact comp_triple_right_cancel_eq G hF α_k α₁ Em α₂ (α₁ ≫ Em) rfl (α_k ≫ α₁ ≫ Em) rfl hbase
    l₁ (eqToHom hb₁ ≫ eqToHom hV₁) (eqToHom hb₂ ≫ eqToHom hV₂) hf_comm
    (KF.map (mk ⟨V₁, x₁⟩).hom ≫ eqToHom (hA ⟨V₁, x₁⟩))
    (KF.map (mk ⟨V₂, x₂⟩).hom ≫ eqToHom (hA ⟨V₂, x₂⟩))
    f_L m (unit_to_image_base G k.base m) hrel_k
    (marked_section_conj_eq G hF N mk φ)
    (markedEvalArrow_sendsUnit G hF N mk hvert y₁ l₁)
    (markedEvalArrow_sendsUnit G hF N mk hvert y₂ l₂)

end HodgeAtoms.Stack
