module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.strict_cogrothendieck_lift
import all HodgeAtoms.Nodes.«def».stack_layer.strict_cogrothendieck_lift
public import HodgeAtoms.Nodes.«def».stack_layer.pointed_torsor_family_evaluation
public import HodgeAtoms.Nodes.«def».stack_layer.action_section_functor
public import HodgeAtoms.Nodes.«def».stack_layer.trivial_torsor_functor
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_total_public.stackActionQuotientProjection
import HodgeAtoms.Nodes.«def».stack_layer.trivial_torsor_functor.api
import HodgeAtoms.Nodes.«def».stack_layer.pointed_torsor_family_evaluation.marked.api
import HodgeAtoms.Nodes.«def».stack_layer.equivariant_unit_functor
import HodgeAtoms.Nodes.«def».stack_layer.grothendieck_cancel
import HodgeAtoms.Nodes.«def».stack_layer.grothendieck_section_functor
import HodgeAtoms.Nodes.Concepts.torsor_section_is_initial_labelled_point
import HodgeAtoms.Nodes.Concepts.coherent_stack_quotient_diagram_public.coherentStackQuotientDiagram.markedTriangle
import HodgeAtoms.Nodes.Concepts.coherent_stack_quotient_diagram_public.coherentStackQuotientDiagram.unitCartesianReverse

/-! # Action-level marked unit lift relations

Small API lemmas for a marked strict unit lift `L` of `unitFunctor_sectionEvaluation`, isolating
all unfolding of `StrictLiftData.functor` in one small `api.lean` module. -/

public section

open CategoryTheory Opposite AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

set_option backward.isDefEq.respectTransparency false

namespace HodgeAtoms.Stack

universe u

variable {S : Scheme.{u}} {G : Grp (Over S)}
  {F : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1}}

theorem stackQuotient_ev_isIso {A : CoherentGroupPresheafAction (yonedaGrp.obj G) F}
    (hF : ∀ U : (Over S)ᵒᵖ, IsGroupoid (F.obj ⟨U⟩))
    {y y' : StackActionQuotientTotal G A} (m : y ⟶ y')
    (l : SchemeActionLabels G ((torsorTotalSpace G).obj y.base)) :
    IsIso ((Functor.Fiber.fiberInclusion.map m.fiber).app l) := by
  have : ∀ b, IsGroupoid (A.action.obj b) := fun b => action_fiber_isGroupoid A hF b.as
  have hb := (Functor.congr_obj y.fiber.property l).trans
    (Functor.congr_obj ((coherentEquivariantMapsPrecomp G A
      ((torsorTotalSpace G).map m.base)).obj y'.fiber).property l).symm
  exact groth_isIso_of_vertical A.action _ hb (PointedTorsorFamily.hom_app_base A m.fiber l hb)

theorem stackQuotient_ev_base {A : CoherentGroupPresheafAction (yonedaGrp.obj G) F}
    {y y' : StackActionQuotientTotal G A} (m : y ⟶ y')
    (l : SchemeActionLabels G ((torsorTotalSpace G).obj y.base)) :
    ∃ h : (y.fiber.val.obj l).base =
        (y'.fiber.val.obj ((schemeActionLabelsMap G ((torsorTotalSpace G).map m.base)).obj l)).base,
      ((Functor.Fiber.fiberInclusion.map m.fiber).app l).base = eqToHom h := by
  have hb := (Functor.congr_obj y.fiber.property l).trans
    (Functor.congr_obj ((coherentEquivariantMapsPrecomp G A
      ((torsorTotalSpace G).map m.base)).obj y'.fiber).property l).symm
  exact ⟨hb, PointedTorsorFamily.hom_app_base A m.fiber l hb⟩

/-- The marked unit label on the trivial torsor underlying `L.functor.obj z`. -/
noncomputable def markedLiftLabel
    [IsAffineHom G.X.hom] [Flat G.X.hom] [LocallyOfFinitePresentation G.X.hom]
    (A : CoherentGroupPresheafAction (yonedaGrp.obj G) F)
    (L : StrictLiftData (PointedTorsorFamily.Kd A)
      (Pseudofunctor.CoGrothendieck.forget F ⋙ trivialTorsorFunctor G))
    (z : F.CoGrothendieck) :
    SchemeActionLabels G ((torsorTotalSpace G).obj (L.functor.obj z).base) :=
  unitLabel ((trivialTorsorPointedFamily G).sec z.base)

/-- The base projection of `L.functor.obj z` is `z.base`. -/
theorem markedLift_proj_obj
    [IsAffineHom G.X.hom] [Flat G.X.hom] [LocallyOfFinitePresentation G.X.hom]
    (A : CoherentGroupPresheafAction (yonedaGrp.obj G) F)
    (L : StrictLiftData (PointedTorsorFamily.Kd A)
      (Pseudofunctor.CoGrothendieck.forget F ⋙ trivialTorsorFunctor G))
    (z : F.CoGrothendieck) :
    (stackActionQuotientProjection G A).obj (L.functor.obj z) = z.base := by
  have hproj : L.functor ⋙ stackActionQuotientProjection G A =
      Pseudofunctor.CoGrothendieck.forget F :=
    (congrArg (· ⋙ Pseudofunctor.CoGrothendieck.forget (quotientSlice G.X (Over.mk (𝟙 S))))
        L.functor_forget).trans
      (congrArg (Pseudofunctor.CoGrothendieck.forget F ⋙ ·) (trivialTorsorFunctor_forget G))
  exact Functor.congr_obj hproj z

/-- The marking isomorphism at `L.functor.obj z` evaluated at `markedLiftLabel`. -/
noncomputable def markedLiftIso
    [IsAffineHom G.X.hom] [Flat G.X.hom] [LocallyOfFinitePresentation G.X.hom]
    (A : CoherentGroupPresheafAction (yonedaGrp.obj G) F)
    (hF : ∀ U : (Over S)ᵒᵖ, IsGroupoid (F.obj ⟨U⟩))
    (L : StrictLiftData (PointedTorsorFamily.Kd A)
      (Pseudofunctor.CoGrothendieck.forget F ⋙ trivialTorsorFunctor G))
    (i : ∀ z : F.CoGrothendieck,
      (((trivialTorsorPointedFamily G).evaluation A hF).ev z.base).obj (L.pt z) ≅
        (actionSectionFunctor A hF).obj (op z))
    (z : F.CoGrothendieck) :
    (L.functor.obj z).fiber.val.obj (markedLiftLabel A L z) ≅
      (actionSectionFunctor A hF).obj (op z) :=
  eqToIso ((trivialTorsorPointedFamily G).evaluation_ev_obj A hF z.base (L.pt z)).symm ≪≫ i z

theorem markedLiftIso_base
    [IsAffineHom G.X.hom] [Flat G.X.hom] [LocallyOfFinitePresentation G.X.hom]
    (A : CoherentGroupPresheafAction (yonedaGrp.obj G) F)
    (hF : ∀ U : (Over S)ᵒᵖ, IsGroupoid (F.obj ⟨U⟩))
    (L : StrictLiftData (PointedTorsorFamily.Kd A)
      (Pseudofunctor.CoGrothendieck.forget F ⋙ trivialTorsorFunctor G))
    (i : ∀ z : F.CoGrothendieck,
      (((trivialTorsorPointedFamily G).evaluation A hF).ev z.base).obj (L.pt z) ≅
        (actionSectionFunctor A hF).obj (op z))
    (hi : ∀ z, (Pseudofunctor.Grothendieck.forget A.action).IsHomLift
      (𝟙 ((yonedaGrp.obj G).singleObjSection.toFunctor.obj (op z.base))) (i z).hom)
    (z : F.CoGrothendieck) :
    ∃ h, (markedLiftIso A hF L i z).hom.base = eqToHom h := by
  have hi_z := hi z
  have hi_b := IsHomLift.fac' (Pseudofunctor.Grothendieck.forget A.action)
    (𝟙 ((yonedaGrp.obj G).singleObjSection.toFunctor.obj (op z.base))) (i z).hom
  rw [Category.id_comp, eqToHom_trans] at hi_b
  unfold markedLiftIso
  have heq : (eqToIso ((trivialTorsorPointedFamily G).evaluation_ev_obj A hF z.base
      (L.pt z)).symm).hom.base =
      eqToHom (congrArg Pseudofunctor.Grothendieck.base
        ((trivialTorsorPointedFamily G).evaluation_ev_obj A hF z.base (L.pt z)).symm) := by
    rw [eqToIso.hom]
    exact groth_base_eqToHom _
  refine ⟨(congrArg Pseudofunctor.Grothendieck.base
    ((trivialTorsorPointedFamily G).evaluation_ev_obj A hF z.base (L.pt z)).symm).trans
    ((IsHomLift.domain_eq (Pseudofunctor.Grothendieck.forget A.action)
        (𝟙 ((yonedaGrp.obj G).singleObjSection.toFunctor.obj (op z.base))) (i z).hom).trans
      (IsHomLift.codomain_eq (Pseudofunctor.Grothendieck.forget A.action)
        (𝟙 ((yonedaGrp.obj G).singleObjSection.toFunctor.obj (op z.base))) (i z).hom).symm), ?_⟩
  change (eqToIso ((trivialTorsorPointedFamily G).evaluation_ev_obj A hF z.base
    (L.pt z)).symm).hom.base ≫ (i z).hom.base = _
  exact (congrArg₂ (· ≫ ·) heq hi_b).trans (eqToHom_trans _ _)

/-- Pushing `markedLiftLabel` along `ε.inv` projects via `y.base.fiber.π` to `ε.inv.base.base`. -/
theorem markedLiftLabel_push_π_op
    [IsAffineHom G.X.hom] [Flat G.X.hom] [LocallyOfFinitePresentation G.X.hom]
    (A : CoherentGroupPresheafAction (yonedaGrp.obj G) F)
    (L : StrictLiftData (PointedTorsorFamily.Kd A)
      (Pseudofunctor.CoGrothendieck.forget F ⋙ trivialTorsorFunctor G))
    (z : F.CoGrothendieck)
    {y : StackActionQuotientTotal G A} (ε : y ≅ L.functor.obj z)
    {U : Over S} (b : y.base.base = U) :
    let l := (schemeActionLabelsMap G ((torsorTotalSpace G).map ε.inv.base)).obj
      (markedLiftLabel A L z)
    HEq ((l.fiber.down.as ≫ y.base.fiber.π ≫ eqToHom b).op)
      ((ε.inv.base.base ≫ eqToHom b).op) := by
  intro l
  have hsec : (trivialTorsorPointedFamily G).sec z.base ≫ (L.functor.obj z).base.fiber.π = 𝟙 _ :=
    (trivialTorsorPointedFamily G).sec_π z.base
  have hπ : ((trivialTorsorPointedFamily G).sec z.base ≫
      ((torsorTotalSpace G).map ε.inv.base).hom) ≫ y.base.fiber.π = ε.inv.base.base := by
    rw [Category.assoc, torsorTotalSpace_map_π, ← Category.assoc, hsec, Category.id_comp]
  have h1 : (((trivialTorsorPointedFamily G).sec z.base ≫
      ((torsorTotalSpace G).map ε.inv.base).hom) ≫ y.base.fiber.π ≫ eqToHom b).op =
      (ε.inv.base.base ≫ eqToHom b).op := by
    rw [← Category.assoc, hπ]
  exact heq_of_eq h1

theorem markedLift_eval_rel
    [IsAffineHom G.X.hom] [Flat G.X.hom] [LocallyOfFinitePresentation G.X.hom]
    (A : CoherentGroupPresheafAction (yonedaGrp.obj G) F)
    (hF : ∀ U : (Over S)ᵒᵖ, IsGroupoid (F.obj ⟨U⟩))
    (L : StrictLiftData (PointedTorsorFamily.Kd A)
      (Pseudofunctor.CoGrothendieck.forget F ⋙ trivialTorsorFunctor G))
    (i : ∀ z : F.CoGrothendieck,
      (((trivialTorsorPointedFamily G).evaluation A hF).ev z.base).obj (L.pt z) ≅
        (actionSectionFunctor A hF).obj (op z))
    (hL : ∀ {z z' : F.CoGrothendieck} (h : z ⟶ z'),
      ((i z').hom ≫ (actionSectionFunctor A hF).map h.op ≫ (i z).inv) ≫
        (((trivialTorsorPointedFamily G).evaluation A hF).ev z.base).map (L.hom h) =
          ((trivialTorsorPointedFamily G).evaluation A hF).θ h.base (L.pt z'))
    {x x' : F.CoGrothendieck} (f : x ⟶ x')
    (a : markedLiftLabel A L x' ⟶
      (schemeActionLabelsMap G ((torsorTotalSpace G).map (L.functor.map f).base)).obj
        (markedLiftLabel A L x)) :
    (markedLiftIso A hF L i x').hom ≫ (actionSectionFunctor A hF).map f.op ≫
        (markedLiftIso A hF L i x).inv ≫
        (Functor.Fiber.fiberInclusion.map (L.functor.map f).fiber).app (markedLiftLabel A L x) =
      (L.functor.obj x').fiber.val.map a := by
  let s₀ := trivialTorsorPointedFamily G
  have h1 := hL f
  have hmap := s₀.evaluation_map_eq hF x.base (L.hom f)
  have hθ := s₀.evaluation_θ_eq hF f.base (L.pt x') a
  have hrel : ∀ {u u' p r v v' w z : A.action.Grothendieck}
      (e₁ : u' = u) (k' : u' ⟶ p) (t : p ⟶ r) (kv : r ⟶ v') (e₂ : v' = v)
      (m₁ : v ⟶ w) (m₂ : u ⟶ w) (h₂ h₃ : w = z),
      (k' ≫ t ≫ kv) ≫ eqToHom e₂ ≫ m₁ ≫ eqToHom h₂ = eqToHom e₁ ≫ m₂ ≫ eqToHom h₃ →
      (eqToHom e₁.symm ≫ k') ≫ t ≫ (kv ≫ eqToHom e₂) ≫ m₁ = m₂ := by
    intro u u' p r v v' w z e₁ k' t kv e₂ m₁ m₂ h₂ h₃ h
    subst e₁ e₂ h₂
    simpa only [eqToHom_refl, Category.id_comp, Category.comp_id, Category.assoc] using h
  exact hrel _ _ _ _ _ _ _ _ _
    (((congrArg (fun u => ((i x').hom ≫ (actionSectionFunctor A hF).map f.op ≫ (i x).inv) ≫ u)
      hmap).symm.trans h1).trans hθ)

private theorem ev_comp_eq_of_eq {A : CoherentGroupPresheafAction (yonedaGrp.obj G) F}
    {w x y z : StackActionQuotientTotal G A}
    (a : w ⟶ x) (b : x ⟶ z) (c : w ⟶ y) (d : y ⟶ z)
    (heq : c ≫ d = a ≫ b)
    (l : SchemeActionLabels G ((torsorTotalSpace G).obj w.base))
    (he : (schemeActionLabelsMap G ((torsorTotalSpace G).map d.base)).obj
        ((schemeActionLabelsMap G ((torsorTotalSpace G).map c.base)).obj l) =
      (schemeActionLabelsMap G ((torsorTotalSpace G).map b.base)).obj
        ((schemeActionLabelsMap G ((torsorTotalSpace G).map a.base)).obj l)) :
    (Functor.Fiber.fiberInclusion.map a.fiber).app l ≫
        (Functor.Fiber.fiberInclusion.map b.fiber).app
          ((schemeActionLabelsMap G ((torsorTotalSpace G).map a.base)).obj l) =
      (Functor.Fiber.fiberInclusion.map c.fiber).app l ≫
        (Functor.Fiber.fiberInclusion.map d.fiber).app
          ((schemeActionLabelsMap G ((torsorTotalSpace G).map c.base)).obj l) ≫
        eqToHom (congrArg z.fiber.val.obj he) := by
  have h1 := quotientTotal_app_comp a b l
  have h2 := quotientTotal_app_comp c d l
  have h3_aux : ∀ {m₁ m₂ : w ⟶ z} (hm : m₁ = m₂),
      (Functor.Fiber.fiberInclusion.map m₁.fiber).app l ≫
        eqToHom (congrArg (fun m : w ⟶ z =>
          z.fiber.val.obj ((schemeActionLabelsMap G ((torsorTotalSpace G).map m.base)).obj l)) hm) =
      (Functor.Fiber.fiberInclusion.map m₂.fiber).app l := by
    rintro m₁ _ rfl
    exact Category.comp_id _
  have h3 := h3_aux heq
  rw [h2, h1] at h3
  have hcancel : ∀ {u v₁ v₂ v₃ v₄ : A.action.Grothendieck}
      (p : u ⟶ v₁) (q : u ⟶ v₂) (e₁ : v₁ = v₃) (e₂ : v₃ = v₄) (e₃ : v₂ = v₄) (e₄ : v₁ = v₂),
      (p ≫ eqToHom e₁) ≫ eqToHom e₂ = q ≫ eqToHom e₃ → q = p ≫ eqToHom e₄ := by
    intro u v₁ v₂ v₃ v₄ p q e₁ e₂ e₃ e₄ h
    subst e₁ e₂ e₃
    simpa only [eqToHom_refl, Category.comp_id] using h.symm
  have h4 := hcancel
    ((Functor.Fiber.fiberInclusion.map c.fiber).app l ≫
      (Functor.Fiber.fiberInclusion.map d.fiber).app
        ((schemeActionLabelsMap G ((torsorTotalSpace G).map c.base)).obj l))
    ((Functor.Fiber.fiberInclusion.map a.fiber).app l ≫
      (Functor.Fiber.fiberInclusion.map b.fiber).app
        ((schemeActionLabelsMap G ((torsorTotalSpace G).map a.base)).obj l))
    (congrArg z.fiber.val.obj (quotientTotal_push_comp c d l))
    _
    (congrArg z.fiber.val.obj (quotientTotal_push_comp a b l))
    (congrArg z.fiber.val.obj he)
    (by simpa only [Category.assoc] using h3)
  simpa only [Category.assoc] using h4

private theorem ev_nat_comp_eqToHom {A : CoherentGroupPresheafAction (yonedaGrp.obj G) F}
    {x y : StackActionQuotientTotal G A} (b : x ⟶ y)
    {l₁ l₂ : SchemeActionLabels G ((torsorTotalSpace G).obj x.base)} (a : l₁ ⟶ l₂)
    {k : SchemeActionLabels G ((torsorTotalSpace G).obj y.base)}
    (he : (schemeActionLabelsMap G ((torsorTotalSpace G).map b.base)).obj l₂ = k) :
    x.fiber.val.map a ≫
        ((Functor.Fiber.fiberInclusion.map b.fiber).app l₂ ≫ eqToHom (congrArg y.fiber.val.obj he)) =
      (Functor.Fiber.fiberInclusion.map b.fiber).app l₁ ≫
        y.fiber.val.map ((schemeActionLabelsMap G ((torsorTotalSpace G).map b.base)).map a ≫
          eqToHom he) := by
  rw [← Category.assoc, quotientTotal_app_naturality b a, Category.assoc,
    ← eqToHom_map y.fiber.val he, ← Functor.map_comp]

theorem nonempty_markedLift_label_hom
    [IsAffineHom G.X.hom] [Flat G.X.hom] [LocallyOfFinitePresentation G.X.hom]
    (A : CoherentGroupPresheafAction (yonedaGrp.obj G) F)
    (L : StrictLiftData (PointedTorsorFamily.Kd A)
      (Pseudofunctor.CoGrothendieck.forget F ⋙ trivialTorsorFunctor G))
    {x x' : F.CoGrothendieck} (f : x ⟶ x') :
    Nonempty (markedLiftLabel A L x' ⟶
      (schemeActionLabelsMap G ((torsorTotalSpace G).map (L.functor.map f).base)).obj
        (markedLiftLabel A L x)) := by
  let s₀ := trivialTorsorPointedFamily G
  let init' : Limits.IsInitial (markedLiftLabel A L x') :=
    letI : @IsFppfGTorsor S G.X ((trivialTorsorFunctor G).obj x'.base).base
        ((torsorTotalSpace G).obj ((trivialTorsorFunctor G).obj x'.base)).X _
        ((torsorTotalSpace G).obj ((trivialTorsorFunctor G).obj x'.base)).mod
        ((trivialTorsorFunctor G).obj x'.base).fiber.π :=
      ((trivialTorsorFunctor G).obj x'.base).fiber.isTorsor
    torsorSectionIsInitialLabelledPoint G
      ((torsorTotalSpace G).obj ((trivialTorsorFunctor G).obj x'.base))
      ((trivialTorsorFunctor G).obj x'.base).fiber.π (s₀.sec x'.base) (s₀.sec_π x'.base)
  exact ⟨init'.to _⟩

theorem quotientTotal_marked_comm
    {A : CoherentGroupPresheafAction (yonedaGrp.obj G) F}
    {lxObj lxObj' yx yx' : StackActionQuotientTotal G A}
    (Lf : lxObj ⟶ lxObj')
    (εx : yx ≅ lxObj) (εx' : yx' ≅ lxObj')
    (Fm : yx ⟶ yx') (hnat : Lf ≫ εx'.inv = εx.inv ≫ Fm)
    (l₀x : SchemeActionLabels G ((torsorTotalSpace G).obj lxObj.base))
    (l₀x' : SchemeActionLabels G ((torsorTotalSpace G).obj lxObj'.base))
    (a : l₀x' ⟶ (schemeActionLabelsMap G ((torsorTotalSpace G).map Lf.base)).obj l₀x)
    {ux ux' : A.action.Grothendieck}
    (mkx : lxObj.fiber.val.obj l₀x ≅ ux)
    (mkx' : lxObj'.fiber.val.obj l₀x' ≅ ux')
    (Tf : ux' ⟶ ux)
    (hrel : mkx'.hom ≫ Tf ≫ mkx.inv ≫
      (Functor.Fiber.fiberInclusion.map Lf.fiber).app l₀x = lxObj'.fiber.val.map a)
    [IsIso ((Functor.Fiber.fiberInclusion.map εx'.inv.fiber).app l₀x')] :
    let lx := (schemeActionLabelsMap G ((torsorTotalSpace G).map εx.inv.base)).obj l₀x
    let lx' := (schemeActionLabelsMap G ((torsorTotalSpace G).map εx'.inv.base)).obj l₀x'
    ∃ a' : lx' ⟶ (schemeActionLabelsMap G ((torsorTotalSpace G).map Fm.base)).obj lx,
      inv ((Functor.Fiber.fiberInclusion.map εx'.inv.fiber).app l₀x') ≫
          mkx'.hom ≫ Tf ≫ mkx.inv ≫
          (Functor.Fiber.fiberInclusion.map εx.inv.fiber).app l₀x ≫
          (Functor.Fiber.fiberInclusion.map Fm.fiber).app lx =
        yx'.fiber.val.map a' := by
  intro lx lx'
  have he : (schemeActionLabelsMap G ((torsorTotalSpace G).map εx'.inv.base)).obj
        ((schemeActionLabelsMap G ((torsorTotalSpace G).map Lf.base)).obj l₀x) =
      (schemeActionLabelsMap G ((torsorTotalSpace G).map Fm.base)).obj lx :=
    (quotientTotal_push_comp Lf εx'.inv l₀x).trans
      ((congrArg (fun u : lxObj ⟶ yx' =>
          (schemeActionLabelsMap G ((torsorTotalSpace G).map u.base)).obj l₀x) hnat).trans
        (quotientTotal_push_comp εx.inv Fm l₀x).symm)
  let a' : lx' ⟶ (schemeActionLabelsMap G ((torsorTotalSpace G).map Fm.base)).obj lx :=
    (schemeActionLabelsMap G ((torsorTotalSpace G).map εx'.inv.base)).map a ≫ eqToHom he
  refine ⟨a', ?_⟩
  exact comm_chase_six
    ((Functor.Fiber.fiberInclusion.map εx'.inv.fiber).app l₀x')
    mkx'.hom Tf mkx.inv
    ((Functor.Fiber.fiberInclusion.map εx.inv.fiber).app l₀x)
    ((Functor.Fiber.fiberInclusion.map Fm.fiber).app lx)
    ((Functor.Fiber.fiberInclusion.map Lf.fiber).app l₀x)
    ((Functor.Fiber.fiberInclusion.map εx'.inv.fiber).app
      ((schemeActionLabelsMap G ((torsorTotalSpace G).map Lf.base)).obj l₀x) ≫
      eqToHom (congrArg yx'.fiber.val.obj he))
    (lxObj'.fiber.val.map a) (yx'.fiber.val.map a')
    (ev_comp_eq_of_eq εx.inv Fm Lf εx'.inv hnat l₀x he)
    hrel
    (ev_nat_comp_eqToHom εx'.inv a he)

/-- Packages a marked strict unit lift `L` as a functor `Φ : F.CoGrothendieck ⥤ StackActionQuotientTotal G A`
equal to `L.functor` together with its base projection, marked labels, and evaluation naturality,
so callers can invoke `exists_unitLift_iso_of_grothChi` on a free functor `Φ` without unfolding `L.functor`. -/
theorem exists_markedLift_data
    [IsAffineHom G.X.hom] [Flat G.X.hom] [LocallyOfFinitePresentation G.X.hom]
    (A : CoherentGroupPresheafAction (yonedaGrp.obj G) F)
    (hF : ∀ U : (Over S)ᵒᵖ, IsGroupoid (F.obj ⟨U⟩))
    (L : StrictLiftData (PointedTorsorFamily.Kd A)
      (Pseudofunctor.CoGrothendieck.forget F ⋙ trivialTorsorFunctor G))
    (i : ∀ z : F.CoGrothendieck,
      (((trivialTorsorPointedFamily G).evaluation A hF).ev z.base).obj (L.pt z) ≅
        (actionSectionFunctor A hF).obj (op z))
    (hi : ∀ z, (Pseudofunctor.Grothendieck.forget A.action).IsHomLift
      (𝟙 ((yonedaGrp.obj G).singleObjSection.toFunctor.obj (op z.base))) (i z).hom)
    (hL : ∀ {z z' : F.CoGrothendieck} (h : z ⟶ z'),
      ((i z').hom ≫ (actionSectionFunctor A hF).map h.op ≫ (i z).inv) ≫
        (((trivialTorsorPointedFamily G).evaluation A hF).ev z.base).map (L.hom h) =
          ((trivialTorsorPointedFamily G).evaluation A hF).θ h.base (L.pt z')) :
    ∃ (Φ : F.CoGrothendieck ⥤ StackActionQuotientTotal G A),
      Φ = L.functor ∧
      (∀ z, (stackActionQuotientProjection G A).obj (Φ.obj z) = z.base) ∧
      ∃ (l₀ : ∀ z, SchemeActionLabels G ((torsorTotalSpace G).obj (Φ.obj z).base)),
        (∀ z {y : StackActionQuotientTotal G A} (ε : y ≅ Φ.obj z) {U : Over S}
          (b : y.base.base = U),
          let l := (schemeActionLabelsMap G ((torsorTotalSpace G).map ε.inv.base)).obj (l₀ z)
          HEq ((l.fiber.down.as ≫ y.base.fiber.π ≫ eqToHom b).op)
            ((ε.inv.base.base ≫ eqToHom b).op)) ∧
        ∃ (mk : ∀ z, (Φ.obj z).fiber.val.obj (l₀ z) ≅ (actionSectionFunctor A hF).obj (op z)),
          (∀ z, ∃ h, (mk z).hom.base = eqToHom h) ∧
          (∀ {x x' : F.CoGrothendieck} (f : x ⟶ x'),
            ∃ a : l₀ x' ⟶ (schemeActionLabelsMap G ((torsorTotalSpace G).map (Φ.map f).base)).obj
                (l₀ x),
              (mk x').hom ≫ (actionSectionFunctor A hF).map f.op ≫ (mk x).inv ≫
                (Functor.Fiber.fiberInclusion.map (Φ.map f).fiber).app (l₀ x) =
              (Φ.obj x').fiber.val.map a) :=
  ⟨L.functor, rfl, markedLift_proj_obj A L, markedLiftLabel A L,
    fun z _ ε _ b => markedLiftLabel_push_π_op A L z ε b,
    markedLiftIso A hF L i, markedLiftIso_base A hF L i hi,
    fun {x x'} f => by
      obtain ⟨a0⟩ := nonempty_markedLift_label_hom A L f
      exact ⟨a0, markedLift_eval_rel A hF L i hL f a0⟩⟩

end HodgeAtoms.Stack
