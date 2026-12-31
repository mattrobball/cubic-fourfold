module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.trivial_action_quotient_cocone_trans
public import HodgeAtoms.Nodes.«def».stack_layer.action_section_functor
public import HodgeAtoms.Nodes.«def».stack_layer.trivial_action_translations
public import HodgeAtoms.Nodes.«def».stack_layer.action_section_functor.forget_labels.api
import HodgeAtoms.Nodes.«def».stack_layer.trivial_torsor_functor.hom_of_section.api
import HodgeAtoms.Nodes.Concepts.torsor_label_projection_fully_faithful
import HodgeAtoms.Nodes.Concepts.torsor_section_is_initial_labelled_point

/-! # Evaluation arrows out of marked trivial torsors

Constructs `markedEvalArrow` from a marked trivial torsor into an arbitrary object `y` of
`TotalMaps` for each labelled point `l` of `y`, together with its base map, unit-section image,
`SendsUnit` characterization, and the marked-section conjugation identity `marked_section_conj_eq`. -/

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
local notation "Torsors" =>
  (Pseudofunctor.CoGrothendieck (quotientSlice G.X (Over.mk (𝟙 S))))

set_option quotPrecheck false in
local notation "unit" U:max =>
  (unitLabel (G := G) (Q := (torsorTotalSpace G).obj ((trivialTorsorFunctor G).obj U))
    ((trivialTorsorPointedFamily G).sec U))

omit [IsAffineHom G.X.hom] [Flat G.X.hom] [LocallyOfFinitePresentation G.X.hom] in
private theorem groth_eqToHom_base_marked {C : Type*} [Category* C]
    {P : LocallyDiscrete C ⥤ᵖ Cat.{u, u + 1}}
    {a b : Pseudofunctor.Grothendieck P} (h : a = b) :
    (eqToHom h).base = eqToHom (congrArg Pseudofunctor.Grothendieck.base h) := by
  subst h
  rfl

omit [IsAffineHom G.X.hom] [Flat G.X.hom] [LocallyOfFinitePresentation G.X.hom] in
private theorem pointValues_map_base_marked {x : Torsors}
    (w : (trivialMapsDiagram G F (torsorTotalSpace G)).obj (op x))
    {l m : SchemeActionLabels G ((torsorTotalSpace G).obj x)} (a : l ⟶ m) :
    ((trivialPointValues G F (torsorTotalSpace G) w).map a).base =
      eqToHom (trivialPointValues_base w l) ≫ a.base.base ≫
        eqToHom (trivialPointValues_base w m).symm := by
  have h := Functor.congr_hom (show CoherentEquivariantMaps G
    (trivialCoherentAction (yonedaGrp.obj G) F) ((torsorTotalSpace G).obj x) from w).property a
  have h' := congrArg (fun u => (Grothendieck.forget (deloopedPresheaf (yonedaGrp.obj G))).map u) h
  rw [Functor.map_comp, Functor.map_comp, eqToHom_map, eqToHom_map] at h'
  exact h'

/-- Existence of the evaluation arrow out of a marked trivial torsor into `y` for a labelled
point `l` of `y`. -/
private theorem exists_markedEvalArrow
    (hF : ∀ V : (Over S)ᵒᵖ, IsGroupoid (F.obj ⟨V⟩))
    (N : StrictLiftData (trivialMapsDiagram G F (torsorTotalSpace G))
      (Pseudofunctor.CoGrothendieck.forget F ⋙ trivialTorsorFunctor G))
    (mk : ∀ z : F.CoGrothendieck,
      (Functor.Fiber.fiberInclusion.obj (markedPt G N z.base z.fiber)).obj (unit z.base) ≅
        (actionSectionFunctor (trivialCoherentAction (yonedaGrp.obj G) F) hF).obj (op z))
    (hvert : ∀ z, ∃ h, (mk z).hom.base = eqToHom h)
    (y : TotalMaps) (l : SchemeActionLabels G ((torsorTotalSpace G).obj y.base)) :
    let KF := grothendieckPrecomp (Grothendieck.forget (deloopedPresheaf (yonedaGrp.obj G))) F
    let w := y.fiber.val.obj l
    let V : Over S := w.base.base.unop
    let x : F.obj ⟨op V⟩ := w.fiber
    let hV : V = l.base.base.unop :=
      congrArg (fun a => a.base.unop) (Functor.congr_obj y.fiber.property l)
    let hb : ((trivialTorsorFunctor G).obj V).base = V :=
      Functor.congr_obj (trivialTorsorFunctor_forget G) V
    let hA := (actionSectionFunctor_trivial_forgetLabels (yonedaGrp.obj G) F hF).choose
    let τ : (trivialPointValues G F (torsorTotalSpace G)
          (d := (trivialTorsorFunctor G).obj V) (markedPt G N V x)).obj (unit V) ⟶
        (trivialPointValues G F (torsorTotalSpace G) y.fiber).obj l :=
      KF.map (mk ⟨V, x⟩).hom ≫ eqToHom (hA ⟨V, x⟩)
    ∃ α : (⟨(trivialTorsorFunctor G).obj V, markedPt G N V x⟩ : TotalMaps) ⟶ y,
      α.base.base = eqToHom hb ≫ eqToHom hV ≫ l.fiber.down.as ≫ y.base.fiber.π ∧
      (trivialTorsorPointedFamily G).sec V ≫ ((torsorTotalSpace G).map α.base).hom =
        eqToHom hb ≫ eqToHom hV ≫ l.fiber.down.as ∧
      SendsUnit α l (eqToHom hb ≫ eqToHom hV) τ := by
  intro KF w V x hV hb hA τ
  let s : V ⟶ ((torsorTotalSpace G).obj y.base).X := eqToHom hV ≫ l.fiber.down.as
  obtain ⟨g, ⟨hg_base, hg_sec⟩, -⟩ :=
    trivialTorsorFunctor_existsUnique_hom G y.base (s ≫ y.base.fiber.π) s rfl hb
  let Q := (torsorTotalSpace G).obj y.base
  let π := y.base.fiber.π
  let _ : @IsFppfGTorsor S G.X y.base.base Q.X _ Q.mod π := y.base.fiber.isTorsor
  let ff := torsorLabelProjectionFullyFaithful G Q π
  have htri : (eqToHom hb ≫ eqToHom hV) ≫ (l.fiber.down.as ≫ π) =
      ((trivialTorsorPointedFamily G).sec V ≫ ((torsorTotalSpace G).map g).hom) ≫ π := by
    rw [hg_sec]
    simp only [s, Category.assoc]
  let mor : (actionLabelInvariantProjection G Q π
        (IsFppfGTorsor.actOver (G := G.X) (π := π))).obj l ⟶
      (actionLabelInvariantProjection G Q π
        (IsFppfGTorsor.actOver (G := G.X) (π := π))).obj (imageLabel g (unit V)) :=
    Quiver.Hom.op (Over.homMk (eqToHom hb ≫ eqToHom hV) htri :
      Over.mk (((trivialTorsorPointedFamily G).sec V ≫ ((torsorTotalSpace G).map g).hom) ≫ π) ⟶
        Over.mk (l.fiber.down.as ≫ π))
  let ε : l ⟶ imageLabel g (unit V) := ff.preimage mor
  have hε_base : ε.base.base = (eqToHom hb ≫ eqToHom hV).op :=
    congrArg (fun v => Quiver.Hom.op (Over.Hom.left (Quiver.Hom.unop v))) (ff.map_preimage mor)
  have hbase_eq : ((trivialPointValues G F (torsorTotalSpace G)
        (d := (trivialTorsorFunctor G).obj V) (markedPt G N V x)).obj (unit V)).base =
      ((trivialPointValues G F (torsorTotalSpace G) y.fiber).obj (imageLabel g (unit V))).base :=
    (trivialPointValues_base (G := G) (F := F) (T := torsorTotalSpace G)
        (d := (trivialTorsorFunctor G).obj V) (markedPt G N V x) (unit V)).trans
      (trivialPointValues_base (G := G) (F := F) (T := torsorTotalSpace G) y.fiber
        (imageLabel g (unit V))).symm
  have hc : (τ ≫ (trivialPointValues G F (torsorTotalSpace G) y.fiber).map ε).base =
      eqToHom hbase_eq := by
    obtain ⟨hmk_b, hmk_eq⟩ := hvert ⟨V, x⟩
    have h1 : (KF.map (mk ⟨V, x⟩).hom).base =
        eqToHom (congrArg Grothendieck.base hmk_b) := by
      have := congrArg (Grothendieck.forget (deloopedPresheaf (yonedaGrp.obj G))).map hmk_eq
      rw [eqToHom_map] at this
      exact this
    have h2 : (eqToHom (hA ⟨V, x⟩)).base =
        eqToHom (congrArg Pseudofunctor.Grothendieck.base (hA ⟨V, x⟩)) :=
      groth_eqToHom_base_marked (hA ⟨V, x⟩)
    have h3 : ((trivialPointValues G F (torsorTotalSpace G) y.fiber).map ε).base =
        eqToHom (trivialPointValues_base y.fiber l) ≫ (eqToHom hb ≫ eqToHom hV).op ≫
          eqToHom (trivialPointValues_base y.fiber (imageLabel g (unit V))).symm := by
      rw [pointValues_map_base_marked, hε_base]
    have h4 : (eqToHom hb ≫ eqToHom hV).op =
        eqToHom (congrArg Opposite.op (hb.trans hV)).symm := by
      rw [eqToHom_trans, eqToHom_op]
    change (KF.map (mk ⟨V, x⟩).hom).base ≫ (eqToHom (hA ⟨V, x⟩)).base ≫
        ((trivialPointValues G F (torsorTotalSpace G) y.fiber).map ε).base = eqToHom hbase_eq
    rw [h1, h2, h3, h4]
    simp only [eqToHom_trans]
  obtain ⟨α, hαg, hSU⟩ := SendsUnit.exists (G := G) (F := F) hF (markedPt G N V x) y g ε
    (eqToHom hb ≫ eqToHom hV) hε_base τ hbase_eq hc
  refine ⟨α, ?_, ?_, hSU⟩
  · rw [hαg, hg_base, Category.assoc]
  · rw [hαg, hg_sec]

/-- Chosen evaluation arrow out of a marked trivial torsor into `y` for a labelled point `l`. -/
def markedEvalArrow
    (hF : ∀ V : (Over S)ᵒᵖ, IsGroupoid (F.obj ⟨V⟩))
    (N : StrictLiftData (trivialMapsDiagram G F (torsorTotalSpace G))
      (Pseudofunctor.CoGrothendieck.forget F ⋙ trivialTorsorFunctor G))
    (mk : ∀ z : F.CoGrothendieck,
      (Functor.Fiber.fiberInclusion.obj (markedPt G N z.base z.fiber)).obj (unit z.base) ≅
        (actionSectionFunctor (trivialCoherentAction (yonedaGrp.obj G) F) hF).obj (op z))
    (hvert : ∀ z, ∃ h, (mk z).hom.base = eqToHom h)
    (y : TotalMaps) (l : SchemeActionLabels G ((torsorTotalSpace G).obj y.base)) :
    (⟨(trivialTorsorFunctor G).obj (y.fiber.val.obj l).base.base.unop,
      markedPt G N (y.fiber.val.obj l).base.base.unop (y.fiber.val.obj l).fiber⟩ : TotalMaps) ⟶ y :=
  (exists_markedEvalArrow G hF N mk hvert y l).choose

/-- Base morphism of `markedEvalArrow`. -/
theorem markedEvalArrow_base
    (hF : ∀ V : (Over S)ᵒᵖ, IsGroupoid (F.obj ⟨V⟩))
    (N : StrictLiftData (trivialMapsDiagram G F (torsorTotalSpace G))
      (Pseudofunctor.CoGrothendieck.forget F ⋙ trivialTorsorFunctor G))
    (mk : ∀ z : F.CoGrothendieck,
      (Functor.Fiber.fiberInclusion.obj (markedPt G N z.base z.fiber)).obj (unit z.base) ≅
        (actionSectionFunctor (trivialCoherentAction (yonedaGrp.obj G) F) hF).obj (op z))
    (hvert : ∀ z, ∃ h, (mk z).hom.base = eqToHom h)
    (y : TotalMaps) (l : SchemeActionLabels G ((torsorTotalSpace G).obj y.base)) :
    let V : Over S := (y.fiber.val.obj l).base.base.unop
    let hV : V = l.base.base.unop :=
      congrArg (fun a => a.base.unop) (Functor.congr_obj y.fiber.property l)
    let hb : ((trivialTorsorFunctor G).obj V).base = V :=
      Functor.congr_obj (trivialTorsorFunctor_forget G) V
    (markedEvalArrow G hF N mk hvert y l).base.base =
      eqToHom hb ≫ eqToHom hV ≫ l.fiber.down.as ≫ y.base.fiber.π :=
  (exists_markedEvalArrow G hF N mk hvert y l).choose_spec.1

/-- Section image of `markedEvalArrow`. -/
theorem markedEvalArrow_sec
    (hF : ∀ V : (Over S)ᵒᵖ, IsGroupoid (F.obj ⟨V⟩))
    (N : StrictLiftData (trivialMapsDiagram G F (torsorTotalSpace G))
      (Pseudofunctor.CoGrothendieck.forget F ⋙ trivialTorsorFunctor G))
    (mk : ∀ z : F.CoGrothendieck,
      (Functor.Fiber.fiberInclusion.obj (markedPt G N z.base z.fiber)).obj (unit z.base) ≅
        (actionSectionFunctor (trivialCoherentAction (yonedaGrp.obj G) F) hF).obj (op z))
    (hvert : ∀ z, ∃ h, (mk z).hom.base = eqToHom h)
    (y : TotalMaps) (l : SchemeActionLabels G ((torsorTotalSpace G).obj y.base)) :
    let V : Over S := (y.fiber.val.obj l).base.base.unop
    let hV : V = l.base.base.unop :=
      congrArg (fun a => a.base.unop) (Functor.congr_obj y.fiber.property l)
    let hb : ((trivialTorsorFunctor G).obj V).base = V :=
      Functor.congr_obj (trivialTorsorFunctor_forget G) V
    (trivialTorsorPointedFamily G).sec V ≫
        ((torsorTotalSpace G).map (markedEvalArrow G hF N mk hvert y l).base).hom =
      eqToHom hb ≫ eqToHom hV ≫ l.fiber.down.as :=
  (exists_markedEvalArrow G hF N mk hvert y l).choose_spec.2.1

/-- `SendsUnit` characterization of `markedEvalArrow`. -/
theorem markedEvalArrow_sendsUnit
    (hF : ∀ V : (Over S)ᵒᵖ, IsGroupoid (F.obj ⟨V⟩))
    (N : StrictLiftData (trivialMapsDiagram G F (torsorTotalSpace G))
      (Pseudofunctor.CoGrothendieck.forget F ⋙ trivialTorsorFunctor G))
    (mk : ∀ z : F.CoGrothendieck,
      (Functor.Fiber.fiberInclusion.obj (markedPt G N z.base z.fiber)).obj (unit z.base) ≅
        (actionSectionFunctor (trivialCoherentAction (yonedaGrp.obj G) F) hF).obj (op z))
    (hvert : ∀ z, ∃ h, (mk z).hom.base = eqToHom h)
    (y : TotalMaps) (l : SchemeActionLabels G ((torsorTotalSpace G).obj y.base)) :
    let KF := grothendieckPrecomp (Grothendieck.forget (deloopedPresheaf (yonedaGrp.obj G))) F
    let w := y.fiber.val.obj l
    let V : Over S := w.base.base.unop
    let x : F.obj ⟨op V⟩ := w.fiber
    let hV : V = l.base.base.unop :=
      congrArg (fun a => a.base.unop) (Functor.congr_obj y.fiber.property l)
    let hb : ((trivialTorsorFunctor G).obj V).base = V :=
      Functor.congr_obj (trivialTorsorFunctor_forget G) V
    let hA := (actionSectionFunctor_trivial_forgetLabels (yonedaGrp.obj G) F hF).choose
    SendsUnit (markedEvalArrow G hF N mk hvert y l) l (eqToHom hb ≫ eqToHom hV)
      (KF.map (mk ⟨V, x⟩).hom ≫ eqToHom (hA ⟨V, x⟩)) :=
  (exists_markedEvalArrow G hF N mk hvert y l).choose_spec.2.2

omit [IsAffineHom G.X.hom] in
/-- Key identity relating the marked-section comparison arrow to `KF.map φ` for any morphism
`φ : w₁ ⟶ w₂` in `A.action.Grothendieck`. -/
theorem marked_section_conj_eq
    (hF : ∀ V : (Over S)ᵒᵖ, IsGroupoid (F.obj ⟨V⟩))
    (N : StrictLiftData (trivialMapsDiagram G F (torsorTotalSpace G))
      (Pseudofunctor.CoGrothendieck.forget F ⋙ trivialTorsorFunctor G))
    (mk : ∀ z : F.CoGrothendieck,
      (Functor.Fiber.fiberInclusion.obj (markedPt G N z.base z.fiber)).obj (unit z.base) ≅
        (actionSectionFunctor (trivialCoherentAction (yonedaGrp.obj G) F) hF).obj (op z))
    {w₁ w₂ : (trivialCoherentAction (yonedaGrp.obj G) F).action.Grothendieck}
    (φ : w₁ ⟶ w₂) :
    letI (U : (Over S)ᵒᵖ) : IsGroupoid (F.obj ⟨U⟩) := hF U
    let KF := grothendieckPrecomp (Grothendieck.forget (deloopedPresheaf (yonedaGrp.obj G))) F
    let T := actionSectionFunctor (trivialCoherentAction (yonedaGrp.obj G) F) hF
    let hA := (actionSectionFunctor_trivial_forgetLabels (yonedaGrp.obj G) F hF).choose
    let z₁ : F.CoGrothendieck := ⟨w₁.base.base.unop, w₁.fiber⟩
    let z₂ : F.CoGrothendieck := ⟨w₂.base.base.unop, w₂.fiber⟩
    let k : z₂ ⟶ z₁ := ⟨φ.base.base.unop, CategoryTheory.inv φ.fiber⟩
    (KF.map (mk z₁).hom ≫ KF.map (T.map k.op) ≫ KF.map (mk z₂).inv) ≫
        (KF.map (mk z₂).hom ≫ eqToHom (hA z₂)) =
      (KF.map (mk z₁).hom ≫ eqToHom (hA z₁)) ≫ KF.map φ := by
  have : IsGroupoid ((trivialCoherentAction (yonedaGrp.obj G) F).action.obj ⟨w₂.base⟩) :=
    hF w₂.base.base
  intro KF T hA z₁ z₂ k
  have hA_map := (actionSectionFunctor_trivial_forgetLabels (yonedaGrp.obj G) F hF).choose_spec k
  have hstep : eqToHom (hA z₁).symm ≫ KF.map (T.map k.op) ≫ eqToHom (hA z₂) = KF.map φ := by
    refine hA_map.trans ?_
    refine Pseudofunctor.Grothendieck.Hom.ext _ _ rfl ?_
    simp only [eqToHom_refl, Category.id_comp]
    change CategoryTheory.inv (CategoryTheory.inv φ.fiber) = φ.fiber
    exact IsIso.inv_inv
  rw [Category.assoc, Category.assoc, ← Category.assoc (KF.map (mk z₂).inv), ← KF.map_comp,
    Iso.inv_hom_id, KF.map_id, Category.id_comp]
  have hstep' : KF.map (T.map k.op) ≫ eqToHom (hA z₂) = eqToHom (hA z₁) ≫ KF.map φ := by
    rw [← hstep, ← Category.assoc, eqToHom_trans, eqToHom_refl, Category.id_comp]
  rw [hstep', ← Category.assoc]

end HodgeAtoms.Stack
