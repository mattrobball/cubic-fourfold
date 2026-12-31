module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_total_public.stackActionQuotientProjection
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_total_public.torsorTotalSpace
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_postcomp_public.stackActionQuotientTotalMap
public import Mathlib.CategoryTheory.FiberedCategory.Grothendieck
import HodgeAtoms.Nodes.«def».stack_layer.pointed_torsor_family_evaluation
import HodgeAtoms.Nodes.«def».stack_layer.section_evaluation_cartesian
import HodgeAtoms.Nodes.«def».stack_layer.strict_cogrothendieck_lift.api
import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_unit_natural
import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_postcomp_public.coherentEquivariantMapsFunctorMap.api
import HodgeAtoms.Nodes.«def».stack_layer.equivariant_unit_functor
import HodgeAtoms.Nodes.«def».stack_layer.trivial_torsor_functor
import HodgeAtoms.Nodes.«def».stack_layer.action_section_functor
import HodgeAtoms.Nodes.«def».stack_layer.grothendieck_vertical_fill
import HodgeAtoms.Nodes.«def».stack_layer.grothendieck_cancel
import HodgeAtoms.Nodes.Concepts.coherent_equivariant_map_fibre_groupoid
import HodgeAtoms.Nodes.Concepts.pointed_torsor_equivariant_object_reconstruction
import HodgeAtoms.Nodes.Concepts.fppf_torsor_section_trivialization
import HodgeAtoms.Nodes.Concepts.torsor_section_is_initial_labelled_point
import HodgeAtoms.Nodes.Concepts.ulift_discrete_hom_subsingleton

/-! # Charts of an action quotient by marked trivial torsors

The group-labelled total category of a coherent action maps fully faithfully to the total category
of its quotient: a labelled point goes to a torsor with a chosen section together with the
equivariant map through the point, and a group label acts by translating the section. -/

public noncomputable section

open CategoryTheory Opposite AlgebraicGeometry Limits MonoidalCategory CartesianMonoidalCategory
open scoped Bicategory MonObj Pseudofunctor.StrongTrans

set_option backward.isDefEq.respectTransparency false

namespace HodgeAtoms.Stack

universe u v₁ u₁ v₂ u₂

variable {S : Scheme.{u}} (G : Grp (Over S))

local notation "TorsorTotal" =>
  Pseudofunctor.CoGrothendieck (quotientSlice G.X (Over.mk (𝟙 S)))
local notation "Label" => Grothendieck (deloopedPresheaf (yonedaGrp.obj G))

/-- A section of the target torsor lifts along an arrow of torsors. -/
theorem torsor_exists_section {x y : TorsorTotal} (φ : x ⟶ y)
    (s : y.base ⟶ ((torsorTotalSpace G).obj y).X) (hs : s ≫ y.fiber.π = 𝟙 _) :
    ∃ t : x.base ⟶ ((torsorTotalSpace G).obj x).X, t ≫ x.fiber.π = 𝟙 _ := by
  let m : QuotientStackHom x.fiber (QuotientStack.pullbackObj φ.base y.fiber) := φ.fiber
  have := m.isIso
  let s' : y.base ⟶ y.fiber.E := s
  have hs' : (φ.base ≫ s') ≫ y.fiber.π = 𝟙 x.base ≫ φ.base := by
    rw [Category.assoc, show s' ≫ y.fiber.π = 𝟙 _ from hs, Category.comp_id, Category.id_comp]
  let t : x.base ⟶ pullback y.fiber.π φ.base := pullback.lift (φ.base ≫ s') (𝟙 _) hs'
  refine ⟨t ≫ inv m.u, ?_⟩
  have e : inv m.u ≫ x.fiber.π = pullback.snd y.fiber.π φ.base :=
    (IsIso.inv_comp_eq m.u).2 m.overT.symm
  change (t ≫ inv m.u) ≫ x.fiber.π = 𝟙 _
  rw [Category.assoc, e]
  exact pullback.lift_snd _ _ _

/-- An arrow out of a torsor with a section is determined by its base and the image of the
section. -/
private theorem torsor_hom_ext_of_section {x y : TorsorTotal}
    (s : x.base ⟶ ((torsorTotalSpace G).obj x).X) (hs : s ≫ x.fiber.π = 𝟙 _) (φ ψ : x ⟶ y)
    (hb : φ.base = ψ.base)
    (h : s ≫ ((torsorTotalSpace G).map φ).hom = s ≫ ((torsorTotalSpace G).map ψ).hom) :
    φ = ψ := by
  apply torsorTotal_hom_ext G φ ψ hb
  let q : QuotientStackObj G.X (Over.mk (𝟙 S)) x.base := x.fiber
  have := q.isTorsor
  let _ : ModObj G.X q.E := q.act
  let s' : x.base ⟶ q.E := s
  let e := fppfTorsorSectionTrivializationIso (G := G.X) q.π s' hs
  have key : ∀ χ : x ⟶ y, (e.hom : G.X ⊗ x.base ⟶ q.E) ≫
      ((torsorTotalSpace G).map χ).hom =
      (fst G.X x.base : G.X ⊗ x.base ⟶ G.X) •
        (snd G.X x.base ≫ s ≫ ((torsorTotalSpace G).map χ).hom) := by
    intro χ
    have he : e.hom = (fst G.X x.base : G.X ⊗ x.base ⟶ G.X) • (snd G.X x.base ≫ s') := by
      rw [show e.hom = G.X ◁ s' ≫ γ[G.X, q.E] from
        fppfTorsorSectionTrivializationIso_hom _ _ _]
      change _ = lift (fst G.X x.base) (snd G.X x.base ≫ s') ≫ γ[G.X, q.E]
      congr 1
    have := ((torsorTotalSpace G).map χ).isModHom
    rw [he]
    exact (IsModHom.map_smul ((torsorTotalSpace G).map χ).hom
      (fst G.X x.base : G.X ⊗ x.base ⟶ G.X) (snd G.X x.base ≫ s')).trans
        (congrArg _ (Category.assoc _ _ _))
  apply (cancel_epi e.hom).1
  refine (key φ).trans (Eq.trans ?_ (key ψ).symm)
  rw [h]

/-- Arrows out of a torsor with a section take the section to any given point over the base
arrow. -/
private theorem torsor_exists_hom_of_section {x y : TorsorTotal}
    (s : x.base ⟶ ((torsorTotalSpace G).obj x).X) (hs : s ≫ x.fiber.π = 𝟙 _)
    (h : x.base ⟶ y.base) (t : x.base ⟶ ((torsorTotalSpace G).obj y).X)
    (ht : t ≫ y.fiber.π = h) :
    ∃ φ : x ⟶ y, φ.base = h ∧ s ≫ ((torsorTotalSpace G).map φ).hom = t := by
  let R : QuotientStackObj G.X (Over.mk (𝟙 S)) x.base := QuotientStack.pullbackObj h y.fiber
  let t' : x.base ⟶ y.fiber.E := t
  have ht' : t' ≫ y.fiber.π = 𝟙 x.base ≫ h := ht.trans (Category.id_comp h).symm
  let r : x.base ⟶ R.E := pullback.lift t' (𝟙 _) ht'
  have hr : r ≫ R.π = 𝟙 _ := pullback.lift_snd _ _ _
  let q : QuotientStackObj G.X (Over.mk (𝟙 S)) x.base := x.fiber
  have := q.isTorsor
  have := R.isTorsor
  let _ : ModObj G.X q.E := q.act
  let _ : ModObj G.X R.E := R.act
  let _ : ModObj G.X (G.X ⊗ x.base) := TauCeti.freeModObj G.X x.base
  let s' : x.base ⟶ q.E := s
  let e := fppfTorsorSectionTrivializationIso (G := G.X) q.π s' hs
  let e' := fppfTorsorSectionTrivializationIso (G := G.X) R.π r hr
  have he : IsModHom G.X e.hom := fppfTorsorSectionTrivializationIso_isModHom _ _ _
  have he' : IsModHom G.X e'.hom := fppfTorsorSectionTrivializationIso_isModHom _ _ _
  have hinv : IsModHom G.X e.inv := inferInstance
  let m : QuotientStackHom q R :=
    { u := e.inv ≫ e'.hom
      overT := by
        rw [Category.assoc, show e'.hom ≫ R.π = snd _ _ from
          fppfTorsorSectionTrivializationIso_hom_over _ _ _, Iso.inv_comp_eq]
        exact (fppfTorsorSectionTrivializationIso_hom_over _ _ _).symm
      isIso := inferInstance
      equivariant := inferInstance
      commutes := Over.mkIdTerminal.hom_ext _ _ }
  refine ⟨⟨h, m⟩, rfl, ?_⟩
  change s' ≫ (e.inv ≫ e'.hom) ≫ pullback.fst y.fiber.π h = t'
  have unit : ∀ {Q : Over S} [ModObj G.X Q] {B : Over S} (π : Q ⟶ B)
      [IsFppfGTorsor (G := G.X) π] (a : B ⟶ Q) (ha : a ≫ π = 𝟙 B),
      lift (toUnit B ≫ η[G.X]) (𝟙 B) ≫ (fppfTorsorSectionTrivializationIso π a ha).hom = a := by
    intro Q _ B π _ a ha
    rw [fppfTorsorSectionTrivializationIso_hom, ← Category.assoc, lift_whiskerLeft,
      Category.id_comp]
    change (toUnit B ≫ η[G.X]) • a = a
    rw [← Hom.one_def, one_smul]
  have h1 : s' ≫ e.inv = lift (toUnit x.base ≫ η[G.X]) (𝟙 _) := by
    rw [Iso.comp_inv_eq]
    exact (unit q.π s' hs).symm
  rw [Category.assoc, ← Category.assoc s', h1, ← Category.assoc,
    show lift (toUnit x.base ≫ η[G.X]) (𝟙 _) ≫ e'.hom = r from unit R.π r hr]
  exact pullback.lift_fst _ _ _

variable [IsAffineHom G.X.hom] [Flat G.X.hom] [LocallyOfFinitePresentation G.X.hom]

omit [IsAffineHom G.X.hom] in
/-- Every scheme over `S` carries a torsor with a section. -/
private theorem exists_pointed_torsor (U : Over S) :
    ∃ (Q : QuotientStackObj G.X (Over.mk (𝟙 S)) U) (s : U ⟶ Q.E), s ≫ Q.π = 𝟙 U := by
  have key : ∀ x : TorsorTotal, x.base = U →
      (∃ s : x.base ⟶ ((torsorTotalSpace G).obj x).X, s ≫ x.fiber.π = 𝟙 _) →
      ∃ (Q : QuotientStackObj G.X (Over.mk (𝟙 S)) U) (s : U ⟶ Q.E), s ≫ Q.π = 𝟙 U := by
    rintro ⟨B, Q⟩ rfl ⟨s, hs⟩
    exact ⟨Q, s, hs⟩
  exact key _ (Functor.congr_obj (trivialTorsorFunctor_forget G) U)
    ⟨(trivialTorsorPointedFamily G).sec U, (trivialTorsorPointedFamily G).sec_π U⟩

/-- The trivial torsor over `U`, with its base written as `U`. -/
private def markedTorsor (U : Over S) : TorsorTotal := by
  have h : ((trivialTorsorFunctor G).obj U).base = U :=
    Functor.congr_obj (trivialTorsorFunctor_forget G) U
  exact ⟨U, QuotientStack.pullbackObj (eqToHom h.symm) ((trivialTorsorFunctor G).obj U).fiber⟩

/-- The unit section of the trivial torsor. -/
private def markedSection (U : Over S) :
    (markedTorsor G U).base ⟶ ((torsorTotalSpace G).obj (markedTorsor G U)).X := by
  have h : ((trivialTorsorFunctor G).obj U).base = U :=
    Functor.congr_obj (trivialTorsorFunctor_forget G) U
  have hcond : (eqToHom h.symm ≫ (trivialTorsorPointedFamily G).sec U) ≫
      ((trivialTorsorFunctor G).obj U).fiber.π = 𝟙 U ≫ eqToHom h.symm := by
    rw [Category.assoc, (trivialTorsorPointedFamily G).sec_π, Category.comp_id, Category.id_comp]
  exact pullback.lift (eqToHom h.symm ≫ (trivialTorsorPointedFamily G).sec U) (𝟙 U) hcond

omit [IsAffineHom G.X.hom] in
private theorem markedSection_π (U : Over S) :
    markedSection G U ≫ (markedTorsor G U).fiber.π = 𝟙 _ :=
  pullback.lift_snd _ _ _

/-- The point of the chosen torsor obtained from the chosen section along a label arrow. -/
private def markedPoint {a b : Labelᵒᵖ} (f : a ⟶ b) :
    a.unop.base.unop ⟶ ((torsorTotalSpace G).obj (markedTorsor G b.unop.base.unop)).X :=
  (schemeActionPoints G ((torsorTotalSpace G).obj (markedTorsor G b.unop.base.unop)).X).map
    f.unop (markedSection G b.unop.base.unop)

omit [IsAffineHom G.X.hom] [Flat G.X.hom] [LocallyOfFinitePresentation G.X.hom] in
private theorem point_π {P T V : Over S} [ModObj G.X P] (Q : QuotientStackObj G.X P T) (g : V ⟶ G.X)
    (k : V ⟶ T) (s : T ⟶ Q.E) (hs : s ≫ Q.π = 𝟙 T) :
    letI := Q.act
    (g • (k ≫ s)) ≫ Q.π = k := by
  let _ := Q.act
  have := Q.isTorsor
  change (lift g (k ≫ s) ≫ γ[G.X, Q.E]) ≫ Q.π = _
  rw [Category.assoc, IsFppfGTorsor.actOver (G := G.X) (π := Q.π), lift_snd_assoc,
    Category.assoc, hs, Category.comp_id]

omit [IsAffineHom G.X.hom] in
private theorem markedPoint_π {a b : Labelᵒᵖ} (f : a ⟶ b) :
    markedPoint G f ≫ (markedTorsor G b.unop.base.unop).fiber.π = f.unop.base.unop :=
  point_π G (markedTorsor G b.unop.base.unop).fiber f.unop.fiber f.unop.base.unop
    (markedSection G _) (markedSection_π G _)

omit [IsAffineHom G.X.hom] in
/-- The arrow of marked torsors attached to a label arrow. -/
private theorem exists_markedHom {a b : Labelᵒᵖ} (f : a ⟶ b) :
    ∃ φ : markedTorsor G a.unop.base.unop ⟶ markedTorsor G b.unop.base.unop,
      φ.base = f.unop.base.unop ∧
        markedSection G _ ≫ ((torsorTotalSpace G).map φ).hom = markedPoint G f :=
  torsor_exists_hom_of_section G (x := markedTorsor G a.unop.base.unop)
    (y := markedTorsor G b.unop.base.unop) (markedSection G _) (markedSection_π G _)
    f.unop.base.unop (markedPoint G f) (markedPoint_π G f)

omit [IsAffineHom G.X.hom] in
private theorem markedHom_unique {a b : Labelᵒᵖ} (f : a ⟶ b)
    (φ ψ : markedTorsor G a.unop.base.unop ⟶ markedTorsor G b.unop.base.unop)
    (hφ : φ.base = f.unop.base.unop) (hψ : ψ.base = f.unop.base.unop)
    (h : markedSection G _ ≫ ((torsorTotalSpace G).map φ).hom = markedPoint G f)
    (h' : markedSection G _ ≫ ((torsorTotalSpace G).map ψ).hom = markedPoint G f) :
    φ = ψ :=
  torsor_hom_ext_of_section G (markedSection G _) (markedSection_π G _) _ _
    (hφ.trans hψ.symm) (h.trans h'.symm)

omit [IsAffineHom G.X.hom] [Flat G.X.hom] [LocallyOfFinitePresentation G.X.hom] in
private theorem point_comp {Q R : Mod (Over S) G.X} (T : Q ⟶ R) {a b c : Labelᵒᵖ} (f : a ⟶ b)
    (g : b ⟶ c) (s₂ : b.unop.base.unop ⟶ Q.X) (s₃ : c.unop.base.unop ⟶ R.X)
    (h : s₂ ≫ T.hom = (schemeActionPoints G R.X).map g.unop s₃) :
    (schemeActionPoints G Q.X).map f.unop s₂ ≫ T.hom =
      (schemeActionPoints G R.X).map (g.unop ≫ f.unop) s₃ := by
  have n : (schemeActionPoints G Q.X).map f.unop s₂ ≫ T.hom =
      (schemeActionPoints G R.X).map f.unop (s₂ ≫ T.hom) := by
    let g' : a.unop.base.unop ⟶ G.X := f.unop.fiber
    let k : a.unop.base.unop ⟶ b.unop.base.unop := f.unop.base.unop
    change (g' • (k ≫ s₂)) ≫ T.hom = g' • (k ≫ s₂ ≫ T.hom)
    have := T.isModHom
    rw [IsModHom.map_smul, Category.assoc]
  have m : (schemeActionPoints G R.X).map (g.unop ≫ f.unop) s₃ =
      (schemeActionPoints G R.X).map f.unop ((schemeActionPoints G R.X).map g.unop s₃) := by
    rw [CategoryTheory.Functor.map_comp]
    rfl
  exact n.trans ((congrArg _ h).trans m.symm)

omit [IsAffineHom G.X.hom] in
private theorem markedHom_id {a : Labelᵒᵖ} :
    markedSection G a.unop.base.unop ≫
        ((torsorTotalSpace G).map (𝟙 (markedTorsor G a.unop.base.unop))).hom =
      markedPoint G (𝟙 a) := by
  rw [(torsorTotalSpace G).map_id]
  refine (Category.comp_id _).trans ?_
  exact (ConcreteCategory.congr_hom ((schemeActionPoints G ((torsorTotalSpace G).obj
    (markedTorsor G a.unop.base.unop)).X).map_id a.unop) (markedSection G _)).symm

omit [IsAffineHom G.X.hom] in
private theorem markedHom_comp {a b c : Labelᵒᵖ} (f : a ⟶ b) (g : b ⟶ c)
    (φ : markedTorsor G a.unop.base.unop ⟶ markedTorsor G b.unop.base.unop)
    (ψ : markedTorsor G b.unop.base.unop ⟶ markedTorsor G c.unop.base.unop)
    (hφ : markedSection G _ ≫ ((torsorTotalSpace G).map φ).hom = markedPoint G f)
    (hψ : markedSection G _ ≫ ((torsorTotalSpace G).map ψ).hom = markedPoint G g) :
    markedSection G _ ≫ ((torsorTotalSpace G).map (φ ≫ ψ)).hom = markedPoint G (f ≫ g) := by
  rw [(torsorTotalSpace G).map_comp, Mod.comp_hom', ← Category.assoc, hφ]
  exact point_comp G ((torsorTotalSpace G).map ψ) f g _ _ hψ

/-- The arrow of marked torsors attached to a label arrow. -/
private def markedHom {a b : Labelᵒᵖ} (f : a ⟶ b) :
    markedTorsor G a.unop.base.unop ⟶ markedTorsor G b.unop.base.unop :=
  (exists_markedHom G f).choose

private theorem markedHom_base {a b : Labelᵒᵖ} (f : a ⟶ b) :
    (markedHom G f).base = f.unop.base.unop :=
  (exists_markedHom G f).choose_spec.1

private theorem markedHom_section {a b : Labelᵒᵖ} (f : a ⟶ b) :
    markedSection G a.unop.base.unop ≫ ((torsorTotalSpace G).map (markedHom G f)).hom =
      markedPoint G f :=
  (exists_markedHom G f).choose_spec.2

/-- The marked torsors, functorial in the group labels. -/
private def markedFunctor : Labelᵒᵖ ⥤ TorsorTotal where
  obj a := markedTorsor G a.unop.base.unop
  map f := markedHom G f
  map_id a :=
    (markedHom_unique G (𝟙 a) (markedHom G (𝟙 a)) (𝟙 _) (markedHom_base G _) rfl
      (markedHom_section G _) (markedHom_id G))
  map_comp {a b c} f g := by
    refine markedHom_unique G (f ≫ g) (markedHom G (f ≫ g)) (markedHom G f ≫ markedHom G g)
      (markedHom_base G _) ?_ (markedHom_section G _)
      (markedHom_comp G f g _ _ (markedHom_section G f) (markedHom_section G g))
    change (markedHom G f).base ≫ (markedHom G g).base = _
    rw [markedHom_base, markedHom_base]
    rfl

private theorem markedFunctor_base {a b : Labelᵒᵖ} (f : a ⟶ b) :
    ((markedFunctor G).map f).base = f.unop.base.unop :=
  markedHom_base G f

private theorem markedFunctor_section {a b : Labelᵒᵖ} (f : a ⟶ b) :
    markedSection G a.unop.base.unop ≫ ((torsorTotalSpace G).map ((markedFunctor G).map f)).hom =
      markedPoint G f :=
  markedHom_section G f

/-- The marked labelled point over `a`. -/
private abbrev markedLabel (a : Labelᵒᵖ) :
    SchemeActionLabels G ((torsorTotalSpace G).obj ((markedFunctor G).obj a)) :=
  unitLabel (Q := (torsorTotalSpace G).obj ((markedFunctor G).obj a))
    (markedSection G a.unop.base.unop)

/-- The marked point is initial among labelled points. -/
private def markedInitial (a : Labelᵒᵖ) : IsInitial (markedLabel G a) :=
  letI : @IsFppfGTorsor S G.X ((markedFunctor G).obj a).base
      ((torsorTotalSpace G).obj ((markedFunctor G).obj a)).X _
      ((torsorTotalSpace G).obj ((markedFunctor G).obj a)).mod
      ((markedFunctor G).obj a).fiber.π := ((markedFunctor G).obj a).fiber.isTorsor
  torsorSectionIsInitialLabelledPoint G ((torsorTotalSpace G).obj ((markedFunctor G).obj a))
    ((markedFunctor G).obj a).fiber.π (markedSection G a.unop.base.unop) (markedSection_π G _)

private theorem markedFunctor_full : (markedFunctor G).Full := ⟨fun {a b} φ => by
  let q : SchemeActionLabels G ((torsorTotalSpace G).obj ((markedFunctor G).obj b)) :=
    ⟨a.unop, ⟨⟨markedSection G a.unop.base.unop ≫ ((torsorTotalSpace G).map φ).hom⟩⟩⟩
  let m := (markedInitial G b).to q
  let m' : b.unop ⟶ a.unop := m.base
  let f : a ⟶ b := m'.op
  have hp : markedPoint G f =
      markedSection G a.unop.base.unop ≫ ((torsorTotalSpace G).map φ).hom :=
    Discrete.eq_of_hom m.fiber
  refine ⟨f, markedHom_unique G f (markedHom G f) φ (markedHom_base G f) ?_
    (markedHom_section G f) hp.symm⟩
  refine Eq.trans ?_ (markedPoint_π G f)
  rw [hp, Category.assoc]
  refine (Eq.trans ?_ (congrArg (markedSection G a.unop.base.unop ≫ ·)
    (torsorTotalSpace_map_π (G := G) φ)).symm)
  rw [← Category.assoc]
  exact ((congrArg (· ≫ φ.base) (markedSection_π G a.unop.base.unop)).trans
    (Category.id_comp _)).symm⟩

private theorem markedFunctor_faithful : (markedFunctor G).Faithful := ⟨fun {a b} f f' h => by
  have hp : markedPoint G f = markedPoint G f' :=
    (markedFunctor_section G f).symm.trans (Eq.trans (by rw [h]) (markedFunctor_section G f'))
  let q : SchemeActionLabels G ((torsorTotalSpace G).obj ((markedFunctor G).obj b)) :=
    ⟨a.unop, ⟨⟨markedPoint G f⟩⟩⟩
  let m : markedLabel G b ⟶ q := ⟨f.unop, Discrete.eqToHom (by rfl)⟩
  let m' : markedLabel G b ⟶ q := ⟨f'.unop, Discrete.eqToHom (by exact hp.symm)⟩
  exact Quiver.Hom.unop_inj (congrArg (fun k : markedLabel G b ⟶ q => k.base)
    ((markedInitial G b).hom_ext m m'))⟩

section Evaluation

variable {F : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1}}
  (A : CoherentGroupPresheafAction (yonedaGrp.obj G) F)

/-- Evaluation of equivariant maps at the marked point. -/
private abbrev markedEv (a : Labelᵒᵖ) :
    CoherentEquivariantMaps G A ((torsorTotalSpace G).obj ((markedFunctor G).obj a)) ⥤
      A.action.Grothendieck :=
  Functor.Fiber.fiberInclusion ⋙ (CategoryTheory.evaluation _ _).obj (markedLabel G a)

omit [IsAffineHom G.X.hom] [Flat G.X.hom] [LocallyOfFinitePresentation G.X.hom] in
/-- A vertical transformation of equivariant maps is a modification. -/
private theorem isHomLift_of_base {Q : Mod (Over S) G.X} {x y : CoherentEquivariantMaps G A Q}
    (ξ : x.val ⟶ y.val)
    (h : ∀ l, (ξ.app l).base = eqToHom ((Functor.congr_obj x.property l).trans
      (Functor.congr_obj y.property l).symm)) :
    ((Functor.whiskeringRight (SchemeActionLabels G Q) _ _).obj
      (Pseudofunctor.Grothendieck.forget A.action)).IsHomLift
      (𝟙 (Grothendieck.forget (schemeActionPoints G Q.X ⋙ discreteCat.{u, u}))) ξ := by
  apply IsHomLift.of_fac' _ _ _ x.property y.property
  apply NatTrans.ext
  funext l
  refine (h l).trans ?_
  simp

private theorem markedEv_fill (hF : ∀ U : (Over S)ᵒᵖ, IsGroupoid (F.obj ⟨U⟩)) (a : Labelᵒᵖ)
    {x y : CoherentEquivariantMaps G A ((torsorTotalSpace G).obj ((markedFunctor G).obj a))}
    {e : A.action.Grothendieck} (p : e ⟶ (markedEv G A a).obj x) (q : e ⟶ (markedEv G A a).obj y)
    (h : p.base ≫ eqToHom ((Functor.congr_obj x.property (markedLabel G a)).trans
      (Functor.congr_obj y.property (markedLabel G a)).symm) = q.base) :
    ∃! ξ : x ⟶ y, p ≫ (markedEv G A a).map ξ = q := by
  have hG : ∀ z, IsGroupoid (A.action.obj z) := fun z => action_fiber_isGroupoid A hF z.as
  obtain ⟨v, ⟨hv, hv'⟩, hvu⟩ := groth_existsUnique_vertical p q _ h
  have hxy : x.val ⋙ Pseudofunctor.Grothendieck.forget A.action =
      y.val ⋙ Pseudofunctor.Grothendieck.forget A.action := x.property.trans y.property.symm
  obtain ⟨ξ, ⟨hξ, hξ'⟩, hξu⟩ :=
    groth_existsUnique_vertical_natTrans (markedInitial G a) x.val y.val hxy v hv
  refine ⟨⟨ξ, isHomLift_of_base G A ξ hξ⟩, ?_, ?_⟩
  · exact (congrArg (p ≫ ·) hξ').trans hv'
  · intro ζ hζ
    apply Functor.Fiber.hom_ext
    exact hξu ζ.val ⟨fun l => PointedTorsorFamily.hom_app_base A ζ l _,
      hvu _ ⟨PointedTorsorFamily.hom_app_base A ζ _ _, hζ⟩⟩

/-- The label arrow from the marked point to the restriction of the marked point. -/
private def markedArrow {a b : Labelᵒᵖ} (f : a ⟶ b) :
    markedLabel G b ⟶ (schemeActionLabelsMap G
      ((torsorTotalSpace G).map ((markedFunctor G).map f))).obj (markedLabel G a) :=
  ⟨f.unop, Discrete.eqToHom (by exact (markedFunctor_section G f).symm)⟩

/-- The comparison of evaluations along a label arrow. -/
private def markedθ {a b : Labelᵒᵖ} (f : a ⟶ b)
    (x : CoherentEquivariantMaps G A ((torsorTotalSpace G).obj ((markedFunctor G).obj b))) :
    (markedEv G A b).obj x ⟶ (markedEv G A a).obj
      ((coherentEquivariantMapsPrecomp G A
        ((torsorTotalSpace G).map ((markedFunctor G).map f))).obj x) :=
  x.val.map (markedArrow G f)

private theorem markedθ_eq {a b : Labelᵒᵖ} (f : a ⟶ b)
    (x : CoherentEquivariantMaps G A ((torsorTotalSpace G).obj ((markedFunctor G).obj b)))
    (m : markedLabel G b ⟶ (schemeActionLabelsMap G
      ((torsorTotalSpace G).map ((markedFunctor G).map f))).obj (markedLabel G a)) :
    markedθ G A f x = x.val.map m :=
  congrArg x.val.map ((markedInitial G b).hom_ext _ _)

private theorem markedθ_nat {a b : Labelᵒᵖ} (f : a ⟶ b)
    {x y : CoherentEquivariantMaps G A ((torsorTotalSpace G).obj ((markedFunctor G).obj b))}
    (ξ : x ⟶ y) :
    (markedEv G A b).map ξ ≫ markedθ G A f y = markedθ G A f x ≫ (markedEv G A a).map
      ((coherentEquivariantMapsPrecomp G A
        ((torsorTotalSpace G).map ((markedFunctor G).map f))).map ξ) :=
  ((Functor.Fiber.fiberInclusion.map ξ).naturality _).symm

private theorem markedθ_id {a : Labelᵒᵖ}
    (x : CoherentEquivariantMaps G A ((torsorTotalSpace G).obj ((markedFunctor G).obj a))) (h) :
    markedθ G A (𝟙 a) x = eqToHom h := by
  have hs : markedSection G a.unop.base.unop = markedSection G a.unop.base.unop ≫
      ((torsorTotalSpace G).map ((markedFunctor G).map (𝟙 a))).hom := by
    rw [(markedFunctor G).map_id, (torsorTotalSpace G).map_id]
    exact (Category.comp_id _).symm
  have hl : markedLabel G a = (schemeActionLabelsMap G
      ((torsorTotalSpace G).map ((markedFunctor G).map (𝟙 a)))).obj (markedLabel G a) :=
    congrArg (fun t => (unitLabel (Q := (torsorTotalSpace G).obj ((markedFunctor G).obj a)) t))
      hs
  exact (markedθ_eq G A (𝟙 a) x (eqToHom hl)).trans (eqToHom_map _ _)

private theorem markedθ_comp {a b c : Labelᵒᵖ} (f : a ⟶ b) (g : b ⟶ c)
    (x : CoherentEquivariantMaps G A ((torsorTotalSpace G).obj ((markedFunctor G).obj c)))
    (h : (markedEv G A a).obj ((coherentEquivariantMapsPrecomp G A
        ((torsorTotalSpace G).map ((markedFunctor G).map f))).obj
          ((coherentEquivariantMapsPrecomp G A
            ((torsorTotalSpace G).map ((markedFunctor G).map g))).obj x)) =
      (markedEv G A a).obj ((coherentEquivariantMapsPrecomp G A
        ((torsorTotalSpace G).map ((markedFunctor G).map (f ≫ g)))).obj x)) :
    markedθ G A (f ≫ g) x = markedθ G A g x ≫ markedθ G A f
      ((coherentEquivariantMapsPrecomp G A
        ((torsorTotalSpace G).map ((markedFunctor G).map g))).obj x) ≫ eqToHom h := by
  have hs : (markedSection G a.unop.base.unop ≫
      ((torsorTotalSpace G).map ((markedFunctor G).map f)).hom) ≫
      ((torsorTotalSpace G).map ((markedFunctor G).map g)).hom =
      markedSection G a.unop.base.unop ≫
        ((torsorTotalSpace G).map ((markedFunctor G).map (f ≫ g))).hom := by
    rw [(markedFunctor G).map_comp, (torsorTotalSpace G).map_comp, Category.assoc]
    rfl
  have hl : (schemeActionLabelsMap G ((torsorTotalSpace G).map ((markedFunctor G).map g))).obj
      ((schemeActionLabelsMap G ((torsorTotalSpace G).map ((markedFunctor G).map f))).obj
        (markedLabel G a)) =
      (schemeActionLabelsMap G ((torsorTotalSpace G).map ((markedFunctor G).map (f ≫ g)))).obj
        (markedLabel G a) :=
    congrArg (fun t => (unitLabel (Q := (torsorTotalSpace G).obj ((markedFunctor G).obj c)) t))
      hs
  let m := markedArrow G g ≫ (schemeActionLabelsMap G
    ((torsorTotalSpace G).map ((markedFunctor G).map g))).map (markedArrow G f) ≫ eqToHom hl
  refine (markedθ_eq G A (f ≫ g) x m).trans ?_
  refine (x.val.map_comp _ _).trans (congrArg (x.val.map (markedArrow G g) ≫ ·) ?_)
  exact (x.val.map_comp _ _).trans (congrArg _ (eqToHom_map _ _))

private theorem markedK_base (a : Labelᵒᵖ)
    (x : (PointedTorsorFamily.Kd A).obj (op ((markedFunctor G).obj a))) :
    (Pseudofunctor.Grothendieck.forget A.action).obj ((markedEv G A a).obj x) = a.unop :=
  Functor.congr_obj x.property (markedLabel G a)

private theorem markedK_id (a : Labelᵒᵖ) (x : (PointedTorsorFamily.Kd A).obj (op ((markedFunctor G).obj a))) :
    ((PointedTorsorFamily.Kd A).map ((markedFunctor G).map (𝟙 a)).op).toFunctor.obj x = x := by
  rw [(markedFunctor G).map_id, op_id, (PointedTorsorFamily.Kd A).map_id]
  rfl

private theorem markedK_comp {a b c : Labelᵒᵖ} (f : a ⟶ b) (g : b ⟶ c)
    (x : (PointedTorsorFamily.Kd A).obj (op ((markedFunctor G).obj c))) :
    ((PointedTorsorFamily.Kd A).map ((markedFunctor G).map f).op).toFunctor.obj
        (((PointedTorsorFamily.Kd A).map ((markedFunctor G).map g).op).toFunctor.obj x) =
      ((PointedTorsorFamily.Kd A).map ((markedFunctor G).map (f ≫ g)).op).toFunctor.obj x := by
  rw [(markedFunctor G).map_comp, op_comp, (PointedTorsorFamily.Kd A).map_comp]
  rfl

private def markedKθ {a b : Labelᵒᵖ} (f : a ⟶ b)
    (x : (PointedTorsorFamily.Kd A).obj (op ((markedFunctor G).obj b))) :
    (markedEv G A b).obj x ⟶ (markedEv G A a).obj
      (((PointedTorsorFamily.Kd A).map ((markedFunctor G).map f).op).toFunctor.obj x) :=
  markedθ G A f x

private theorem markedK_nat {a b : Labelᵒᵖ} (f : a ⟶ b)
    {x y : (PointedTorsorFamily.Kd A).obj (op ((markedFunctor G).obj b))} (ξ : x ⟶ y) :
    (markedEv G A b).map ξ ≫ markedKθ G A f y = markedKθ G A f x ≫ (markedEv G A a).map
      (((PointedTorsorFamily.Kd A).map ((markedFunctor G).map f).op).toFunctor.map ξ) :=
  markedθ_nat G A f ξ

private theorem markedK_θid (a : Labelᵒᵖ)
    (x : (PointedTorsorFamily.Kd A).obj (op ((markedFunctor G).obj a))) :
    markedKθ G A (𝟙 a) x = eqToHom (congrArg (markedEv G A a).obj (markedK_id G A a x).symm) :=
  markedθ_id G A x _

private theorem markedK_θcomp {a b c : Labelᵒᵖ} (f : a ⟶ b) (g : b ⟶ c)
    (x : (PointedTorsorFamily.Kd A).obj (op ((markedFunctor G).obj c))) :
    markedKθ G A (f ≫ g) x = markedKθ G A g x ≫ markedKθ G A f _ ≫
      eqToHom (congrArg (markedEv G A a).obj (markedK_comp G A f g x)) :=
  markedθ_comp G A f g x _

/-- The evaluation at the marked points. -/
private def markedEvaluation (hF : ∀ U : (Over S)ᵒᵖ, IsGroupoid (F.obj ⟨U⟩)) :
    StrictEvaluation (PointedTorsorFamily.Kd A) (markedFunctor G) (Pseudofunctor.Grothendieck.forget A.action) where
  ev a := markedEv G A a
  base a := a.unop
  base_eq := markedK_base G A
  fill a _ _ _ p q h := markedEv_fill G A hF a p q h
  θ f x := markedKθ G A f x
  θ_nat f _ _ ξ := markedK_nat G A f ξ
  id_obj := markedK_id G A
  θ_id := markedK_θid G A
  comp_obj f g x := markedK_comp G A f g x
  θ_comp f g x := markedK_θcomp G A f g x

private theorem marked_sectionEvaluation (hF : ∀ U : (Over S)ᵒᵖ, IsGroupoid (F.obj ⟨U⟩)) :
    SectionEvaluation (markedEvaluation G A hF) (unopUnop Label)
      (Pseudofunctor.Grothendieck.forget A.action).op (unopUnop A.action.Grothendieck) where
  ev_lift a x y ξ :=
    isHomLift_of_eqToHom _ _ ((Functor.congr_obj x.property (markedLabel G a)).trans
      (Functor.congr_obj y.property (markedLabel G a)).symm)
      (PointedTorsorFamily.hom_app_base A ξ (markedLabel G a) _)
      (Functor.congr_obj y.property (markedLabel G a))
  θ_lift {a b} f x := by
    refine IsHomLift.of_fac' _ _ _ (Functor.congr_obj x.property (markedLabel G b))
      (Functor.congr_obj ((coherentEquivariantMapsPrecomp G A
        ((torsorTotalSpace G).map ((markedFunctor G).map f))).obj x).property (markedLabel G a))
      ?_
    exact Functor.congr_hom x.property (markedArrow G f)
  T_lift {z z'} h := IsHomLift.map (Pseudofunctor.Grothendieck.forget A.action) h.unop
  full {z z'} g k hk := by
    have hg : g.unop = (Pseudofunctor.Grothendieck.forget A.action).map k := by
      have : (Pseudofunctor.Grothendieck.forget A.action).IsHomLift g.unop k := hk
      exact IsHomLift.eq_of_isHomLift (Pseudofunctor.Grothendieck.forget A.action) g.unop k
    refine ⟨k.op, ⟨Quiver.Hom.unop_inj hg.symm, rfl⟩, fun h hh => ?_⟩
    exact Quiver.Hom.unop_inj hh.2
  ess a e he := by
    refine ⟨op e, ?_, Iso.refl _, IsHomLift.id he⟩
    exact congrArg op he
  pt z := by
    let e : A.action.Grothendieck := z.unop
    let a : Labelᵒᵖ := op e.base
    have h₂ : A.action.obj ⟨e.base⟩ = F.obj ⟨op e.base.base.unop⟩ :=
      congrArg (fun K : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1} =>
        K.obj ⟨op e.base.base.unop⟩) A.restrict
    let v : F.obj ⟨op e.base.base.unop⟩ := (eqToHom h₂).toFunctor.obj e.fiber
    have : @IsFppfGTorsor S G.X ((markedFunctor G).obj a).base
        ((torsorTotalSpace G).obj ((markedFunctor G).obj a)).X _
        ((torsorTotalSpace G).obj ((markedFunctor G).obj a)).mod
        ((markedFunctor G).obj a).fiber.π := ((markedFunctor G).obj a).fiber.isTorsor
    let p := (pointedTorsorEquivariantObjectReconstruction G
      ((torsorTotalSpace G).obj ((markedFunctor G).obj a)) ((markedFunctor G).obj a).fiber.π
      (markedSection G e.base.base.unop) (markedSection_π G _) A v).1
    obtain ⟨i, hi⟩ := (nonempty_fiberIso_iff_actionSectionFunctor A hF
      (p.1.val.obj (markedLabel G a)) e.base.base.unop v
      (Functor.congr_obj p.1.property (markedLabel G a))
      ((congrArg (fun t => A.action.obj ⟨t⟩)
        (Functor.congr_obj p.1.property (markedLabel G a))).trans h₂)).1 ⟨p.2⟩
    obtain ⟨j, hj⟩ := (nonempty_fiberIso_iff_actionSectionFunctor A hF e e.base.base.unop v
      rfl h₂).1 ⟨Iso.refl _⟩
    refine ⟨p.1, i ≪≫ j.symm, ?_⟩
    refine isHomLift_of_eqToHom _ _ (Functor.congr_obj p.1.property (markedLabel G a)) ?_ rfl
    have hj' : (Pseudofunctor.Grothendieck.forget A.action).map j.inv = eqToHom
        ((Functor.congr_obj (actionSectionFunctor_forget A hF)
          (op ⟨e.base.base.unop, v⟩)).trans rfl) := by
      have h1 : (Pseudofunctor.Grothendieck.forget A.action).map j.hom ≫
          (Pseudofunctor.Grothendieck.forget A.action).map j.inv = 𝟙 _ := by
        rw [← Functor.map_comp, j.hom_inv_id, CategoryTheory.Functor.map_id]
      rw [show (Pseudofunctor.Grothendieck.forget A.action).map j.hom = eqToHom _ from hj] at h1
      exact (eqToHom_comp_iff _ _ _).1 h1 |>.trans (by simp)
    change (Pseudofunctor.Grothendieck.forget A.action).map (i.hom ≫ j.inv) = _
    rw [Functor.map_comp, show (Pseudofunctor.Grothendieck.forget A.action).map i.hom = eqToHom _
      from hi, hj', eqToHom_trans]

/-- The charts of the quotient of one coherent action: points of the labelled total category give
equivariant maps from the marked torsors. -/
private theorem exists_markedCharts (hF : ∀ U : (Over S)ᵒᵖ, IsGroupoid (F.obj ⟨U⟩)) :
    ∃ (N : StrictLiftData (PointedTorsorFamily.Kd A) ((Pseudofunctor.Grothendieck.forget A.action).op ⋙ markedFunctor G))
      (iso : ∀ z : A.action.Grothendieckᵒᵖ, ((markedEvaluation G A hF).ev
        ((Pseudofunctor.Grothendieck.forget A.action).op.obj z)).obj (N.pt z) ≅
          (unopUnop A.action.Grothendieck).obj (op z)),
      (∀ z, (Pseudofunctor.Grothendieck.forget A.action).IsHomLift
        (𝟙 ((Pseudofunctor.Grothendieck.forget A.action).obj z.unop)) (iso z).hom) ∧
      (∀ {z z' : A.action.Grothendieckᵒᵖ} (h : z ⟶ z'),
        ((iso z').hom ≫ (unopUnop A.action.Grothendieck).map h.op ≫ (iso z).inv) ≫
          ((markedEvaluation G A hF).ev
            ((Pseudofunctor.Grothendieck.forget A.action).op.obj z)).map (N.hom h) =
        (markedEvaluation G A hF).θ
          ((Pseudofunctor.Grothendieck.forget A.action).op.map h) (N.pt z')) ∧
      N.functor.Full ∧ N.functor.Faithful ∧
      ∀ y : StackActionQuotientTotal G A,
        (∃ t : y.base.base ⟶ ((torsorTotalSpace G).obj y.base).X, t ≫ y.base.fiber.π = 𝟙 _) →
          ∃ z, Nonempty (N.functor.obj z ≅ y) := by
  have hK : ∀ c, IsGroupoid ((PointedTorsorFamily.Kd A).obj c) := fun c =>
    coherentEquivariantMapFibreGroupoid G A hF _
  obtain ⟨N, iso, hiso, hN, full, ess⟩ :=
    StrictEvaluation.exists_strictLiftData_cartesian (marked_sectionEvaluation G A hF) hK
  have := markedFunctor_full G
  have := markedFunctor_faithful G
  refine ⟨N, iso, hiso, hN, ⟨fun {z z'} n => ?_⟩, ⟨fun {z z'} h h' e => ?_⟩, fun y hy => ?_⟩
  · have eo := fun w => Functor.congr_obj N.functor_forget w
    obtain ⟨g, hg⟩ := (markedFunctor G).map_surjective
      (eqToHom (eo z).symm ≫ n.base ≫ eqToHom (eo z'))
    obtain ⟨h, ⟨-, hh⟩, -⟩ := full n g (by rw [hg]; simp)
    exact ⟨h, hh⟩
  · have e1 := Functor.congr_hom N.functor_forget h
    have e2 := Functor.congr_hom N.functor_forget h'
    have hb' : (markedFunctor G).map ((Pseudofunctor.Grothendieck.forget A.action).op.map h) =
        (markedFunctor G).map ((Pseudofunctor.Grothendieck.forget A.action).op.map h') := by
      have := (e1.symm.trans (congrArg (Pseudofunctor.CoGrothendieck.forget _).map e)).trans e2
      exact (cancel_mono _).1 ((cancel_epi _).1 this)
    have hb'' := (markedFunctor G).map_injective hb'
    obtain ⟨k, -, hk⟩ := full (N.functor.map h')
      ((Pseudofunctor.Grothendieck.forget A.action).op.map h')
      ((congrArg (· ≫ _) e2).trans (by simp))
    exact (hk h ⟨hb'', e⟩).trans (hk h' ⟨rfl, rfl⟩).symm
  · obtain ⟨t, ht⟩ := hy
    let U := y.base.base
    let a : Labelᵒᵖ := op ((yonedaGrp.obj G).singleObjSection.toFunctor.obj (op U))
    obtain ⟨φ, hφ, hφt⟩ := torsor_exists_hom_of_section G (x := y.base)
      (y := (markedFunctor G).obj a) t ht (𝟙 U) (markedSection G U)
      (markedSection_π G U)
    have : ∀ c, IsGroupoid ((quotientSlice G.X (Over.mk (𝟙 S))).obj c) := fun c =>
      inferInstanceAs (IsGroupoid (QuotientStackObj G.X (Over.mk (𝟙 S)) c.as.unop))
    have : IsIso ((Pseudofunctor.CoGrothendieck.forget
        (quotientSlice G.X (Over.mk (𝟙 S)))).map φ) := by
      change IsIso φ.base
      rw [hφ]
      exact inferInstanceAs (IsIso (𝟙 U))
    have : IsIso φ := Functor.IsStronglyCartesian.isIso_of_base_isIso
      (Pseudofunctor.CoGrothendieck.forget (quotientSlice G.X (Over.mk (𝟙 S))))
      ((Pseudofunctor.CoGrothendieck.forget (quotientSlice G.X (Over.mk (𝟙 S)))).map φ) φ
    obtain ⟨z, -, k, -⟩ := ess y a (asIso φ)
    exact ⟨z, ⟨k.symm⟩⟩

private theorem markedEv_cancel (hF : ∀ U : (Over S)ᵒᵖ, IsGroupoid (F.obj ⟨U⟩)) (a : Labelᵒᵖ)
    {x y : (PointedTorsorFamily.Kd A).obj (op ((markedFunctor G).obj a))} {e : A.action.Grothendieck}
    (p : e ⟶ (markedEv G A a).obj x) (ξ ξ' : x ⟶ y)
    (h : p ≫ (markedEv G A a).map ξ = p ≫ (markedEv G A a).map ξ') : ξ = ξ' := by
  have hv : (Pseudofunctor.Grothendieck.forget A.action).map ((markedEv G A a).map ξ) =
      eqToHom ((Functor.congr_obj x.property (markedLabel G a)).trans
        (Functor.congr_obj y.property (markedLabel G a)).symm) :=
    PointedTorsorFamily.hom_app_base A ξ (markedLabel G a) _
  have hh : (Pseudofunctor.Grothendieck.forget A.action).map p ≫
      eqToHom ((Functor.congr_obj x.property (markedLabel G a)).trans
        (Functor.congr_obj y.property (markedLabel G a)).symm) =
      (Pseudofunctor.Grothendieck.forget A.action).map (p ≫ (markedEv G A a).map ξ) := by
    rw [Functor.map_comp, hv]
  refine (markedEv_fill G A hF a p (p ≫ (markedEv G A a).map ξ) hh).unique rfl h.symm

end Evaluation

section Abstract

universe w w' v₃ v₄ v₅ v₆ u₃ u₄ u₅ u₆ uC vC uD vD

variable {C : Type uC} [Category.{vC} C] {K K' : Cᵒᵖ ⥤ Cat.{w, w'}} {D₀ : Type uD}
  [Category.{vD} D₀] {β : D₀ ⥤ C} {E : Type u₃} [Category.{v₃} E] {E' : Type u₄}
  [Category.{v₄} E'] {B : Type*} [Category B] {p : E ⥤ B} {p' : E' ⥤ B}
  {𝓕 : Type u₅} [Category.{v₅} 𝓕] {𝓖 : Type u₆} [Category.{v₆} 𝓖]

/-- Compatible evaluations give an isomorphism between the two lifted functors after changing the
diagram. -/
private theorem exists_functorIso_of_evaluations (V : StrictEvaluation K β p)
    (V' : StrictEvaluation K' β p') (κ : K ⟶ K') (P : E ⥤ E') (hP : P ⋙ p' = p)
    (hobj : ∀ d (x : K.obj (op (β.obj d))),
      (V'.ev d).obj ((κ.app (op (β.obj d))).toFunctor.obj x) = P.obj ((V.ev d).obj x))
    (hmap : ∀ d {x y : K.obj (op (β.obj d))} (φ : x ⟶ y),
      (V'.ev d).map ((κ.app (op (β.obj d))).toFunctor.map φ) =
        eqToHom (hobj d x) ≫ P.map ((V.ev d).map φ) ≫ eqToHom (hobj d y).symm)
    (hθ : ∀ {a b : D₀} (g : a ⟶ b) (x : K.obj (op (β.obj b)))
      (h₂ : P.obj ((V.ev a).obj ((K.map (β.map g).op).toFunctor.obj x)) =
        (V'.ev a).obj ((K'.map (β.map g).op).toFunctor.obj
          ((κ.app (op (β.obj b))).toFunctor.obj x))),
      V'.θ g ((κ.app (op (β.obj b))).toFunctor.obj x) =
        eqToHom (hobj b x) ≫ P.map (V.θ g x) ≫ eqToHom h₂)
    (hlift : ∀ d {x y : K'.obj (op (β.obj d))} (ξ : x ⟶ y),
      ∃ h, p'.map ((V'.ev d).map ξ) = eqToHom h)
    (m : 𝓕 ⥤ 𝓖) (M : 𝓖 ⥤ D₀) (T : 𝓕ᵒᵖ ⥤ E) (T' : 𝓖ᵒᵖ ⥤ E') (e : T ⋙ P ≅ m.op ⋙ T')
    (he : ∀ z, ∃ h, p'.map (e.hom.app z) = eqToHom h)
    (L : StrictLiftData K ((m ⋙ M) ⋙ β)) (L' : StrictLiftData K' (M ⋙ β))
    (i : ∀ z, (V.ev ((m ⋙ M).obj z)).obj (L.pt z) ≅ T.obj (op z))
    (hi : ∀ z, ∃ h, p.map (i z).hom = eqToHom h)
    (i' : ∀ z, (V'.ev (M.obj z)).obj (L'.pt z) ≅ T'.obj (op z))
    (hi' : ∀ z, ∃ h, p'.map (i' z).inv = eqToHom h)
    (hL : ∀ {z z' : 𝓕} (f : z ⟶ z'), ((i z').hom ≫ T.map f.op ≫ (i z).inv) ≫
      (V.ev ((m ⋙ M).obj z)).map (L.hom f) = V.θ ((m ⋙ M).map f) (L.pt z'))
    (hL' : ∀ {z z' : 𝓖} (f : z ⟶ z'), ((i' z').hom ≫ T'.map f.op ≫ (i' z).inv) ≫
      (V'.ev (M.obj z)).map (L'.hom f) = V'.θ (M.map f) (L'.pt z'))
    (hK : ∀ c, IsGroupoid (K'.obj c)) :
    Nonempty (L.functor ⋙ Pseudofunctor.CoGrothendieck.map
        ((𝟭 Cat.{w, w'}).toPseudofunctor'.mapNatTrans κ) ≅ m ⋙ L'.functor) := by
  obtain ⟨ξ, hξ⟩ := exists_lift_compatible V V' κ P hP hobj hmap hθ hlift m M T T' e he L L' i hi
    i' hi' hL hL'
  obtain ⟨j, -⟩ := StrictLiftData.exists_mapIso (β := M ⋙ β) κ m L L' hK ξ
    (fun f e₀ => hξ f e₀)
  exact ⟨j⟩

end Abstract

section Charts

variable {F H : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1}}
  {A : CoherentGroupPresheafAction (yonedaGrp.obj G) F}
  {D : CoherentGroupPresheafAction (yonedaGrp.obj G) H}
  (α : A.action ⟶ D.action)

private def chartTargetIso :
    unopUnop A.action.Grothendieck ⋙ Pseudofunctor.Grothendieck.map α ≅
      (Pseudofunctor.Grothendieck.map α).op.op ⋙ unopUnop D.action.Grothendieck :=
  NatIso.ofComponents (fun _ => Iso.refl _) (fun _ =>
    (Category.comp_id _).trans (Category.id_comp _).symm)

omit [IsAffineHom G.X.hom] [Flat G.X.hom] [LocallyOfFinitePresentation G.X.hom] in
private theorem chartTargetIso_vertical (z : (A.action.Grothendieckᵒᵖ)ᵒᵖ) :
    ∃ h, (Pseudofunctor.Grothendieck.forget D.action).map
      ((chartTargetIso G α).hom.app z) = eqToHom h :=
  ⟨rfl, CategoryTheory.Functor.map_id _ _⟩

/-- Postcomposition with `α`, as a map of the diagrams of equivariant maps. -/
private def chartPostcomp : PointedTorsorFamily.Kd A ⟶ PointedTorsorFamily.Kd D :=
  Functor.whiskerLeft (torsorTotalSpace G).op
    { app := fun Q => (coherentEquivariantMapsPostcomp G α Q.unop).toCatHom
      naturality := fun {_ _} _ => by
        apply Cat.Hom.ext
        apply eq_of_comp_fiberInclusion
        rfl }

omit [IsAffineHom G.X.hom] [Flat G.X.hom] [LocallyOfFinitePresentation G.X.hom] in
private theorem chartPostcomp_eq :
    stackActionQuotientTotalMap G α = Pseudofunctor.CoGrothendieck.map
      ((𝟭 Cat.{u + 1, u + 1}).toPseudofunctor'.mapNatTrans (chartPostcomp G α)) := by
  unfold stackActionQuotientTotalMap
  rw [coherentEquivariantMapsFunctorMap_def G α]
  rfl

variable (hF : ∀ U : (Over S)ᵒᵖ, IsGroupoid (F.obj ⟨U⟩))
  (hH : ∀ U : (Over S)ᵒᵖ, IsGroupoid (H.obj ⟨U⟩))

private theorem chart_obj_postcomp (d : Labelᵒᵖ)
    (x : (PointedTorsorFamily.Kd A).obj (op ((markedFunctor G).obj d))) :
    ((markedEvaluation G D hH).ev d).obj
        (((chartPostcomp G α).app (op ((markedFunctor G).obj d))).toFunctor.obj x) =
      (Pseudofunctor.Grothendieck.map α).obj (((markedEvaluation G A hF).ev d).obj x) := by
  rfl

private theorem chart_map_postcomp (d : Labelᵒᵖ)
    {x y : (PointedTorsorFamily.Kd A).obj (op ((markedFunctor G).obj d))} (ψ : x ⟶ y) :
    ((markedEvaluation G D hH).ev d).map
        (((chartPostcomp G α).app (op ((markedFunctor G).obj d))).toFunctor.map ψ) =
      eqToHom (chart_obj_postcomp G α hF hH d x) ≫
        (Pseudofunctor.Grothendieck.map α).map (((markedEvaluation G A hF).ev d).map ψ) ≫
          eqToHom (chart_obj_postcomp G α hF hH d y).symm := by
  change _ = 𝟙 _ ≫ _ ≫ 𝟙 _
  rw [Category.id_comp, Category.comp_id]
  rfl

private theorem chart_θ_postcomp {a b : Labelᵒᵖ} (g : a ⟶ b)
    (x : (PointedTorsorFamily.Kd A).obj (op ((markedFunctor G).obj b)))
    (h₂ : (Pseudofunctor.Grothendieck.map α).obj (((markedEvaluation G A hF).ev a).obj
        (((PointedTorsorFamily.Kd A).map ((markedFunctor G).map g).op).toFunctor.obj x)) =
      ((markedEvaluation G D hH).ev a).obj
        (((PointedTorsorFamily.Kd D).map ((markedFunctor G).map g).op).toFunctor.obj
          (((chartPostcomp G α).app (op ((markedFunctor G).obj b))).toFunctor.obj x))) :
    (markedEvaluation G D hH).θ g
        (((chartPostcomp G α).app (op ((markedFunctor G).obj b))).toFunctor.obj x) =
      eqToHom (chart_obj_postcomp G α hF hH b x) ≫
        (Pseudofunctor.Grothendieck.map α).map ((markedEvaluation G A hF).θ g x) ≫
          eqToHom h₂ := by
  change _ = 𝟙 _ ≫ _ ≫ 𝟙 _
  rw [Category.id_comp, Category.comp_id]
  rfl

private theorem chart_vertical_inv {E B : Type*} [Category* E] [Category* B] (p : E ⥤ B)
    {x y : E} (i : x ≅ y) (c : B) (h : p.IsHomLift (𝟙 c) i.hom) :
    ∃ e, p.map i.inv = eqToHom e :=
  vertical_of_isHomLift (c := c) p i.inv inferInstance

private theorem marked_charts_square
    (N : StrictLiftData (PointedTorsorFamily.Kd A)
      ((Pseudofunctor.Grothendieck.forget A.action).op ⋙ markedFunctor G))
    (M : StrictLiftData (PointedTorsorFamily.Kd D)
      ((Pseudofunctor.Grothendieck.forget D.action).op ⋙ markedFunctor G))
    (iso : ∀ z : A.action.Grothendieckᵒᵖ, ((markedEvaluation G A hF).ev
      ((Pseudofunctor.Grothendieck.forget A.action).op.obj z)).obj (N.pt z) ≅
        (unopUnop A.action.Grothendieck).obj (op z))
    (hiso : ∀ z, (Pseudofunctor.Grothendieck.forget A.action).IsHomLift
      (𝟙 ((Pseudofunctor.Grothendieck.forget A.action).obj z.unop)) (iso z).hom)
    (hN : ∀ {z z' : A.action.Grothendieckᵒᵖ} (h : z ⟶ z'),
      ((iso z').hom ≫ (unopUnop A.action.Grothendieck).map h.op ≫ (iso z).inv) ≫
        ((markedEvaluation G A hF).ev
          ((Pseudofunctor.Grothendieck.forget A.action).op.obj z)).map (N.hom h) =
      (markedEvaluation G A hF).θ
        ((Pseudofunctor.Grothendieck.forget A.action).op.map h) (N.pt z'))
    (iso' : ∀ z : D.action.Grothendieckᵒᵖ, ((markedEvaluation G D hH).ev
      ((Pseudofunctor.Grothendieck.forget D.action).op.obj z)).obj (M.pt z) ≅
        (unopUnop D.action.Grothendieck).obj (op z))
    (hiso' : ∀ z, (Pseudofunctor.Grothendieck.forget D.action).IsHomLift
      (𝟙 ((Pseudofunctor.Grothendieck.forget D.action).obj z.unop)) (iso' z).hom)
    (hM : ∀ {z z' : D.action.Grothendieckᵒᵖ} (h : z ⟶ z'),
      ((iso' z').hom ≫ (unopUnop D.action.Grothendieck).map h.op ≫ (iso' z).inv) ≫
        ((markedEvaluation G D hH).ev
          ((Pseudofunctor.Grothendieck.forget D.action).op.obj z)).map (M.hom h) =
      (markedEvaluation G D hH).θ
        ((Pseudofunctor.Grothendieck.forget D.action).op.map h) (M.pt z')) :
    Nonempty (N.functor ⋙ stackActionQuotientTotalMap G α ≅
      (Pseudofunctor.Grothendieck.map α).op ⋙ M.functor) := by
  rw [chartPostcomp_eq]
  exact exists_functorIso_of_evaluations (markedEvaluation G A hF) (markedEvaluation G D hH)
    (chartPostcomp G α) (Pseudofunctor.Grothendieck.map α)
    (Pseudofunctor.Grothendieck.map_comp_forget α)
    (chart_obj_postcomp G α hF hH)
    (fun d _ _ ψ => chart_map_postcomp G α hF hH d ψ)
    (fun g x h₂ => chart_θ_postcomp G α hF hH g x h₂)
    (fun d _ _ ψ => vertical_of_isHomLift _ _ ((marked_sectionEvaluation G D hH).ev_lift d ψ))
    (Pseudofunctor.Grothendieck.map α).op (Pseudofunctor.Grothendieck.forget D.action).op
    (unopUnop A.action.Grothendieck) (unopUnop D.action.Grothendieck)
    (chartTargetIso G α) (chartTargetIso_vertical G α)
    N M iso (fun z => vertical_of_isHomLift _ _ (hiso z)) iso'
    (fun z => chart_vertical_inv _ _ _ (hiso' z)) hN hM
    (fun _ => coherentEquivariantMapFibreGroupoid G D hH _)

include hF hH in
/-- **Charts of the action quotients by marked trivial torsors.** For an equivariant map of
coherent actions, the group-labelled total categories of the two actions map fully faithfully to
the total categories of the quotients, compatibly with the maps. Their values have torsors with a
section, and every point whose torsor has a section is a value. -/
@[blueprint "stack_action_quotient_labelled_charts"]
theorem exists_stackActionQuotient_labelledCharts :
    ∃ (Φ : A.action.Grothendieckᵒᵖ ⥤ StackActionQuotientTotal G A)
      (Ψ : D.action.Grothendieckᵒᵖ ⥤ StackActionQuotientTotal G D),
      Φ.Full ∧ Φ.Faithful ∧ Ψ.Full ∧ Ψ.Faithful ∧
      Ψ ⋙ stackActionQuotientProjection G D =
        (Pseudofunctor.Grothendieck.forget D.action ⋙
          Grothendieck.forget (deloopedPresheaf (yonedaGrp.obj G))).op ⋙ unopUnop (Over S) ∧
      (∀ z, ∃ t : (Ψ.obj z).base.base ⟶ ((torsorTotalSpace G).obj (Ψ.obj z).base).X,
        t ≫ (Ψ.obj z).base.fiber.π = 𝟙 _) ∧
      (∀ z, ∃ t : (Φ.obj z).base.base ⟶ ((torsorTotalSpace G).obj (Φ.obj z).base).X,
        t ≫ (Φ.obj z).base.fiber.π = 𝟙 _) ∧
      (∀ y : StackActionQuotientTotal G A,
        (∃ t : y.base.base ⟶ ((torsorTotalSpace G).obj y.base).X, t ≫ y.base.fiber.π = 𝟙 _) →
          ∃ z, Nonempty (Φ.obj z ≅ y)) ∧
      (∀ y : StackActionQuotientTotal G D,
        (∃ t : y.base.base ⟶ ((torsorTotalSpace G).obj y.base).X, t ≫ y.base.fiber.π = 𝟙 _) →
          ∃ z, Nonempty (Ψ.obj z ≅ y)) ∧
      Nonempty (Φ ⋙ stackActionQuotientTotalMap G α ≅
        (Pseudofunctor.Grothendieck.map α).op ⋙ Ψ) := by
  obtain ⟨N, iso, hiso, hN, full, faithful, ess⟩ := exists_markedCharts G A hF
  obtain ⟨M, iso', hiso', hM, full', faithful', ess'⟩ := exists_markedCharts G D hH
  refine ⟨N.functor, M.functor, full, faithful, full', faithful', ?_, ?_, ?_, ess, ess', ?_⟩
  · have e : M.functor ⋙ stackActionQuotientProjection G D =
        ((Pseudofunctor.Grothendieck.forget D.action).op ⋙ markedFunctor G) ⋙
          Pseudofunctor.CoGrothendieck.forget (quotientSlice G.X (Over.mk (𝟙 S))) :=
      congrArg (· ⋙ Pseudofunctor.CoGrothendieck.forget (quotientSlice G.X (Over.mk (𝟙 S))))
        M.functor_forget
    refine e.trans (CategoryTheory.Functor.ext (fun _ => rfl) (fun a b f => ?_))
    rw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]
    exact markedHom_base G _
  · intro z
    have e : (M.functor.obj z).base =
        (markedFunctor G).obj ((Pseudofunctor.Grothendieck.forget D.action).op.obj z) :=
      Functor.congr_obj M.functor_forget z
    have key : ∀ y : Pseudofunctor.CoGrothendieck (quotientSlice G.X (Over.mk (𝟙 S))),
        y = (markedFunctor G).obj ((Pseudofunctor.Grothendieck.forget D.action).op.obj z) →
        ∃ t : y.base ⟶ ((torsorTotalSpace G).obj y).X, t ≫ y.fiber.π = 𝟙 _ := by
      rintro y rfl
      exact ⟨markedSection G _, markedSection_π G _⟩
    exact key _ e
  · intro z
    have e : (N.functor.obj z).base =
        (markedFunctor G).obj ((Pseudofunctor.Grothendieck.forget A.action).op.obj z) :=
      Functor.congr_obj N.functor_forget z
    have key : ∀ y : Pseudofunctor.CoGrothendieck (quotientSlice G.X (Over.mk (𝟙 S))),
        y = (markedFunctor G).obj ((Pseudofunctor.Grothendieck.forget A.action).op.obj z) →
        ∃ t : y.base ⟶ ((torsorTotalSpace G).obj y).X, t ≫ y.fiber.π = 𝟙 _ := by
      rintro y rfl
      exact ⟨markedSection G _, markedSection_π G _⟩
    exact key _ e
  · exact marked_charts_square G α hF hH N M iso hiso hN iso' hiso' hM

end Charts

section MarkedChartEval

universe uC vC wK wK' uD vD

private theorem assoc_eqToHom_labelled {E : Type*} [Category E] {a b c d e : E}
    (p : a ⟶ b) (q : b ⟶ c) (h : c = d) (h' : d = e) (h'' : c = e) :
    p ≫ q ≫ eqToHom h'' = (p ≫ q ≫ eqToHom h) ≫ eqToHom h' := by
  cases h; cases h'; simp

private noncomputable def strictLiftFunctorCopy {C : Type uC} [Category.{vC} C]
    {K : Cᵒᵖ ⥤ Cat.{wK, wK'}} {D : Type uD} [Category.{vD} D] {β : D ⥤ C}
    (L : StrictLiftData K β) : D ⥤ (strictPseudofunctor K).CoGrothendieck where
  obj d := ⟨β.obj d, L.pt d⟩
  map f := ⟨β.map f, L.hom f⟩
  map_id a := by
    refine Pseudofunctor.CoGrothendieck.Hom.ext _ _ (β.map_id a) ?_
    refine (L.hom_id a).trans ?_
    refine Eq.trans ?_ (congrArg (fun t => t ≫ eqToHom _)
      (strictPseudofunctor_mapId_inv_app K _ (L.pt a)).symm)
    exact (eqToHom_trans _ _).symm
  map_comp {a b c} f g := by
    refine Pseudofunctor.CoGrothendieck.Hom.ext _ _ (β.map_comp f g) ?_
    refine (L.hom_comp f g).trans ?_
    refine Eq.trans ?_ (congrArg (fun t => (L.hom f ≫ (K.map (β.map f).op).toFunctor.map
      (L.hom g) ≫ t) ≫ eqToHom _) (strictPseudofunctor_mapComp_inv_app K _ _ (L.pt c)).symm)
    exact assoc_eqToHom_labelled _ _ _ _ _

private theorem strictLiftFunctorCopy_obj {C : Type uC} [Category.{vC} C]
    {K : Cᵒᵖ ⥤ Cat.{wK, wK'}} {D : Type uD} [Category.{vD} D] {β : D ⥤ C}
    (L : StrictLiftData K β) (d : D) :
    (strictLiftFunctorCopy L).obj d = ⟨β.obj d, L.pt d⟩ := rfl

private theorem strictLiftFunctorCopy_map {C : Type uC} [Category.{vC} C]
    {K : Cᵒᵖ ⥤ Cat.{wK, wK'}} {D : Type uD} [Category.{vD} D] {β : D ⥤ C}
    (L : StrictLiftData K β) {a b : D} (f : a ⟶ b) :
    (strictLiftFunctorCopy L).map f =
      (⟨β.map f, L.hom f⟩ : (strictLiftFunctorCopy L).obj a ⟶ (strictLiftFunctorCopy L).obj b) := rfl

private theorem markedChart_labelledData {F : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1}}
    {A : CoherentGroupPresheafAction (yonedaGrp.obj G) F}
    (hF : ∀ U : (Over S)ᵒᵖ, IsGroupoid (F.obj ⟨U⟩))
    (N : StrictLiftData (PointedTorsorFamily.Kd A)
      ((Pseudofunctor.Grothendieck.forget A.action).op ⋙ markedFunctor G))
    (iso : ∀ z : A.action.Grothendieckᵒᵖ, ((markedEvaluation G A hF).ev
      ((Pseudofunctor.Grothendieck.forget A.action).op.obj z)).obj (N.pt z) ≅
        (unopUnop A.action.Grothendieck).obj (op z))
    (hiso : ∀ z, (Pseudofunctor.Grothendieck.forget A.action).IsHomLift
      (𝟙 ((Pseudofunctor.Grothendieck.forget A.action).obj z.unop)) (iso z).hom)
    (hN : ∀ {z z' : A.action.Grothendieckᵒᵖ} (h : z ⟶ z'),
      ((iso z').hom ≫ (unopUnop A.action.Grothendieck).map h.op ≫ (iso z).inv) ≫
        ((markedEvaluation G A hF).ev
          ((Pseudofunctor.Grothendieck.forget A.action).op.obj z)).map (N.hom h) =
      (markedEvaluation G A hF).θ
        ((Pseudofunctor.Grothendieck.forget A.action).op.map h) (N.pt z')) :
    ∃ (l : ∀ z : A.action.Grothendieckᵒᵖ,
          SchemeActionLabels G ((torsorTotalSpace G).obj
            ((strictLiftFunctorCopy N).obj z).base))
      (e : ∀ z : A.action.Grothendieckᵒᵖ,
        ((strictLiftFunctorCopy N).obj z).fiber.val.obj (l z) ≅ z.unop)
      (a : ∀ {z z' : A.action.Grothendieckᵒᵖ} (h : z ⟶ z'),
          l z' ⟶ (schemeActionLabelsMap G
            ((torsorTotalSpace G).map ((strictLiftFunctorCopy N).map h).base)).obj (l z)),
      (∀ z, (l z).base = z.unop.base ∧
        HEq ((l z).fiber.down.as ≫ ((strictLiftFunctorCopy N).obj z).base.fiber.π)
          (𝟙 z.unop.base.base.unop)) ∧
      (∀ z, (Pseudofunctor.Grothendieck.forget A.action).IsHomLift (𝟙 z.unop.base) (e z).hom) ∧
      (∀ {z z' : A.action.Grothendieckᵒᵖ} (h : z ⟶ z'),
        (e z').hom ≫ h.unop ≫ (e z).inv ≫
          (Functor.Fiber.fiberInclusion.map ((strictLiftFunctorCopy N).map h).fiber).app (l z) =
        ((strictLiftFunctorCopy N).obj z').fiber.val.map (a h)) := by
  refine ⟨fun z => markedLabel G ((Pseudofunctor.Grothendieck.forget A.action).op.obj z),
    fun z => iso z,
    fun h => markedArrow G ((Pseudofunctor.Grothendieck.forget A.action).op.map h), ?_, ?_, ?_⟩
  · intro z
    exact ⟨rfl, heq_of_eq (markedSection_π G _)⟩
  · intro z
    exact hiso z
  · intro z z' h
    change (iso z').hom ≫ h.unop ≫ (iso z).inv ≫
      (Functor.Fiber.fiberInclusion.map (N.hom h)).app
        (markedLabel G ((Pseudofunctor.Grothendieck.forget A.action).op.obj z)) =
      ((N.pt z').val).map (markedArrow G ((Pseudofunctor.Grothendieck.forget A.action).op.map h))
    have h1 : (unopUnop A.action.Grothendieck).map h.op = h.unop := by
      simpa using (CategoryTheory.unopUnop_map (C := A.action.Grothendieck) h.op)
    have hmap : ((markedEvaluation G A hF).ev
        ((Pseudofunctor.Grothendieck.forget A.action).op.obj z)).map (N.hom h) =
        (Functor.Fiber.fiberInclusion.map (N.hom h)).app
          (markedLabel G ((Pseudofunctor.Grothendieck.forget A.action).op.obj z)) := rfl
    have hθ : (markedEvaluation G A hF).θ
        ((Pseudofunctor.Grothendieck.forget A.action).op.map h) (N.pt z') =
        ((N.pt z').val).map (markedArrow G
          ((Pseudofunctor.Grothendieck.forget A.action).op.map h)) := rfl
    have h' := hN h
    rw [h1, hmap, hθ] at h'
    simpa only [Category.assoc] using h'

private theorem grothendieck_obj_eq_of_heq {C : Type*} [Category C]
    {F : C ⥤ Cat.{u, u}} {X Y : CategoryTheory.Grothendieck F}
    (hb : X.base = Y.base) (hf : HEq X.fiber Y.fiber) : X = Y := by
  rcases X with ⟨b, f⟩
  rcases Y with ⟨b', f'⟩
  dsimp only at hb hf
  subst hb
  exact congrArg (fun x => (⟨b, x⟩ : CategoryTheory.Grothendieck F)) (eq_of_heq hf)

private theorem ulift_discrete_heq {V W : Over S} (hV : V = W)
    {q : Over S} {p : V ⟶ q} {r : W ⟶ q}
    (h : p = eqToHom hV ≫ r) :
    HEq (show ULift.{u} (Discrete (V ⟶ q)) from ULift.up (Discrete.mk p))
        (show ULift.{u} (Discrete (W ⟶ q)) from ULift.up (Discrete.mk r)) := by
  subst hV
  simp only [eqToHom_refl, Category.id_comp] at h
  subst h
  exact HEq.refl _

private theorem markedChart_label_map_eq {F : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1}}
    {A : CoherentGroupPresheafAction (yonedaGrp.obj G) F}
    (y : StackActionQuotientTotal G A)
    (l : SchemeActionLabels G ((torsorTotalSpace G).obj y.base))
    (φ : markedTorsor G (y.fiber.val.obj l).base.base.unop ⟶ y.base)
    (hφs : markedSection G (y.fiber.val.obj l).base.base.unop ≫
        ((torsorTotalSpace G).map φ).hom =
      eqToHom (congrArg (fun b : Label => b.base.unop)
        (Functor.congr_obj y.fiber.property l)) ≫ l.fiber.down.as) :
    (schemeActionLabelsMap G ((torsorTotalSpace G).map φ)).obj
      (markedLabel G (op (y.fiber.val.obj l).base)) = l := by
  let z := y.fiber.val.obj l
  let hbase : z.base = l.base := Functor.congr_obj y.fiber.property l
  let hV : z.base.base.unop = l.base.base.unop :=
    congrArg (fun b : Label => b.base.unop) hbase
  apply grothendieck_obj_eq_of_heq
    (F := schemeActionPoints G ((torsorTotalSpace G).obj y.base).X ⋙ discreteCat.{u, u})
  · exact hbase
  · let p : z.base.base.unop ⟶ ((torsorTotalSpace G).obj y.base).X :=
      markedSection G z.base.base.unop ≫ ((torsorTotalSpace G).map φ).hom
    have hp : p = eqToHom hV ≫ l.fiber.down.as := hφs
    change HEq (show ULift.{u} (Discrete (z.base.base.unop ⟶ ((torsorTotalSpace G).obj y.base).X))
      from ULift.up (Discrete.mk p)) l.fiber
    exact ulift_discrete_heq hV hp

private theorem coGroth_hom_eq_of_fiber_heq {C : Type*} [Category C]
    {P : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{u, u + 1}}
    {X Y : Pseudofunctor.CoGrothendieck P} {f g : X ⟶ Y}
    (hb : f.base = g.base) (hf : HEq f.fiber g.fiber) : f = g := by
  rcases f with ⟨fb, ff⟩
  rcases g with ⟨gb, gf⟩
  dsimp only at hb hf
  subst hb
  obtain rfl := eq_of_heq hf
  rfl

private theorem delooped_eqToHom_fiber {b1 b2 : Label} (h : b1 = b2) :
    (show b2.base.unop ⟶ G.X from (eqToHom h).fiber) = 1 := by
  subst h
  rfl

private theorem delooped_eqToHom_base {b1 b2 : Label} (e : b1 = b2) :
    (eqToHom e).base.unop =
      eqToHom (congrArg (fun b : Label => b.base.unop) e.symm) := by
  subst e
  rfl

private theorem coGroth_hom_eq_of_fiber_heq_SAQ
    {F : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1}}
    {A : CoherentGroupPresheafAction (yonedaGrp.obj G) F}
    {X Y : StackActionQuotientTotal G A} {f g : X ⟶ Y}
    (hb : f.base = g.base) (hf : HEq f.fiber g.fiber) : f = g := by
  rcases f with ⟨fb, ff⟩
  rcases g with ⟨gb, gf⟩
  dsimp only at hb hf
  subst hb
  obtain rfl := eq_of_heq hf
  rfl

private theorem delooped_eqToHom_conj_base {b1 b2 c1 c2 : Label}
    (e1 : b1 = c1) (e2 : b2 = c2) (m : c1 ⟶ c2) (n : b1 ⟶ b2)
    (hn : n = eqToHom e1 ≫ m ≫ eqToHom e2.symm) :
    n.base.unop =
      eqToHom (congrArg (fun b : Label => b.base.unop) e2) ≫ m.base.unop ≫
        eqToHom (congrArg (fun b : Label => b.base.unop) e1).symm := by
  subst e1 e2 hn
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id]

private theorem schemeActionPoints_map_eqToHom {Q : Mod (Over S) G.X}
    {b1 b2 : Label} (h : b1 = b2) (q : (schemeActionPoints G Q.X).obj b1) :
    (schemeActionPoints G Q.X).map (eqToHom h) q =
      eqToHom (congrArg (fun b : Label => b.base.unop) h.symm) ≫ q := by
  let q' : b1.base.unop ⟶ Q.X := q
  change (show b2.base.unop ⟶ G.X from (eqToHom h).fiber) •
    ((eqToHom h).base.unop ≫ q') =
      eqToHom (congrArg (fun b : Label => b.base.unop) h.symm) ≫ q'
  have hfib : (show b2.base.unop ⟶ G.X from (eqToHom h).fiber) =
      (1 : b2.base.unop ⟶ G.X) := by
    subst h
    rfl
  rw [hfib, delooped_eqToHom_base G h]
  exact one_smul (b2.base.unop ⟶ G.X)
    (eqToHom (congrArg (fun b : Label => b.base.unop) h.symm) ≫ q')
private theorem smul_comp_π {Q : Mod (Over S) G.X} {B : Over S} (π : Q.X ⟶ B)
    [IsFppfGTorsor (G := G.X) π] {X : Over S} (g : X ⟶ G.X) (p : X ⟶ Q.X) :
    (g • p) ≫ π = p ≫ π := by
  rw [Hom.smul_def, Category.assoc, IsFppfGTorsor.actOver (G := G.X) (π := π)]
  rw [lift_snd_assoc]

private theorem pseudoGroth_base_eqToHom {B : Type*} [Category B]
    {P : LocallyDiscrete B ⥤ᵖ Cat.{u, u + 1}}
    {a b : Pseudofunctor.Grothendieck P} (h : a = b) :
    (eqToHom h).base = eqToHom (congrArg Pseudofunctor.Grothendieck.base h) := by
  subst h
  rfl

private theorem markedChart_label_nat_base {F : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1}}
    {A : CoherentGroupPresheafAction (yonedaGrp.obj G) F}
    (N : StrictLiftData (PointedTorsorFamily.Kd A)
      ((Pseudofunctor.Grothendieck.forget A.action).op ⋙ markedFunctor G))
    (y : StackActionQuotientTotal G A)
    (ℓ ℓ' : SchemeActionLabels G ((torsorTotalSpace G).obj y.base))
    (a : ℓ ⟶ ℓ')
    (b : (strictLiftFunctorCopy N).obj (op (y.fiber.val.obj ℓ)) ⟶ y)
    (b' : (strictLiftFunctorCopy N).obj (op (y.fiber.val.obj ℓ')) ⟶ y)
    (hbℓ : b.base.base =
      (eqToHom (congrArg (fun b : Label => b.base.unop)
        (Functor.congr_obj y.fiber.property ℓ)) ≫ ℓ.fiber.down.as) ≫ y.base.fiber.π)
    (hsℓ : markedSection G ((y.fiber.val.obj ℓ).base.base.unop) ≫
        ((torsorTotalSpace G).map b.base).hom =
      eqToHom (congrArg (fun b : Label => b.base.unop)
        (Functor.congr_obj y.fiber.property ℓ)) ≫ ℓ.fiber.down.as)
    (hbℓ' : b'.base.base =
      (eqToHom (congrArg (fun b : Label => b.base.unop)
        (Functor.congr_obj y.fiber.property ℓ')) ≫ ℓ'.fiber.down.as) ≫ y.base.fiber.π)
    (hsℓ' : markedSection G ((y.fiber.val.obj ℓ').base.base.unop) ≫
        ((torsorTotalSpace G).map b'.base).hom =
      eqToHom (congrArg (fun b : Label => b.base.unop)
        (Functor.congr_obj y.fiber.property ℓ')) ≫ ℓ'.fiber.down.as) :
    ((strictLiftFunctorCopy N).map (y.fiber.val.map a).op ≫ b).base = b'.base := by
  let z := y.fiber.val.obj ℓ
  let z' := y.fiber.val.obj ℓ'
  let hA : z ⟶ z' := y.fiber.val.map a
  let hbaseℓ : z.base = ℓ.base := Functor.congr_obj y.fiber.property ℓ
  let hbaseℓ' : z'.base = ℓ'.base := Functor.congr_obj y.fiber.property ℓ'
  let V : Over S := z.base.base.unop
  let V' : Over S := z'.base.base.unop
  let hV : V = ℓ.base.base.unop := congrArg (fun b : Label => b.base.unop) hbaseℓ
  let hV' : V' = ℓ'.base.base.unop := congrArg (fun b : Label => b.base.unop) hbaseℓ'
  have hΦbase : ((strictLiftFunctorCopy N).map hA.op).base =
      (markedFunctor G).map
        ((Pseudofunctor.Grothendieck.forget A.action).op.map hA.op) := by
    simpa using congrArg Pseudofunctor.CoGrothendieck.Hom.base
      (strictLiftFunctorCopy_map N hA.op)
  have hforget : (Pseudofunctor.Grothendieck.forget A.action).map hA =
      eqToHom hbaseℓ ≫ a.base ≫ eqToHom hbaseℓ'.symm :=
    Functor.congr_hom y.fiber.property a
  have hmarked : ((strictLiftFunctorCopy N).map hA.op).base.base =
      eqToHom hV' ≫ a.base.base.unop ≫ eqToHom hV.symm := by
    rw [hΦbase, markedFunctor_base]
    have hconj := delooped_eqToHom_conj_base G hbaseℓ hbaseℓ' a.base
      ((Pseudofunctor.Grothendieck.forget A.action).map hA) hforget
    simpa [hA] using hconj
  change ((strictLiftFunctorCopy N).map hA.op).base ≫ b.base = b'.base
  refine torsor_hom_ext_of_section G (x := markedTorsor G V') (y := y.base)
    (markedSection G V') (markedSection_π G V') _ _ ?_ ?_
  · change ((strictLiftFunctorCopy N).map hA.op).base.base ≫
      b.base.base = b'.base.base
    rw [hmarked, hbℓ, hbℓ']
    have hpt : a.base.base.unop ≫ ℓ.fiber.down.as ≫ y.base.fiber.π =
        ℓ'.fiber.down.as ≫ y.base.fiber.π := by
      letI : @IsFppfGTorsor S G.X y.base.base ((torsorTotalSpace G).obj y.base).X _
          ((torsorTotalSpace G).obj y.base).mod y.base.fiber.π := y.base.fiber.isTorsor
      have ha_fib : (show ℓ'.base.base.unop ⟶ G.X from a.base.fiber) •
          (a.base.base.unop ≫ ℓ.fiber.down.as) = ℓ'.fiber.down.as :=
        Discrete.eq_of_hom a.fiber
      have hsmul := smul_comp_π (G := G) (Q := (torsorTotalSpace G).obj y.base)
        (B := y.base.base) y.base.fiber.π
        (show ℓ'.base.base.unop ⟶ G.X from a.base.fiber)
        (a.base.base.unop ≫ ℓ.fiber.down.as)
      calc
        a.base.base.unop ≫ ℓ.fiber.down.as ≫ y.base.fiber.π
            = (a.base.base.unop ≫ ℓ.fiber.down.as) ≫ y.base.fiber.π :=
                (Category.assoc _ _ _).symm
        _ = ((show ℓ'.base.base.unop ⟶ G.X from a.base.fiber) •
              (a.base.base.unop ≫ ℓ.fiber.down.as)) ≫ y.base.fiber.π := by
                rw [← hsmul]
        _ = ℓ'.fiber.down.as ≫ y.base.fiber.π := by rw [ha_fib]
    have hcancel : eqToHom hV.symm ≫ eqToHom hV = 𝟙 (ℓ.base.base.unop) := by
      rw [eqToHom_trans, eqToHom_refl]
    calc
      eqToHom hV' ≫ a.base.base.unop ≫ eqToHom hV.symm ≫
          (eqToHom hV ≫ ℓ.fiber.down.as) ≫ y.base.fiber.π
        = eqToHom hV' ≫ a.base.base.unop ≫
            (eqToHom hV.symm ≫ eqToHom hV) ≫ ℓ.fiber.down.as ≫ y.base.fiber.π := by
            simp only [Category.assoc]
      _ = eqToHom hV' ≫ a.base.base.unop ≫ ℓ.fiber.down.as ≫ y.base.fiber.π := by
            rw [hcancel, Category.id_comp]
      _ = eqToHom hV' ≫ (a.base.base.unop ≫ ℓ.fiber.down.as ≫ y.base.fiber.π) := by
            simp only [Category.assoc]
      _ = eqToHom hV' ≫ (ℓ'.fiber.down.as ≫ y.base.fiber.π) := by rw [hpt]
      _ = (eqToHom hV' ≫ ℓ'.fiber.down.as) ≫ y.base.fiber.π :=
            (Category.assoc _ _ _).symm
  · let gLabel := (Pseudofunctor.Grothendieck.forget A.action).op.map hA.op
    have h1 : markedSection G V' ≫
        ((torsorTotalSpace G).map ((strictLiftFunctorCopy N).map hA.op).base).hom =
        markedPoint G gLabel := by
      rw [hΦbase]
      exact markedFunctor_section G gLabel
    have hmapcomp : (torsorTotalSpace G).map
        (((strictLiftFunctorCopy N).map hA.op).base ≫ b.base) =
        (torsorTotalSpace G).map ((strictLiftFunctorCopy N).map hA.op).base ≫
          (torsorTotalSpace G).map b.base :=
      (torsorTotalSpace G).map_comp _ _
    rw [hmapcomp, Mod.comp_hom', ← Category.assoc, h1]
    let Q : Mod (Over S) G.X := (torsorTotalSpace G).obj (markedTorsor G V)
    letI : ModObj G.X Q.X := Q.mod
    let f : Q.X ⟶ ((torsorTotalSpace G).obj y.base).X :=
      ((torsorTotalSpace G).map b.base).hom
    have hfmod : IsModHom G.X f := ((torsorTotalSpace G).map b.base).isModHom
    change (schemeActionPoints G Q.X).map gLabel.unop (markedSection G V) ≫ f =
      markedSection G V' ≫ ((torsorTotalSpace G).map b'.base).hom
    have hcomp : ∀ {A₁ B₁ C₁ : Label} (u : A₁ ⟶ B₁) (v : B₁ ⟶ C₁)
        (x : (schemeActionPoints G Q.X).obj A₁),
        (schemeActionPoints G Q.X).map (u ≫ v) x =
          (schemeActionPoints G Q.X).map v ((schemeActionPoints G Q.X).map u x) := by
      intro A₁ B₁ C₁ u v x
      rw [Functor.map_comp]
      rfl
    have hgl : gLabel.unop =
        eqToHom hbaseℓ ≫ a.base ≫ eqToHom hbaseℓ'.symm := by
      change (Pseudofunctor.Grothendieck.forget A.action).map hA = _
      exact hforget
    have hmapLabels : (schemeActionPoints G Q.X).map gLabel.unop (markedSection G V) =
        eqToHom hV' ≫ ((show ℓ'.base.base.unop ⟶ G.X from a.base.fiber) •
          (a.base.base.unop ≫ (eqToHom hV.symm ≫ markedSection G V))) := by
      rw [hgl]
      have hassoc : eqToHom hbaseℓ ≫ a.base ≫ eqToHom hbaseℓ'.symm =
          (eqToHom hbaseℓ ≫ a.base) ≫ eqToHom hbaseℓ'.symm :=
        (Category.assoc _ _ _).symm
      rw [hassoc]
      erw [hcomp (A₁ := z.base) (B₁ := ℓ'.base) (C₁ := z'.base)
        (u := eqToHom hbaseℓ ≫ a.base) (v := eqToHom hbaseℓ'.symm)]
      rw [hcomp (eqToHom hbaseℓ) a.base]
      rw [schemeActionPoints_map_eqToHom (G := G) (Q := Q) hbaseℓ (markedSection G V)]
      rw [schemeActionPoints_map_eqToHom (G := G) (Q := Q) hbaseℓ'.symm]
      change eqToHom (congrArg (fun b : Label => b.base.unop) hbaseℓ') ≫
        ((show ℓ'.base.base.unop ⟶ G.X from a.base.fiber) •
          (a.base.base.unop ≫ (eqToHom hV.symm ≫ (markedSection G V)))) =
        eqToHom hV' ≫ ((show ℓ'.base.base.unop ⟶ G.X from a.base.fiber) •
          (a.base.base.unop ≫ (eqToHom hV.symm ≫ markedSection G V)))
      rfl
    rw [hmapLabels]
    have hsmul := IsModHom.map_smul f
      (show ℓ'.base.base.unop ⟶ G.X from a.base.fiber)
      (a.base.base.unop ≫ (eqToHom hV.symm ≫ markedSection G V))
    rw [Category.assoc, hsmul]
    have hcancel : eqToHom hV.symm ≫ eqToHom hV = 𝟙 (ℓ.base.base.unop) := by
      rw [eqToHom_trans, eqToHom_refl]
    have hp_f : (a.base.base.unop ≫ (eqToHom hV.symm ≫ markedSection G V)) ≫ f =
        a.base.base.unop ≫ ℓ.fiber.down.as := by
      have hstep : (eqToHom hV.symm ≫ markedSection G V) ≫ f =
          eqToHom hV.symm ≫ (eqToHom hV ≫ ℓ.fiber.down.as) := by
        rw [Category.assoc, hsℓ]
      calc
        (a.base.base.unop ≫ (eqToHom hV.symm ≫ markedSection G V)) ≫ f
            = a.base.base.unop ≫ ((eqToHom hV.symm ≫ markedSection G V) ≫ f) :=
                (Category.assoc _ _ _).symm
        _ = a.base.base.unop ≫ (eqToHom hV.symm ≫ (eqToHom hV ≫ ℓ.fiber.down.as)) := by
              rw [hstep]
        _ = a.base.base.unop ≫ ((eqToHom hV.symm ≫ eqToHom hV) ≫ ℓ.fiber.down.as) := by
              rw [← Category.assoc (eqToHom hV.symm) (eqToHom hV) (ℓ.fiber.down.as)]
        _ = a.base.base.unop ≫ ℓ.fiber.down.as := by
              rw [hcancel, Category.id_comp]
    rw [hp_f]
    rw [show (show ℓ'.base.base.unop ⟶ G.X from a.base.fiber) •
        (a.base.base.unop ≫ ℓ.fiber.down.as) = ℓ'.fiber.down.as from
      Discrete.eq_of_hom a.fiber]
    exact hsℓ'.symm

private theorem markedChart_evalArrow_exists
    {F : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1}}
    {A : CoherentGroupPresheafAction (yonedaGrp.obj G) F}
    (hF : ∀ U : (Over S)ᵒᵖ, IsGroupoid (F.obj ⟨U⟩))
    (N : StrictLiftData (PointedTorsorFamily.Kd A)
      ((Pseudofunctor.Grothendieck.forget A.action).op ⋙ markedFunctor G))
    (iso : ∀ z : A.action.Grothendieckᵒᵖ, ((markedEvaluation G A hF).ev
      ((Pseudofunctor.Grothendieck.forget A.action).op.obj z)).obj (N.pt z) ≅
        (unopUnop A.action.Grothendieck).obj (op z))
    (hiso : ∀ z, (Pseudofunctor.Grothendieck.forget A.action).IsHomLift
      (𝟙 ((Pseudofunctor.Grothendieck.forget A.action).obj z.unop)) (iso z).hom) :
    ∀ (y : StackActionQuotientTotal G A)
      (ℓ : SchemeActionLabels G ((torsorTotalSpace G).obj y.base)),
      ∃ α : (strictLiftFunctorCopy N).obj (op (y.fiber.val.obj ℓ)) ⟶ y,
        α.base.base = (eqToHom (congrArg (fun b : Label => b.base.unop)
            (Functor.congr_obj y.fiber.property ℓ)) ≫ ℓ.fiber.down.as) ≫
              y.base.fiber.π ∧
        markedSection G ((y.fiber.val.obj ℓ).base.base.unop) ≫
            ((torsorTotalSpace G).map α.base).hom =
          eqToHom (congrArg (fun b : Label => b.base.unop)
            (Functor.congr_obj y.fiber.property ℓ)) ≫ ℓ.fiber.down.as ∧
        ∃ hlabel : (schemeActionLabelsMap G ((torsorTotalSpace G).map α.base)).obj
            (markedLabel G (op (y.fiber.val.obj ℓ).base)) = ℓ,
          (markedEv G A (op (y.fiber.val.obj ℓ).base)).map α.fiber =
            (iso (op (y.fiber.val.obj ℓ))).hom ≫
              eqToHom (congrArg y.fiber.val.obj hlabel.symm) := by
  intro y ℓ
  let z : A.action.Grothendieck := y.fiber.val.obj ℓ
  let hbase : z.base = ℓ.base := Functor.congr_obj y.fiber.property ℓ
  let V : Over S := z.base.base.unop
  let hV : V = ℓ.base.base.unop := congrArg (fun b : Label => b.base.unop) hbase
  let s : V ⟶ ((torsorTotalSpace G).obj y.base).X := eqToHom hV ≫ ℓ.fiber.down.as
  obtain ⟨φ, hφb, hφs⟩ := torsor_exists_hom_of_section G
    (markedSection G V) (markedSection_π G V) (s ≫ y.base.fiber.π) s rfl
  have hlabel := markedChart_label_map_eq G y ℓ φ hφs
  let x0 : CoherentEquivariantMaps G A
      ((torsorTotalSpace G).obj ((markedFunctor G).obj (op z.base))) := N.pt (op z)
  let ytgt : CoherentEquivariantMaps G A
      ((torsorTotalSpace G).obj ((markedFunctor G).obj (op z.base))) :=
    ((PointedTorsorFamily.Kd A).map φ.op).toFunctor.obj y.fiber
  have heval : (markedEv G A (op z.base)).obj ytgt = z := by
    change y.fiber.val.obj ((schemeActionLabelsMap G ((torsorTotalSpace G).map φ)).obj
      (markedLabel G (op z.base))) = y.fiber.val.obj ℓ
    exact congrArg y.fiber.val.obj hlabel
  let q : (markedEv G A (op z.base)).obj x0 ⟶ (markedEv G A (op z.base)).obj ytgt :=
    (iso (op z)).hom ≫ eqToHom heval.symm
  have hcond : Pseudofunctor.Grothendieck.Hom.base
      (𝟙 ((markedEv G A (op z.base)).obj x0)) ≫
      eqToHom ((Functor.congr_obj x0.property (markedLabel G (op z.base))).trans
        (Functor.congr_obj ytgt.property (markedLabel G (op z.base))).symm) =
      Pseudofunctor.Grothendieck.Hom.base q := by
    have hiso_base : (iso (op z)).hom.base =
        eqToHom (IsHomLift.domain_eq (Pseudofunctor.Grothendieck.forget A.action)
          (𝟙 ((Pseudofunctor.Grothendieck.forget A.action).obj (op z).unop))
          (iso (op z)).hom) := by
      have h := IsHomLift.fac' (Pseudofunctor.Grothendieck.forget A.action)
        (𝟙 ((Pseudofunctor.Grothendieck.forget A.action).obj (op z).unop))
        (iso (op z)).hom
      simpa using h
    change Pseudofunctor.Grothendieck.Hom.base
        (𝟙 ((markedEv G A (op z.base)).obj x0)) ≫ _ =
      Pseudofunctor.Grothendieck.Hom.base ((iso (op z)).hom ≫ eqToHom heval.symm)
    rw [Pseudofunctor.Grothendieck.categoryStruct_id_base,
      Pseudofunctor.Grothendieck.categoryStruct_comp_base, hiso_base,
      pseudoGroth_base_eqToHom heval.symm]
    simp only [Category.id_comp, eqToHom_trans]
  let hfill := markedEv_fill G A hF (op z.base)
    (x := x0) (y := ytgt) (e := (markedEv G A (op z.base)).obj x0)
    (p := 𝟙 _) (q := q) hcond
  refine ⟨⟨φ, hfill.choose⟩, ?_, ?_, ?_⟩
  · exact hφb
  · exact hφs
  · refine ⟨hlabel, ?_⟩
    have hξ : (markedEv G A (op z.base)).map hfill.choose = q := by
      simpa using hfill.choose_spec.1
    rw [hξ]

private noncomputable def markedChart_evalArrow
    {F : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1}}
    {A : CoherentGroupPresheafAction (yonedaGrp.obj G) F}
    (hF : ∀ U : (Over S)ᵒᵖ, IsGroupoid (F.obj ⟨U⟩))
    (N : StrictLiftData (PointedTorsorFamily.Kd A)
      ((Pseudofunctor.Grothendieck.forget A.action).op ⋙ markedFunctor G))
    (iso : ∀ z : A.action.Grothendieckᵒᵖ, ((markedEvaluation G A hF).ev
      ((Pseudofunctor.Grothendieck.forget A.action).op.obj z)).obj (N.pt z) ≅
        (unopUnop A.action.Grothendieck).obj (op z))
    (hiso : ∀ z, (Pseudofunctor.Grothendieck.forget A.action).IsHomLift
      (𝟙 ((Pseudofunctor.Grothendieck.forget A.action).obj z.unop)) (iso z).hom)
    (y : StackActionQuotientTotal G A)
    (ℓ : SchemeActionLabels G ((torsorTotalSpace G).obj y.base)) :
    (strictLiftFunctorCopy N).obj (op (y.fiber.val.obj ℓ)) ⟶ y :=
  (markedChart_evalArrow_exists (G := G) hF N iso hiso y ℓ).choose

private theorem markedChart_evalArrow_spec
    {F : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1}}
    {A : CoherentGroupPresheafAction (yonedaGrp.obj G) F}
    (hF : ∀ U : (Over S)ᵒᵖ, IsGroupoid (F.obj ⟨U⟩))
    (N : StrictLiftData (PointedTorsorFamily.Kd A)
      ((Pseudofunctor.Grothendieck.forget A.action).op ⋙ markedFunctor G))
    (iso : ∀ z : A.action.Grothendieckᵒᵖ, ((markedEvaluation G A hF).ev
      ((Pseudofunctor.Grothendieck.forget A.action).op.obj z)).obj (N.pt z) ≅
        (unopUnop A.action.Grothendieck).obj (op z))
    (hiso : ∀ z, (Pseudofunctor.Grothendieck.forget A.action).IsHomLift
      (𝟙 ((Pseudofunctor.Grothendieck.forget A.action).obj z.unop)) (iso z).hom)
    (y : StackActionQuotientTotal G A)
    (ℓ : SchemeActionLabels G ((torsorTotalSpace G).obj y.base)) :
    (markedChart_evalArrow G hF N iso hiso y ℓ).base.base =
        (eqToHom (congrArg (fun b : Label => b.base.unop)
            (Functor.congr_obj y.fiber.property ℓ)) ≫ ℓ.fiber.down.as) ≫
              y.base.fiber.π ∧
      markedSection G ((y.fiber.val.obj ℓ).base.base.unop) ≫
          ((torsorTotalSpace G).map (markedChart_evalArrow G hF N iso hiso y ℓ).base).hom =
        eqToHom (congrArg (fun b : Label => b.base.unop)
          (Functor.congr_obj y.fiber.property ℓ)) ≫ ℓ.fiber.down.as ∧
      ∃ hlabel : (schemeActionLabelsMap G ((torsorTotalSpace G).map
            (markedChart_evalArrow G hF N iso hiso y ℓ).base)).obj
          (markedLabel G (op (y.fiber.val.obj ℓ).base)) = ℓ,
        (markedEv G A (op (y.fiber.val.obj ℓ).base)).map
            (markedChart_evalArrow G hF N iso hiso y ℓ).fiber =
          (iso (op (y.fiber.val.obj ℓ))).hom ≫
            eqToHom (congrArg y.fiber.val.obj hlabel.symm) :=
  (markedChart_evalArrow_exists (G := G) hF N iso hiso y ℓ).choose_spec

private theorem markedChart_evalArrow_base
    {F : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1}}
    {A : CoherentGroupPresheafAction (yonedaGrp.obj G) F}
    (hF : ∀ U : (Over S)ᵒᵖ, IsGroupoid (F.obj ⟨U⟩))
    (N : StrictLiftData (PointedTorsorFamily.Kd A)
      ((Pseudofunctor.Grothendieck.forget A.action).op ⋙ markedFunctor G))
    (iso : ∀ z : A.action.Grothendieckᵒᵖ, ((markedEvaluation G A hF).ev
      ((Pseudofunctor.Grothendieck.forget A.action).op.obj z)).obj (N.pt z) ≅
        (unopUnop A.action.Grothendieck).obj (op z))
    (hiso : ∀ z, (Pseudofunctor.Grothendieck.forget A.action).IsHomLift
      (𝟙 ((Pseudofunctor.Grothendieck.forget A.action).obj z.unop)) (iso z).hom)
    (y : StackActionQuotientTotal G A)
    (ℓ : SchemeActionLabels G ((torsorTotalSpace G).obj y.base)) :
    (markedChart_evalArrow G hF N iso hiso y ℓ).base.base =
        (eqToHom (congrArg (fun b : Label => b.base.unop)
            (Functor.congr_obj y.fiber.property ℓ)) ≫ ℓ.fiber.down.as) ≫
              y.base.fiber.π :=
  (markedChart_evalArrow_spec G hF N iso hiso y ℓ).1

private theorem markedChart_evalArrow_section
    {F : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1}}
    {A : CoherentGroupPresheafAction (yonedaGrp.obj G) F}
    (hF : ∀ U : (Over S)ᵒᵖ, IsGroupoid (F.obj ⟨U⟩))
    (N : StrictLiftData (PointedTorsorFamily.Kd A)
      ((Pseudofunctor.Grothendieck.forget A.action).op ⋙ markedFunctor G))
    (iso : ∀ z : A.action.Grothendieckᵒᵖ, ((markedEvaluation G A hF).ev
      ((Pseudofunctor.Grothendieck.forget A.action).op.obj z)).obj (N.pt z) ≅
        (unopUnop A.action.Grothendieck).obj (op z))
    (hiso : ∀ z, (Pseudofunctor.Grothendieck.forget A.action).IsHomLift
      (𝟙 ((Pseudofunctor.Grothendieck.forget A.action).obj z.unop)) (iso z).hom)
    (y : StackActionQuotientTotal G A)
    (ℓ : SchemeActionLabels G ((torsorTotalSpace G).obj y.base)) :
    markedSection G ((y.fiber.val.obj ℓ).base.base.unop) ≫
        ((torsorTotalSpace G).map (markedChart_evalArrow G hF N iso hiso y ℓ).base).hom =
      eqToHom (congrArg (fun b : Label => b.base.unop)
        (Functor.congr_obj y.fiber.property ℓ)) ≫ ℓ.fiber.down.as :=
  (markedChart_evalArrow_spec G hF N iso hiso y ℓ).2.1

private theorem markedChart_evalArrow_label
    {F : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1}}
    {A : CoherentGroupPresheafAction (yonedaGrp.obj G) F}
    (hF : ∀ U : (Over S)ᵒᵖ, IsGroupoid (F.obj ⟨U⟩))
    (N : StrictLiftData (PointedTorsorFamily.Kd A)
      ((Pseudofunctor.Grothendieck.forget A.action).op ⋙ markedFunctor G))
    (iso : ∀ z : A.action.Grothendieckᵒᵖ, ((markedEvaluation G A hF).ev
      ((Pseudofunctor.Grothendieck.forget A.action).op.obj z)).obj (N.pt z) ≅
        (unopUnop A.action.Grothendieck).obj (op z))
    (hiso : ∀ z, (Pseudofunctor.Grothendieck.forget A.action).IsHomLift
      (𝟙 ((Pseudofunctor.Grothendieck.forget A.action).obj z.unop)) (iso z).hom)
    (y : StackActionQuotientTotal G A)
    (ℓ : SchemeActionLabels G ((torsorTotalSpace G).obj y.base)) :
    (schemeActionLabelsMap G ((torsorTotalSpace G).map
        (markedChart_evalArrow G hF N iso hiso y ℓ).base)).obj
      (markedLabel G (op (y.fiber.val.obj ℓ).base)) = ℓ :=
  (markedChart_evalArrow_spec G hF N iso hiso y ℓ).2.2.choose

private theorem markedChart_evalArrow_ev
    {F : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1}}
    {A : CoherentGroupPresheafAction (yonedaGrp.obj G) F}
    (hF : ∀ U : (Over S)ᵒᵖ, IsGroupoid (F.obj ⟨U⟩))
    (N : StrictLiftData (PointedTorsorFamily.Kd A)
      ((Pseudofunctor.Grothendieck.forget A.action).op ⋙ markedFunctor G))
    (iso : ∀ z : A.action.Grothendieckᵒᵖ, ((markedEvaluation G A hF).ev
      ((Pseudofunctor.Grothendieck.forget A.action).op.obj z)).obj (N.pt z) ≅
        (unopUnop A.action.Grothendieck).obj (op z))
    (hiso : ∀ z, (Pseudofunctor.Grothendieck.forget A.action).IsHomLift
      (𝟙 ((Pseudofunctor.Grothendieck.forget A.action).obj z.unop)) (iso z).hom)
    (y : StackActionQuotientTotal G A)
    (ℓ : SchemeActionLabels G ((torsorTotalSpace G).obj y.base)) :
    (markedEv G A (op (y.fiber.val.obj ℓ).base)).map
        (markedChart_evalArrow G hF N iso hiso y ℓ).fiber =
      (iso (op (y.fiber.val.obj ℓ))).hom ≫
        eqToHom (congrArg y.fiber.val.obj
          (markedChart_evalArrow_label G hF N iso hiso y ℓ).symm) :=
  (markedChart_evalArrow_spec G hF N iso hiso y ℓ).2.2.choose_spec

private theorem schemeActionLabels_hom_ext {Q : Mod (Over S) G.X}
    {X Y : SchemeActionLabels G Q} {f g : X ⟶ Y} (h : f.base = g.base) : f = g := by
  apply CategoryTheory.Grothendieck.ext f g h
  exact _root_.HodgeAtoms.uliftDiscrete_hom_subsingleton _ _

/-- A marked chart over the base with initial marks, their evaluation
isomorphisms, lifted label arrows and pointwise evaluation arrows. -/
theorem exists_markedChart_witnesses
    {F : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1}}
    (A : CoherentGroupPresheafAction (yonedaGrp.obj G) F)
    (hF : ∀ U : (Over S)ᵒᵖ, IsGroupoid (F.obj ⟨U⟩)) :
    ∃ (Φ : A.action.Grothendieckᵒᵖ ⥤ StackActionQuotientTotal G A)
      (l : ∀ z : A.action.Grothendieck,
        SchemeActionLabels G ((torsorTotalSpace G).obj (Φ.obj (op z)).base))
      (i : ∀ z, (Φ.obj (op z)).fiber.val.obj (l z) ≅ z)
      (base : ∀ z, (l z).base = z.base)
      (b : ∀ (y : StackActionQuotientTotal G A)
        (k : SchemeActionLabels G ((torsorTotalSpace G).obj y.base)),
        Φ.obj (op (y.fiber.val.obj k)) ⟶ y),
      Φ ⋙ stackActionQuotientProjection G A =
        (Pseudofunctor.Grothendieck.forget A.action ⋙
          Grothendieck.forget (deloopedPresheaf (yonedaGrp.obj G))).op ⋙ unopUnop (Over S) ∧
      Nonempty (∀ z, IsInitial (l z)) ∧
      (∀ z, ∃ s : (Φ.obj (op z)).base.base ⟶ ((torsorTotalSpace G).obj (Φ.obj (op z)).base).X,
        s ≫ (Φ.obj (op z)).base.fiber.π = 𝟙 _) ∧
      (∀ z, HEq ((l z).fiber.down.as ≫ (Φ.obj (op z)).base.fiber.π) (𝟙 z.base.base.unop)) ∧
      (∀ z, (Pseudofunctor.Grothendieck.forget A.action).IsHomLift (𝟙 z.base) (i z).hom) ∧
      (∀ {z z' : A.action.Grothendieck} (h : z ⟶ z'),
        ∃ a : l z ⟶ (schemeActionLabelsMap G ((torsorTotalSpace G).map (Φ.map h.op).base)).obj (l z'),
          a.base = eqToHom (base z) ≫ h.base ≫ eqToHom (base z').symm ∧
          ((i z).hom ≫ h ≫ (i z').inv) ≫ (Functor.Fiber.fiberInclusion.map
            (Φ.map h.op).fiber).app (l z') = (Φ.obj (op z)).fiber.val.map a) ∧
      (∀ y k, HEq (b y k).base.base (k.fiber.down.as ≫ y.base.fiber.π)) ∧
      (∀ y k, ∃ e : (schemeActionLabelsMap G ((torsorTotalSpace G).map (b y k).base)).obj
            (l (y.fiber.val.obj k)) = k,
        (Functor.Fiber.fiberInclusion.map (b y k).fiber).app (l (y.fiber.val.obj k)) =
          (i (y.fiber.val.obj k)).hom ≫ eqToHom (congrArg y.fiber.val.obj e.symm)) := by
  obtain ⟨N, iso, hiso, hN, -, -, -⟩ := exists_markedCharts G A hF
  refine ⟨strictLiftFunctorCopy N, fun z => markedLabel G (op z.base), fun z => iso (op z),
    fun _ => rfl, markedChart_evalArrow G hF N iso hiso, ?_,
    ⟨fun z => markedInitial G (op z.base)⟩, fun z => ⟨markedSection G _, markedSection_π G _⟩,
    fun z => heq_of_eq (markedSection_π G _), fun z => hiso (op z), ?_, ?_, ?_⟩
  · refine CategoryTheory.Functor.ext (fun _ => rfl) (fun _ _ h => ?_)
    rw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]
    exact markedFunctor_base G h.unop.base.op
  · intro z z' h
    refine ⟨markedArrow G h.base.op, ?_, hN h.op⟩
    exact ((Category.id_comp h.base).symm.trans
      (congrArg (𝟙 _ ≫ ·) (Category.comp_id h.base).symm))
  · intro y k
    rw [markedChart_evalArrow_base, Category.assoc]
    exact CategoryTheory.eqToHom_comp_heq (k.fiber.down.as ≫ y.base.fiber.π)
      (congrArg (fun t : Label => t.base.unop) (Functor.congr_obj y.fiber.property k))
  · intro y k
    exact (markedChart_evalArrow_spec G hF N iso hiso y k).2.2

end MarkedChartEval

end HodgeAtoms.Stack
