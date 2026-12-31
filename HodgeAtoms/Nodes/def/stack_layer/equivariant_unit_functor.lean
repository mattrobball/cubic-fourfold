module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_total_public.stackActionQuotientProjection
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_unit
public import HodgeAtoms.Nodes.«def».stack_layer.trivial_torsor_functor
public import HodgeAtoms.Nodes.«def».stack_layer.section_evaluation_cartesian
public import HodgeAtoms.Nodes.«def».stack_layer.action_section_functor
import HodgeAtoms.Nodes.«def».stack_layer.grothendieck_section_functor
import HodgeAtoms.Nodes.«def».stack_layer.grothendieck_cancel
import HodgeAtoms.Nodes.Concepts.coherent_equivariant_map_fibre_groupoid
import HodgeAtoms.Nodes.Concepts.pointed_torsor_equivariant_object_reconstruction

/-! # The functor from a stack to the total category of its action quotient

A point of `F` over `U` is sent to the trivial torsor on `U` with the equivariant map whose value
at the unit section is the point. -/

public noncomputable section

open CategoryTheory Opposite AlgebraicGeometry Limits
open scoped MonObj Bicategory Pseudofunctor.StrongTrans

set_option backward.isDefEq.respectTransparency false

namespace HodgeAtoms.Stack

universe u

variable {S : Scheme.{u}} {G : Grp (Over S)}
  {F : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1}}
  (A : CoherentGroupPresheafAction (yonedaGrp.obj G) F)
  (hF : ∀ U : (Over S)ᵒᵖ, IsGroupoid (F.obj ⟨U⟩))

/-- An object of the total category has a section at which its equivariant map takes the value `z`. -/
private def IsMarkedBy (y : StackActionQuotientTotal G A) (z : F.CoGrothendieck) : Prop :=
  ∃ t : y.base.base ⟶ ((torsorTotalSpace G).obj y.base).X, t ≫ y.base.fiber.π = 𝟙 _ ∧
    ∃ i : (Functor.Fiber.fiberInclusion.obj y.fiber).obj (unitLabel t) ≅
      (actionSectionFunctor A hF).obj (op z), ∃ h, i.hom.base = eqToHom h

theorem torsorTotalSpace_map_π
    {x y : Pseudofunctor.CoGrothendieck (quotientSlice G.X (Over.mk (𝟙 S)))} (f : x ⟶ y) :
    ((torsorTotalSpace G).map f).hom ≫ y.fiber.π = x.fiber.π ≫ f.base := by
  let m : QuotientStackHom x.fiber (QuotientStack.pullbackObj f.base y.fiber) := f.fiber
  change (m.u ≫ pullback.fst y.fiber.π f.base) ≫ y.fiber.π = _
  rw [Category.assoc, pullback.condition, ← Category.assoc]
  exact congrArg (· ≫ f.base) m.overT

include hF in
/-- An arrow of equivariant maps compares values at a section and at its image. -/
private theorem exists_value_iso {Q R : Mod (Over S) G.X} (a : Q ⟶ R)
    {x : CoherentEquivariantMaps G A Q} {y : CoherentEquivariantMaps G A R}
    (ξ : x ⟶ (coherentEquivariantMapsPrecomp G A a).obj y) {U : Over S} (t : U ⟶ Q.X)
    {V : Over S} (h : V = U) (t' : V ⟶ R.X) (ht : t' = eqToHom h ≫ t ≫ a.hom) :
    ∃ i : (Functor.Fiber.fiberInclusion.obj x).obj (unitLabel t) ≅
      (Functor.Fiber.fiberInclusion.obj y).obj (unitLabel t'), ∃ h, i.hom.base = eqToHom h := by
  subst h
  rw [eqToHom_refl, Category.id_comp] at ht
  subst ht
  have : ∀ z, IsGroupoid (A.action.obj z) := fun z => action_fiber_isGroupoid A hF z.as
  have h := (Functor.congr_obj x.property (unitLabel t)).trans
    (Functor.congr_obj ((coherentEquivariantMapsPrecomp G A a).obj y).property (unitLabel t)).symm
  have hb := PointedTorsorFamily.hom_app_base A ξ (unitLabel t) h
  have := groth_isIso_of_vertical A.action
    ((Functor.Fiber.fiberInclusion.map ξ).app (unitLabel t)) h hb
  exact ⟨asIso ((Functor.Fiber.fiberInclusion.map ξ).app (unitLabel t)), h, hb⟩

private theorem trans_vertical {B : Type*} [Category* B] {P : LocallyDiscrete B ⥤ᵖ Cat.{u, u + 1}}
    {a b c : Pseudofunctor.Grothendieck P} (i : a ≅ b) (j : b ≅ c)
    (hi : ∃ h, i.hom.base = eqToHom h) (hj : ∃ h, j.hom.base = eqToHom h) :
    ∃ h, (i ≪≫ j).hom.base = eqToHom h := by
  obtain ⟨h, hi⟩ := hi
  obtain ⟨h', hj⟩ := hj
  exact ⟨h.trans h', (congrArg₂ (· ≫ ·) hi hj).trans (eqToHom_trans _ _)⟩

private theorem symm_vertical {B : Type*} [Category* B] {P : LocallyDiscrete B ⥤ᵖ Cat.{u, u + 1}}
    {a b : Pseudofunctor.Grothendieck P} (i : a ≅ b) (hi : ∃ h, i.hom.base = eqToHom h) :
    ∃ h, i.symm.hom.base = eqToHom h := by
  obtain ⟨h, hi⟩ := hi
  refine ⟨h.symm, ?_⟩
  have e : i.hom.base ≫ i.inv.base = 𝟙 _ :=
    congrArg (Pseudofunctor.Grothendieck.forget P).map i.hom_inv_id
  rw [hi] at e
  exact (cancel_epi (eqToHom h)).1 (e.trans (by simp))

/-- Being marked by `z` only depends on the object up to vertical isomorphism. -/
private theorem IsMarkedBy.of_arrow {x y : StackActionQuotientTotal G A} {z : F.CoGrothendieck}
    (hx : IsMarkedBy A hF x z) (n : x ⟶ y) (h : x.base.base = y.base.base)
    (hn : n.base.base = eqToHom h) : IsMarkedBy A hF y z := by
  obtain ⟨t, ht, i, hi⟩ := hx
  obtain ⟨j, hj⟩ := exists_value_iso A hF ((torsorTotalSpace G).map n.base) n.fiber t h.symm _ rfl
  refine ⟨_, ?_, j.symm ≪≫ i, trans_vertical _ _ (symm_vertical j hj) hi⟩
  rw [Category.assoc, Category.assoc, torsorTotalSpace_map_π, reassoc_of% ht, hn, eqToHom_trans,
    eqToHom_refl]

private theorem value_eq {Q : Mod (Over S) G.X} {V U : Over S} (h : V = U) (t : V ⟶ Q.X)
    (f : CoherentEquivariantMaps G A Q) (x : F.obj ⟨op U⟩)
    (i : (Functor.Fiber.fiberInclusion.obj f).obj (unitLabel t) ≅
      (actionSectionFunctor A hF).obj (op ⟨U, x⟩)) (hi : ∃ h, i.hom.base = eqToHom h) :
    Nonempty ((eqToHom (congrArg (fun V => F.obj ⟨op V⟩) h)).toFunctor.obj
      (coherentEquivariantMap_at G A Q V t f) ≅ x) := by
  subst h
  obtain ⟨_, hi⟩ := hi
  exact (nonempty_fiberIso_iff_actionSectionFunctor A hF (f.val.obj (unitLabel t)) V x
    (Functor.congr_obj f.property (unitLabel t)) _).2 ⟨i, hi⟩

private theorem fiber_eq {y : StackActionQuotientTotal G A} {z : F.CoGrothendieck}
    (hy : IsMarkedBy A hF y z) (h : y.base.base = z.base) :
    ∃ t : y.base.base ⟶ ((torsorTotalSpace G).obj y.base).X, t ≫ y.base.fiber.π = 𝟙 _ ∧
      Nonempty ((eqToHom (congrArg (fun V => F.obj ⟨op V⟩) h)).toFunctor.obj
        (coherentEquivariantMap_at G A ((torsorTotalSpace G).obj y.base) y.base.base t y.fiber) ≅
          z.fiber) := by
  obtain ⟨t, ht, i, hi⟩ := hy
  exact ⟨t, ht, value_eq A hF h t y.fiber z.fiber i hi⟩

private theorem conj_op_map {C B : Type*} [Category* C] [Category* B] (J : Cᵒᵖ ⥤ B)
    {a b c d : C} (f : a ⟶ b) (g : c ⟶ d) (ha : c = a) (hb : b = d)
    (e : g = eqToHom ha ≫ f ≫ eqToHom hb) {p q : B} (h₁ : p = J.obj (op b))
    (h₂ : J.obj (op a) = q) (h₁' : p = J.obj (op d)) (h₂' : J.obj (op c) = q) :
    eqToHom h₁ ≫ J.map f.op ≫ eqToHom h₂ = eqToHom h₁' ≫ J.map g.op ≫ eqToHom h₂' := by
  subst ha hb e
  simp

/-- Every point over the base of a torsor with a section is the value of an equivariant map. -/
private theorem exists_marked {Q : Mod (Over S) G.X} {B : Over S} (π : Q.X ⟶ B)
    [IsFppfGTorsor (G := G.X) π] (t : B ⟶ Q.X) (ht : t ≫ π = 𝟙 B) (z : F.CoGrothendieck)
    (h : B = z.base) :
    ∃ x : CoherentEquivariantMaps G A Q,
      ∃ i : (Functor.Fiber.fiberInclusion.obj x).obj (unitLabel t) ≅
        (actionSectionFunctor A hF).obj (op z), ∃ h, i.hom.base = eqToHom h := by
  obtain ⟨U, v⟩ := z
  dsimp only at h
  subst h
  let p := (pointedTorsorEquivariantObjectReconstruction G Q π t ht A v).1
  obtain ⟨i, hi⟩ := (nonempty_fiberIso_iff_actionSectionFunctor A hF (p.1.val.obj (unitLabel t)) B v
    (Functor.congr_obj p.1.property (unitLabel t)) _).1 ⟨p.2⟩
  exact ⟨p.1, i, _, hi⟩

include hF in
/-- The functor from the total category of a stack in groupoids `F` with an action of `G` to the
total category of the quotient, sending a point to the trivial torsor with the equivariant map
through that point. -/
@[blueprint "equivariant_unit_functor"]
theorem exists_equivariantUnitFunctor
    [IsAffineHom G.X.hom] [Flat G.X.hom] [LocallyOfFinitePresentation G.X.hom] :
    ∃ Φ : F.CoGrothendieck ⥤ StackActionQuotientTotal G A,
      Φ ⋙ stackActionQuotientProjection G A = Pseudofunctor.CoGrothendieck.forget F ∧
      ∀ (z : F.CoGrothendieck) (y : StackActionQuotientTotal G A) (n : Φ.obj z ⟶ y)
        (h : (Φ.obj z).base.base = y.base.base) (_ : n.base.base = eqToHom h)
        (h' : y.base.base = z.base),
        ∃ t : y.base.base ⟶ ((torsorTotalSpace G).obj y.base).X, t ≫ y.base.fiber.π = 𝟙 _ ∧
          Nonempty ((eqToHom (congrArg (fun V => F.obj ⟨op V⟩) h')).toFunctor.obj
            (coherentEquivariantMap_at G A ((torsorTotalSpace G).obj y.base) y.base.base t
              y.fiber) ≅ z.fiber) := by
  let β := Pseudofunctor.CoGrothendieck.forget F ⋙ trivialTorsorFunctor G
  let s : PointedTorsorFamily β := (trivialTorsorPointedFamily G).comp _
  have hβ : β ⋙ Pseudofunctor.CoGrothendieck.forget _ = Pseudofunctor.CoGrothendieck.forget F :=
    congrArg (Pseudofunctor.CoGrothendieck.forget F ⋙ ·) (trivialTorsorFunctor_forget G)
  have hT := actionSectionFunctor_forget A hF
  have key : ∀ z : F.CoGrothendieck,
      ∃ x : CoherentEquivariantMaps G A ((torsorTotalSpace G).obj (β.obj z)),
        ∃ i : (Functor.Fiber.fiberInclusion.obj x).obj (unitLabel (s.sec z)) ≅ (actionSectionFunctor A hF).obj (op z),
          ∃ h, i.hom.base = eqToHom h := by
    intro z
    have : @IsFppfGTorsor S G.X (β.obj z).base ((torsorTotalSpace G).obj (β.obj z)).X _
      ((torsorTotalSpace G).obj (β.obj z)).mod (β.obj z).fiber.π := (β.obj z).fiber.isTorsor
    exact exists_marked A hF (β.obj z).fiber.π (s.sec z) (s.sec_π z) z (Functor.congr_obj hβ z)
  choose x i hx hi using key
  obtain ⟨L, hL⟩ := s.exists_strictLiftData A hF (actionSectionFunctor A hF) x i hx hi
    (fun z => (Functor.congr_obj hT (op z)).trans (congrArg (fun U => (yonedaGrp.obj
      G).singleObjSection.toFunctor.obj (op U)) (Functor.congr_obj hβ z).symm))
    (fun {a b} f => by
      have e : (β.map f).base = eqToHom (Functor.congr_obj hβ a) ≫ f.base ≫
        eqToHom (Functor.congr_obj hβ b).symm := Functor.congr_hom hβ f
      exact (Functor.congr_hom hT f.op).trans
        (conj_op_map (yonedaGrp.obj G).singleObjSection.toFunctor f.base (β.map f).base _ _ e
          _ _ _ _))
  refine ⟨L.functor, (congrArg (· ⋙ Pseudofunctor.CoGrothendieck.forget _)
    L.functor_forget).trans hβ, fun z y n h hn h' => ?_⟩
  refine fiber_eq A hF (IsMarkedBy.of_arrow A hF ?_ n h hn) h'
  rw [L.functor_obj, hL]
  exact ⟨s.sec z, s.sec_π z, i z, hx z, hi z⟩

theorem isHomLift_of_eqToHom {E B : Type*} [Category* E] [Category* B] (p : E ⥤ B) {a b : E}
    (i : a ⟶ b) {c : B} (h : p.obj a = p.obj b) (hi : p.map i = eqToHom h) (hb : p.obj b = c) :
    p.IsHomLift (𝟙 c) i := by
  subst hb
  exact IsHomLift.of_fac' _ _ _ h rfl (hi.trans (by simp))

private theorem isHomLift_eqToIso_trans {E B : Type*} [Category* E] [Category* B] (p : E ⥤ B)
    {a b c : E} (h : a = b) (i : b ≅ c) {d : B} (hi : p.IsHomLift (𝟙 d) i.hom) :
    p.IsHomLift (𝟙 d) (eqToIso h ≪≫ i).hom := by
  subst h
  rwa [eqToIso_refl, Iso.refl_trans]

private theorem isHomLift_id_of_eq {D E B : Type*} [Category* D] [Category* E] [Category* B]
    (p : E ⥤ B) (J : Dᵒᵖ ⥤ B) (R : D ⥤ D) (hR : R = 𝟭 D) (d : D) {a b : E} (m : a ⟶ b)
    (hm : p.IsHomLift (𝟙 (J.obj (op (R.obj d)))) m) : p.IsHomLift (𝟙 (J.obj (op d))) m := by
  subst hR; exact hm

private theorem isHomLift_map_of_eq {D E B : Type*} [Category* D] [Category* E] [Category* B]
    (p : E ⥤ B) (J : Dᵒᵖ ⥤ B) (R : D ⥤ D) (hR : R = 𝟭 D) {d d' : D} (g : d ⟶ d') {a b : E}
    (m : a ⟶ b) (hm : p.IsHomLift (J.map (R.map g).op) m) : p.IsHomLift (J.map g.op) m := by
  subst hR; exact hm

private theorem eqToHom_obj_iso {P : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1}} {C : Cat.{u, u + 1}}
    (U : Over S) (h : C = P.obj ⟨op U⟩) (a : C) : ∃ x : P.obj ⟨op U⟩,
      Nonempty ((eqToHom h).toFunctor.obj a ≅ x) := ⟨_, ⟨Iso.refl _⟩⟩

/-- Points of `F` over the base are the evaluations of equivariant maps from trivial torsors. -/
theorem unitFunctor_sectionEvaluation
    [IsAffineHom G.X.hom] [Flat G.X.hom] [LocallyOfFinitePresentation G.X.hom] :
    SectionEvaluation ((trivialTorsorPointedFamily G).evaluation A hF)
      (yonedaGrp.obj G).singleObjSection.toFunctor (Pseudofunctor.CoGrothendieck.forget F)
      (actionSectionFunctor A hF) where
  ev_lift d _ _ ξ := isHomLift_id_of_eq _ _
    (trivialTorsorFunctor G ⋙ Pseudofunctor.CoGrothendieck.forget _) (trivialTorsorFunctor_forget G)
    d _ ((trivialTorsorPointedFamily G).evaluation_ev_lift A hF d ξ)
  θ_lift g x := isHomLift_map_of_eq _ _
    (trivialTorsorFunctor G ⋙ Pseudofunctor.CoGrothendieck.forget _) (trivialTorsorFunctor_forget G)
    g _ ((trivialTorsorPointedFamily G).evaluation_θ_lift A hF g x)
  T_lift {z z'} h := IsHomLift.of_fac' _ _ _
    (Functor.congr_obj (actionSectionFunctor_forget A hF) (op z'))
    (Functor.congr_obj (actionSectionFunctor_forget A hF) (op z))
    (Functor.congr_hom (actionSectionFunctor_forget A hF) h.op)
  full {z z'} g k hk := by
    refine actionSectionFunctor_existsUnique_map A hF g k ?_
    have h := IsHomLift.fac' (Pseudofunctor.Grothendieck.forget A.action)
      ((yonedaGrp.obj G).singleObjSection.toFunctor.map g.op) k
    refine (congrArg (· ≫ _) h).trans ?_
    rw [Category.assoc, Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]
  ess d e he := by
    obtain ⟨x, hx⟩ := eqToHom_obj_iso (P := F) d
      ((congrArg (fun q => A.action.obj ⟨q⟩) he).trans
        (congrArg (fun P : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1} => P.obj ⟨op d⟩)
          A.restrict)) e.fiber
    obtain ⟨i, hi⟩ := (nonempty_fiberIso_iff_actionSectionFunctor A hF e d x he _).1 hx
    exact ⟨⟨d, x⟩, rfl, i, isHomLift_of_eqToHom _ _ _ hi
      (Functor.congr_obj (actionSectionFunctor_forget A hF) (op ⟨d, x⟩))⟩
  pt z := by
    let β := trivialTorsorFunctor G
    have : @IsFppfGTorsor S G.X (β.obj z.base).base ((torsorTotalSpace G).obj (β.obj z.base)).X _
      ((torsorTotalSpace G).obj (β.obj z.base)).mod (β.obj z.base).fiber.π :=
        (β.obj z.base).fiber.isTorsor
    obtain ⟨x, i, h, hi⟩ := exists_marked A hF (β.obj z.base).fiber.π
      ((trivialTorsorPointedFamily G).sec z.base) ((trivialTorsorPointedFamily G).sec_π z.base) z
      (Functor.congr_obj (trivialTorsorFunctor_forget G) z.base)
    exact ⟨x, _, isHomLift_eqToIso_trans _
      ((trivialTorsorPointedFamily G).evaluation_ev_obj A hF z.base x) i
      (isHomLift_of_eqToHom _ _ h hi
        (Functor.congr_obj (actionSectionFunctor_forget A hF) (op z)))⟩

include hF in
/-- The functor from the total category of `F` to that of its quotient by `G` over the trivial
torsors identifies `F` with the 2-fibre product of the quotient and the base over the torsors:
an arrow between images over an arrow of trivial torsors comes from exactly one arrow over the
same arrow of the base, and an object whose torsor is trivialized comes from an object of `F`. -/
@[blueprint "equivariant_unit_functor_cartesian"]
theorem exists_equivariantUnitFunctor_cartesian
    [IsAffineHom G.X.hom] [Flat G.X.hom] [LocallyOfFinitePresentation G.X.hom] :
    ∃ (Φ : F.CoGrothendieck ⥤ StackActionQuotientTotal G A)
      (hΦ : Φ ⋙ Pseudofunctor.CoGrothendieck.forget _ =
        Pseudofunctor.CoGrothendieck.forget F ⋙ trivialTorsorFunctor G),
      (∀ {z z' : F.CoGrothendieck} (n : Φ.obj z ⟶ Φ.obj z') (g : z.base ⟶ z'.base),
        n.base ≫ eqToHom (Functor.congr_obj hΦ z') =
          eqToHom (Functor.congr_obj hΦ z) ≫ (trivialTorsorFunctor G).map g →
            ∃! h : z ⟶ z', h.base = g ∧ Φ.map h = n) ∧
      ∀ (y : StackActionQuotientTotal G A) (U : Over S)
        (ζ : y.base ≅ (trivialTorsorFunctor G).obj U),
        ∃ (z : F.CoGrothendieck) (hz : z.base = U) (k : y ≅ Φ.obj z),
          k.hom.base ≫ eqToHom (Functor.congr_obj hΦ z) ≫
            (trivialTorsorFunctor G).map (eqToHom hz) = ζ.hom :=
  StrictEvaluation.exists_cartesian_functor (unitFunctor_sectionEvaluation A hF)
    (fun _ => coherentEquivariantMapFibreGroupoid G A hF _)

end HodgeAtoms.Stack
