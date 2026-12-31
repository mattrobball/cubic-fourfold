module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_unit
public import HodgeAtoms.Nodes.«def».stack_layer.trivial_torsor_functor
public import HodgeAtoms.Nodes.«def».stack_layer.action_section_functor
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_total_public.stackActionQuotientProjection
public import HodgeAtoms.Nodes.«def».stack_layer.strict_cogrothendieck_lift
public import HodgeAtoms.Nodes.«def».stack_layer.pointed_torsor_family_evaluation
import HodgeAtoms.Nodes.«def».stack_layer.equivariant_unit_functor
import HodgeAtoms.Nodes.«def».stack_layer.section_evaluation_cartesian
import HodgeAtoms.Nodes.«def».stack_layer.strong_trans_of_fibred_functor
import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_descent
import HodgeAtoms.Nodes.«def».stack_layer.grothendieck_section_functor
import HodgeAtoms.Nodes.«def».stack_layer.grothendieck_cancel
import HodgeAtoms.Nodes.«def».stack_layer.pointed_torsor_family_evaluation.marked.api
import HodgeAtoms.Nodes.Concepts.coherent_equivariant_map_fibre_groupoid

/-! # A unit map into the quotient described by marked points

The map of a stack into its action quotient can be chosen together with the equivariant maps on
trivial torsors it stands for: their values at the unit sections are the points of the stack, and
the arrows between them are the ones prescribed by these values. -/

public noncomputable section

open CategoryTheory Opposite AlgebraicGeometry
open scoped Bicategory MonObj Pseudofunctor.StrongTrans

set_option backward.isDefEq.respectTransparency false

universe u

namespace HodgeAtoms.Stack

private theorem exists_over_of_equivalence {X Y T C : Type*} [Category* X] [Category* Y]
    [Category* T] [Category* C] (φ : X ⥤ T) (E : Y ≌ T) (q : T ⥤ C) (p : Y ⥤ C)
    (w : E.functor ⋙ q = p) (r : X ⥤ C) (hφ : φ ⋙ q = r) :
    ∃ over : (φ ⋙ E.inverse) ⋙ p ≅ r, ∀ (J : X ⥤ Y) (e : J ≅ φ ⋙ E.inverse) (z : X)
      (h : p.obj (J.obj z) = r.obj z), p.map (e.hom.app z) ≫ over.hom.app z = eqToHom h →
      ∀ h', q.map (E.counitIso.inv.app (φ.obj z) ≫ E.functor.map (e.inv.app z)) = eqToHom h' := by
  subst w hφ
  refine ⟨Functor.isoWhiskerRight (Functor.isoWhiskerLeft φ E.counitIso) q, ?_⟩
  intro J e z h he h'
  have he' : q.map (E.functor.map (e.hom.app z)) ≫ q.map (E.counitIso.hom.app (φ.obj z)) =
      eqToHom h := he
  have hc : (q.map (E.functor.map (e.hom.app z)) ≫ q.map (E.counitIso.hom.app (φ.obj z))) ≫
      q.map (E.counitIso.inv.app (φ.obj z) ≫ E.functor.map (e.inv.app z)) = 𝟙 _ := by
    rw [← q.map_comp, ← q.map_comp, Category.assoc, Iso.hom_inv_id_app_assoc, ← E.functor.map_comp,
      Iso.hom_inv_id_app, E.functor.map_id, q.map_id]
  rw [he'] at hc
  exact (cancel_epi (eqToHom h)).1 (hc.trans (by simp))

private theorem vertical_of_inv {E B : Type*} [Category* E] [Category* B] (p : E ⥤ B)
    {x y : E} (i : x ≅ y) (h : ∃ e, p.map i.inv = eqToHom e) : ∃ e, p.map i.hom = eqToHom e := by
  obtain ⟨e, h⟩ := h
  refine ⟨e.symm, ?_⟩
  rw [← cancel_epi (p.map i.inv), ← p.map_comp, i.inv_hom_id, p.map_id, h, eqToHom_trans,
    eqToHom_refl]

private theorem base_eqToHom {B : Type*} [Category* B] {P : LocallyDiscrete B ⥤ᵖ Cat.{u, u + 1}}
    {a b : Pseudofunctor.Grothendieck P} (h : a = b) :
    (eqToHom h).base = eqToHom (congrArg Pseudofunctor.Grothendieck.base h) := by
  subst h
  rfl

private theorem marked_relation {C : Type*} [Category* C] {x x' p r y y' w v : C} (e₁ : x' = x)
    (i' : x' ⟶ p) (t : p ⟶ r) (iv : r ⟶ y') (e₂ : y' = y) (a : y ⟶ w) (b : x ⟶ w)
    (h₂ : w = v) (h₃ : w = v)
    (h : (i' ≫ t ≫ iv) ≫ eqToHom e₂ ≫ a ≫ eqToHom h₂ = eqToHom e₁ ≫ b ≫ eqToHom h₃) :
    (eqToHom e₁.symm ≫ i') ≫ t ≫ (iv ≫ eqToHom e₂) ≫ a = b := by
  subst e₁ e₂ h₂
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id, Category.assoc] at h ⊢
  exact h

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
  have e : i.hom.base ≫ i.inv.base = 𝟙 a.base :=
    (Pseudofunctor.Grothendieck.categoryStruct_comp_base _ _).symm.trans
      (congrArg Pseudofunctor.Grothendieck.Hom.base i.hom_inv_id)
  rw [hi] at e
  exact (cancel_epi (eqToHom h)).1 (e.trans (by simp))

variable {S : Scheme.{u}} {G : Grp (Over S)}
  {F : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1}}
  (A : CoherentGroupPresheafAction (yonedaGrp.obj G) F)
  (hF : ∀ U : (Over S)ᵒᵖ, IsGroupoid (F.obj ⟨U⟩))

include hF in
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

private theorem vertical_trans_eqToIso {E B : Type*} [Category* E] [Category* B] (p : E ⥤ B)
    {a b c : E} (i : a ≅ b) (h : b = c) (hi : ∃ e, p.map i.inv = eqToHom e) :
    ∃ e, p.map (i ≪≫ eqToIso h).inv = eqToHom e := by
  subst h
  rw [eqToIso_refl, Iso.trans_refl]
  exact hi

/-- The relation of lifting data at the marked points, read on the components of the maps. -/
private theorem marked_evaluation_relation {S : Scheme.{u}} {G : Grp (Over S)}
    {F : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1}}
    [IsAffineHom G.X.hom] [Flat G.X.hom] [LocallyOfFinitePresentation G.X.hom]
    (A : CoherentGroupPresheafAction (yonedaGrp.obj G) F)
    (hF : ∀ U : (Over S)ᵒᵖ, IsGroupoid (F.obj ⟨U⟩))
    {a b : Over S} (g : a ⟶ b)
    (x : CoherentEquivariantMaps G A ((torsorTotalSpace G).obj ((trivialTorsorFunctor G).obj a)))
    (y : CoherentEquivariantMaps G A ((torsorTotalSpace G).obj ((trivialTorsorFunctor G).obj b)))
    (ξ : x ⟶ (coherentEquivariantMapsPrecomp G A ((torsorTotalSpace G).map
      ((trivialTorsorFunctor G).map g))).obj y)
    {v w : A.action.Grothendieck}
    (i : (((trivialTorsorPointedFamily G).evaluation A hF).ev a).obj x ≅ v)
    (i' : (((trivialTorsorPointedFamily G).evaluation A hF).ev b).obj y ≅ w) (t : w ⟶ v)
    (h : (i'.hom ≫ t ≫ i.inv) ≫ (((trivialTorsorPointedFamily G).evaluation A hF).ev a).map ξ =
      ((trivialTorsorPointedFamily G).evaluation A hF).θ g y)
    (m : unitLabel ((trivialTorsorPointedFamily G).sec b) ⟶
      (schemeActionLabelsMap G ((torsorTotalSpace G).map ((trivialTorsorFunctor G).map g))).obj
        (unitLabel ((trivialTorsorPointedFamily G).sec a))) :
    (eqToIso ((trivialTorsorPointedFamily G).evaluation_ev_obj A hF b y).symm ≪≫ i').hom ≫ t ≫
        (eqToIso ((trivialTorsorPointedFamily G).evaluation_ev_obj A hF a x).symm ≪≫ i).inv ≫
          (Functor.Fiber.fiberInclusion.map ξ).app
            (unitLabel ((trivialTorsorPointedFamily G).sec a)) =
      (Functor.Fiber.fiberInclusion.obj y).map m := by
  exact marked_relation _ _ _ _ _ _ _ _ _
    (((congrArg (fun u => (i'.hom ≫ t ≫ i.inv) ≫ u)
      ((trivialTorsorPointedFamily G).evaluation_map_eq hF a ξ)).symm.trans h).trans
      ((trivialTorsorPointedFamily G).evaluation_θ_eq hF g y m))

/-- A functor over the base from the total category of `F` to a category equivalent over the base
to the total category of a stack `Z` comes from a map `F ⟶ Z`. -/
private theorem exists_unit_of_functor {S : Scheme.{u}}
    (X Z : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1})
    (hZ : ∀ U : (Over S)ᵒᵖ, IsGroupoid (Z.obj ⟨U⟩))
    {T : Type*} [Category* T] (E : Z.CoGrothendieck ≌ T) (q : T ⥤ Over S)
    (hE : E.functor ⋙ q = Pseudofunctor.CoGrothendieck.forget Z)
    (Φ : X.CoGrothendieck ⥤ T) (hΦ : Φ ⋙ q = Pseudofunctor.CoGrothendieck.forget X) :
    ∃ (j : X ⟶ Z) (θ : Pseudofunctor.CoGrothendieck.map j ⋙ E.functor ≅ Φ),
      (∀ x, ∃ h, q.map (θ.hom.app x) = eqToHom h) ∧ ∀ x, ∃ h, q.map (θ.inv.app x) = eqToHom h := by
  obtain ⟨over, hover⟩ := exists_over_of_equivalence Φ E q
    (Pseudofunctor.CoGrothendieck.forget Z) hE (Pseudofunctor.CoGrothendieck.forget X) hΦ
  obtain ⟨j, e, he⟩ := strongTrans_of_fibredFunctor hZ (Φ ⋙ E.inverse) over
  let θ : Pseudofunctor.CoGrothendieck.map j ⋙ E.functor ≅ Φ :=
    NatIso.ofComponents (fun x => E.functor.mapIso (e.app x) ≪≫ E.counitIso.app (Φ.obj x))
      (fun {x y} f => by
        have h₁ := congrArg E.functor.map (e.hom.naturality f)
        rw [E.functor.map_comp, E.functor.map_comp] at h₁
        have h₂ := E.counitIso.hom.naturality (Φ.map f)
        dsimp only [Functor.comp_map, Functor.comp_obj, Functor.id_map, Functor.id_obj,
          Functor.mapIso_hom, Iso.trans_hom, Iso.app_hom] at h₁ h₂ ⊢
        rw [reassoc_of% h₁, h₂, Category.assoc])
  have hθ : ∀ x, ∃ h, q.map (θ.inv.app x) = eqToHom h := by
    intro x
    have h := Functor.congr_obj hE ((Pseudofunctor.CoGrothendieck.map j).obj x)
    have h₀ := Functor.congr_obj hΦ x
    exact ⟨h₀.trans h.symm, hover _ e x rfl (he x) (h₀.trans h.symm)⟩
  exact ⟨j, θ, fun x => vertical_of_inv _ (θ.app x) (hθ x), hθ⟩

/-- A point of the quotient isomorphic over the base to a marked equivariant map on a trivial
torsor has a section at which it takes the marked value. -/
private theorem exists_section_of_marked {S : Scheme.{u}} {G : Grp (Over S)}
    {F : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1}}
    [IsAffineHom G.X.hom] [Flat G.X.hom] [LocallyOfFinitePresentation G.X.hom]
    (A : CoherentGroupPresheafAction (yonedaGrp.obj G) F)
    (hF : ∀ U : (Over S)ᵒᵖ, IsGroupoid (F.obj ⟨U⟩))
    (y : StackActionQuotientTotal G A) (U : Over S) (hy : y.base.base = U)
    (pt : CoherentEquivariantMaps G A
      ((torsorTotalSpace G).obj ((trivialTorsorFunctor G).obj U)))
    (κ : y ≅ (⟨(trivialTorsorFunctor G).obj U, pt⟩ : StackActionQuotientTotal G A))
    (hκ : ∃ h, (stackActionQuotientProjection G A).map κ.inv = eqToHom h)
    (x : F.obj ⟨op U⟩)
    (mk : (Functor.Fiber.fiberInclusion.obj pt).obj
        (unitLabel ((trivialTorsorPointedFamily G).sec U)) ≅
      (actionSectionFunctor A hF).obj (op ⟨U, x⟩))
    (hmk : ∃ h, mk.hom.base = eqToHom h) :
    ∃ s : y.base.base ⟶ y.base.fiber.E, s ≫ y.base.fiber.π = 𝟙 _ ∧
      Nonempty ((eqToHom (congrArg (fun V => F.obj ⟨op V⟩) hy)).toFunctor.obj
        (coherentEquivariantMap_at G A ((torsorTotalSpace G).obj y.base)
          y.base.base s y.fiber) ≅ x) := by
  obtain ⟨hk, hk'⟩ := hκ
  let a : (trivialTorsorFunctor G).obj U ⟶ y.base := κ.inv.base
  have ha : a.base = eqToHom hk := hk'
  let sec := (trivialTorsorPointedFamily G).sec U
  let s : y.base.base ⟶ ((torsorTotalSpace G).obj y.base).X :=
    eqToHom hk.symm ≫ sec ≫ ((torsorTotalSpace G).map a).hom
  have hs : s ≫ y.base.fiber.π = 𝟙 y.base.base := by
    have h₂ := torsorTotalSpace_map_π a
    have h₃ := (trivialTorsorPointedFamily G).sec_π U
    refine (Category.assoc _ _ _).trans ?_
    refine (congrArg (eqToHom hk.symm ≫ ·) ((Category.assoc _ _ _).trans
      (congrArg (sec ≫ ·) h₂))).trans ?_
    refine (congrArg (eqToHom hk.symm ≫ ·) ((Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ a.base) h₃).trans (Category.id_comp _)))).trans ?_
    rw [ha, eqToHom_trans, eqToHom_refl]
    rfl
  obtain ⟨i, hi⟩ := exists_value_iso A hF ((torsorTotalSpace G).map a) κ.inv.fiber sec hk.symm
    s rfl
  exact ⟨s, hs, value_eq A hF hy s y.fiber x (i.symm ≪≫ mk)
    (trans_vertical _ _ (symm_vertical i hi) hmk)⟩

/-- A unit map of a stack into its action quotient, with the equivariant maps on trivial torsors
that it stands for. -/
@[blueprint "stack_action_quotient_unit_marked"]
theorem stackActionQuotient_unit_marked_exists {S : Scheme.{u}} (G : Grp (Over S))
    [IsAffineHom G.X.hom] [Flat G.X.hom] [LocallyOfFinitePresentation G.X.hom]
    (X : FppfSliceStack S) (A : CoherentGroupPresheafAction (yonedaGrp.obj G) X.val) :
    let P := stackActionQuotientSlicePresentation G X A
    let T := actionSectionFunctor A X.property.1
    ∃ j : X.val ⟶ P.1,
      (∀ (U : Over S) (x : X.val.obj ⟨op U⟩),
        let t : P.1.CoGrothendieck := ⟨U, (j.app ⟨op U⟩).toFunctor.obj x⟩
        let y := P.2.val.functor.obj t
        let q : QuotientStackObj G.X (Over.mk (𝟙 S)) y.base.base := y.base.fiber
        let h : y.base.base = U := CategoryTheory.Functor.congr_obj P.2.property t
        ∃ s : y.base.base ⟶ q.E, s ≫ q.π = 𝟙 _ ∧
          Nonempty ((eqToHom (congrArg (fun V => X.val.obj ⟨op V⟩) h)).toFunctor.obj
            (coherentEquivariantMap_at G A ((torsorTotalSpace G).obj y.base)
              y.base.base s y.fiber) ≅ x)) ∧
      ∃ (N : StrictLiftData ((torsorTotalSpace G).op ⋙ coherentEquivariantMapsFunctor G A)
              (Pseudofunctor.CoGrothendieck.forget X.val ⋙ trivialTorsorFunctor G))
        (mk : ∀ z : X.val.CoGrothendieck,
          (Functor.Fiber.fiberInclusion.obj
            (show CoherentEquivariantMaps G A
              ((torsorTotalSpace G).obj ((trivialTorsorFunctor G).obj z.base)) from N.pt z)).obj
            (unitLabel ((trivialTorsorPointedFamily G).sec z.base)) ≅ T.obj (op z)),
        (∀ z, ∃ h, (mk z).hom.base = eqToHom h) ∧
        (∀ {z z' : X.val.CoGrothendieck} (f : z ⟶ z')
            (m : unitLabel ((trivialTorsorPointedFamily G).sec z'.base) ⟶
              (schemeActionLabelsMap G ((torsorTotalSpace G).map
                ((trivialTorsorFunctor G).map f.base))).obj
                (unitLabel ((trivialTorsorPointedFamily G).sec z.base))),
          (mk z').hom ≫ T.map f.op ≫ (mk z).inv ≫
              (Functor.Fiber.fiberInclusion.map
                (show (show CoherentEquivariantMaps G A
                    ((torsorTotalSpace G).obj ((trivialTorsorFunctor G).obj z.base)) from N.pt z) ⟶
                  (coherentEquivariantMapsPrecomp G A ((torsorTotalSpace G).map
                    ((trivialTorsorFunctor G).map f.base))).obj
                    (show CoherentEquivariantMaps G A
                      ((torsorTotalSpace G).obj ((trivialTorsorFunctor G).obj z'.base))
                      from N.pt z') from N.hom f)).app
                (unitLabel ((trivialTorsorPointedFamily G).sec z.base)) =
            (Functor.Fiber.fiberInclusion.obj
              (show CoherentEquivariantMaps G A
                ((torsorTotalSpace G).obj ((trivialTorsorFunctor G).obj z'.base))
                from N.pt z')).map m) ∧
        ∃ θ : Pseudofunctor.CoGrothendieck.map j ⋙ P.2.val.functor ≅ N.functor,
          ∀ x, ∃ h, (stackActionQuotientProjection G A).map (θ.hom.app x) = eqToHom h := by
  intro P T
  have hF := X.property.1
  obtain ⟨N, mk', hι, hN, -, -⟩ := StrictEvaluation.exists_strictLiftData_cartesian
    (unitFunctor_sectionEvaluation A hF) (fun _ => coherentEquivariantMapFibreGroupoid G A hF _)
  let s₀ := trivialTorsorPointedFamily G
  let mk : ∀ z : X.val.CoGrothendieck,
      (Functor.Fiber.fiberInclusion.obj
        (show CoherentEquivariantMaps G A
          ((torsorTotalSpace G).obj ((trivialTorsorFunctor G).obj z.base)) from N.pt z)).obj
        (unitLabel (s₀.sec z.base)) ≅ T.obj (op z) := fun z =>
    eqToIso (s₀.evaluation_ev_obj A hF z.base (N.pt z)).symm ≪≫ mk' z
  have hvert : ∀ z, ∃ h, (mk z).hom.base = eqToHom h := by
    intro z
    refine trans_vertical (P := A.action) _ (mk' z) ?_ ?_
    · refine ⟨?_, ?_⟩
      · exact congrArg Pseudofunctor.Grothendieck.base
          (s₀.evaluation_ev_obj A hF z.base (N.pt z)).symm
      · rw [eqToIso.hom]
        exact base_eqToHom _
    · have := hι z
      have h := IsHomLift.fac' (Pseudofunctor.Grothendieck.forget A.action)
        (𝟙 ((yonedaGrp.obj G).singleObjSection.toFunctor.obj
          (op ((Pseudofunctor.CoGrothendieck.forget X.val).obj z)))) (mk' z).hom
      rw [Category.id_comp, eqToHom_trans] at h
      exact ⟨_, h⟩
  have hrel : ∀ {z z' : X.val.CoGrothendieck} (f : z ⟶ z')
      (m : unitLabel (s₀.sec z'.base) ⟶
        (schemeActionLabelsMap G ((torsorTotalSpace G).map
          ((trivialTorsorFunctor G).map f.base))).obj (unitLabel (s₀.sec z.base))),
      (mk z').hom ≫ T.map f.op ≫ (mk z).inv ≫
          (Functor.Fiber.fiberInclusion.map
            (show (show CoherentEquivariantMaps G A
                ((torsorTotalSpace G).obj ((trivialTorsorFunctor G).obj z.base)) from N.pt z) ⟶
              (coherentEquivariantMapsPrecomp G A ((torsorTotalSpace G).map
                ((trivialTorsorFunctor G).map f.base))).obj
                (show CoherentEquivariantMaps G A
                  ((torsorTotalSpace G).obj ((trivialTorsorFunctor G).obj z'.base))
                  from N.pt z') from N.hom f)).app (unitLabel (s₀.sec z.base)) =
        (Functor.Fiber.fiberInclusion.obj
          (show CoherentEquivariantMaps G A
            ((torsorTotalSpace G).obj ((trivialTorsorFunctor G).obj z'.base))
            from N.pt z')).map m := by
    intro z z' f m
    exact marked_evaluation_relation A hF f.base _ _ (N.hom f) (mk' z) (mk' z') (T.map f.op)
      (hN f) m
  have hproj : N.functor ⋙ stackActionQuotientProjection G A =
      Pseudofunctor.CoGrothendieck.forget X.val :=
    (congrArg (· ⋙ Pseudofunctor.CoGrothendieck.forget (quotientSlice G.X (Over.mk (𝟙 S))))
        N.functor_forget).trans
      (congrArg (Pseudofunctor.CoGrothendieck.forget X.val ⋙ ·) (trivialTorsorFunctor_forget G))
  obtain ⟨j, θ, hθ, hθ'⟩ := exists_unit_of_functor X.val P.1
    (stackActionQuotient_isStack G X A P.1 P.2.val P.2.property).1 P.2.val
    (stackActionQuotientProjection G A) P.2.property N.functor hproj
  refine ⟨j, fun U x => ?_, N, mk, hvert, hrel, θ, hθ⟩
  let z : X.val.CoGrothendieck := ⟨U, x⟩
  exact exists_section_of_marked A hF
    (P.2.val.functor.obj ((Pseudofunctor.CoGrothendieck.map j).obj z)) U
    (CategoryTheory.Functor.congr_obj P.2.property _)
    (show CoherentEquivariantMaps G A
      ((torsorTotalSpace G).obj ((trivialTorsorFunctor G).obj U)) from N.pt z)
    (θ.app z ≪≫ eqToIso (N.functor_obj z))
    (vertical_trans_eqToIso _ (θ.app z) (N.functor_obj z) (hθ' z)) x (mk z) (hvert z)

end HodgeAtoms.Stack
