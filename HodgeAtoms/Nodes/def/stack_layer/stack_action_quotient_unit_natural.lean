module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_postcomp_public.stackActionQuotientTotalMap
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_total_public.stackActionQuotientProjection
public import HodgeAtoms.Nodes.«def».stack_layer.trivial_torsor_functor
import HodgeAtoms.Nodes.«def».stack_layer.equivariant_unit_functor
public import HodgeAtoms.Nodes.«def».stack_layer.section_evaluation_cartesian
import HodgeAtoms.Nodes.«def».stack_layer.pointed_torsor_family_evaluation.api
import HodgeAtoms.Nodes.«def».stack_layer.action_section_functor.api
import HodgeAtoms.Nodes.«def».stack_layer.strict_cogrothendieck_lift.api
import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_postcomp_public.coherentEquivariantMapsFunctorMap.api
import HodgeAtoms.Nodes.Concepts.coherent_equivariant_map_fibre_groupoid

/-! # The unit functor of an action quotient commutes with equivariant maps -/

public section

open CategoryTheory Opposite AlgebraicGeometry
open scoped MonObj Bicategory Pseudofunctor.StrongTrans

set_option backward.isDefEq.respectTransparency false

namespace HodgeAtoms.Stack

universe u

section Abstract

universe w w' v₁ v₂ v₃ v₄ v₅ v₆ u₁ u₂ u₃ u₄ u₅ u₆

variable {C : Type u₁} [Category.{v₁} C] {K K' : Cᵒᵖ ⥤ Cat.{w, w'}} {D₀ : Type u₂}
  [Category.{v₂} D₀] {β : D₀ ⥤ C} {E : Type u₃} [Category.{v₃} E] {E' : Type u₄}
  [Category.{v₄} E'] {B : Type*} [Category B] {p : E ⥤ B} {p' : E' ⥤ B}
  {𝓕 : Type u₅} [Category.{v₅} 𝓕] {𝓖 : Type u₆} [Category.{v₆} 𝓖]

/-- A map of evaluations that carries one family of values to another carries the lifting data of
the first family to that of the second. -/
theorem exists_lift_compatible (V : StrictEvaluation K β p)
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
      (V'.ev (M.obj z)).map (L'.hom f) = V'.θ (M.map f) (L'.pt z')) :
    ∃ ξ : ∀ z, (κ.app (op (((m ⋙ M) ⋙ β).obj z))).toFunctor.obj (L.pt z) ⟶ L'.pt (m.obj z),
      ∀ {a b : 𝓕} (f : a ⟶ b)
        (e₀ : (κ.app (op (((m ⋙ M) ⋙ β).obj a))).toFunctor.obj
            ((K.map (((m ⋙ M) ⋙ β).map f).op).toFunctor.obj (L.pt b)) =
          (K'.map (((m ⋙ M) ⋙ β).map f).op).toFunctor.obj
            ((κ.app (op (((m ⋙ M) ⋙ β).obj b))).toFunctor.obj (L.pt b))),
        (κ.app (op (((m ⋙ M) ⋙ β).obj a))).toFunctor.map (L.hom f) ≫ eqToHom e₀ ≫
          (K'.map (((m ⋙ M) ⋙ β).map f).op).toFunctor.map (ξ b) = ξ a ≫ L'.hom (m.map f) := by
  let c : ∀ z, (V'.ev ((m ⋙ M).obj z)).obj
      ((κ.app (op (β.obj ((m ⋙ M).obj z)))).toFunctor.obj (L.pt z)) ⟶
        (V'.ev ((m ⋙ M).obj z)).obj (L'.pt (m.obj z)) := fun z =>
    eqToHom (hobj _ (L.pt z)) ≫ P.map (i z).hom ≫ e.hom.app (op z) ≫ (i' (m.obj z)).inv
  have hc : ∀ z, ∃ h, p'.map (c z) = eqToHom h := fun z => by
    obtain ⟨h₁, e₁⟩ := hi z
    obtain ⟨h₂, e₂⟩ := he (op z)
    obtain ⟨h₃, e₃⟩ := hi' (m.obj z)
    have e₄ := Functor.congr_hom hP (i z).hom
    rw [Functor.comp_map, e₁] at e₄
    refine ⟨(V'.base_eq _ _).trans (V'.base_eq _ _).symm, ?_⟩
    dsimp only [c]
    simp only [Functor.map_comp, eqToHom_map, e₂, e₃, e₄, eqToHom_trans]
  have hfill : ∀ z, ∃! ξ : (κ.app (op (β.obj ((m ⋙ M).obj z)))).toFunctor.obj (L.pt z) ⟶
      L'.pt (m.obj z), 𝟙 _ ≫ (V'.ev ((m ⋙ M).obj z)).map ξ = c z := fun z => by
    refine V'.fill _ _ _ ?_
    obtain ⟨h, eh⟩ := hc z
    rw [eh, CategoryTheory.Functor.map_id, Category.id_comp]
  choose ξ hξ using fun z => (hfill z).exists
  replace hξ : ∀ z, (V'.ev ((m ⋙ M).obj z)).map (ξ z) = c z := fun z =>
    (Category.id_comp _).symm.trans (hξ z)
  refine ⟨ξ, fun {a b} f e₀ => ?_⟩
  let g' : (m ⋙ M).obj a ⟶ (m ⋙ M).obj b := (m ⋙ M).map f
  let A : (V'.ev ((m ⋙ M).obj b)).obj
        ((κ.app (op (β.obj ((m ⋙ M).obj b)))).toFunctor.obj (L.pt b)) ⟶
      (V'.ev ((m ⋙ M).obj a)).obj
        ((κ.app (op (β.obj ((m ⋙ M).obj a)))).toFunctor.obj (L.pt a)) :=
    eqToHom (hobj _ (L.pt b)) ≫ P.map ((i b).hom ≫ T.map f.op ≫ (i a).inv) ≫
      eqToHom (hobj _ (L.pt a)).symm
  have h₂ : P.obj ((V.ev ((m ⋙ M).obj a)).obj
        ((K.map (β.map g').op).toFunctor.obj (L.pt b))) =
      (V'.ev ((m ⋙ M).obj a)).obj ((K'.map (β.map g').op).toFunctor.obj
        ((κ.app (op (β.obj ((m ⋙ M).obj b)))).toFunctor.obj (L.pt b))) :=
    (hobj _ _).symm.trans (congrArg (V'.ev ((m ⋙ M).obj a)).obj e₀)
  have s1 : A ≫ (V'.ev ((m ⋙ M).obj a)).map
        ((κ.app (op (β.obj ((m ⋙ M).obj a)))).toFunctor.map (L.hom f)) ≫
          (V'.ev ((m ⋙ M).obj a)).map (eqToHom e₀) =
      V'.θ g' ((κ.app (op (β.obj ((m ⋙ M).obj b)))).toFunctor.obj (L.pt b)) := by
    have l : ((i b).hom ≫ T.map f.op ≫ (i a).inv) ≫ (V.ev ((m ⋙ M).obj a)).map (L.hom f) =
        V.θ g' (L.pt b) := hL f
    rw [hθ g' (L.pt b) h₂, ← l, hmap, eqToHom_map]
    simp only [A, Functor.map_comp, Category.assoc, eqToHom_trans, eqToHom_trans_assoc,
      eqToHom_refl, Category.id_comp]
  have s3 : A ≫ c a ≫ (V'.ev ((m ⋙ M).obj a)).map (L'.hom (m.map f)) =
      c b ≫ V'.θ g' (L'.pt (m.obj b)) := by
    have n : P.map (T.map f.op) ≫ e.hom.app (op a) =
        e.hom.app (op b) ≫ T'.map (m.map f).op := e.hom.naturality f.op
    have l : ((i' (m.obj b)).hom ≫ T'.map (m.map f).op ≫ (i' (m.obj a)).inv) ≫
        (V'.ev ((m ⋙ M).obj a)).map (L'.hom (m.map f)) = V'.θ g' (L'.pt (m.obj b)) :=
      hL' (m.map f)
    have l' : T'.map (m.map f).op ≫ (i' (m.obj a)).inv ≫
        (V'.ev ((m ⋙ M).obj a)).map (L'.hom (m.map f)) =
          (i' (m.obj b)).inv ≫ V'.θ g' (L'.pt (m.obj b)) := by
      rw [← l]
      simp only [Category.assoc]
      exact (Iso.inv_hom_id_assoc _ _).symm
    have k : P.map (i a).inv ≫ P.map (i a).hom = 𝟙 _ := by
      rw [← P.map_comp, Iso.inv_hom_id, P.map_id]
    simp only [A, c, Functor.map_comp, Category.assoc, eqToHom_trans_assoc, eqToHom_refl,
      Category.id_comp]
    rw [reassoc_of% k, reassoc_of% n, l']
  have hv : ∃ h, p'.map ((V'.ev ((m ⋙ M).obj a)).map (ξ a ≫ L'.hom (m.map f))) = eqToHom h :=
    hlift _ _
  refine (V'.fill ((m ⋙ M).obj a) A
    (A ≫ (V'.ev ((m ⋙ M).obj a)).map (ξ a ≫ L'.hom (m.map f))) ?_).unique ?_ rfl
  · obtain ⟨h, eh⟩ := hv
    refine Eq.trans ?_ (p'.map_comp _ _).symm
    rw [eh]
  · rw [Functor.map_comp, Functor.map_comp, Functor.map_comp]
    erw [reassoc_of% s1, hξ a, s3]
    exact ((V'.θ_nat g' (ξ b)).symm.trans (congrArg (· ≫ _) (hξ b)))

end Abstract

theorem vertical_of_isHomLift {E B : Type*} [Category* E] [Category* B] (p : E ⥤ B)
    {x y : E} (φ : x ⟶ y) {c : B} (h : p.IsHomLift (𝟙 c) φ) : ∃ e, p.map φ = eqToHom e := by
  have := h
  refine ⟨(IsHomLift.domain_eq p (𝟙 c) φ).trans (IsHomLift.codomain_eq p (𝟙 c) φ).symm, ?_⟩
  rw [IsHomLift.fac' p (𝟙 c) φ, Category.id_comp, eqToHom_trans]

private theorem vertical_inv {E B : Type*} [Category* E] [Category* B] (p : E ⥤ B)
    {x y : E} (i : x ≅ y) (h : ∃ e, p.map i.hom = eqToHom e) : ∃ e, p.map i.inv = eqToHom e := by
  obtain ⟨e, h⟩ := h
  refine ⟨e.symm, ?_⟩
  rw [← cancel_epi (p.map i.hom), ← p.map_comp, i.hom_inv_id, p.map_id, h, eqToHom_trans,
    eqToHom_refl]

variable {S : Scheme.{u}} {G : Grp (Over S)}
  {F F' : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1}}
  (A : CoherentGroupPresheafAction (yonedaGrp.obj G) F)
  (A' : CoherentGroupPresheafAction (yonedaGrp.obj G) F')
  (hF : ∀ U : (Over S)ᵒᵖ, IsGroupoid (F.obj ⟨U⟩))
  (hF' : ∀ U : (Over S)ᵒᵖ, IsGroupoid (F'.obj ⟨U⟩))

include hF hF' in
/-- The functors sending a point to the trivial torsor with the equivariant map through it commute
with equivariant maps of coherent actions, and both are cartesian over the trivial torsors. -/
theorem exists_equivariantUnitFunctor_natural
    [IsAffineHom G.X.hom] [Flat G.X.hom] [LocallyOfFinitePresentation G.X.hom]
    (α : A.action ⟶ A'.action) :
    ∃ (Φ : F.CoGrothendieck ⥤ StackActionQuotientTotal G A)
      (Φ' : F'.CoGrothendieck ⥤ StackActionQuotientTotal G A')
      (hΦ : Φ ⋙ Pseudofunctor.CoGrothendieck.forget _ =
        Pseudofunctor.CoGrothendieck.forget F ⋙ trivialTorsorFunctor G)
      (hΦ' : Φ' ⋙ Pseudofunctor.CoGrothendieck.forget _ =
        Pseudofunctor.CoGrothendieck.forget F' ⋙ trivialTorsorFunctor G)
      (N : Φ ⋙ stackActionQuotientTotalMap G α ≅
        Pseudofunctor.CoGrothendieck.map (show F ⟶ F' from A.restrict ▸ A'.restrict ▸
          (yonedaGrp.obj G).singleObjSection.toFunctor.toPseudofunctor.whiskerLeft α) ⋙ Φ'),
      (∀ z, ∃ h, (N.hom.app z).base = eqToHom h) ∧
      (∀ {z z' : F.CoGrothendieck} (n : Φ.obj z ⟶ Φ.obj z') (g : z.base ⟶ z'.base),
        n.base ≫ eqToHom (Functor.congr_obj hΦ z') =
          eqToHom (Functor.congr_obj hΦ z) ≫ (trivialTorsorFunctor G).map g →
            ∃! h : z ⟶ z', h.base = g ∧ Φ.map h = n) ∧
      (∀ (y : StackActionQuotientTotal G A) (U : Over S)
        (ζ : y.base ≅ (trivialTorsorFunctor G).obj U),
        ∃ (z : F.CoGrothendieck) (hz : z.base = U) (k : y ≅ Φ.obj z),
          k.hom.base ≫ eqToHom (Functor.congr_obj hΦ z) ≫
            (trivialTorsorFunctor G).map (eqToHom hz) = ζ.hom) ∧
      (∀ {z z' : F'.CoGrothendieck} (n : Φ'.obj z ⟶ Φ'.obj z') (g : z.base ⟶ z'.base),
        n.base ≫ eqToHom (Functor.congr_obj hΦ' z') =
          eqToHom (Functor.congr_obj hΦ' z) ≫ (trivialTorsorFunctor G).map g →
            ∃! h : z ⟶ z', h.base = g ∧ Φ'.map h = n) ∧
      ∀ (y : StackActionQuotientTotal G A') (U : Over S)
        (ζ : y.base ≅ (trivialTorsorFunctor G).obj U),
        ∃ (z : F'.CoGrothendieck) (hz : z.base = U) (k : y ≅ Φ'.obj z),
          k.hom.base ≫ eqToHom (Functor.congr_obj hΦ' z) ≫
            (trivialTorsorFunctor G).map (eqToHom hz) = ζ.hom := by
  obtain ⟨L, i, hi, hL, full, ess⟩ :=
    StrictEvaluation.exists_strictLiftData_cartesian (unitFunctor_sectionEvaluation A hF)
      (fun _ => coherentEquivariantMapFibreGroupoid G A hF _)
  obtain ⟨L', i', hi', hL', full', ess'⟩ :=
    StrictEvaluation.exists_strictLiftData_cartesian (unitFunctor_sectionEvaluation A' hF')
      (fun _ => coherentEquivariantMapFibreGroupoid G A' hF' _)
  obtain ⟨e, he⟩ := actionSectionFunctor_naturality A A' hF hF' α
  let f' : F ⟶ F' := A.restrict ▸ A'.restrict ▸
    (yonedaGrp.obj G).singleObjSection.toFunctor.toPseudofunctor.whiskerLeft α
  let m := Pseudofunctor.CoGrothendieck.map f'
  have hN : ∃ N : L.functor ⋙ stackActionQuotientTotalMap G α ≅ m ⋙ L'.functor,
      ∀ z, ∃ h, (N.hom.app z).base = eqToHom h := by
    let φ : coherentEquivariantMapsFunctor G A ⟶ coherentEquivariantMapsFunctor G A' :=
      { app := fun Q => (coherentEquivariantMapsPostcomp G α Q.unop).toCatHom
        naturality := fun {Q Q'} a => by
          apply Cat.Hom.ext
          apply eq_of_comp_fiberInclusion
          rfl }
    have hφ : coherentEquivariantMapsFunctorMap G α = φ :=
      coherentEquivariantMapsFunctorMap_def G α
    let κ := Functor.whiskerLeft (torsorTotalSpace G).op φ
    unfold stackActionQuotientTotalMap
    rw [hφ]
    let V := (trivialTorsorPointedFamily G).evaluation A hF
    let V' := (trivialTorsorPointedFamily G).evaluation A' hF'
    obtain ⟨ξ, hξ⟩ := exists_lift_compatible V V'
      κ (Pseudofunctor.Grothendieck.map α)
      (Pseudofunctor.Grothendieck.map_comp_forget α)
      (fun d x => (trivialTorsorPointedFamily G).evaluation_obj_postcomp hF hF' α d x)
      (fun d _ _ ξ => (trivialTorsorPointedFamily G).evaluation_map_postcomp hF hF' α d ξ _ _)
      (fun g x h₂ => (trivialTorsorPointedFamily G).evaluation_θ_postcomp hF hF' α g x _ h₂)
      (fun d _ _ ξ => vertical_of_isHomLift _ _
        ((trivialTorsorPointedFamily G).evaluation_ev_lift A' hF' d ξ))
      m (Pseudofunctor.CoGrothendieck.forget F') (actionSectionFunctor A hF)
      (actionSectionFunctor A' hF') e (fun z => vertical_of_isHomLift _ _ (he z)) L L' i
      (fun z => vertical_of_isHomLift _ _ (hi z)) i'
      (fun z => vertical_inv _ _ (vertical_of_isHomLift _ _ (hi' z))) hL hL'
    exact StrictLiftData.exists_mapIso (β := Pseudofunctor.CoGrothendieck.forget F' ⋙ trivialTorsorFunctor G) κ m L L'
      (fun _ => coherentEquivariantMapFibreGroupoid G A' hF' _) ξ (fun f e₀ => hξ f e₀)
  obtain ⟨N, hNbase⟩ := hN
  exact ⟨L.functor, L'.functor, L.functor_forget, L'.functor_forget, N, hNbase, full, ess, full',
    ess'⟩

end HodgeAtoms.Stack
