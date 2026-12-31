module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.equivariant_chow_induced_test
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_change_group
public import HodgeAtoms.Nodes.Concepts.coherent_stack_quotient_diagram_public.coherentStackQuotientDiagram.evaluationIdDefs
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_induced_test.induction.model
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_induced_test.induction.product_action
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_induced_test.induction.quotient_equiv
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_induced_test.induction.slice_map
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_induced_test.induction.restrict_hom.api
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_induced_test.induction.change_group.api
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_trivial_point.api
import HodgeAtoms.Nodes.Concepts.stable_map_virtual_localization_formula.point.api
import HodgeAtoms.Nodes.«def».stack_layer.coherent_action_restriction_public.restrictGroupHom.«def».api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.gw_nodal_grr.virtual_nodal_grr.section_gysin_support
import TauCeti.CategoryTheory.Bicategory.FunctorBicategory.Precomposition

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Opposite
open scoped Bicategory MonObj Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

variable {k : Type u} [Field k] {r s : ℕ}

local notation "Torus" n:max => TauCeti.SplitTorus.groupScheme k (ULift (Fin n))
set_option quotPrecheck false in
local notation "Act" X:max => (X).action.action

/-- An equivariant map from an `H`-stack to a `G`-stack which induces an equivalence of quotient
stacks. -/
structure InducesQuotientEquiv {S : Scheme.{u}} {G H : Grp (Over S)}
    [IsAffineHom G.X.hom] [Flat G.X.hom] [LocallyOfFinitePresentation G.X.hom]
    [IsAffineHom H.X.hom] [Flat H.X.hom] [LocallyOfFinitePresentation H.X.hom]
    (ρ : H ⟶ G) (E X : FppfSliceStack S)
    (B : CoherentGroupPresheafAction (yonedaGrp.obj H) E.val)
    (A : CoherentGroupPresheafAction (yonedaGrp.obj G) X.val)
    (i : B.action ⟶ (A.restrictGroup (yonedaGrp.map ρ)).action) : Prop where
  isFiberwiseEquiv : ∀ c,
    IsTorsorQuotientCoconeEvaluationId G X (stackActionQuotientSliceStack G X A) A c (𝟙 _) →
    StackInGroupoids.Hom.IsFiberwiseEquiv
      ((stackActionQuotientMap H E X B (A.restrictGroup (yonedaGrp.map ρ)) i).left.vcomp
        (stackActionQuotientChangeGroupMap G ρ X A c).left)

/-- The factorization of an equivariant map, with the quotient equivalence stated for maps of
quotient stacks. -/
theorem exists_induced_quotientEquiv {G H : Grp (Over (Spec (CommRingCat.of k)))}
    [IsAffineHom G.X.hom] [Flat G.X.hom] [LocallyOfFinitePresentation G.X.hom]
    [IsAffineHom H.X.hom] [Flat H.X.hom] [LocallyOfFinitePresentation H.X.hom]
    (ρ : H ⟶ G) (E V : FppfSliceStack (Spec (CommRingCat.of k)))
    (A : CoherentGroupPresheafAction (yonedaGrp.obj H) E.val)
    (B : CoherentGroupPresheafAction (yonedaGrp.obj G) V.val)
    (l : A.action ⟶ (B.restrictGroup (yonedaGrp.map ρ)).action) :
    ∃ (W : FppfSliceStack (Spec (CommRingCat.of k)))
      (C : CoherentGroupPresheafAction (yonedaGrp.obj G) W.val)
      (p : C.action ⟶ B.action) (i : A.action ⟶ (C.restrictGroup (yonedaGrp.map ρ)).action),
      Nonempty (i ≫ CoherentGroupPresheafAction.restrictGroupHom (yonedaGrp.map ρ)
        (A := C) (A' := B) p ≅ l) ∧ InducesQuotientEquiv ρ E W A C i := by
  obtain ⟨W, C, p, i, e, h⟩ := exists_induced_model ρ E V A B l
  refine ⟨W, C, p, i, e, ⟨fun c hc => ?_⟩⟩
  rw [stackActionQuotientChangeGroupMap_eq]
  obtain ⟨t⟩ := ofSliceMap_comp_iso (X := stackActionQuotientSliceStack H E A)
    (Y := stackActionQuotientSliceStack H W (C.restrictGroup (yonedaGrp.map ρ)))
    (Z := stackActionQuotientSliceStack G W C)
    (stackActionQuotientSliceMap H E W A (C.restrictGroup (yonedaGrp.map ρ)) i)
    (torsorQuotientCoconeDescentMap ρ W (stackActionQuotientSliceStack G W C) C c)
  exact isFiberwiseEquiv_of_iso t (h c hc)

/-- Precomposition respects isomorphisms of strong transformations. -/
private theorem whiskerLeft_congr {B C : Type*} [Bicategory B] [Bicategory C] (K : B ⥤ᵖ C)
    {F H : C ⥤ᵖ Cat.{u, u + 1}} {a b : F ⟶ H} (e : a ≅ b) :
    Nonempty (K.whiskerLeft a ≅ K.whiskerLeft b) :=
  ⟨⟨K.whiskerLeft₂ e.hom, K.whiskerLeft₂ e.inv,
    by rw [← Pseudofunctor.whiskerLeft₂_comp, e.hom_inv_id, Pseudofunctor.whiskerLeft₂_id],
    by rw [← Pseudofunctor.whiskerLeft₂_comp, e.inv_hom_id, Pseudofunctor.whiskerLeft₂_id]⟩⟩

section Restrict

variable {G H : Grp (Over (Spec (CommRingCat.of k)))} (ρ : H ⟶ G)
  {F₁ F₂ F₃ : LocallyDiscrete (Over (Spec (CommRingCat.of k)))ᵒᵖ ⥤ᵖ Cat.{u, u + 1}}
  {A₁ : CoherentGroupPresheafAction (yonedaGrp.obj G) F₁}
  {A₂ : CoherentGroupPresheafAction (yonedaGrp.obj G) F₂}
  {A₃ : CoherentGroupPresheafAction (yonedaGrp.obj G) F₃}

private theorem res_comp (a : A₁.action ⟶ A₂.action) (b : A₂.action ⟶ A₃.action) :
    Nonempty (CoherentGroupPresheafAction.restrictGroupHom (yonedaGrp.map ρ) (A := A₁) (A' := A₃)
        (a ≫ b) ≅
      CoherentGroupPresheafAction.restrictGroupHom (yonedaGrp.map ρ) (A := A₁) (A' := A₂) a ≫
        CoherentGroupPresheafAction.restrictGroupHom (yonedaGrp.map ρ) (A := A₂) (A' := A₃) b) := by
  simp only [CoherentGroupPresheafAction.restrictGroupHom_eq_whiskerLeft]
  exact ⟨Pseudofunctor.whiskerLeftComp _ a b⟩

private theorem res_congr {a b : A₁.action ⟶ A₂.action} (e : a ≅ b) :
    Nonempty (CoherentGroupPresheafAction.restrictGroupHom (yonedaGrp.map ρ) (A := A₁) (A' := A₂)
        a ≅
      CoherentGroupPresheafAction.restrictGroupHom (yonedaGrp.map ρ) (A := A₁) (A' := A₂) b) := by
  simp only [CoherentGroupPresheafAction.restrictGroupHom_eq_whiskerLeft]
  exact whiskerLeft_congr _ e

private theorem res_id :
    Nonempty (CoherentGroupPresheafAction.restrictGroupHom (yonedaGrp.map ρ) (A := A₁) (A' := A₁)
        (𝟙 _) ≅ 𝟙 _) := by
  rw [CoherentGroupPresheafAction.restrictGroupHom_eq_whiskerLeft]
  exact ⟨Pseudofunctor.whiskerLeftId _ A₁.action⟩

/-- Composing a map into a restricted action with the restrictions of `u` and `v` is composing it
with the restriction of a map isomorphic to `u ≫ v`. -/
private theorem res_through {E : LocallyDiscrete (Grothendieck
      (yonedaGrp.obj H ⋙ forget₂ GrpCat MonCat ⋙ MonCat.toCat)) ⥤ᵖ Cat.{u, u + 1}}
    (x : E ⟶ (A₁.restrictGroup (yonedaGrp.map ρ)).action)
    (a : A₁.action ⟶ A₂.action) (b : A₂.action ⟶ A₃.action) (c : A₁.action ⟶ A₃.action)
    (e : a ≫ b ≅ c) :
    Nonempty ((x ≫ CoherentGroupPresheafAction.restrictGroupHom (yonedaGrp.map ρ)
        (A := A₁) (A' := A₂) a) ≫
        CoherentGroupPresheafAction.restrictGroupHom (yonedaGrp.map ρ) (A := A₂) (A' := A₃) b ≅
      x ≫ CoherentGroupPresheafAction.restrictGroupHom (yonedaGrp.map ρ)
        (A := A₁) (A' := A₃) c) := by
  obtain ⟨m⟩ := res_comp ρ a b
  obtain ⟨n⟩ := res_congr ρ e
  exact ⟨α_ _ _ _ ≪≫ Bicategory.whiskerLeftIso x (m.symm ≪≫ n)⟩

private theorem res_through_id {E : LocallyDiscrete (Grothendieck
      (yonedaGrp.obj H ⋙ forget₂ GrpCat MonCat ⋙ MonCat.toCat)) ⥤ᵖ Cat.{u, u + 1}}
    (x : E ⟶ (A₁.restrictGroup (yonedaGrp.map ρ)).action) :
    Nonempty (x ≫ CoherentGroupPresheafAction.restrictGroupHom (yonedaGrp.map ρ)
        (A := A₁) (A' := A₁) (𝟙 _) ≅ x) := by
  obtain ⟨m⟩ := res_id ρ (A₁ := A₁)
  exact ⟨Bicategory.whiskerLeftIso x m ≪≫ ρ_ x⟩

end Restrict

section Point

/-- Maps to a pseudofunctor with one object and one arrow in each fibre are isomorphic. -/
private theorem iso_of_trivial {C : Type*} [Category* C] {F H : LocallyDiscrete C ⥤ᵖ Cat.{u, u + 1}}
    (hobj : ∀ a (x y : H.obj a), x = y) (hhom : ∀ a {x y : H.obj a} (m n : x ⟶ y), m = n)
    (f g : F ⟶ H) : Nonempty (f ≅ g) := by
  refine ⟨Pseudofunctor.StrongTrans.isoMk (fun a => Cat.Hom.isoMk (eqToIso
    (CategoryTheory.Functor.ext (fun x => hobj a _ _) (fun x y f => hhom a _ _)))) ?_⟩
  intro a b φ
  apply Cat.Hom₂.ext
  ext x
  exact hhom b _ _

private theorem point_trivial (r : ℕ) (a) :
    (∀ x y : (Act (equivariantChowPoint (k := k) r)).obj a, x = y) ∧
      ∀ {x y : (Act (equivariantChowPoint (k := k) r)).obj a} (m n : x ⟶ y), m = n := by
  let : ModObj (Grp.X (Torus r)) (Over.mk (𝟙 (Spec (CommRingCat.of k)))) :=
    ModObj.trivialAction _ _
  rw [equivariantChowPoint_action (k := k) r]
  constructor
  · intro x y
    apply ULift.ext
    apply Discrete.ext
    exact Over.mkIdTerminal.hom_ext _ _
  · intro x y m n
    exact (@IsDiscrete.subsingleton (ULift.{u + 1} (Discrete (a.as.base.unop ⟶
      Over.mk (𝟙 (Spec (CommRingCat.of k)))))) _ (CategoryTheory.isDiscrete_ulift _) x y).elim m n

end Point

section Bicat

variable {B : Type*} [Bicategory B]

private theorem cancel_left {a b c : B} (v' : a ⟶ b) (v : b ⟶ a) (e : v' ≫ v ≅ 𝟙 _)
    (q : a ⟶ c) : Nonempty (v' ≫ v ≫ q ≅ q) :=
  ⟨(α_ _ _ _).symm ≪≫ Bicategory.whiskerRightIso e q ≪≫ λ_ q⟩

private theorem through_equalizer {W I Y P : B} (t : W ⟶ I) (r₁ : I ⟶ W) (r₂ : I ⟶ Y)
    (u₀ : W ⟶ P) (d₀ : Y ⟶ P) (n₀ : r₁ ≫ u₀ ≅ r₂ ≫ d₀) (q : P ⟶ Y) (g : W ⟶ Y) (e : u₀ ≫ q ≅ g)
    (d : d₀ ≫ q ≅ 𝟙 _) : Nonempty ((t ≫ r₁) ≫ g ≅ t ≫ r₂) :=
  ⟨α_ _ _ _ ≪≫ Bicategory.whiskerLeftIso t (Bicategory.whiskerLeftIso r₁ e.symm ≪≫
    (α_ _ _ _).symm ≪≫ Bicategory.whiskerRightIso n₀ q ≪≫ α_ _ _ _ ≪≫
    Bicategory.whiskerLeftIso r₂ d ≪≫ ρ_ r₂)⟩

end Bicat

set_option quotPrecheck false in
local notation "R[" ρ "," X "," Y "]" t:max =>
  CoherentGroupPresheafAction.restrictGroupHom (yonedaGrp.map ρ)
    (A := (X).action) (A' := (Y).action) t
set_option quotPrecheck false in
local notation "RAct(" ρ "," X ")" => ((X).action.restrictGroup (yonedaGrp.map ρ)).action
local notation "Pt" => equivariantChowPoint (k := k)

/-- Maps out of the source extend along a map inducing an equivalence of quotient stacks. -/
theorem exists_extension (ρ : Torus s ⟶ Torus r) (E : AffineEquivariantDMStack k s)
    (W : AffineEquivariantDMStack k r) (i : Act E ⟶ RAct(ρ,W))
    (hi : InducesQuotientEquiv ρ E.stack W.stack E.action W.action i)
    (Y : AffineEquivariantDMStack k r) (f : Act E ⟶ RAct(ρ,Y)) :
    ∃ g : Act W ⟶ Act Y, Nonempty (i ≫ R[ρ,W,Y] g ≅ f) := by
  obtain ⟨V, a, b, ε, hV⟩ := exists_equivariantDMStack_fibreProduct W Y (Pt r)
    (equivariantChowToPoint W) (equivariantChowToPoint Y)
  obtain ⟨ε', hV'⟩ := hV.restrict (Grothendieck.map (Functor.whiskerRight (yonedaGrp.map ρ)
    (forget₂ GrpCat MonCat ⋙ MonCat.toCat))).toPseudofunctor
  obtain ⟨t⟩ := iso_of_trivial (H := RAct(ρ,Pt r)) (fun a => (point_trivial r _).1)
    (fun a => (point_trivial r _).2) (i ≫ R[ρ,W,Pt r] (equivariantChowToPoint W))
    (f ≫ R[ρ,Y,Pt r] (equivariantChowToPoint Y))
  obtain ⟨l, ⟨l₁⟩, ⟨l₂⟩⟩ := hV'.exists_lift i f (by
    rw [← CoherentGroupPresheafAction.restrictGroupHom_eq_whiskerLeft (yonedaGrp.map ρ)
      (A := W.action) (A' := (Pt r).action) (equivariantChowToPoint W),
      ← CoherentGroupPresheafAction.restrictGroupHom_eq_whiskerLeft (yonedaGrp.map ρ)
      (A := Y.action) (A' := (Pt r).action) (equivariantChowToPoint Y)]
    exact t)
  rw [← CoherentGroupPresheafAction.restrictGroupHom_eq_whiskerLeft (yonedaGrp.map ρ)
    (A := V.action) (A' := W.action) a] at l₁
  rw [← CoherentGroupPresheafAction.restrictGroupHom_eq_whiskerLeft (yonedaGrp.map ρ)
    (A := V.action) (A' := Y.action) b] at l₂
  obtain ⟨W', C, p, i', ⟨e⟩, hi'⟩ :=
    exists_induced_quotientEquiv ρ E.stack V.stack E.action V.action l
  obtain ⟨c₁⟩ := res_through ρ i' p a (p ≫ a) (Iso.refl _)
  let e₁ := c₁.symm ≪≫ Bicategory.whiskerRightIso e _ ≪≫ l₁
  obtain ⟨s, -, ⟨s₂⟩⟩ := exists_inverse_of_induced ρ E.stack W' W.stack E.action C W.action
    i' i (p ≫ a) ⟨e₁⟩ hi'.isFiberwiseEquiv hi.isFiberwiseEquiv
  refine ⟨s ≫ p ≫ b, ?_⟩
  obtain ⟨n⟩ := cancel_left (p ≫ a) s s₂ (p ≫ b)
  obtain ⟨c₂⟩ := res_through ρ i' (p ≫ a) (s ≫ p ≫ b) (p ≫ b) n
  obtain ⟨c₃⟩ := res_through ρ i' p b (p ≫ b) (Iso.refl _)
  exact ⟨Bicategory.whiskerRightIso e₁.symm _ ≪≫ c₂ ≪≫ c₃.symm ≪≫
    Bicategory.whiskerRightIso e _ ≪≫ l₂⟩

/-- Two equivariant maps which agree after a map inducing an equivalence of quotient stacks are
isomorphic. -/
theorem extension_unique (ρ : Torus s ⟶ Torus r) (E : AffineEquivariantDMStack k s)
    (W : AffineEquivariantDMStack k r) (i : Act E ⟶ RAct(ρ,W))
    (hi : InducesQuotientEquiv ρ E.stack W.stack E.action W.action i)
    (Y : AffineEquivariantDMStack k r) (g h : Act W ⟶ Act Y)
    (e : i ≫ R[ρ,W,Y] g ≅ i ≫ R[ρ,W,Y] h) : Nonempty (g ≅ h) := by
  obtain ⟨P, q₁, q₂, ε, hP⟩ := exists_equivariantDMStack_fibreProduct Y Y (Pt r)
    (equivariantChowToPoint Y) (equivariantChowToPoint Y)
  obtain ⟨t⟩ := equivariantChowToPoint_iso W (g ≫ equivariantChowToPoint Y)
  obtain ⟨t'⟩ := equivariantChowToPoint_iso W (h ≫ equivariantChowToPoint Y)
  obtain ⟨u₀, ⟨u₁⟩, ⟨u₂⟩⟩ := hP.exists_lift g h (t ≪≫ t'.symm)
  obtain ⟨d₀, ⟨d₁⟩, ⟨d₂⟩⟩ := hP.exists_lift (𝟙 _) (𝟙 _) (Iso.refl _)
  obtain ⟨I, r₁, r₂, n₀, hI⟩ := exists_equivariantDMStack_fibreProduct W Y P u₀ d₀
  let K := (Grothendieck.map (Functor.whiskerRight (yonedaGrp.map ρ)
    (forget₂ GrpCat MonCat ⋙ MonCat.toCat))).toPseudofunctor
  obtain ⟨ε', hP'⟩ := hP.restrict K
  obtain ⟨n', hI'⟩ := hI.restrict K
  let x := i ≫ R[ρ,W,Y] g
  have hx : Nonempty (i ≫ R[ρ,W,P] u₀ ≅ x ≫ R[ρ,Y,P] d₀) := by
    obtain ⟨a₁⟩ := res_through ρ i u₀ q₁ g u₁
    obtain ⟨a₂⟩ := res_through ρ i u₀ q₂ h u₂
    obtain ⟨b₁⟩ := res_through ρ x d₀ q₁ (𝟙 _) d₁
    obtain ⟨b₂⟩ := res_through ρ x d₀ q₂ (𝟙 _) d₂
    obtain ⟨c⟩ := res_through_id ρ x
    refine hP'.iso_of_components (fun b => (point_trivial r _).2) (i ≫ R[ρ,W,P] u₀)
      (x ≫ R[ρ,Y,P] d₀) ?_ ?_
    · rw [← CoherentGroupPresheafAction.restrictGroupHom_eq_whiskerLeft (yonedaGrp.map ρ)
        (A := P.action) (A' := Y.action) q₁]
      exact a₁ ≪≫ (b₁ ≪≫ c).symm
    · rw [← CoherentGroupPresheafAction.restrictGroupHom_eq_whiskerLeft (yonedaGrp.map ρ)
        (A := P.action) (A' := Y.action) q₂]
      exact a₂ ≪≫ e.symm ≪≫ (b₂ ≪≫ c).symm
  obtain ⟨hx⟩ := hx
  obtain ⟨j, ⟨j₁⟩, -⟩ := hI'.exists_lift i x (by
    rw [← CoherentGroupPresheafAction.restrictGroupHom_eq_whiskerLeft (yonedaGrp.map ρ)
      (A := W.action) (A' := P.action) u₀,
      ← CoherentGroupPresheafAction.restrictGroupHom_eq_whiskerLeft (yonedaGrp.map ρ)
      (A := Y.action) (A' := P.action) d₀]
    exact hx)
  rw [← CoherentGroupPresheafAction.restrictGroupHom_eq_whiskerLeft (yonedaGrp.map ρ)
    (A := I.action) (A' := W.action) r₁] at j₁
  obtain ⟨m, ⟨m₁⟩⟩ := exists_extension ρ E W i hi I j
  obtain ⟨n⟩ := res_through ρ i m r₁ (m ≫ r₁) (Iso.refl _)
  obtain ⟨v', ⟨v₁⟩, -⟩ := exists_inverse_of_induced ρ E.stack W.stack W.stack E.action W.action
    W.action i i (m ≫ r₁) ⟨n.symm ≪≫ Bicategory.whiskerRightIso m₁ _ ≪≫ j₁⟩
    hi.isFiberwiseEquiv hi.isFiberwiseEquiv
  obtain ⟨z₁⟩ := through_equalizer m r₁ r₂ u₀ d₀ n₀ q₁ g u₁ d₁
  obtain ⟨z₂⟩ := through_equalizer m r₁ r₂ u₀ d₀ n₀ q₂ h u₂ d₂
  obtain ⟨y₁⟩ := cancel_left v' (m ≫ r₁) v₁ g
  obtain ⟨y₂⟩ := cancel_left v' (m ≫ r₁) v₁ h
  exact ⟨y₁.symm ≪≫ Bicategory.whiskerLeftIso v' (z₁ ≪≫ z₂.symm) ≪≫ y₂⟩

/-- An equivariant map inducing an equivalence of quotient stacks is a unit of induction. -/
theorem InducesQuotientEquiv.isTorusInductionUnit (ρ : Torus s ⟶ Torus r)
    (E : AffineEquivariantDMStack k s) (W : AffineEquivariantDMStack k r)
    (i : Act E ⟶ RAct(ρ,W))
    (hi : InducesQuotientEquiv ρ E.stack W.stack E.action W.action i) :
    IsTorusInductionUnit ρ E W i := by
  rw [isTorusInductionUnit_iff]
  intro Y f
  obtain ⟨g, ⟨e⟩⟩ := exists_extension ρ E W i hi Y f
  refine ⟨g, ⟨e⟩, fun h => ?_⟩
  rintro ⟨e'⟩
  exact extension_unique ρ E W i hi Y g h (e ≪≫ e'.symm)

end HodgeAtoms.Stack
