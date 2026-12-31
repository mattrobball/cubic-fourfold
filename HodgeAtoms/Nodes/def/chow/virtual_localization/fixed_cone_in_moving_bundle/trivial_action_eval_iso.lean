module

public import HodgeAtoms.Nodes.«def».chow.virtual_localization.fixed_cone_in_moving_bundle.pointed_torsor_translation
public import HodgeAtoms.Nodes.Concepts.torsor_section_is_initial_labelled_point
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_unit
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_total_public.coherentEquivariantMapsPrecomp
public import HodgeAtoms.Nodes.«def».stack_layer.grothendieck_precomp
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.fixed_cone_in_moving_bundle.split_torus_comm
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.trivial_coherent_action_public.trivialCoherentAction

/-!
# Evaluation equivalence on pointed torsors for the trivial action

For a pointed fppf `G`-torsor `(Q, π : Q.X ⟶ U, s : U ⟶ Q.X, hs : s ≫ π = 𝟙 U)` and the trivial
coherent action `A = trivialCoherentAction (yonedaGrp.obj G) F`:
1. `equivariantMaps_evalHomEquiv`: morphisms `V₁ ⟶ V₂` in `CoherentEquivariantMaps G A Q` are in
   bijection with morphisms `coherentEquivariantMap_at G A Q U s V₁ ⟶ coherentEquivariantMap_at G A Q U s V₂`
   in `F.obj ⟨op U⟩`, because `o = ⟨singleObjSection U, s⟩` is initial in `SchemeActionLabels G Q`.
2. `trivialAction_eval_sectionTranslate_iso`: for any `g : U ⟶ G.X`, evaluating `V` at
   `g • s` is canonically isomorphic to evaluating `V` at `s`.
-/

public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open CartesianMonoidalCategory MonoidalCategory
open scoped Bicategory MonObj Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

set_option backward.isDefEq.respectTransparency false

/-- Transport the fiber of a Grothendieck morphism whose base is `eqToHom hbo` across
category equalities. -/
private def grothHomFiberTransport {S : Scheme.{u}} (G : Grp (Over S))
    {F : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1}}
    (A : CoherentGroupPresheafAction (yonedaGrp.obj G) F)
    {x₁ x₂ : Pseudofunctor.Grothendieck A.action} (φ : x₁ ⟶ x₂)
    (hbo : x₁.base = x₂.base) (hb : φ.base = eqToHom hbo)
    {D : Cat.{u, u + 1}} (e : A.action.obj ⟨x₁.base⟩ = D) :
    (eqToHom e).toFunctor.obj x₁.fiber ⟶
      (eqToHom ((congrArg (fun a => A.action.obj ⟨a⟩) hbo.symm).trans e)).toFunctor.obj
        x₂.fiber := by
  obtain ⟨a₁, f₁⟩ := x₁
  obtain ⟨a₂, f₂⟩ := x₂
  cases hbo
  have hb' : φ.base = 𝟙 _ := by simpa using hb
  exact (eqToHom e).toFunctor.map
    ((Cat.Hom.toNatIso (A.action.mapId ⟨a₁⟩)).inv.app f₁ ≫
      eqToHom (congrArg (fun g => (A.action.map g.toLoc).toFunctor.obj f₁) hb'.symm) ≫
        φ.fiber)

/-- The transport construction determines the Grothendieck morphism. -/
private lemma grothHomFiberTransport_injective {S : Scheme.{u}} (G : Grp (Over S))
    {F : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1}}
    (A : CoherentGroupPresheafAction (yonedaGrp.obj G) F)
    {x₁ x₂ : Pseudofunctor.Grothendieck A.action} {φ ψ : x₁ ⟶ x₂}
    (hbo : x₁.base = x₂.base) (hbφ : φ.base = eqToHom hbo) (hbψ : ψ.base = eqToHom hbo)
    {D : Cat.{u, u + 1}} (e : A.action.obj ⟨x₁.base⟩ = D)
    (h : grothHomFiberTransport G A φ hbo hbφ e = grothHomFiberTransport G A ψ hbo hbψ e) :
    φ = ψ := by
  obtain ⟨a₁, f₁⟩ := x₁
  obtain ⟨a₂, f₂⟩ := x₂
  cases hbo
  cases e
  obtain ⟨φb, φf⟩ := φ
  obtain ⟨ψb, ψf⟩ := ψ
  have hbφ' : φb = 𝟙 _ := by simpa using hbφ
  have hbψ' : ψb = 𝟙 _ := by simpa using hbψ
  subst hbφ'
  subst hbψ'
  have h' : (Cat.Hom.toNatIso (A.action.mapId ⟨a₁⟩)).inv.app f₁ ≫ 𝟙 _ ≫ φf =
      (Cat.Hom.toNatIso (A.action.mapId ⟨a₁⟩)).inv.app f₁ ≫ 𝟙 _ ≫ ψf := h
  simp only [Category.id_comp] at h'
  have hφf : φf = ψf := (cancel_epi _).mp h'
  cases hφf
  rfl

/-- The fiber transport depends on a Grothendieck morphism only through the morphism
itself, not through the proofs about its base. -/
private lemma grothHomFiberTransport_congr {S : Scheme.{u}} (G : Grp (Over S))
    {F : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1}}
    (A : CoherentGroupPresheafAction (yonedaGrp.obj G) F)
    {x₁ x₂ : Pseudofunctor.Grothendieck A.action} {φ ψ : x₁ ⟶ x₂} (h : φ = ψ)
    (hbo : x₁.base = x₂.base) (hbφ : φ.base = eqToHom hbo) (hbψ : ψ.base = eqToHom hbo)
    {D : Cat.{u, u + 1}} (e : A.action.obj ⟨x₁.base⟩ = D) :
    grothHomFiberTransport G A φ hbo hbφ e = grothHomFiberTransport G A ψ hbo hbψ e := by
  cases h
  rfl

/-- Morphisms in `CoherentEquivariantMaps` are vertical: their components have base
`eqToHom` of the equality of the base objects. -/
private lemma equivariantHom_app_base {S : Scheme.{u}} (G : Grp (Over S))
    {F : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1}}
    (A : CoherentGroupPresheafAction (yonedaGrp.obj G) F) (Q : Mod (Over S) G.X)
    {V₁ V₂ : CoherentEquivariantMaps G A Q} (φ : V₁ ⟶ V₂) (y : SchemeActionLabels G Q)
    (h : (V₁.val.obj y).base = (V₂.val.obj y).base) :
    (φ.val.app y).base = eqToHom h := by
  have hφ := φ.property
  have hfac := CategoryTheory.IsHomLift.fac'
    (p := (Functor.whiskeringRight _ _ _).obj (Pseudofunctor.Grothendieck.forget A.action))
    (f := 𝟙 (Grothendieck.forget (schemeActionPoints G Q.X ⋙ discreteCat))) φ.val
  have h2 := NatTrans.congr_app hfac y
  refine h2.trans ?_
  simp

/-- A natural transformation between the underlying functors of equivariant maps whose
components are vertical is a morphism in `CoherentEquivariantMaps`. -/
private lemma equivariantIsHomLift_of_app_base {S : Scheme.{u}} (G : Grp (Over S))
    {F : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1}}
    (A : CoherentGroupPresheafAction (yonedaGrp.obj G) F) (Q : Mod (Over S) G.X)
    {V₁ V₂ : CoherentEquivariantMaps G A Q} (ξ : V₁.val ⟶ V₂.val)
    (h : ∀ y, (ξ.app y).base = eqToHom ((Functor.congr_obj V₁.property y).trans
      (Functor.congr_obj V₂.property y).symm)) :
    ((Functor.whiskeringRight (SchemeActionLabels G Q) _ _).obj
      (Pseudofunctor.Grothendieck.forget A.action)).IsHomLift
      (𝟙 (Grothendieck.forget (schemeActionPoints G Q.X ⋙ discreteCat.{u, u}))) ξ := by
  apply CategoryTheory.IsHomLift.of_fac' _ _ _ V₁.property V₂.property
  apply NatTrans.ext
  funext y
  refine (h y).trans ?_
  simp

/-- Cancellation in a Grothendieck construction against a morphism whose target fiber
category is a groupoid. -/
private lemma grothCancelLocal {S : Scheme.{u}} (G : Grp (Over S))
    {F : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1}}
    (A : CoherentGroupPresheafAction (yonedaGrp.obj G) F)
    {a b c : Pseudofunctor.Grothendieck A.action} (f : a ⟶ b) (g g' : b ⟶ c)
    (hb : g.base = g'.base) [IsGroupoid (A.action.obj ⟨b.base⟩)]
    (h : f ≫ g = f ≫ g') : g = g' := by
  rcases g with ⟨gb, gf⟩
  rcases g' with ⟨gb', gf'⟩
  dsimp only at hb
  subst hb
  have hc := Pseudofunctor.Grothendieck.Hom.congr h
  simp only [Pseudofunctor.Grothendieck.categoryStruct_comp_fiber, eqToHom_refl] at hc
  erw [Category.id_comp] at hc
  have hc' := (cancel_epi _).1 ((cancel_epi _).1 hc)
  rw [hc']

/-- Two arrows out of one object of `∫ A.action` with the same base, up to an equality of
targets, differ by a unique vertical arrow. -/
private lemma grothExistsUniqueVerticalLocal {S : Scheme.{u}} (G : Grp (Over S))
    {F : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1}}
    (A : CoherentGroupPresheafAction (yonedaGrp.obj G) F)
    [∀ b, IsGroupoid (A.action.obj b)]
    {a b c : Pseudofunctor.Grothendieck A.action} (f : a ⟶ b) (g : a ⟶ c)
    (h : b.base = c.base) (hb : f.base ≫ eqToHom h = g.base) :
    ∃! v : b ⟶ c, v.base = eqToHom h ∧ f ≫ v = g := by
  rcases b with ⟨b, y⟩
  rcases c with ⟨c, x⟩
  rcases f with ⟨f, φ⟩
  rcases g with ⟨g, gam⟩
  dsimp only at h
  subst h
  dsimp only at hb
  rw [eqToHom_refl] at hb
  have hg : f = g := (Category.comp_id f).symm.trans hb
  subst hg
  have hz : (A.action.map (f ≫ 𝟙 b).toLoc).toFunctor.obj a.fiber =
      (A.action.map f.toLoc).toFunctor.obj a.fiber := by rw [Category.comp_id]
  let F₁ : a ⟶ (⟨b, y⟩ : Pseudofunctor.Grothendieck A.action) := ⟨f, φ⟩
  let Γ₁ : a ⟶ (⟨b, x⟩ : Pseudofunctor.Grothendieck A.action) := ⟨f, gam⟩
  let V₁' : (⟨b, y⟩ : Pseudofunctor.Grothendieck A.action) ⟶ ⟨b, x⟩ :=
    ⟨𝟙 b, inv ((A.action.map (𝟙 b).toLoc).toFunctor.map φ) ≫
      inv ((A.action.mapComp f.toLoc (𝟙 b).toLoc).hom.toNatTrans.app a.fiber) ≫ eqToHom hz ≫ gam⟩
  have hcomp : F₁ ≫ V₁' = Γ₁ := by
    apply Pseudofunctor.Grothendieck.Hom.ext
    · simp only [Pseudofunctor.Grothendieck.categoryStruct_comp_fiber, F₁, V₁', Γ₁,
        IsIso.hom_inv_id_assoc]
      exact (eqToHom_trans_assoc _ _ _).trans (by simp)
    · exact Category.comp_id f
  refine ⟨V₁', ⟨rfl, hcomp⟩, ?_⟩
  · rintro v ⟨hv, hv'⟩
    exact grothCancelLocal G A F₁ _ _ (hv.trans rfl) (hv'.trans hcomp.symm)

private lemma compEqToHomOfEqLocal {C : Type*} [Category* C] {a b c d : C} {m : a ⟶ c}
    {n : b ⟶ d} {h₁ : a = b} {h₂ : d = c} (e : m = eqToHom h₁ ≫ n ≫ eqToHom h₂)
    (h₃ : c = d) :
    m ≫ eqToHom h₃ = eqToHom h₁ ≫ n := by
  subst h₁ h₂
  simpa using e

/-- Vertical transformations of diagrams in `∫ A.action` are prescribed freely and
uniquely at an initial index. -/
private lemma grothExistsUniqueVerticalNatTransLocal {S : Scheme.{u}} (G : Grp (Over S))
    {F : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1}}
    (A : CoherentGroupPresheafAction (yonedaGrp.obj G) F)
    (hFG : ∀ U : (Over S)ᵒᵖ, IsGroupoid (F.obj ⟨U⟩))
    {L : Type*} [Category* L] {o : L} (ho : Limits.IsInitial o)
    (x y : L ⥤ Pseudofunctor.Grothendieck A.action)
    (h : x ⋙ Pseudofunctor.Grothendieck.forget A.action =
      y ⋙ Pseudofunctor.Grothendieck.forget A.action)
    (δ : x.obj o ⟶ y.obj o) (hδ : δ.base = eqToHom (Functor.congr_obj h o)) :
    ∃! ξ : x ⟶ y, (∀ l, (ξ.app l).base = eqToHom (Functor.congr_obj h l)) ∧ ξ.app o = δ := by
  haveI : ∀ b, IsGroupoid (A.action.obj b) := by
    intro b
    obtain ⟨V, s⟩ := b
    have hx : (⟨V, s⟩ : Grothendieck ((yonedaGrp.obj G) ⋙ forget₂ GrpCat MonCat ⋙
        MonCat.toCat)) = (yonedaGrp.obj G).singleObjSection.toFunctor.obj V := rfl
    rw [hx]
    have h1 : F.obj ⟨V⟩ = A.action.obj
        ⟨(yonedaGrp.obj G).singleObjSection.toFunctor.obj V⟩ :=
      congrArg (fun P : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1} => P.obj ⟨V⟩)
        A.restrict.symm
    exact h1 ▸ hFG V
  have hbase : ∀ {l l' : L} (m : l ⟶ l'), (x.map m).base ≫ eqToHom (Functor.congr_obj h l') =
      eqToHom (Functor.congr_obj h l) ≫ (y.map m).base := by
    intro l l' m
    exact compEqToHomOfEqLocal (Functor.congr_hom h m) _
  have hfill := fun l => grothExistsUniqueVerticalLocal G A (x.map (ho.to l))
    (δ ≫ y.map (ho.to l)) (Functor.congr_obj h l)
    ((hbase (ho.to l)).trans (congrArg (· ≫ (y.map (ho.to l)).base) hδ.symm))
  choose ξ hξ hu using hfill
  refine ⟨⟨ξ, ?_⟩, ⟨fun l => (hξ l).1, ?_⟩, ?_⟩
  · intro l l' m
    refine grothCancelLocal G A (x.map (ho.to l)) _ _ ?_ ?_
    · exact (congrArg ((x.map m).base ≫ ·) (hξ l').1).trans
        ((hbase m).trans (congrArg (· ≫ (y.map m).base) (hξ l).1.symm))
    · rw [← Category.assoc, ← x.map_comp, ho.hom_ext (ho.to l ≫ m) (ho.to l'), (hξ l').2,
        ← Category.assoc, (hξ l).2, Category.assoc, ← y.map_comp,
        ho.hom_ext (ho.to l ≫ m) (ho.to l')]
  · symm
    apply hu
    have e : ho.to o = 𝟙 o := ho.hom_ext _ _
    exact ⟨hδ, by rw [e, x.map_id, y.map_id, Category.id_comp, Category.comp_id]⟩
  · rintro ζ ⟨hζ, hζ'⟩
    exact NatTrans.ext (funext fun l => hu l _ ⟨hζ l, by rw [ζ.naturality, hζ']⟩)

/-- The action map along `eqToHom h` is canonically the `eqToHom` functor. -/
private def actionMapEqToHomIso {S : Scheme.{u}} (G : Grp (Over S))
    {F : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1}}
    (A : CoherentGroupPresheafAction (yonedaGrp.obj G) F)
    {x y : Grothendieck ((yonedaGrp.obj G) ⋙ forget₂ GrpCat MonCat ⋙ MonCat.toCat)}
    (h : x = y) :
    (A.action.map (eqToHom h).toLoc).toFunctor ≅
      (eqToHom (congrArg (fun a => A.action.obj ⟨a⟩) h)).toFunctor := by
  cases h
  exact Cat.Hom.toNatIso (A.action.mapId ⟨x⟩)

/-- The base of `eqToHom` in a Grothendieck construction is `eqToHom` of the
congruent equality of bases. -/
private lemma grothEqToHom_base {S : Scheme.{u}} (G : Grp (Over S))
    {a₁ a₂ : Grothendieck ((yonedaGrp.obj G) ⋙ forget₂ GrpCat MonCat ⋙ MonCat.toCat)}
    (h : a₁ = a₂) :
    (eqToHom h).base = eqToHom (congrArg Grothendieck.base h) := by
  cases h
  simp

/-- Conjugating a morphism by mutually inverse `eqToHom` functors is, up to
`eqToHom` morphisms at the endpoints, the morphism itself. -/
private lemma eqToHom_map_eqToHom_map {C D : Cat.{u, u + 1}} {p : C = D} {x y : C}
    (f : (eqToHom p).toFunctor.obj x ⟶ (eqToHom p).toFunctor.obj y) :
    (eqToHom p).toFunctor.map ((eqToHom p.symm).toFunctor.map f) =
      eqToHom (congrArg (fun (F : D ⥤ D) => F.obj ((eqToHom p).toFunctor.obj x))
        (show (eqToHom p.symm).toFunctor ⋙ (eqToHom p).toFunctor = 𝟭 D by
          simp [← Cat.Hom.comp_toFunctor, eqToHom_trans])) ≫ f ≫
      eqToHom (congrArg (fun (F : D ⥤ D) => F.obj ((eqToHom p).toFunctor.obj y))
        (show (eqToHom p.symm).toFunctor ⋙ (eqToHom p).toFunctor = 𝟭 D by
          simp [← Cat.Hom.comp_toFunctor, eqToHom_trans])).symm := by
  cases p
  simp

/-- Given a morphism `e` between the fiber transports of `f₁` and `f₂` to a common
category `D`, there is a morphism `⟨a₁, f₁⟩ ⟶ ⟨a₂, f₂⟩` over `eqToHom hbo` whose fiber
transport is `e`. -/
private lemma exists_grothHomFiberTransport_eq {S : Scheme.{u}} (G : Grp (Over S))
    {F : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1}}
    (A : CoherentGroupPresheafAction (yonedaGrp.obj G) F)
    {a₁ a₂ : Grothendieck ((yonedaGrp.obj G) ⋙ forget₂ GrpCat MonCat ⋙ MonCat.toCat)}
    {f₁ : A.action.obj ⟨a₁⟩} {f₂ : A.action.obj ⟨a₂⟩} (hbo : a₁ = a₂)
    {D : Cat.{u, u + 1}} (e₁ : A.action.obj ⟨a₁⟩ = D) (e₂ : A.action.obj ⟨a₂⟩ = D)
    (e : (eqToHom e₁).toFunctor.obj f₁ ⟶ (eqToHom e₂).toFunctor.obj f₂) :
    ∃ δ : (⟨a₁, f₁⟩ : Pseudofunctor.Grothendieck A.action) ⟶ ⟨a₂, f₂⟩,
      ∃ hδ : δ.base = eqToHom hbo, grothHomFiberTransport G A δ hbo hδ e₁ = e := by
  cases hbo
  let eq₁ := eqToIso e₁
  let eq₂ := eqToIso e₂
  let heval : (eqToHom (congrArg (fun a => A.action.obj ⟨a⟩) (rfl : a₁ = a₁))).toFunctor.obj
        f₁ ⟶ f₂ :=
    (eqToIso (congrArg (fun (K : Cat.Hom (A.action.obj ⟨a₁⟩) (A.action.obj ⟨a₁⟩)) =>
          K.toFunctor.obj f₁)
        (show eq₁.hom ≫ eq₂.inv =
          eqToHom (congrArg (fun a => A.action.obj ⟨a⟩) (rfl : a₁ = a₁)) by
          simp [eq₁, eq₂]))).inv ≫
      eq₂.inv.toFunctor.map e ≫
        (eqToIso (by
          have hfun : (eqToHom e₂).toFunctor ⋙ (eqToHom e₂.symm).toFunctor = 𝟭 _ := by
            simp only [← Cat.Hom.comp_toFunctor, eqToHom_trans, eqToHom_refl,
              Cat.Hom.id_toFunctor]
          simp only [eq₂, ← CategoryTheory.Functor.comp_obj]
          exact congrArg (fun Fcat => Fcat.obj f₂) hfun)).hom
  let hiso := actionMapEqToHomIso G A (rfl : a₁ = a₁)
  refine ⟨Pseudofunctor.Grothendieck.Hom.mk (eqToHom rfl)
    (hiso.hom.app f₁ ≫ heval), rfl, ?_⟩
  dsimp [grothHomFiberTransport, heval, eq₁, eq₂, hiso, actionMapEqToHomIso]
  simp [eqToHom_map, eqToHom_trans, Category.assoc, eqToHom_map_eqToHom_map]

/-- Evaluation at a section `s : U ⟶ Q.X` of a morphism `φ : V₁ ⟶ V₂` in
`CoherentEquivariantMaps G A Q`. -/
def coherentEquivariantMap_at_map {S : Scheme.{u}} (G : Grp (Over S))
    {F : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1}}
    (A : CoherentGroupPresheafAction (yonedaGrp.obj G) F)
    (Q : Mod (Over S) G.X) (U : Over S) (s : U ⟶ Q.X)
    {V₁ V₂ : CoherentEquivariantMaps G A Q} (φ : V₁ ⟶ V₂) :
    coherentEquivariantMap_at G A Q U s V₁ ⟶ coherentEquivariantMap_at G A Q U s V₂ := by
  let b := (yonedaGrp.obj G).singleObjSection.toFunctor.obj (op U)
  let o : SchemeActionLabels G Q := ⟨b, ⟨⟨s⟩⟩⟩
  have h1 : (V₁.val.obj o).base = b := CategoryTheory.Functor.congr_obj V₁.property o
  have h2 : (V₂.val.obj o).base = b := CategoryTheory.Functor.congr_obj V₂.property o
  have h3 : A.action.obj ⟨b⟩ = F.obj ⟨op U⟩ :=
    congrArg (fun (K : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1}) => K.obj ⟨op U⟩) A.restrict
  have hφBase : (φ.val.app o).base = eqToHom (h1.trans h2.symm) :=
    equivariantHom_app_base G A Q φ o (h1.trans h2.symm)
  exact grothHomFiberTransport G A (φ.val.app o) (h1.trans h2.symm) hφBase
    ((congrArg (fun a => A.action.obj ⟨a⟩) h1).trans h3)

/-- On a pointed fppf `G`-torsor `(Q, π, s, hs)`, morphisms `V₁ ⟶ V₂` in
`CoherentEquivariantMaps G A Q` are in bijection with morphisms between their evaluations at `s`. -/
theorem coherentEquivariantMap_at_map_bijective {S : Scheme.{u}} (G : Grp (Over S))
    {F : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1}}
    (hFG : ∀ U : (Over S)ᵒᵖ, IsGroupoid (F.obj ⟨U⟩))
    (A : CoherentGroupPresheafAction (yonedaGrp.obj G) F)
    (Q : Mod (Over S) G.X) {U : Over S} (π : Q.X ⟶ U) [IsFppfGTorsor (G := G.X) π]
    (s : U ⟶ Q.X) (hs : s ≫ π = 𝟙 U)
    (V₁ V₂ : CoherentEquivariantMaps G A Q) :
    Function.Bijective (coherentEquivariantMap_at_map G A Q U s (V₁ := V₁) (V₂ := V₂)) := by
  let b := Grothendieck.forget (schemeActionPoints G Q.X ⋙ discreteCat.{u, u})
  let o : SchemeActionLabels G Q :=
    ⟨(yonedaGrp.obj G).singleObjSection.toFunctor.obj (op U), ⟨⟨s⟩⟩⟩
  let h₀ : Limits.IsInitial o := torsorSectionIsInitialLabelledPoint G Q π s hs
  have hGroupoid : ∀ a, IsGroupoid (A.action.obj ⟨a⟩) := fun a => by
    have ha : A.action.obj ⟨a⟩ = F.obj ⟨a.base⟩ := by
      have h := congrArg (fun (K : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1}) => K.obj ⟨a.base⟩)
        A.restrict
      exact h
    exact ha ▸ hFG a.base
  have hbase : ∀ (V : CoherentEquivariantMaps G A Q) (y : SchemeActionLabels G Q),
      (V.val.obj y).base = b.obj y := fun V y => CategoryTheory.Functor.congr_obj V.property y
  constructor
  · -- Injectivity: any morphism `φ : V₁ ⟶ V₂` is uniquely determined by `φ.val.app o` via
    -- naturality along the unique arrow `h₀.to y : o ⟶ y`.
    intro φ₁ φ₂ hEq
    apply Subtype.ext
    apply NatTrans.ext
    funext y
    have hAtO : φ₁.val.app o = φ₂.val.app o := by
      have h1 : (V₁.val.obj o).base = b.obj o := hbase V₁ o
      have h2 : (V₂.val.obj o).base = b.obj o := hbase V₂ o
      have h3 : A.action.obj ⟨b.obj o⟩ = F.obj ⟨op U⟩ :=
        congrArg (fun (K : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1}) => K.obj ⟨op U⟩) A.restrict
      have hφ₁Base : (φ₁.val.app o).base = eqToHom (h1.trans h2.symm) :=
        equivariantHom_app_base G A Q φ₁ o (h1.trans h2.symm)
      have hφ₂Base : (φ₂.val.app o).base = eqToHom (h1.trans h2.symm) :=
        equivariantHom_app_base G A Q φ₂ o (h1.trans h2.symm)
      have hEq' : grothHomFiberTransport G A (φ₁.val.app o) (h1.trans h2.symm) hφ₁Base
            ((congrArg (fun a => A.action.obj ⟨a⟩) h1).trans h3) =
          grothHomFiberTransport G A (φ₂.val.app o) (h1.trans h2.symm) hφ₂Base
            ((congrArg (fun a => A.action.obj ⟨a⟩) h1).trans h3) := by
        simpa only [coherentEquivariantMap_at_map] using hEq
      exact grothHomFiberTransport_injective G A (h1.trans h2.symm) hφ₁Base hφ₂Base
        ((congrArg (fun a => A.action.obj ⟨a⟩) h1).trans h3) hEq'
    have hn₁ := φ₁.val.naturality (h₀.to y)
    have hn₂ := φ₂.val.naturality (h₀.to y)
    have hEqY : V₁.val.map (h₀.to y) ≫ φ₁.val.app y = V₁.val.map (h₀.to y) ≫ φ₂.val.app y := by
      rw [hn₁, hn₂, hAtO]
    have hφ₁y : (φ₁.val.app y).base = eqToHom ((hbase V₁ y).trans (hbase V₂ y).symm) :=
      equivariantHom_app_base G A Q φ₁ y ((hbase V₁ y).trans (hbase V₂ y).symm)
    have hφ₂y : (φ₂.val.app y).base = eqToHom ((hbase V₁ y).trans (hbase V₂ y).symm) :=
      equivariantHom_app_base G A Q φ₂ y ((hbase V₁ y).trans (hbase V₂ y).symm)
    haveI : IsGroupoid (A.action.obj ⟨(V₁.val.obj y).base⟩) := hGroupoid _
    exact grothCancelLocal G A (V₁.val.map (h₀.to y)) (φ₁.val.app y) (φ₂.val.app y)
      (hφ₁y.trans hφ₂y.symm) hEqY
  · -- Surjectivity: given `e : eval V₁ ⟶ eval V₂`, transport to `eoHom : V₁.val.obj o ⟶ V₂.val.obj o`
    -- and extend uniquely to all `y : SchemeActionLabels G Q` along `h₀.to y`.
    intro e
    have h1 : (V₁.val.obj o).base = b.obj o := hbase V₁ o
    have h2 : (V₂.val.obj o).base = b.obj o := hbase V₂ o
    have h3 : A.action.obj ⟨b.obj o⟩ = F.obj ⟨op U⟩ :=
      congrArg (fun (K : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1}) => K.obj ⟨op U⟩) A.restrict
    have hbo : (V₁.val.obj o).base = (V₂.val.obj o).base := h1.trans h2.symm
    obtain ⟨eoHom, hδbase, htransportEo⟩ := exists_grothHomFiberTransport_eq G A hbo
      ((congrArg (fun a => A.action.obj ⟨a⟩) h1).trans h3)
      ((congrArg (fun a => A.action.obj ⟨a⟩) h2).trans h3) e
    have hxy : V₁.val ⋙ Pseudofunctor.Grothendieck.forget A.action =
        V₂.val ⋙ Pseudofunctor.Grothendieck.forget A.action :=
      V₁.property.trans V₂.property.symm
    have hδ : eoHom.base = eqToHom (Functor.congr_obj hxy o) := hδbase
    obtain ⟨ξ, ⟨hξbase, hξo⟩, _hξu⟩ :=
      grothExistsUniqueVerticalNatTransLocal G A hFG h₀ V₁.val V₂.val hxy eoHom hδ
    let φ : V₁ ⟶ V₂ := ⟨ξ, equivariantIsHomLift_of_app_base G A Q ξ (fun l => hξbase l)⟩
    refine ⟨φ, ?_⟩
    have hAtO : φ.val.app o = eoHom := hξo
    exact (grothHomFiberTransport_congr G A hAtO hbo
      (equivariantHom_app_base G A Q φ o hbo) hδbase
      ((congrArg (fun a => A.action.obj ⟨a⟩) h1).trans h3)).trans htransportEo

/-- For the trivial coherent action, evaluating an equivariant map `V` on a pointed torsor
at `g • s` is canonically isomorphic to evaluating `V` at `s`. -/
def trivialAction_eval_sectionTranslate_iso {S : Scheme.{u}} (G : Grp (Over S))
    {F : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1}}
    (hFG : ∀ U : (Over S)ᵒᵖ, IsGroupoid (F.obj ⟨U⟩))
    {U : Over S} (q : QuotientStackObj G.X (Over.mk (𝟙 S)) U)
    (s : U ⟶ q.E) (hs : s ≫ q.π = 𝟙 U) (g : U ⟶ G.X)
    (V : CoherentEquivariantMaps G (trivialCoherentAction (yonedaGrp.obj G) F)
      (letI := q.act; (⟨q.E⟩ : Mod (Over S) G.X))) :
    coherentEquivariantMap_at G (trivialCoherentAction (yonedaGrp.obj G) F)
      (letI := q.act; (⟨q.E⟩ : Mod (Over S) G.X)) U s V ≅
      coherentEquivariantMap_at G (trivialCoherentAction (yonedaGrp.obj G) F)
        (letI := q.act; (⟨q.E⟩ : Mod (Over S) G.X)) U
        (sectionTranslate G q g s) V := by
  let A := trivialCoherentAction (yonedaGrp.obj G) F
  letI := q.act
  let Q : Mod (Over S) G.X := ⟨q.E⟩
  letI := q.act
  letI := q.isTorsor
  let b := (yonedaGrp.obj G).singleObjSection.toFunctor.obj (op U)
  let o : SchemeActionLabels G Q := ⟨b, ⟨⟨s⟩⟩⟩
  let o' : SchemeActionLabels G Q := ⟨b, ⟨⟨sectionTranslate G q g s⟩⟩⟩
  let h₀ : Limits.IsInitial o := torsorSectionIsInitialLabelledPoint G Q q.π s hs
  let f : o ⟶ o' := h₀.to o'
  -- The arrow `V.val.map f : V.val.obj o ⟶ V.val.obj o'` has base in `deloopedPresheaf` over
  -- `𝟙 (op U)`, and under the trivial action `A.action.map` acts as `F.map (𝟙 (op U)) ≅ 𝟙`.
  have h1 : (V.val.obj o).base = b := CategoryTheory.Functor.congr_obj V.property o
  have h2 : (V.val.obj o').base = b := CategoryTheory.Functor.congr_obj V.property o'
  have h3 : A.action.obj ⟨b⟩ = F.obj ⟨op U⟩ := by
    have h := congrArg (fun (K : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1}) =>
      K.obj ⟨op U⟩) A.restrict
    exact h
  haveI : IsGroupoid (F.obj ⟨op U⟩) := hFG (op U)
  have hOver : f.base.base = 𝟙 (op U) := by
    have hs1 : (sectionTranslate G q g s) ≫ q.π = 𝟙 U := sectionTranslate_over G q g s hs
    have hw2 := Over.w (((actionLabelInvariantProjection G Q q.π q.isTorsor.actOver).map
      f).unop)
    have hbase_eq : f.base.base.unop = 𝟙 U := by
      have ho1 : o.fiber.down.as = s := rfl
      have ho2 : o'.fiber.down.as = sectionTranslate G q g s := rfl
      have h2 : f.base.base.unop ≫ (𝟙 U) = 𝟙 U := by
        simpa [actionLabelInvariantProjection, Category.assoc, hs, hs1, ho1, ho2] using hw2
      exact (Category.comp_id _).symm.trans h2
    exact Quiver.Hom.unop_inj hbase_eq
  have hfbT : (V.val.map f).base = eqToHom h1 ≫ f.base ≫ eqToHom h2.symm := by
    have hm1 := Functor.congr_hom V.property f
    simp only [Functor.whiskeringRight_obj_obj, CategoryTheory.Functor.comp_map,
      Pseudofunctor.Grothendieck.forget_map] at hm1
    exact hm1
  have hfbT2 : (V.val.map f).base.base =
      eqToHom (congrArg (fun a => a.base) h1) ≫ f.base.base ≫
        eqToHom (congrArg (fun a => a.base) h2.symm) := by
    have h2' := congrArg (fun α => α.base) hfbT
    simpa using h2'
  have hbo : (V.val.obj o).base = (V.val.obj o').base := h1.trans h2.symm
  have hbasebase : (V.val.map f).base.base = (eqToHom hbo).base := by
    rw [hfbT2, hOver, grothEqToHom_base G hbo]
    exact (congrArg (eqToHom (congrArg (fun a => a.base) h1) ≫ ·)
      (Category.id_comp (eqToHom (congrArg (fun a => a.base) h2.symm)))).trans
      (eqToHom_trans _ _)
  have hFunctorEq : (A.action.map (eqToHom hbo).toLoc).toFunctor =
      (A.action.map (V.val.map f).base.toLoc).toFunctor := by
    change (F.map (eqToHom hbo).base.toLoc).toFunctor =
      (F.map (V.val.map f).base.base.toLoc).toFunctor
    rw [hbasebase]
  let φ' : V.val.obj o ⟶ V.val.obj o' :=
    Pseudofunctor.Grothendieck.Hom.mk (eqToHom hbo)
      (eqToHom (congrArg (fun (K : A.action.obj ⟨(V.val.obj o).base⟩ ⥤
          A.action.obj ⟨(V.val.obj o').base⟩) =>
        K.obj (V.val.obj o).fiber) hFunctorEq) ≫ (V.val.map f).fiber)
  let stepF : coherentEquivariantMap_at G A Q U s V ⟶
      coherentEquivariantMap_at G A Q U (sectionTranslate G q g s) V :=
    grothHomFiberTransport G A φ' hbo rfl
      ((congrArg (fun a => A.action.obj ⟨a⟩) h1).trans h3)
  haveI : IsIso stepF := IsGroupoid.all_isIso _
  exact asIso stepF

/-! ### The translation of a pointed torsor on equivariant maps -/

private lemma grothHom_base_eqToHom {C : Type*} [Category* C]
    (F : LocallyDiscrete C ⥤ᵖ Cat.{u, u + 1}) {a b : Pseudofunctor.Grothendieck F}
    (h : a = b) :
    (eqToHom h).base = eqToHom (congrArg Pseudofunctor.Grothendieck.base h) := by
  cases h
  simp

/-- The component at the initial labelled point of the translation morphism on equivariant maps
associated with a pointed torsor and a group point. -/
private noncomputable def trivialActionSectionTranslateComponent
    {S : Scheme.{u}} (G : Grp (Over S))
    {F : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1}}
    (hFG : ∀ U : (Over S)ᵒᵖ, IsGroupoid (F.obj ⟨U⟩))
    {U : Over S} (q : QuotientStackObj G.X (Over.mk (𝟙 S)) U)
    (s : U ⟶ q.E) (hs : s ≫ q.π = 𝟙 U) (g : U ⟶ G.X)
    (V : CoherentEquivariantMaps G (trivialCoherentAction (yonedaGrp.obj G) F)
      (letI := q.act; (⟨q.E⟩ : Mod (Over S) G.X))) :
    letI := q.act
    let y := (⟨q.E⟩ : Mod (Over S) G.X)
    let b := (yonedaGrp.obj G).singleObjSection.toFunctor.obj (op U)
    V.val.obj (⟨b, ⟨⟨s⟩⟩⟩ : SchemeActionLabels G y) ⟶
      V.val.obj (⟨b, ⟨⟨sectionTranslate G q g s⟩⟩⟩ : SchemeActionLabels G y) := by
  let A := trivialCoherentAction (yonedaGrp.obj G) F
  letI := q.act
  let Q : Mod (Over S) G.X := ⟨q.E⟩
  let b := (yonedaGrp.obj G).singleObjSection.toFunctor.obj (op U)
  let o : SchemeActionLabels G Q := ⟨b, ⟨⟨s⟩⟩⟩
  let o' : SchemeActionLabels G Q := ⟨b, ⟨⟨sectionTranslate G q g s⟩⟩⟩
  let f : o ⟶ o' := (torsorSectionIsInitialLabelledPoint G Q q.π s hs).to o'
  have h1 : (V.val.obj o).base = b := CategoryTheory.Functor.congr_obj V.property o
  have h2 : (V.val.obj o').base = b := CategoryTheory.Functor.congr_obj V.property o'
  have h3 : A.action.obj ⟨b⟩ = F.obj ⟨op U⟩ := by
    have h := congrArg (fun (K : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1}) =>
      K.obj ⟨op U⟩) A.restrict
    exact h
  haveI : IsGroupoid (F.obj ⟨op U⟩) := hFG (op U)
  have hOver : f.base.base = 𝟙 (op U) := by
    have hs1 : (sectionTranslate G q g s) ≫ q.π = 𝟙 U := sectionTranslate_over G q g s hs
    have hw2 := Over.w (((actionLabelInvariantProjection G Q q.π q.isTorsor.actOver).map
      f).unop)
    have hbase_eq : f.base.base.unop = 𝟙 U := by
      have ho1 : o.fiber.down.as = s := rfl
      have ho2 : o'.fiber.down.as = sectionTranslate G q g s := rfl
      have h2 : f.base.base.unop ≫ (𝟙 U) = 𝟙 U := by
        simpa [actionLabelInvariantProjection, Category.assoc, hs, hs1, ho1, ho2] using hw2
      exact (Category.comp_id _).symm.trans h2
    exact Quiver.Hom.unop_inj hbase_eq
  have hfbT : (V.val.map f).base = eqToHom h1 ≫ f.base ≫ eqToHom h2.symm := by
    have hm1 := Functor.congr_hom V.property f
    simp only [Functor.whiskeringRight_obj_obj, CategoryTheory.Functor.comp_map,
      Pseudofunctor.Grothendieck.forget_map] at hm1
    exact hm1
  have hfbT2 : (V.val.map f).base.base =
      eqToHom (congrArg (fun a => a.base) h1) ≫ f.base.base ≫
        eqToHom (congrArg (fun a => a.base) h2.symm) := by
    have h2' := congrArg (fun α => α.base) hfbT
    simpa using h2'
  have hbo : (V.val.obj o).base = (V.val.obj o').base := h1.trans h2.symm
  have hbasebase : (V.val.map f).base.base = (eqToHom hbo).base := by
    rw [hfbT2, hOver, grothEqToHom_base G hbo]
    exact (congrArg (eqToHom (congrArg (fun a => a.base) h1) ≫ ·)
      (Category.id_comp (eqToHom (congrArg (fun a => a.base) h2.symm)))).trans
      (eqToHom_trans _ _)
  have hFunctorEq : (A.action.map (eqToHom hbo).toLoc).toFunctor =
      (A.action.map (V.val.map f).base.toLoc).toFunctor := by
    change (F.map (eqToHom hbo).base.toLoc).toFunctor =
      (F.map (V.val.map f).base.base.toLoc).toFunctor
    rw [hbasebase]
  exact Pseudofunctor.Grothendieck.Hom.mk (eqToHom hbo)
    (eqToHom (congrArg (fun (K : A.action.obj ⟨(V.val.obj o).base⟩ ⥤
        A.action.obj ⟨(V.val.obj o').base⟩) =>
      K.obj (V.val.obj o).fiber) hFunctorEq) ≫ (V.val.map f).fiber)

/-- The component at the initial labelled point of the translation morphism on equivariant maps,
as a morphism in the total category of the trivial action. -/
noncomputable def trivialActionSectionTranslateDelta
    {S : Scheme.{u}} (G : Grp (Over S))
    {F : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1}}
    (hFG : ∀ U : (Over S)ᵒᵖ, IsGroupoid (F.obj ⟨U⟩))
    {U : Over S} (q : QuotientStackObj G.X (Over.mk (𝟙 S)) U)
    (s : U ⟶ q.E) (hs : s ≫ q.π = 𝟙 U) (g : U ⟶ G.X)
    (V : CoherentEquivariantMaps G (trivialCoherentAction (yonedaGrp.obj G) F)
      (letI := q.act; (⟨q.E⟩ : Mod (Over S) G.X))) :
    letI := q.act
    let Q : Mod (Over S) G.X := ⟨q.E⟩
    let A := trivialCoherentAction (yonedaGrp.obj G) F
    let τ := pointedTorsorTranslation G q s hs g
    let a : Q ⟶ Q := { hom := τ.u, isModHom := τ.equivariant }
    let W : CoherentEquivariantMaps G A Q :=
      (coherentEquivariantMapsPrecomp G A a).obj V
    let o : SchemeActionLabels G Q :=
      ⟨(yonedaGrp.obj G).singleObjSection.toFunctor.obj (op U), ⟨⟨s⟩⟩⟩
    V.val.obj o ⟶ W.val.obj o := by
  letI := q.act
  let Q : Mod (Over S) G.X := ⟨q.E⟩
  let A := trivialCoherentAction (yonedaGrp.obj G) F
  let τ := pointedTorsorTranslation G q s hs g
  let a : Q ⟶ Q := { hom := τ.u, isModHom := τ.equivariant }
  let W : CoherentEquivariantMaps G A Q :=
    (coherentEquivariantMapsPrecomp G A a).obj V
  let b := (yonedaGrp.obj G).singleObjSection.toFunctor.obj (op U)
  let o : SchemeActionLabels G Q := ⟨b, ⟨⟨s⟩⟩⟩
  let o' : SchemeActionLabels G Q := ⟨b, ⟨⟨sectionTranslate G q g s⟩⟩⟩
  have h_l : (schemeActionLabelsMap G a).obj o = o' := by
    have hpt : s ≫ a.hom = sectionTranslate G q g s := pointedTorsorTranslation_section G q s hs g
    change (⟨b, ⟨⟨s ≫ a.hom⟩⟩⟩ : SchemeActionLabels G Q) = o'
    rw [hpt]
  have hpres : W.val.obj o = V.val.obj o' := congrArg (fun l => V.val.obj l) h_l
  exact trivialActionSectionTranslateComponent G hFG q s hs g V ≫ eqToHom hpres.symm

private lemma exists_trivialActionSectionTranslateMap
    {S : Scheme.{u}} (G : Grp (Over S))
    {F : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1}}
    (hFG : ∀ U : (Over S)ᵒᵖ, IsGroupoid (F.obj ⟨U⟩))
    {U : Over S} (q : QuotientStackObj G.X (Over.mk (𝟙 S)) U)
    (s : U ⟶ q.E) (hs : s ≫ q.π = 𝟙 U) (g : U ⟶ G.X)
    (V : CoherentEquivariantMaps G (trivialCoherentAction (yonedaGrp.obj G) F)
      (letI := q.act; (⟨q.E⟩ : Mod (Over S) G.X))) :
    letI := q.act
    let Q : Mod (Over S) G.X := ⟨q.E⟩
    let A := trivialCoherentAction (yonedaGrp.obj G) F
    let τ := pointedTorsorTranslation G q s hs g
    let a : Q ⟶ Q := { hom := τ.u, isModHom := τ.equivariant }
    let W : CoherentEquivariantMaps G A Q :=
      (coherentEquivariantMapsPrecomp G A a).obj V
    let o : SchemeActionLabels G Q :=
      ⟨(yonedaGrp.obj G).singleObjSection.toFunctor.obj (op U), ⟨⟨s⟩⟩⟩
    ∃ τV : V ⟶ W,
      τV.val.app o = trivialActionSectionTranslateDelta G hFG q s hs g V := by
  letI := q.act
  let Q : Mod (Over S) G.X := ⟨q.E⟩
  let A := trivialCoherentAction (yonedaGrp.obj G) F
  let τ := pointedTorsorTranslation G q s hs g
  let a : Q ⟶ Q := { hom := τ.u, isModHom := τ.equivariant }
  let W : CoherentEquivariantMaps G A Q :=
    (coherentEquivariantMapsPrecomp G A a).obj V
  let b := (yonedaGrp.obj G).singleObjSection.toFunctor.obj (op U)
  let o : SchemeActionLabels G Q := ⟨b, ⟨⟨s⟩⟩⟩
  let o' : SchemeActionLabels G Q := ⟨b, ⟨⟨sectionTranslate G q g s⟩⟩⟩
  have h₀ : Limits.IsInitial o := torsorSectionIsInitialLabelledPoint G Q q.π s hs
  have h_l : (schemeActionLabelsMap G a).obj o = o' := by
    have hpt : s ≫ a.hom = sectionTranslate G q g s := pointedTorsorTranslation_section G q s hs g
    change (⟨b, ⟨⟨s ≫ a.hom⟩⟩⟩ : SchemeActionLabels G Q) = o'
    rw [hpt]
  have hxy : V.val ⋙ Pseudofunctor.Grothendieck.forget A.action =
      W.val ⋙ Pseudofunctor.Grothendieck.forget A.action :=
    V.property.trans W.property.symm
  have hpres : W.val.obj o = V.val.obj o' := congrArg (fun l => V.val.obj l) h_l
  let comp := trivialActionSectionTranslateComponent G hFG q s hs g V
  have hδbase : (trivialActionSectionTranslateDelta G hFG q s hs g V).base =
      eqToHom (CategoryTheory.Functor.congr_obj hxy o) := by
    have hcomp : comp.base = eqToHom ((CategoryTheory.Functor.congr_obj V.property o).trans
        (CategoryTheory.Functor.congr_obj V.property o').symm) := rfl
    have hstep : (eqToHom hpres.symm : V.val.obj o' ⟶ W.val.obj o).base =
        eqToHom (congrArg Pseudofunctor.Grothendieck.base hpres.symm) :=
      grothHom_base_eqToHom A.action hpres.symm
    change (comp ≫ (eqToHom hpres.symm : V.val.obj o' ⟶ W.val.obj o)).base = _
    rw [Pseudofunctor.Grothendieck.categoryStruct_comp_base]
    rw [hcomp, hstep, eqToHom_trans]
  have hξ := grothExistsUniqueVerticalNatTransLocal G A hFG h₀ V.val W.val hxy
    (trivialActionSectionTranslateDelta G hFG q s hs g V) hδbase
  let ξ := hξ.choose
  have hξspec := hξ.choose_spec
  have hξbase : ∀ l, (ξ.app l).base = eqToHom (CategoryTheory.Functor.congr_obj hxy l) :=
    hξspec.1.1
  have hξo : ξ.app o = trivialActionSectionTranslateDelta G hFG q s hs g V := hξspec.1.2
  let τV : V ⟶ W := ⟨ξ, equivariantIsHomLift_of_app_base G A Q ξ (fun l => hξbase l)⟩
  exact ⟨τV, hξo⟩

/-- The translation morphism on equivariant maps induced by a pointed torsor and a group point. -/
noncomputable def trivialActionSectionTranslateMap
    {S : Scheme.{u}} (G : Grp (Over S))
    {F : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1}}
    (hFG : ∀ U : (Over S)ᵒᵖ, IsGroupoid (F.obj ⟨U⟩))
    {U : Over S} (q : QuotientStackObj G.X (Over.mk (𝟙 S)) U)
    (s : U ⟶ q.E) (hs : s ≫ q.π = 𝟙 U) (g : U ⟶ G.X)
    (V : CoherentEquivariantMaps G (trivialCoherentAction (yonedaGrp.obj G) F)
      (letI := q.act; (⟨q.E⟩ : Mod (Over S) G.X))) :
    letI := q.act
    let Q : Mod (Over S) G.X := ⟨q.E⟩
    let a : Q ⟶ Q :=
      { hom := (pointedTorsorTranslation G q s hs g).u,
        isModHom := (pointedTorsorTranslation G q s hs g).equivariant }
    V ⟶ (coherentEquivariantMapsPrecomp G
      (trivialCoherentAction (yonedaGrp.obj G) F) a).obj V :=
  (exists_trivialActionSectionTranslateMap G hFG q s hs g V).choose

/-- The component of the translation morphism at the initial labelled point is the explicit
translation component in the total category of the trivial action. -/
theorem trivialActionSectionTranslateMap_component
    {S : Scheme.{u}} (G : Grp (Over S))
    {F : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1}}
    (hFG : ∀ U : (Over S)ᵒᵖ, IsGroupoid (F.obj ⟨U⟩))
    {U : Over S} (q : QuotientStackObj G.X (Over.mk (𝟙 S)) U)
    (s : U ⟶ q.E) (hs : s ≫ q.π = 𝟙 U) (g : U ⟶ G.X)
    (V : CoherentEquivariantMaps G (trivialCoherentAction (yonedaGrp.obj G) F)
      (letI := q.act; (⟨q.E⟩ : Mod (Over S) G.X))) :
    letI := q.act
    let Q : Mod (Over S) G.X := ⟨q.E⟩
    let A := trivialCoherentAction (yonedaGrp.obj G) F
    let τ := pointedTorsorTranslation G q s hs g
    let a : Q ⟶ Q := { hom := τ.u, isModHom := τ.equivariant }
    let W : CoherentEquivariantMaps G A Q :=
      (coherentEquivariantMapsPrecomp G A a).obj V
    let o : SchemeActionLabels G Q :=
      ⟨(yonedaGrp.obj G).singleObjSection.toFunctor.obj (op U), ⟨⟨s⟩⟩⟩
    (trivialActionSectionTranslateMap G hFG q s hs g V).val.app o =
      trivialActionSectionTranslateDelta G hFG q s hs g V :=
  (exists_trivialActionSectionTranslateMap G hFG q s hs g V).choose_spec

end HodgeAtoms.Stack
