module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.torsor_quotient_cocone_evaluation
public import HodgeAtoms.Nodes.Concepts.torsor_label_projection_fully_faithful
public import HodgeAtoms.Nodes.Concepts.action_label_invariant_projection
public import HodgeAtoms.Nodes.«def».stack_layer.torsor_label_comparison
import Mathlib.CategoryTheory.Sites.Descent.IsStack
import Mathlib.CategoryTheory.Sites.Over
import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.Cat
import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_postcomp_public.coherentEquivariantMapsFunctorMap.api
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.integral_coarse_moduli_space.coarse_moduli_space_separated.coarse_map_universally_closed.finite_inertia_slice_quotient_algebraic_smooth_atlas.reflection_space_rep_fibre_pin_sigma_restrict_helpers
import HodgeAtoms.Nodes.«def».stack_layer.grothendieck_precomp

public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry CartesianMonoidalCategory MonoidalCategory
open scoped MonObj Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack.TorsorCoconeDescent

universe u v₁ v₂

set_option backward.isDefEq.respectTransparency false

instance coconeTargetGroupoid {S : Scheme.{u}} (Z : FppfSliceStack S)
    (U : LocallyDiscrete (Over S)ᵒᵖ) :
    IsGroupoid (Z.val.obj U) :=
  Z.property.1 U.as

section DescentHelpers

variable {S : Scheme.{u}} {G H : Grp (Over S)}
  [IsAffineHom H.X.hom] [Flat H.X.hom] [LocallyOfFinitePresentation H.X.hom]
  (ρ : H ⟶ G) (X Z : FppfSliceStack S)
  (A : CoherentGroupPresheafAction (yonedaGrp.obj G) X.val)
  (c : A.action ⟶ (trivialCoherentAction (yonedaGrp.obj G) Z.val).action)

lemma iso_rearrange {C : Type*} [Category C] {W X Y Z' U V : C}
    (A : Y ⟶ X) [IsIso A] (C₁ : W ⟶ X) [IsIso C₁] (E : Y ⟶ Z') [IsIso E]
    (P : U ⟶ Z') [IsIso P] (B : V ⟶ U) [IsIso B] (C₂ : W ⟶ V) [IsIso C₂] :
    A = E ≫ inv P ≫ inv B ≫ inv C₂ ≫ C₁ ↔ C₁ ≫ inv A ≫ E = C₂ ≫ B ≫ P := by
  constructor
  · rintro rfl; simp [IsIso.inv_comp]
  · intro h
    rw [← cancel_epi (C₁ ≫ inv A)]
    calc
      (C₁ ≫ inv A) ≫ A = C₁ := by simp
      _ = (C₂ ≫ B ≫ P) ≫ inv P ≫ inv B ≫ inv C₂ ≫ C₁ := by simp
      _ = (C₁ ≫ inv A ≫ E) ≫ inv P ≫ inv B ≫ inv C₂ ≫ C₁ := by rw [← h]
      _ = (C₁ ≫ inv A) ≫ E ≫ inv P ≫ inv B ≫ inv C₂ ≫ C₁ := by simp only [Category.assoc]

/-- A 2-morphism in a locally discrete bicategory acts on a pseudofunctor by `eqToHom`. -/
lemma coconeMapTwo_app_eq_eqToHom {D : Type*} [Category D]
    (F : LocallyDiscrete D ⥤ᵖ Cat.{u, u + 1}) {a b : LocallyDiscrete D}
    {f g : a ⟶ b} (t : f ⟶ g) (x : F.obj a) :
    (F.map₂ t).toNatTrans.app x = eqToHom (by rw [LocallyDiscrete.eq_of_hom t]) := by
  obtain rfl := LocallyDiscrete.eq_of_hom t
  obtain rfl : t = 𝟙 _ := Subsingleton.elim _ _
  simp

/-- Forget group labels from the Grothendieck category of the restricted trivial action. -/
def coconeForgetLabels :
    ((trivialCoherentAction (yonedaGrp.obj G) Z.val).restrictGroup
      (yonedaGrp.map ρ)).action.Grothendieck ⥤ Z.val.Grothendieck where
  obj x := ⟨x.base.base, x.fiber⟩
  map f := ⟨f.base.base, f.fiber⟩
  map_id x :=
    (grothendieckPrecomp (Grothendieck.map (Functor.whiskerRight (yonedaGrp.map ρ)
        (forget₂ GrpCat MonCat ⋙ MonCat.toCat))) (trivialCoherentAction (yonedaGrp.obj G) Z.val).action ⋙
      grothendieckPrecomp (Grothendieck.forget (deloopedPresheaf (yonedaGrp.obj G))) Z.val).map_id x
  map_comp f g :=
    (grothendieckPrecomp (Grothendieck.map (Functor.whiskerRight (yonedaGrp.map ρ)
        (forget₂ GrpCat MonCat ⋙ MonCat.toCat))) (trivialCoherentAction (yonedaGrp.obj G) Z.val).action ⋙
      grothendieckPrecomp (Grothendieck.forget (deloopedPresheaf (yonedaGrp.obj G))) Z.val).map_comp f g

/-- Transport the fibre of a Grothendieck object along a base equality. -/
def grothCast {F : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1}}
    (x : F.Grothendieck) {b : (Over S)ᵒᵖ} (e : x.base = b) : F.obj ⟨b⟩ :=
  e ▸ x.fiber

lemma grothCast_mk {F : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1}}
    (x : F.Grothendieck) {b : (Over S)ᵒᵖ} (e : x.base = b) :
    (⟨b, grothCast x e⟩ : F.Grothendieck) = x := by
  cases x
  dsimp at e
  subst e
  rfl

lemma groth_eqToHom_base {F : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1}}
    {x y : F.Grothendieck} (h : x = y) :
    (eqToHom h).base = eqToHom (congrArg Pseudofunctor.Grothendieck.base h) := by
  subst h
  rfl

/-- Extracting the fibre arrow of a Grothendieck morphism with prescribed base. -/
def grothFiber {F : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1}}
    {U V : Over S} {x : F.obj ⟨op U⟩} {y : F.obj ⟨op V⟩}
    (φ : (⟨op U, x⟩ : F.Grothendieck) ⟶ ⟨op V, y⟩) {f : V ⟶ U} (hf : φ.base = f.op) :
    (F.map f.op.toLoc).toFunctor.obj x ⟶ y :=
  eqToHom (by rw [hf]) ≫ φ.fiber

lemma grothFiber_congr {F : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1}}
    {U V : Over S} {x : F.obj ⟨op U⟩} {y : F.obj ⟨op V⟩}
    {φ₁ φ₂ : (⟨op U, x⟩ : F.Grothendieck) ⟶ ⟨op V, y⟩} (h : φ₁ = φ₂)
    {f : V ⟶ U} (hf₁ : φ₁.base = f.op) (hf₂ : φ₂.base = f.op) :
    grothFiber φ₁ hf₁ = grothFiber φ₂ hf₂ := by
  subst h
  rfl

lemma grothFiber_comp {F : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1}}
    {U V W : Over S} {x : F.obj ⟨op U⟩} {y : F.obj ⟨op V⟩} {z : F.obj ⟨op W⟩}
    (φ : (⟨op U, x⟩ : F.Grothendieck) ⟶ ⟨op V, y⟩)
    (ψ : (⟨op V, y⟩ : F.Grothendieck) ⟶ ⟨op W, z⟩)
    {f : V ⟶ U} {g : W ⟶ V} {gf : W ⟶ U}
    (hf : φ.base = f.op) (hg : ψ.base = g.op) (hgf : g ≫ f = gf) :
    grothFiber (φ ≫ ψ) (by change φ.base ≫ ψ.base = gf.op; rw [hf, hg, ← op_comp, hgf]) =
      (F.mapComp' f.op.toLoc g.op.toLoc gf.op.toLoc (by rw [← hgf]; rfl)).hom.toNatTrans.app x ≫
        (F.map g.op.toLoc).toFunctor.map (grothFiber φ hf) ≫ grothFiber ψ hg := by
  subst hgf
  cases φ with | mk b₁ fib₁ =>
  cases ψ with | mk b₂ fib₂ =>
  dsimp at hf hg
  subst hf hg
  simp [grothFiber, Pseudofunctor.mapComp'_eq_mapComp]

lemma grothFiber_comp_id {F : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1}}
    {U V : Over S} {x : F.obj ⟨op U⟩} {y z : F.obj ⟨op V⟩}
    (φ : (⟨op U, x⟩ : F.Grothendieck) ⟶ ⟨op V, y⟩)
    (ψ : (⟨op V, y⟩ : F.Grothendieck) ⟶ ⟨op V, z⟩)
    {f : V ⟶ U} (hf : φ.base = f.op) (hψ : ψ.base = 𝟙 (op V)) :
    grothFiber (φ ≫ ψ) (by change φ.base ≫ ψ.base = f.op; rw [hf, hψ, Category.comp_id]) =
      grothFiber φ hf ≫
        (F.mapId ⟨op V⟩).inv.toNatTrans.app y ≫ grothFiber ψ hψ := by
  have h1 := grothFiber_comp φ ψ hf (g := 𝟙 V) (by simpa using hψ) (Category.id_comp f)
  have h2 := congrArg (fun e => e.hom.toNatTrans.app x) (F.mapComp'_comp_id f.op.toLoc)
  simp only [Iso.trans_hom, Bicategory.whiskerLeftIso_hom, Cat.Hom₂.comp_app,
    Cat.whiskerLeft_app] at h2
  have h3 : (F.mapComp' f.op.toLoc (𝟙 V).op.toLoc f.op.toLoc (by simp)).hom.toNatTrans.app x =
      (F.mapId ⟨op V⟩).inv.toNatTrans.app ((F.map f.op.toLoc).toFunctor.obj x) := by
    simpa [Cat.Hom.id_toFunctor] using h2
  rw [h1, h3]
  have hnat : (F.mapId ⟨op V⟩).inv.toNatTrans.app ((F.map f.op.toLoc).toFunctor.obj x) ≫
      (F.map (𝟙 V).op.toLoc).toFunctor.map (grothFiber φ hf) =
      grothFiber φ hf ≫ (F.mapId ⟨op V⟩).inv.toNatTrans.app y := by
    simpa [Cat.Hom.id_toFunctor] using ((F.mapId ⟨op V⟩).inv.toNatTrans.naturality (grothFiber φ hf)).symm
  rw [reassoc_of% hnat]

lemma grothFiber_id_comp {F : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1}}
    {U V : Over S} {x y : F.obj ⟨op U⟩} {z : F.obj ⟨op V⟩}
    (φ : (⟨op U, x⟩ : F.Grothendieck) ⟶ ⟨op U, y⟩)
    (ψ : (⟨op U, y⟩ : F.Grothendieck) ⟶ ⟨op V, z⟩)
    {f : V ⟶ U} (hφ : φ.base = 𝟙 (op U)) (hg : ψ.base = f.op) :
    grothFiber (φ ≫ ψ) (by change φ.base ≫ ψ.base = f.op; rw [hφ, hg, Category.id_comp]) =
      (F.map f.op.toLoc).toFunctor.map
        ((F.mapId ⟨op U⟩).inv.toNatTrans.app x ≫ grothFiber φ hφ) ≫ grothFiber ψ hg := by
  have h1 := grothFiber_comp φ ψ (f := 𝟙 U) (by simpa using hφ) hg (Category.comp_id f)
  have h2 := congrArg (fun e => e.hom.toNatTrans.app x) (F.mapComp'_id_comp f.op.toLoc)
  simp only [Iso.trans_hom, Bicategory.whiskerRightIso_hom, Cat.Hom₂.comp_app,
    Cat.whiskerRight_app] at h2
  have h3 : (F.mapComp' (𝟙 U).op.toLoc f.op.toLoc f.op.toLoc (by simp)).hom.toNatTrans.app x =
      (F.map f.op.toLoc).toFunctor.map ((F.mapId ⟨op U⟩).inv.toNatTrans.app x) := by
    simpa [Cat.Hom.id_toFunctor] using h2
  rw [h1, h3, Functor.map_comp, Category.assoc]

/-- Postcomposition functor from the slice presentation into the restricted trivial action. -/
def coconePost :
    (stackActionQuotientSlicePresentation H X
      (A.restrictGroup (yonedaGrp.map ρ))).1.CoGrothendieck ⥤
    StackActionQuotientTotal H
      ((trivialCoherentAction (yonedaGrp.obj G) Z.val).restrictGroup (yonedaGrp.map ρ)) :=
  (stackActionQuotientSlicePresentation H X
    (A.restrictGroup (yonedaGrp.map ρ))).2.val.functor ⋙
    stackActionQuotientTotalMap H
      (CoherentGroupPresheafAction.restrictGroupHom (yonedaGrp.map ρ)
        (A := A) (A' := trivialCoherentAction (yonedaGrp.obj G) Z.val) c)

/-- The torsor underlying an object `t` of the slice presentation. -/
abbrev coconeTorsor
    (t : (stackActionQuotientSlicePresentation H X
      (A.restrictGroup (yonedaGrp.map ρ))).1.CoGrothendieck) :
    QuotientStackObj H.X (Over.mk (𝟙 S)) ((coconePost ρ X Z A c).obj t).base.base :=
  ((coconePost ρ X Z A c).obj t).base.fiber

/-- The single-arrow fppf cover of `t.base` given by the torsor underlying `t`. -/
def coconeTorsorCover
    (t : (stackActionQuotientSlicePresentation H X
      (A.restrictGroup (yonedaGrp.map ρ))).1.CoGrothendieck) :
    ∀ _ : PUnit.{1}, (coconeTorsor ρ X Z A c t).E ⟶ t.base :=
  fun _ =>
    (coconeTorsor ρ X Z A c t).π ≫
      eqToHom (CategoryTheory.Functor.congr_obj
        (stackActionQuotientSlicePresentation H X
          (A.restrictGroup (yonedaGrp.map ρ))).2.property t)

omit [IsAffineHom H.X.hom] [Flat H.X.hom] [LocallyOfFinitePresentation H.X.hom] in
/-- The torsor cover belongs to the fppf Grothendieck topology on the slice over `S`. -/
private lemma coconeTorsorCover_mem
    (t : (stackActionQuotientSlicePresentation H X
      (A.restrictGroup (yonedaGrp.map ρ))).1.CoGrothendieck) :
    Sieve.ofArrows _ (coconeTorsorCover ρ X Z A c t) ∈
      (Scheme.fppfTopology.over S) t.base := by
  let q := coconeTorsor ρ X Z A c t
  have hb : ((coconePost ρ X Z A c).obj t).base.base = t.base :=
    CategoryTheory.Functor.congr_obj
      (stackActionQuotientSlicePresentation H X
        (A.restrictGroup (yonedaGrp.map ρ))).2.property t
  have h1 : Sieve.generate (Presieve.singleton (q.π ≫ eqToHom hb)) =
      Sieve.ofArrows _ (coconeTorsorCover ρ X Z A c t) := by
    ext W k
    constructor
    · rintro ⟨V, l, _, ⟨⟩, rfl⟩
      exact ⟨_, l, _, ⟨PUnit.unit⟩, rfl⟩
    · rintro ⟨V, l, _, ⟨⟨⟩⟩, rfl⟩
      exact ⟨_, l, _, ⟨⟩, rfl⟩
  rw [← h1]
  have hmem : ∀ {T T' : Over S} (q' : QuotientStackObj H.X (Over.mk (𝟙 S)) T) (e : T = T'),
      Sieve.generate (Presieve.singleton (q'.π ≫ eqToHom e)) ∈
        Scheme.fppfTopology.over S T' := by
    rintro T _ q' rfl
    have := IsFppfGTorsor.isFlat (G := H.X) (π := q'.π)
    have := IsFppfGTorsor.isSurjective (G := H.X) (π := q'.π)
    have := IsFppfGTorsor.locallyOfFinitePresentation (G := H.X) (π := q'.π)
    rw [eqToHom_refl, Category.comp_id, Scheme.fppfTopology.mem_over_iff]
    refine GrothendieckTopology.superset_covering _ ?_
      (Precoverage.generate_mem_toGrothendieck (Scheme.Hom.singleton_mem_fppfPrecoverage q'.π.left))
    rintro W k ⟨V, l, _, ⟨⟩, rfl⟩
    rw [Sieve.overEquiv_iff]
    exact ⟨q'.E, Over.homMk l (by simp), q'.π, ⟨⟩, by ext; rfl⟩
  exact hmem q hb

/-- Evaluation functor of the equivariant map at `t` into `Z.val.Grothendieck`. -/
abbrev coconeEval
    (t : (stackActionQuotientSlicePresentation H X
      (A.restrictGroup (yonedaGrp.map ρ))).1.CoGrothendieck) :
    SchemeActionLabels H ((torsorTotalSpace H).obj ((coconePost ρ X Z A c).obj t).base) ⥤
      Z.val.Grothendieck :=
  ((coconePost ρ X Z A c).obj t).fiber.val ⋙ coconeForgetLabels ρ Z

omit [IsAffineHom H.X.hom] [Flat H.X.hom] [LocallyOfFinitePresentation H.X.hom] in
lemma coconeEval_base
    (t : (stackActionQuotientSlicePresentation H X
      (A.restrictGroup (yonedaGrp.map ρ))).1.CoGrothendieck)
    (l : SchemeActionLabels H ((torsorTotalSpace H).obj ((coconePost ρ X Z A c).obj t).base)) :
    ((coconeEval ρ X Z A c t).obj l).base = l.base.base :=
  congrArg Grothendieck.base
    (CategoryTheory.Functor.congr_obj ((coconePost ρ X Z A c).obj t).fiber.2 l)

omit [IsAffineHom H.X.hom] [Flat H.X.hom] [LocallyOfFinitePresentation H.X.hom] in
lemma coconeEval_map_base
    (t : (stackActionQuotientSlicePresentation H X
      (A.restrictGroup (yonedaGrp.map ρ))).1.CoGrothendieck)
    {l₁ l₂ : SchemeActionLabels H ((torsorTotalSpace H).obj ((coconePost ρ X Z A c).obj t).base)}
    (a : l₁ ⟶ l₂) :
    ((coconeEval ρ X Z A c t).map a).base =
      eqToHom (coconeEval_base ρ X Z A c t l₁) ≫ a.base.base ≫
        eqToHom (coconeEval_base ρ X Z A c t l₂).symm := by
  have h := CategoryTheory.Functor.congr_hom ((coconePost ρ X Z A c).obj t).fiber.2 a
  have h' := congrArg (fun u => (Grothendieck.forget (deloopedPresheaf (yonedaGrp.obj H))).map u) h
  rw [Functor.map_comp, Functor.map_comp, eqToHom_map, eqToHom_map] at h'
  exact h'

/-- Transported fibre object of `coconeEval` over `l.base.base`. -/
abbrev coconeObjAt
    (t : (stackActionQuotientSlicePresentation H X
      (A.restrictGroup (yonedaGrp.map ρ))).1.CoGrothendieck)
    (l : SchemeActionLabels H ((torsorTotalSpace H).obj ((coconePost ρ X Z A c).obj t).base)) :
    Z.val.obj ⟨l.base.base⟩ :=
  grothCast ((coconeEval ρ X Z A c t).obj l) (coconeEval_base ρ X Z A c t l)

/-- Conjugated image of a labelled arrow in `Z.val.Grothendieck`, lying strictly over `a.base.base`. -/
def coconeConjMap
    (t : (stackActionQuotientSlicePresentation H X
      (A.restrictGroup (yonedaGrp.map ρ))).1.CoGrothendieck)
    {l₁ l₂ : SchemeActionLabels H ((torsorTotalSpace H).obj ((coconePost ρ X Z A c).obj t).base)}
    (a : l₁ ⟶ l₂) :
    (⟨l₁.base.base, coconeObjAt ρ X Z A c t l₁⟩ : Z.val.Grothendieck) ⟶
      ⟨l₂.base.base, coconeObjAt ρ X Z A c t l₂⟩ :=
  eqToHom (grothCast_mk _ (coconeEval_base ρ X Z A c t l₁)) ≫
    (coconeEval ρ X Z A c t).map a ≫
    eqToHom (grothCast_mk _ (coconeEval_base ρ X Z A c t l₂)).symm

omit [IsAffineHom H.X.hom] [Flat H.X.hom] [LocallyOfFinitePresentation H.X.hom] in
lemma coconeConjMap_comp
    (t : (stackActionQuotientSlicePresentation H X
      (A.restrictGroup (yonedaGrp.map ρ))).1.CoGrothendieck)
    {l₁ l₂ l₃ : SchemeActionLabels H ((torsorTotalSpace H).obj ((coconePost ρ X Z A c).obj t).base)}
    (a : l₁ ⟶ l₂) (b : l₂ ⟶ l₃) :
    coconeConjMap ρ X Z A c t (a ≫ b) =
      coconeConjMap ρ X Z A c t a ≫ coconeConjMap ρ X Z A c t b := by
  unfold coconeConjMap
  rw [Functor.map_comp, Category.assoc, Category.assoc, Category.assoc,
    eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]

omit [IsAffineHom H.X.hom] [Flat H.X.hom] [LocallyOfFinitePresentation H.X.hom] in
lemma coconeConjMap_base
    (t : (stackActionQuotientSlicePresentation H X
      (A.restrictGroup (yonedaGrp.map ρ))).1.CoGrothendieck)
    {l₁ l₂ : SchemeActionLabels H ((torsorTotalSpace H).obj ((coconePost ρ X Z A c).obj t).base)}
    (a : l₁ ⟶ l₂) :
    (coconeConjMap ρ X Z A c t a).base = a.base.base := by
  change (eqToHom (grothCast_mk _ (coconeEval_base ρ X Z A c t l₁))).base ≫
    ((coconeEval ρ X Z A c t).map a).base ≫
    (eqToHom (grothCast_mk _ (coconeEval_base ρ X Z A c t l₂)).symm).base = a.base.base
  rw [groth_eqToHom_base, groth_eqToHom_base, coconeEval_map_base]
  simp

/-- Canonical labelled point attached to a morphism `Y ⟶ (coconeTorsor ... t).E`. -/
abbrev coconeLbl
    (t : (stackActionQuotientSlicePresentation H X
      (A.restrictGroup (yonedaGrp.map ρ))).1.CoGrothendieck)
    {Y : Over S} (f : Y ⟶ (coconeTorsor ρ X Z A c t).E) :
    SchemeActionLabels H ((torsorTotalSpace H).obj ((coconePost ρ X Z A c).obj t).base) :=
  ⟨(yonedaGrp.obj H).singleObjSection.toFunctor.obj (op Y), ⟨⟨f⟩⟩⟩

/-- Canonical lift from the identity point of the torsor to `coconeLbl t f₂` along `f₁`. -/
def coconeLiftTo
    (t : (stackActionQuotientSlicePresentation H X
      (A.restrictGroup (yonedaGrp.map ρ))).1.CoGrothendieck)
    {Y : Over S} (f₁ f₂ : Y ⟶ (coconeTorsor ρ X Z A c t).E)
    (h : f₁ ≫ (coconeTorsor ρ X Z A c t).π = f₂ ≫ (coconeTorsor ρ X Z A c t).π) :
    coconeLbl ρ X Z A c t (𝟙 (coconeTorsor ρ X Z A c t).E) ⟶ coconeLbl ρ X Z A c t f₂ :=
  (torsorLabelProjectionFullyFaithful H
      ((torsorTotalSpace H).obj ((coconePost ρ X Z A c).obj t).base)
      (coconeTorsor ρ X Z A c t).π).preimage
    (Quiver.Hom.op (Over.homMk f₁ (by dsimp; rw [Category.id_comp]; exact h) :
      Over.mk (f₂ ≫ (coconeTorsor ρ X Z A c t).π) ⟶
        Over.mk (𝟙 (coconeTorsor ρ X Z A c t).E ≫ (coconeTorsor ρ X Z A c t).π)))

omit [IsAffineHom H.X.hom] [Flat H.X.hom] [LocallyOfFinitePresentation H.X.hom] in
lemma coconeLiftTo_map
    (t : (stackActionQuotientSlicePresentation H X
      (A.restrictGroup (yonedaGrp.map ρ))).1.CoGrothendieck)
    {Y : Over S} (f₁ f₂ : Y ⟶ (coconeTorsor ρ X Z A c t).E)
    (h : f₁ ≫ (coconeTorsor ρ X Z A c t).π = f₂ ≫ (coconeTorsor ρ X Z A c t).π) :
    (actionLabelInvariantProjection H
      ((torsorTotalSpace H).obj ((coconePost ρ X Z A c).obj t).base)
      (coconeTorsor ρ X Z A c t).π
      (IsFppfGTorsor.actOver (G := H.X) (π := (coconeTorsor ρ X Z A c t).π))).map
      (coconeLiftTo ρ X Z A c t f₁ f₂ h) =
    Quiver.Hom.op (Over.homMk f₁ (by dsimp; rw [Category.id_comp]; exact h) :
      Over.mk (f₂ ≫ (coconeTorsor ρ X Z A c t).π) ⟶
        Over.mk (𝟙 (coconeTorsor ρ X Z A c t).E ≫ (coconeTorsor ρ X Z A c t).π)) :=
  (torsorLabelProjectionFullyFaithful H
      ((torsorTotalSpace H).obj ((coconePost ρ X Z A c).obj t).base)
      (coconeTorsor ρ X Z A c t).π).map_preimage _

omit [IsAffineHom H.X.hom] [Flat H.X.hom] [LocallyOfFinitePresentation H.X.hom] in
lemma coconeLiftTo_base
    (t : (stackActionQuotientSlicePresentation H X
      (A.restrictGroup (yonedaGrp.map ρ))).1.CoGrothendieck)
    {Y : Over S} (f₁ f₂ : Y ⟶ (coconeTorsor ρ X Z A c t).E)
    (h : f₁ ≫ (coconeTorsor ρ X Z A c t).π = f₂ ≫ (coconeTorsor ρ X Z A c t).π) :
    (coconeLiftTo ρ X Z A c t f₁ f₂ h).base.base = f₁.op :=
  congrArg (fun v => Quiver.Hom.op (Over.Hom.left (Quiver.Hom.unop v)))
    (coconeLiftTo_map ρ X Z A c t f₁ f₂ h)

/-- Fibre comparison morphism along `f₁` into `coconeObjAt t (coconeLbl t f₂)`. -/
def coconePhi
    (t : (stackActionQuotientSlicePresentation H X
      (A.restrictGroup (yonedaGrp.map ρ))).1.CoGrothendieck)
    {Y : Over S} (f₁ f₂ : Y ⟶ (coconeTorsor ρ X Z A c t).E)
    (h : f₁ ≫ (coconeTorsor ρ X Z A c t).π = f₂ ≫ (coconeTorsor ρ X Z A c t).π) :
    (Z.val.map f₁.op.toLoc).toFunctor.obj
        (coconeObjAt ρ X Z A c t (coconeLbl ρ X Z A c t (𝟙 (coconeTorsor ρ X Z A c t).E))) ⟶
      coconeObjAt ρ X Z A c t (coconeLbl ρ X Z A c t f₂) :=
  grothFiber (coconeConjMap ρ X Z A c t (coconeLiftTo ρ X Z A c t f₁ f₂ h))
    ((coconeConjMap_base ρ X Z A c t _).trans (coconeLiftTo_base ρ X Z A c t f₁ f₂ h))

omit [IsAffineHom H.X.hom] [Flat H.X.hom] [LocallyOfFinitePresentation H.X.hom] in
lemma coconeTorsorCover_cancel
    (t : (stackActionQuotientSlicePresentation H X
      (A.restrictGroup (yonedaGrp.map ρ))).1.CoGrothendieck)
    {Y : Over S} {q' : Y ⟶ t.base} {f₁ f₂ : Y ⟶ (coconeTorsor ρ X Z A c t).E}
    (hf₁ : f₁ ≫ coconeTorsorCover ρ X Z A c t PUnit.unit = q')
    (hf₂ : f₂ ≫ coconeTorsorCover ρ X Z A c t PUnit.unit = q') :
    f₁ ≫ (coconeTorsor ρ X Z A c t).π = f₂ ≫ (coconeTorsor ρ X Z A c t).π := by
  dsimp only [coconeTorsorCover] at hf₁ hf₂
  rw [← Category.assoc] at hf₁ hf₂
  exact (cancel_mono (eqToHom (CategoryTheory.Functor.congr_obj
    (stackActionQuotientSlicePresentation H X (A.restrictGroup (yonedaGrp.map ρ))).2.property t))).mp
    (hf₁.trans hf₂.symm)

/-- The descent datum on the torsor cover of `t` induced by evaluating the equivariant cocone. -/
def coconeDescentDatum
    (t : (stackActionQuotientSlicePresentation H X
      (A.restrictGroup (yonedaGrp.map ρ))).1.CoGrothendieck) :
    Z.val.DescentData (coconeTorsorCover ρ X Z A c t) where
  obj _ := coconeObjAt ρ X Z A c t (coconeLbl ρ X Z A c t (𝟙 (coconeTorsor ρ X Z A c t).E))
  hom {Y} q' _ _ f₁ f₂ hf₁ hf₂ :=
    coconePhi ρ X Z A c t f₁ f₂ (coconeTorsorCover_cancel ρ X Z A c t hf₁ hf₂) ≫
      inv (coconePhi ρ X Z A c t f₂ f₂ rfl)
  pullHom_hom := by
    let q := coconeTorsor ρ X Z A c t
    let Q := (torsorTotalSpace H).obj ((coconePost ρ X Z A c).obj t).base
    let p := actionLabelInvariantProjection H Q q.π (IsFppfGTorsor.actOver (G := H.X) (π := q.π))
    let ff : p.FullyFaithful := torsorLabelProjectionFullyFaithful H Q q.π
    intro Y' Y g q' q'' hq _ _ f₁ f₂ hf₁ hf₂ gf₁ gf₂ hgf₁ hgf₂
    have h₁₂ : f₁ ≫ q.π = f₂ ≫ q.π := coconeTorsorCover_cancel ρ X Z A c t hf₁ hf₂
    have hg₁₂ : gf₁ ≫ q.π = gf₂ ≫ q.π := by
      rw [← hgf₁, ← hgf₂, Category.assoc, Category.assoc, h₁₂]
    let wg : p.obj (coconeLbl ρ X Z A c t f₂) ⟶ p.obj (coconeLbl ρ X Z A c t gf₂) :=
      Quiver.Hom.op (Over.homMk g (by dsimp; rw [← Category.assoc, hgf₂]) :
        Over.mk (gf₂ ≫ q.π) ⟶ Over.mk (f₂ ≫ q.π))
    let w : coconeLbl ρ X Z A c t f₂ ⟶ coconeLbl ρ X Z A c t gf₂ := ff.preimage wg
    have hw_base : w.base.base = g.op :=
      congrArg (fun v => Quiver.Hom.op (Over.Hom.left (Quiver.Hom.unop v))) (ff.map_preimage wg)
    have ha₁ : coconeLiftTo ρ X Z A c t f₁ f₂ h₁₂ ≫ w = coconeLiftTo ρ X Z A c t gf₁ gf₂ hg₁₂ := by
      apply ff.map_injective
      rw [CategoryTheory.Functor.map_comp, coconeLiftTo_map, coconeLiftTo_map, ff.map_preimage]
      apply Quiver.Hom.unop_inj
      apply Over.OverMorphism.ext
      exact hgf₁
    have ha₂ : coconeLiftTo ρ X Z A c t f₂ f₂ rfl ≫ w = coconeLiftTo ρ X Z A c t gf₂ gf₂ rfl := by
      apply ff.map_injective
      rw [CategoryTheory.Functor.map_comp, coconeLiftTo_map, coconeLiftTo_map, ff.map_preimage]
      apply Quiver.Hom.unop_inj
      apply Over.OverMorphism.ext
      exact hgf₂
    let ω := grothFiber (coconeConjMap ρ X Z A c t w)
      ((coconeConjMap_base ρ X Z A c t w).trans hw_base)
    have hphi₁ : coconePhi ρ X Z A c t gf₁ gf₂ hg₁₂ =
        (Z.val.mapComp' f₁.op.toLoc g.op.toLoc gf₁.op.toLoc (by rw [← hgf₁]; rfl)).hom.toNatTrans.app _ ≫
          (Z.val.map g.op.toLoc).toFunctor.map (coconePhi ρ X Z A c t f₁ f₂ h₁₂) ≫ ω := by
      have hc : coconeConjMap ρ X Z A c t (coconeLiftTo ρ X Z A c t gf₁ gf₂ hg₁₂) =
          coconeConjMap ρ X Z A c t (coconeLiftTo ρ X Z A c t f₁ f₂ h₁₂) ≫
            coconeConjMap ρ X Z A c t w :=
        (congrArg (coconeConjMap ρ X Z A c t) ha₁.symm).trans (coconeConjMap_comp _ _ _ _ _ _ _ _)
      exact (grothFiber_congr hc _ _).trans
        (grothFiber_comp (coconeConjMap ρ X Z A c t (coconeLiftTo ρ X Z A c t f₁ f₂ h₁₂))
          (coconeConjMap ρ X Z A c t w)
          ((coconeConjMap_base ρ X Z A c t _).trans (coconeLiftTo_base ρ X Z A c t f₁ f₂ h₁₂))
          ((coconeConjMap_base ρ X Z A c t w).trans hw_base) hgf₁)
    have hphi₂ : coconePhi ρ X Z A c t gf₂ gf₂ rfl =
        (Z.val.mapComp' f₂.op.toLoc g.op.toLoc gf₂.op.toLoc (by rw [← hgf₂]; rfl)).hom.toNatTrans.app _ ≫
          (Z.val.map g.op.toLoc).toFunctor.map (coconePhi ρ X Z A c t f₂ f₂ rfl) ≫ ω := by
      have hc : coconeConjMap ρ X Z A c t (coconeLiftTo ρ X Z A c t gf₂ gf₂ rfl) =
          coconeConjMap ρ X Z A c t (coconeLiftTo ρ X Z A c t f₂ f₂ rfl) ≫
            coconeConjMap ρ X Z A c t w :=
        (congrArg (coconeConjMap ρ X Z A c t) ha₂.symm).trans (coconeConjMap_comp _ _ _ _ _ _ _ _)
      exact (grothFiber_congr hc _ _).trans
        (grothFiber_comp (coconeConjMap ρ X Z A c t (coconeLiftTo ρ X Z A c t f₂ f₂ rfl))
          (coconeConjMap ρ X Z A c t w)
          ((coconeConjMap_base ρ X Z A c t _).trans (coconeLiftTo_base ρ X Z A c t f₂ f₂ rfl))
          ((coconeConjMap_base ρ X Z A c t w).trans hw_base) hgf₂)
    have hinv : inv ((Z.val.mapComp' f₂.op.toLoc g.op.toLoc gf₂.op.toLoc
        (by rw [← hgf₂]; rfl)).hom.toNatTrans.app
          (coconeObjAt ρ X Z A c t (coconeLbl ρ X Z A c t (𝟙 q.E)))) =
        (Z.val.mapComp' f₂.op.toLoc g.op.toLoc gf₂.op.toLoc
          (by rw [← hgf₂]; rfl)).inv.toNatTrans.app
            (coconeObjAt ρ X Z A c t (coconeLbl ρ X Z A c t (𝟙 q.E))) :=
      IsIso.inv_eq_of_hom_inv_id (Cat.Hom.hom_inv_id_toNatTrans_app _ _)
    rw [hphi₁, hphi₂, IsIso.inv_comp, IsIso.inv_comp, hinv,
      Pseudofunctor.LocallyDiscreteOpToCat.pullHom]
    simp only [CategoryTheory.Functor.map_comp, Functor.map_inv, Category.assoc, IsIso.hom_inv_id_assoc]
    rfl
  hom_self := by
    intro Y q' _ g hg
    simp
  hom_comp := by
    let q := coconeTorsor ρ X Z A c t
    let Q := (torsorTotalSpace H).obj ((coconePost ρ X Z A c).obj t).base
    let p := actionLabelInvariantProjection H Q q.π (IsFppfGTorsor.actOver (G := H.X) (π := q.π))
    let ff : p.FullyFaithful := torsorLabelProjectionFullyFaithful H Q q.π
    intro Y q' _ _ _ f₁ f₂ f₃ hf₁ hf₂ hf₃
    have h₁₂ : f₁ ≫ q.π = f₂ ≫ q.π := coconeTorsorCover_cancel ρ X Z A c t hf₁ hf₂
    have h₂₃ : f₂ ≫ q.π = f₃ ≫ q.π := coconeTorsorCover_cancel ρ X Z A c t hf₂ hf₃
    have h₁₃ : f₁ ≫ q.π = f₃ ≫ q.π := h₁₂.trans h₂₃
    let wu : p.obj (coconeLbl ρ X Z A c t f₂) ⟶ p.obj (coconeLbl ρ X Z A c t f₃) :=
      Quiver.Hom.op (Over.homMk (𝟙 Y) (by dsimp; rw [Category.id_comp]; exact h₂₃) :
        Over.mk (f₃ ≫ q.π) ⟶ Over.mk (f₂ ≫ q.π))
    let u : coconeLbl ρ X Z A c t f₂ ⟶ coconeLbl ρ X Z A c t f₃ := ff.preimage wu
    have hu_base : u.base.base = 𝟙 (op Y) :=
      congrArg (fun v => Quiver.Hom.op (Over.Hom.left (Quiver.Hom.unop v))) (ff.map_preimage wu)
    have ha₁ : coconeLiftTo ρ X Z A c t f₁ f₂ h₁₂ ≫ u = coconeLiftTo ρ X Z A c t f₁ f₃ h₁₃ := by
      apply ff.map_injective
      rw [CategoryTheory.Functor.map_comp, coconeLiftTo_map, coconeLiftTo_map, ff.map_preimage]
      apply Quiver.Hom.unop_inj
      apply Over.OverMorphism.ext
      exact Category.id_comp f₁
    have ha₂ : coconeLiftTo ρ X Z A c t f₂ f₂ rfl ≫ u = coconeLiftTo ρ X Z A c t f₂ f₃ h₂₃ := by
      apply ff.map_injective
      rw [CategoryTheory.Functor.map_comp, coconeLiftTo_map, coconeLiftTo_map, ff.map_preimage]
      apply Quiver.Hom.unop_inj
      apply Over.OverMorphism.ext
      exact Category.id_comp f₂
    let uGroth : (⟨op Y, coconeObjAt ρ X Z A c t (coconeLbl ρ X Z A c t f₂)⟩ : Z.val.Grothendieck) ⟶
        ⟨op Y, coconeObjAt ρ X Z A c t (coconeLbl ρ X Z A c t f₃)⟩ :=
      coconeConjMap ρ X Z A c t u
    let ψ := (Z.val.mapId ⟨op Y⟩).inv.toNatTrans.app
        (coconeObjAt ρ X Z A c t (coconeLbl ρ X Z A c t f₂)) ≫
      grothFiber uGroth ((coconeConjMap_base ρ X Z A c t u).trans hu_base)
    have hphi₁ : coconePhi ρ X Z A c t f₁ f₃ h₁₃ = coconePhi ρ X Z A c t f₁ f₂ h₁₂ ≫ ψ := by
      have hc : coconeConjMap ρ X Z A c t (coconeLiftTo ρ X Z A c t f₁ f₃ h₁₃) =
          coconeConjMap ρ X Z A c t (coconeLiftTo ρ X Z A c t f₁ f₂ h₁₂) ≫ uGroth :=
        (congrArg (coconeConjMap ρ X Z A c t) ha₁.symm).trans (coconeConjMap_comp _ _ _ _ _ _ _ _)
      exact (grothFiber_congr hc _ _).trans
        (grothFiber_comp_id (coconeConjMap ρ X Z A c t (coconeLiftTo ρ X Z A c t f₁ f₂ h₁₂))
          uGroth
          ((coconeConjMap_base ρ X Z A c t _).trans (coconeLiftTo_base ρ X Z A c t f₁ f₂ h₁₂))
          ((coconeConjMap_base ρ X Z A c t u).trans hu_base))
    have hphi₂ : coconePhi ρ X Z A c t f₂ f₃ h₂₃ = coconePhi ρ X Z A c t f₂ f₂ rfl ≫ ψ := by
      have hc : coconeConjMap ρ X Z A c t (coconeLiftTo ρ X Z A c t f₂ f₃ h₂₃) =
          coconeConjMap ρ X Z A c t (coconeLiftTo ρ X Z A c t f₂ f₂ rfl) ≫ uGroth :=
        (congrArg (coconeConjMap ρ X Z A c t) ha₂.symm).trans (coconeConjMap_comp _ _ _ _ _ _ _ _)
      exact (grothFiber_congr hc _ _).trans
        (grothFiber_comp_id (coconeConjMap ρ X Z A c t (coconeLiftTo ρ X Z A c t f₂ f₂ rfl))
          uGroth
          ((coconeConjMap_base ρ X Z A c t _).trans (coconeLiftTo_base ρ X Z A c t f₂ f₂ rfl))
          ((coconeConjMap_base ρ X Z A c t u).trans hu_base))
    have hstep : coconePhi ρ X Z A c t f₁ f₂ h₁₂ ≫ inv (coconePhi ρ X Z A c t f₂ f₂ rfl) =
        coconePhi ρ X Z A c t f₁ f₃ h₁₃ ≫ inv (coconePhi ρ X Z A c t f₂ f₃ h₂₃) := by
      rw [hphi₁, hphi₂, IsIso.inv_comp, Category.assoc, IsIso.hom_inv_id_assoc]
    rw [hstep, Category.assoc, IsIso.inv_hom_id_assoc]

/-- The effective descent equivalence for `Z` along the torsor cover of `t`. -/
def coconeDescentEquiv
    (t : (stackActionQuotientSlicePresentation H X
      (A.restrictGroup (yonedaGrp.map ρ))).1.CoGrothendieck) :
    Z.val.obj ⟨op t.base⟩ ≌ Z.val.DescentData (coconeTorsorCover ρ X Z A c t) :=
  haveI : Z.val.IsStack (Scheme.fppfTopology.over S) := Z.property.2
  haveI := Z.val.isEquivalence_toDescentData
    (coconeTorsorCover ρ X Z A c t) (coconeTorsorCover_mem ρ X Z A c t)
  (Z.val.toDescentData (coconeTorsorCover ρ X Z A c t)).asEquivalence

/-- The descended object in `Z.val.obj ⟨op t.base⟩`. -/
def coconeDescentObj
    (t : (stackActionQuotientSlicePresentation H X
      (A.restrictGroup (yonedaGrp.map ρ))).1.CoGrothendieck) :
    Z.val.obj ⟨op t.base⟩ :=
  (coconeDescentEquiv ρ X Z A c t).inverse.obj (coconeDescentDatum ρ X Z A c t)

/-- The base evaluation arrow `⟨op t.base, coconeDescentObj t⟩ ⟶ ⟨op q.E, coconeObjAt t m₀⟩`. -/
def coconeDescentChi0
    (t : (stackActionQuotientSlicePresentation H X
      (A.restrictGroup (yonedaGrp.map ρ))).1.CoGrothendieck) :
    (⟨op t.base, coconeDescentObj ρ X Z A c t⟩ : Z.val.Grothendieck) ⟶
      ⟨op (coconeTorsor ρ X Z A c t).E,
        coconeObjAt ρ X Z A c t (coconeLbl ρ X Z A c t (𝟙 (coconeTorsor ρ X Z A c t).E))⟩ :=
  ⟨(coconeTorsorCover ρ X Z A c t PUnit.unit).op,
    ((coconeDescentEquiv ρ X Z A c t).counitIso.app
      (coconeDescentDatum ρ X Z A c t)).hom.hom PUnit.unit⟩

/-- The canonical morphism in `SchemeActionLabels` from `m₀` to `l`. -/
def coconeChiMor
    (t : (stackActionQuotientSlicePresentation H X
      (A.restrictGroup (yonedaGrp.map ρ))).1.CoGrothendieck)
    (l : SchemeActionLabels H ((torsorTotalSpace H).obj ((coconePost ρ X Z A c).obj t).base)) :
    coconeLbl ρ X Z A c t (𝟙 (coconeTorsor ρ X Z A c t).E) ⟶ l :=
  (torsorLabelProjectionFullyFaithful H
      ((torsorTotalSpace H).obj ((coconePost ρ X Z A c).obj t).base)
      (coconeTorsor ρ X Z A c t).π).preimage
    (Quiver.Hom.op (Over.homMk l.fiber.down.as (by dsimp; rw [Category.id_comp]) :
      Over.mk (l.fiber.down.as ≫ (coconeTorsor ρ X Z A c t).π) ⟶
        Over.mk (𝟙 (coconeTorsor ρ X Z A c t).E ≫ (coconeTorsor ρ X Z A c t).π)))

/-- The canonical evaluation arrow `⟨op t.base, coconeDescentObj t⟩ ⟶ (coconeEval t).obj l`. -/
def coconeDescentChi
    (t : (stackActionQuotientSlicePresentation H X
      (A.restrictGroup (yonedaGrp.map ρ))).1.CoGrothendieck)
    (l : SchemeActionLabels H ((torsorTotalSpace H).obj ((coconePost ρ X Z A c).obj t).base)) :
    (⟨op t.base, coconeDescentObj ρ X Z A c t⟩ : Z.val.Grothendieck) ⟶
      (coconeEval ρ X Z A c t).obj l :=
  coconeDescentChi0 ρ X Z A c t ≫
    eqToHom (grothCast_mk _
      (coconeEval_base ρ X Z A c t (coconeLbl ρ X Z A c t (𝟙 (coconeTorsor ρ X Z A c t).E)))) ≫
    (coconeEval ρ X Z A c t).map (coconeChiMor ρ X Z A c t l)

/-- The equivariant morphism of torsor total spaces induced by `m : t ⟶ t'`. -/
def coconeTorsorMap
    {t t' : (stackActionQuotientSlicePresentation H X
      (A.restrictGroup (yonedaGrp.map ρ))).1.CoGrothendieck}
    (m : t ⟶ t') :
    (coconeTorsor ρ X Z A c t).E ⟶ (coconeTorsor ρ X Z A c t').E :=
  ((torsorTotalSpace H).map ((coconePost ρ X Z A c).map m).base).hom

omit [IsAffineHom H.X.hom] [Flat H.X.hom] [LocallyOfFinitePresentation H.X.hom] in
lemma coconeTorsorMap_pi
    {t t' : (stackActionQuotientSlicePresentation H X
      (A.restrictGroup (yonedaGrp.map ρ))).1.CoGrothendieck}
    (m : t ⟶ t') :
    coconeTorsorMap ρ X Z A c m ≫ (coconeTorsor ρ X Z A c t').π =
      (coconeTorsor ρ X Z A c t).π ≫ ((coconePost ρ X Z A c).map m).base.base := by
  let f := ((coconePost ρ X Z A c).map m).base
  change (f.fiber.u ≫ pullback.fst (coconeTorsor ρ X Z A c t').π f.base) ≫
      (coconeTorsor ρ X Z A c t').π =
    (coconeTorsor ρ X Z A c t).π ≫ f.base
  rw [Category.assoc, pullback.condition, ← Category.assoc]
  exact congrArg (· ≫ f.base) f.fiber.overT

omit [IsAffineHom H.X.hom] [Flat H.X.hom] [LocallyOfFinitePresentation H.X.hom] in
lemma coconeTorsorMap_comm
    {t t' : (stackActionQuotientSlicePresentation H X
      (A.restrictGroup (yonedaGrp.map ρ))).1.CoGrothendieck}
    (m : t ⟶ t') (i : PUnit.{1}) :
    coconeTorsorMap ρ X Z A c m ≫ coconeTorsorCover ρ X Z A c t' i =
      coconeTorsorCover ρ X Z A c t i ≫ m.base := by
  dsimp only [coconeTorsorCover]
  rw [← Category.assoc, coconeTorsorMap_pi, Category.assoc, Category.assoc]
  have hm := CategoryTheory.Functor.congr_hom
    (stackActionQuotientSlicePresentation H X
      (A.restrictGroup (yonedaGrp.map ρ))).2.property m
  have hm' : ((coconePost ρ X Z A c).map m).base.base ≫
      eqToHom (CategoryTheory.Functor.congr_obj
        (stackActionQuotientSlicePresentation H X
          (A.restrictGroup (yonedaGrp.map ρ))).2.property t') =
      eqToHom (CategoryTheory.Functor.congr_obj
        (stackActionQuotientSlicePresentation H X
          (A.restrictGroup (yonedaGrp.map ρ))).2.property t) ≫ m.base := by
    have hcomp : ((coconePost ρ X Z A c).map m).base.base =
        eqToHom (CategoryTheory.Functor.congr_obj
          (stackActionQuotientSlicePresentation H X
            (A.restrictGroup (yonedaGrp.map ρ))).2.property t) ≫
        m.base ≫
        eqToHom (CategoryTheory.Functor.congr_obj
          (stackActionQuotientSlicePresentation H X
            (A.restrictGroup (yonedaGrp.map ρ))).2.property t').symm := hm
    rw [hcomp, Category.assoc, Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]
  rw [hm']

/-- Conjugated fibre transition arrow induced by `m : t ⟶ t'` at a labelled point `l`. -/
def coconeConjV
    {t t' : (stackActionQuotientSlicePresentation H X
      (A.restrictGroup (yonedaGrp.map ρ))).1.CoGrothendieck}
    (m : t ⟶ t')
    (l : SchemeActionLabels H ((torsorTotalSpace H).obj ((coconePost ρ X Z A c).obj t).base)) :
    (⟨l.base.base, coconeObjAt ρ X Z A c t l⟩ : Z.val.Grothendieck) ⟶
      ⟨l.base.base, coconeObjAt ρ X Z A c t'
        ((schemeActionLabelsMap H ((torsorTotalSpace H).map ((coconePost ρ X Z A c).map m).base)).obj l)⟩ :=
  let v := (coconeForgetLabels ρ Z).map
    ((CategoryTheory.Functor.Fiber.fiberInclusion.map ((coconePost ρ X Z A c).map m).fiber).app l)
  eqToHom (grothCast_mk _ (coconeEval_base ρ X Z A c t l)) ≫
    v ≫
    eqToHom (grothCast_mk _ (coconeEval_base ρ X Z A c t' _)).symm

omit [IsAffineHom H.X.hom] [Flat H.X.hom] [LocallyOfFinitePresentation H.X.hom] in
private lemma coconeTotal_fiber_base
    {y₁ y₂ : StackActionQuotientTotal H
      ((trivialCoherentAction (yonedaGrp.obj G) Z.val).restrictGroup (yonedaGrp.map ρ))}
    (g : y₁ ⟶ y₂)
    (l : SchemeActionLabels H ((torsorTotalSpace H).obj y₁.base)) :
    ((coconeForgetLabels ρ Z).map
      ((CategoryTheory.Functor.Fiber.fiberInclusion.map g.fiber).app l)).base =
      eqToHom ((congrArg Grothendieck.base (CategoryTheory.Functor.congr_obj y₁.fiber.2 l)).trans
        (congrArg Grothendieck.base (CategoryTheory.Functor.congr_obj y₂.fiber.2
          ((schemeActionLabelsMap H ((torsorTotalSpace H).map g.base)).obj l))).symm) := by
  let B := (trivialCoherentAction (yonedaGrp.obj G) Z.val).restrictGroup (yonedaGrp.map ρ)
  let Q := (torsorTotalSpace H).obj y₁.base
  let p := (Functor.whiskeringRight (SchemeActionLabels H Q) _ _).obj
    (Pseudofunctor.Grothendieck.forget B.action)
  let N := CategoryTheory.Functor.Fiber.fiberInclusion.map g.fiber
  let b := Grothendieck.forget (schemeActionPoints H Q.X ⋙ discreteCat.{u, u})
  have hN : p.IsHomLift (𝟙 b) N := g.fiber.2
  have hfac := IsHomLift.fac' p (𝟙 b) N
  have happ := congrArg (fun τ => (Grothendieck.forget (deloopedPresheaf (yonedaGrp.obj H))).map (τ.app l)) hfac
  rw [NatTrans.comp_app, NatTrans.comp_app, NatTrans.id_app, eqToHom_app, eqToHom_app,
    CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp,
    CategoryTheory.Functor.map_id, eqToHom_map, eqToHom_map] at happ
  exact happ.trans (HodgeAtoms.Stack.eqToHom_trans_id _ _).symm

omit [IsAffineHom H.X.hom] [Flat H.X.hom] [LocallyOfFinitePresentation H.X.hom] in
lemma coconeTotal_fiber_naturality
    {F : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1}}
    {B : CoherentGroupPresheafAction (yonedaGrp.obj H) F}
    {y₁ y₂ : StackActionQuotientTotal H B} (g : y₁ ⟶ y₂)
    {l₁ l₂ : SchemeActionLabels H ((torsorTotalSpace H).obj y₁.base)} (a : l₁ ⟶ l₂) :
    y₁.fiber.val.map a ≫ (CategoryTheory.Functor.Fiber.fiberInclusion.map g.fiber).app l₂ =
      (CategoryTheory.Functor.Fiber.fiberInclusion.map g.fiber).app l₁ ≫
        y₂.fiber.val.map ((schemeActionLabelsMap H ((torsorTotalSpace H).map g.base)).map a) := by
  let F₂ : SchemeActionLabels H ((torsorTotalSpace H).obj y₁.base) ⥤ B.action.Grothendieck :=
    schemeActionLabelsMap H ((torsorTotalSpace H).map g.base) ⋙ y₂.fiber.val
  let N : y₁.fiber.val ⟶ F₂ := CategoryTheory.Functor.Fiber.fiberInclusion.map g.fiber
  exact (N.naturality a).trans
    (congrArg (N.app l₁ ≫ ·) (CategoryTheory.Functor.comp_map
      (schemeActionLabelsMap H ((torsorTotalSpace H).map g.base)) y₂.fiber.val a))

private lemma cat_eqToIso_inv_toNatTrans_app {C D : Cat.{v₁, v₂}} {F G : C ⟶ D}
    (h : F = G) (x : C) :
    (eqToIso h).inv.toNatTrans.app x =
      eqToHom (Functor.congr_obj (congrArg Cat.Hom.toFunctor h) x).symm := by
  subst h; simp

private lemma functorToPseudofunctor_mapId_inv_app {D : Type*} [Category D]
    (K : D ⥤ Cat.{v₁, v₂}) (X : D) (x : K.obj X) :
    (((K.toPseudofunctor.comp (𝟭 Cat).toPseudofunctor').mapId ⟨X⟩).inv.toNatTrans.app x) =
      eqToHom (Functor.congr_obj (congrArg Cat.Hom.toFunctor (K.map_id X)) x).symm := by
  change 𝟙 x ≫ (eqToIso (K.map_id X)).inv.toNatTrans.app x = _
  rw [Category.id_comp, cat_eqToIso_inv_toNatTrans_app]

private lemma functorToPseudofunctor_mapComp_inv_app {D : Type*} [Category D]
    (K : D ⥤ Cat.{v₁, v₂}) {X Y Z : D} (f : X ⟶ Y) (g : Y ⟶ Z) (x : K.obj X) :
    (((K.toPseudofunctor.comp (𝟭 Cat).toPseudofunctor').mapComp f.toLoc g.toLoc).inv.toNatTrans.app x) =
      eqToHom (Functor.congr_obj (congrArg Cat.Hom.toFunctor (K.map_comp f g)) x).symm := by
  change 𝟙 ((K.map f ≫ K.map g).toFunctor.obj x) ≫ (eqToIso (K.map_comp f g)).inv.toNatTrans.app x = _
  rw [Category.id_comp, cat_eqToIso_inv_toNatTrans_app]

omit [IsAffineHom H.X.hom] [Flat H.X.hom] [LocallyOfFinitePresentation H.X.hom] in
lemma coconeTotal_fiber_id_app
    {F : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1}}
    {B : CoherentGroupPresheafAction (yonedaGrp.obj H) F}
    {y : StackActionQuotientTotal H B} (g : y ⟶ y) (hg : g = 𝟙 y)
    (l : SchemeActionLabels H ((torsorTotalSpace H).obj y.base))
    (hl : (schemeActionLabelsMap H ((torsorTotalSpace H).map g.base)).obj l = l) :
    (CategoryTheory.Functor.Fiber.fiberInclusion.map g.fiber).app l =
      eqToHom (congrArg y.fiber.val.obj hl.symm) := by
  subst hg
  have hmapId := functorToPseudofunctor_mapId_inv_app
    ((torsorTotalSpace H).op ⋙ coherentEquivariantMapsFunctor H B) (op y.base) y.fiber
  change (CategoryTheory.Functor.Fiber.fiberInclusion.map
    ((((((torsorTotalSpace H).op ⋙ coherentEquivariantMapsFunctor H B).toPseudofunctor.comp
      (𝟭 Cat).toPseudofunctor').mapId ⟨op y.base⟩).inv.toNatTrans.app y.fiber))).app l = _
  rw [hmapId, eqToHom_map, eqToHom_app]


omit [IsAffineHom H.X.hom] [Flat H.X.hom] [LocallyOfFinitePresentation H.X.hom] in
lemma coconeConjV_base
    {t t' : (stackActionQuotientSlicePresentation H X
      (A.restrictGroup (yonedaGrp.map ρ))).1.CoGrothendieck}
    (m : t ⟶ t')
    (l : SchemeActionLabels H ((torsorTotalSpace H).obj ((coconePost ρ X Z A c).obj t).base)) :
    (coconeConjV ρ X Z A c m l).base = 𝟙 l.base.base := by
  let l' := (schemeActionLabelsMap H ((torsorTotalSpace H).map ((coconePost ρ X Z A c).map m).base)).obj l
  have hv := coconeTotal_fiber_base ρ Z ((coconePost ρ X Z A c).map m) l
  change (eqToHom (grothCast_mk _ (coconeEval_base ρ X Z A c t l))).base ≫
      ((coconeForgetLabels ρ Z).map
        ((CategoryTheory.Functor.Fiber.fiberInclusion.map ((coconePost ρ X Z A c).map m).fiber).app l)).base ≫
      (eqToHom (grothCast_mk _ (coconeEval_base ρ X Z A c t' l')).symm).base = 𝟙 l.base.base
  rw [groth_eqToHom_base, groth_eqToHom_base, hv]
  simp

omit [IsAffineHom H.X.hom] [Flat H.X.hom] [LocallyOfFinitePresentation H.X.hom] in
lemma coconeConjV_naturality
    {t t' : (stackActionQuotientSlicePresentation H X
      (A.restrictGroup (yonedaGrp.map ρ))).1.CoGrothendieck}
    (m : t ⟶ t')
    {l₁ l₂ : SchemeActionLabels H ((torsorTotalSpace H).obj ((coconePost ρ X Z A c).obj t).base)}
    (a : l₁ ⟶ l₂) :
    coconeConjMap ρ X Z A c t a ≫ coconeConjV ρ X Z A c m l₂ =
      coconeConjV ρ X Z A c m l₁ ≫
        coconeConjMap ρ X Z A c t'
          ((schemeActionLabelsMap H ((torsorTotalSpace H).map ((coconePost ρ X Z A c).map m).base)).map a) := by
  have hnat : (coconeEval ρ X Z A c t).map a ≫
        (coconeForgetLabels ρ Z).map
          ((CategoryTheory.Functor.Fiber.fiberInclusion.map ((coconePost ρ X Z A c).map m).fiber).app l₂) =
      (coconeForgetLabels ρ Z).map
          ((CategoryTheory.Functor.Fiber.fiberInclusion.map ((coconePost ρ X Z A c).map m).fiber).app l₁) ≫
        (coconeEval ρ X Z A c t').map
          ((schemeActionLabelsMap H ((torsorTotalSpace H).map ((coconePost ρ X Z A c).map m).base)).map a) := by
    have h := congrArg (coconeForgetLabels ρ Z).map
      (coconeTotal_fiber_naturality ((coconePost ρ X Z A c).map m) a)
    rw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp] at h
    exact h
  unfold coconeConjMap coconeConjV coconeEval
  simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp,
    CategoryTheory.Functor.comp_map]
  rw [reassoc_of% hnat]

instance coconePhi_isIso
    (t : (stackActionQuotientSlicePresentation H X
      (A.restrictGroup (yonedaGrp.map ρ))).1.CoGrothendieck)
    {Y : Over S} (f₁ f₂ : Y ⟶ (coconeTorsor ρ X Z A c t).E)
    (h : f₁ ≫ (coconeTorsor ρ X Z A c t).π = f₂ ≫ (coconeTorsor ρ X Z A c t).π) :
    IsIso (coconePhi ρ X Z A c t f₁ f₂ h) := by
  unfold coconePhi grothFiber coconeConjMap coconeEval coconeLiftTo coconePost
    stackActionQuotientTotalMap
  simp only [Pseudofunctor.Grothendieck.categoryStruct_comp_fiber]
  infer_instance


/-- The descent datum morphism induced by `m : t ⟶ t'`. -/
def coconeDescentHom
    {t t' : (stackActionQuotientSlicePresentation H X
      (A.restrictGroup (yonedaGrp.map ρ))).1.CoGrothendieck}
    (m : t ⟶ t') :
    coconeDescentDatum ρ X Z A c t ⟶
      (Pseudofunctor.DescentData.pullFunctor Z.val (coconeTorsorMap_comm ρ X Z A c m)).obj
        (coconeDescentDatum ρ X Z A c t') where
  hom _ :=
    ((Z.val.mapId ⟨op (coconeTorsor ρ X Z A c t).E⟩).inv.toNatTrans.app
        (coconeObjAt ρ X Z A c t (coconeLbl ρ X Z A c t (𝟙 (coconeTorsor ρ X Z A c t).E))) ≫
      grothFiber (coconeConjV ρ X Z A c m (coconeLbl ρ X Z A c t (𝟙 (coconeTorsor ρ X Z A c t).E)))
        (coconeConjV_base ρ X Z A c m (coconeLbl ρ X Z A c t (𝟙 (coconeTorsor ρ X Z A c t).E)))) ≫
    inv (coconePhi ρ X Z A c t' (coconeTorsorMap ρ X Z A c m)
      (𝟙 (coconeTorsor ρ X Z A c t).E ≫ coconeTorsorMap ρ X Z A c m) (by rw [Category.id_comp]))
  comm := by
    let qt := coconeTorsor ρ X Z A c t
    let qt' := coconeTorsor ρ X Z A c t'
    let fm := coconeTorsorMap ρ X Z A c m
    let lMap := schemeActionLabelsMap H ((torsorTotalSpace H).map ((coconePost ρ X Z A c).map m).base)
    let m₀t := coconeLbl ρ X Z A c t (𝟙 qt.E)
    let v₀ : coconeObjAt ρ X Z A c t m₀t ⟶ coconeObjAt ρ X Z A c t' (lMap.obj m₀t) :=
      (Z.val.mapId ⟨op qt.E⟩).inv.toNatTrans.app (coconeObjAt ρ X Z A c t m₀t) ≫
        grothFiber (coconeConjV ρ X Z A c m m₀t) (coconeConjV_base ρ X Z A c m m₀t)
    let phiM : (Z.val.map fm.op.toLoc).toFunctor.obj
        (coconeObjAt ρ X Z A c t' (coconeLbl ρ X Z A c t' (𝟙 qt'.E))) ⟶
        coconeObjAt ρ X Z A c t' (lMap.obj m₀t) :=
      coconePhi ρ X Z A c t' fm (𝟙 qt.E ≫ fm) (by rw [Category.id_comp])
    let h0 : (coconeDescentDatum ρ X Z A c t).obj PUnit.unit ⟶
        ((Pseudofunctor.DescentData.pullFunctor Z.val (coconeTorsorMap_comm ρ X Z A c m)).obj
          (coconeDescentDatum ρ X Z A c t')).obj PUnit.unit :=
      v₀ ≫ inv phiM
    intro Y q' _ _ f₁ f₂ hf₁ hf₂
    have h₁₂ : f₁ ≫ qt.π = f₂ ≫ qt.π := coconeTorsorCover_cancel ρ X Z A c t hf₁ hf₂
    have hfm : (f₁ ≫ fm) ≫ qt'.π = (f₂ ≫ fm) ≫ qt'.π := by
      rw [Category.assoc, Category.assoc, coconeTorsorMap_pi, ← Category.assoc, ← Category.assoc, h₁₂]
    let Qt' := (torsorTotalSpace H).obj ((coconePost ρ X Z A c).obj t').base
    let ff' := torsorLabelProjectionFullyFaithful H Qt' qt'.π
    have key : ∀ (f : Y ⟶ qt.E) (hf : f ≫ qt.π = f₂ ≫ qt.π)
        (hff : (f ≫ fm) ≫ qt'.π = (f₂ ≫ fm) ≫ qt'.π),
        (Z.val.map f.op.toLoc).toFunctor.map h0 ≫
          (Z.val.mapComp fm.op.toLoc f.op.toLoc).inv.toNatTrans.app
            (coconeObjAt ρ X Z A c t' (coconeLbl ρ X Z A c t' (𝟙 qt'.E))) ≫
          coconePhi ρ X Z A c t' (f ≫ fm) (f₂ ≫ fm) hff =
        coconePhi ρ X Z A c t f f₂ hf ≫
          (Z.val.mapId ⟨op Y⟩).inv.toNatTrans.app (coconeObjAt ρ X Z A c t (coconeLbl ρ X Z A c t f₂)) ≫
          grothFiber (coconeConjV ρ X Z A c m (coconeLbl ρ X Z A c t f₂))
            (coconeConjV_base ρ X Z A c m (coconeLbl ρ X Z A c t f₂)) := by
      intro f hf hff
      let a := coconeLiftTo ρ X Z A c t f f₂ hf
      let a' : lMap.obj m₀t ⟶ coconeLbl ρ X Z A c t' (f₂ ≫ fm) := lMap.map a
      have ha'_base : a'.base.base = f.op := coconeLiftTo_base ρ X Z A c t f f₂ hf
      have hcomp_lift : coconeLiftTo ρ X Z A c t' fm (𝟙 qt.E ≫ fm) (by rw [Category.id_comp]) ≫ a' =
          coconeLiftTo ρ X Z A c t' (f ≫ fm) (f₂ ≫ fm) hff := by
        apply ff'.map_injective
        rw [CategoryTheory.Functor.map_comp, coconeLiftTo_map, coconeLiftTo_map]
        apply Quiver.Hom.unop_inj
        apply Over.OverMorphism.ext
        change (a'.base.base.unop) ≫ fm = f ≫ fm
        rw [ha'_base]
        rfl
      have hphi_comp : coconePhi ρ X Z A c t' (f ≫ fm) (f₂ ≫ fm) hff =
          (Z.val.mapComp fm.op.toLoc f.op.toLoc).hom.toNatTrans.app _ ≫
            (Z.val.map f.op.toLoc).toFunctor.map phiM ≫
            grothFiber (coconeConjMap ρ X Z A c t' a')
              ((coconeConjMap_base ρ X Z A c t' a').trans ha'_base) := by
        have hc : coconeConjMap ρ X Z A c t' (coconeLiftTo ρ X Z A c t' (f ≫ fm) (f₂ ≫ fm) hff) =
            coconeConjMap ρ X Z A c t'
              (coconeLiftTo ρ X Z A c t' fm (𝟙 qt.E ≫ fm) (by rw [Category.id_comp])) ≫
            coconeConjMap ρ X Z A c t' a' :=
          (congrArg (coconeConjMap ρ X Z A c t') hcomp_lift.symm).trans
            (coconeConjMap_comp _ _ _ _ _ _ _ _)
        have hgc := grothFiber_comp
          (coconeConjMap ρ X Z A c t'
            (coconeLiftTo ρ X Z A c t' fm (𝟙 qt.E ≫ fm) (by rw [Category.id_comp])))
          (coconeConjMap ρ X Z A c t' a')
          ((coconeConjMap_base ρ X Z A c t' _).trans (coconeLiftTo_base ρ X Z A c t' _ _ _))
          ((coconeConjMap_base ρ X Z A c t' a').trans ha'_base) rfl
        have hmc : (Z.val.mapComp' fm.op.toLoc f.op.toLoc (f ≫ fm).op.toLoc rfl).hom.toNatTrans.app
              (coconeObjAt ρ X Z A c t' (coconeLbl ρ X Z A c t' (𝟙 qt'.E))) =
            (Z.val.mapComp fm.op.toLoc f.op.toLoc).hom.toNatTrans.app
              (coconeObjAt ρ X Z A c t' (coconeLbl ρ X Z A c t' (𝟙 qt'.E))) := by
          simpa using congrArg (fun e => e.hom.toNatTrans.app
              (coconeObjAt ρ X Z A c t' (coconeLbl ρ X Z A c t' (𝟙 qt'.E))))
            (Z.val.mapComp'_eq_mapComp fm.op.toLoc f.op.toLoc)
        rw [hmc] at hgc
        exact (grothFiber_congr hc _ _).trans hgc
      have hnat_fib : coconePhi ρ X Z A c t f f₂ hf ≫
            (Z.val.mapId ⟨op Y⟩).inv.toNatTrans.app (coconeObjAt ρ X Z A c t (coconeLbl ρ X Z A c t f₂)) ≫
            grothFiber (coconeConjV ρ X Z A c m (coconeLbl ρ X Z A c t f₂))
              (coconeConjV_base ρ X Z A c m (coconeLbl ρ X Z A c t f₂)) =
          (Z.val.map f.op.toLoc).toFunctor.map v₀ ≫
            grothFiber (coconeConjMap ρ X Z A c t' a')
              ((coconeConjMap_base ρ X Z A c t' a').trans ha'_base) := by
        have h1 := grothFiber_comp_id
          (coconeConjMap ρ X Z A c t a)
          (coconeConjV ρ X Z A c m (coconeLbl ρ X Z A c t f₂))
          ((coconeConjMap_base ρ X Z A c t a).trans (coconeLiftTo_base ρ X Z A c t f f₂ hf))
          (coconeConjV_base ρ X Z A c m (coconeLbl ρ X Z A c t f₂))
        have h2 := grothFiber_id_comp
          (coconeConjV ρ X Z A c m m₀t)
          (coconeConjMap ρ X Z A c t' a')
          (coconeConjV_base ρ X Z A c m m₀t)
          ((coconeConjMap_base ρ X Z A c t' a').trans ha'_base)
        exact h1.symm.trans ((grothFiber_congr (coconeConjV_naturality ρ X Z A c m a) _ _).trans h2)
      rw [hphi_comp, ← Category.assoc, ← Category.assoc,
        Category.assoc ((Z.val.map f.op.toLoc).toFunctor.map h0)]
      have hcan : (Z.val.mapComp fm.op.toLoc f.op.toLoc).inv.toNatTrans.app
            (coconeObjAt ρ X Z A c t' (coconeLbl ρ X Z A c t' (𝟙 qt'.E))) ≫
          (Z.val.mapComp fm.op.toLoc f.op.toLoc).hom.toNatTrans.app
            (coconeObjAt ρ X Z A c t' (coconeLbl ρ X Z A c t' (𝟙 qt'.E))) = 𝟙 _ :=
        Cat.Hom.inv_hom_id_toNatTrans_app (Z.val.mapComp fm.op.toLoc f.op.toLoc) _
      rw [hcan]
      erw [Category.comp_id]
      rw [← CategoryTheory.Functor.map_comp_assoc]
      dsimp only [h0]
      rw [Category.assoc, IsIso.inv_hom_id, Category.comp_id, hnat_fib]
    have k1 := key f₁ h₁₂ hfm
    have k2 := key f₂ rfl rfl
    change (Z.val.map f₁.op.toLoc).toFunctor.map h0 ≫
        ((Z.val.mapComp fm.op.toLoc f₁.op.toLoc).inv.toNatTrans.app
            (coconeObjAt ρ X Z A c t' (coconeLbl ρ X Z A c t' (𝟙 qt'.E))) ≫
          (coconePhi ρ X Z A c t' (f₁ ≫ fm) (f₂ ≫ fm) hfm ≫
            inv (coconePhi ρ X Z A c t' (f₂ ≫ fm) (f₂ ≫ fm) rfl)) ≫
          (Z.val.mapComp fm.op.toLoc f₂.op.toLoc).hom.toNatTrans.app
            (coconeObjAt ρ X Z A c t' (coconeLbl ρ X Z A c t' (𝟙 qt'.E)))) =
      (coconePhi ρ X Z A c t f₁ f₂ h₁₂ ≫ inv (coconePhi ρ X Z A c t f₂ f₂ rfl)) ≫
        (Z.val.map f₂.op.toLoc).toFunctor.map h0
    rw [← Category.assoc, ← Category.assoc, Category.assoc ((Z.val.map f₁.op.toLoc).toFunctor.map h0),
      reassoc_of% k1]
    rw [← cancel_mono ((Z.val.mapComp fm.op.toLoc f₂.op.toLoc).inv.toNatTrans.app _ ≫
      coconePhi ρ X Z A c t' (f₂ ≫ fm) (f₂ ≫ fm) rfl)]
    simp only [Category.assoc]
    rw [Cat.Hom.hom_inv_id_toNatTrans_app_assoc, IsIso.inv_hom_id, Category.comp_id, k2,
      IsIso.inv_hom_id_assoc]

/-- The descended morphism `coconeDescentObj t ⟶ (Z.val.map m.base.op.toLoc).obj (coconeDescentObj t')`. -/
def coconeDescentMap
    {t t' : (stackActionQuotientSlicePresentation H X
      (A.restrictGroup (yonedaGrp.map ρ))).1.CoGrothendieck}
    (m : t ⟶ t') :
    coconeDescentObj ρ X Z A c t ⟶
      (Z.val.map m.base.op.toLoc).toFunctor.obj (coconeDescentObj ρ X Z A c t') :=
  (coconeDescentEquiv ρ X Z A c t).fullyFaithfulFunctor.preimage
    (((coconeDescentEquiv ρ X Z A c t).counitIso.app (coconeDescentDatum ρ X Z A c t)).hom ≫
      coconeDescentHom ρ X Z A c m ≫
      (Pseudofunctor.DescentData.pullFunctor Z.val (coconeTorsorMap_comm ρ X Z A c m)).map
        ((coconeDescentEquiv ρ X Z A c t').counitIso.app (coconeDescentDatum ρ X Z A c t')).inv ≫
      ((Pseudofunctor.DescentData.toDescentDataCompPullFunctorIso Z.val
        (coconeTorsorMap_comm ρ X Z A c m)).app (coconeDescentObj ρ X Z A c t')).hom)

private lemma heq_of_eq_comp_eqToHom {C : Type*} [Category C] {X Y Z : C}
    {f : X ⟶ Y} {g : X ⟶ Z} (e : Z = Y) (h : f = g ≫ eqToHom e) : HEq f g := by
  subst e
  simpa using h

lemma groth_ext_of_grothFiber {F : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1}}
    {U V : Over S} {x : F.obj ⟨op U⟩} {y : F.obj ⟨op V⟩}
    {φ₁ φ₂ : (⟨op U, x⟩ : F.Grothendieck) ⟶ ⟨op V, y⟩} {f : V ⟶ U}
    (hf₁ : φ₁.base = f.op) (hf₂ : φ₂.base = f.op)
    (h : grothFiber φ₁ hf₁ = grothFiber φ₂ hf₂) : φ₁ = φ₂ := by
  cases φ₁ with | mk b₁ fib₁ =>
  cases φ₂ with | mk b₂ fib₂ =>
  dsimp at hf₁ hf₂
  subst hf₁ hf₂
  simp only [grothFiber, eqToHom_refl, Category.id_comp] at h
  subst h
  rfl

omit [IsAffineHom H.X.hom] [Flat H.X.hom] [LocallyOfFinitePresentation H.X.hom] in
lemma coconeDescentChi_base
    (t : (stackActionQuotientSlicePresentation H X
      (A.restrictGroup (yonedaGrp.map ρ))).1.CoGrothendieck)
    (l : SchemeActionLabels H ((torsorTotalSpace H).obj ((coconePost ρ X Z A c).obj t).base)) :
    let y := (coconePost ρ X Z A c).obj t
    let b : y.base.base = t.base := by
      show ((coconePost ρ X Z A c).obj t).base.base = t.base
      unfold coconePost
      exact CategoryTheory.Functor.congr_obj
        (stackActionQuotientSlicePresentation H X
          (A.restrictGroup (yonedaGrp.map ρ))).2.property t
    let s : l.base.base.unop ⟶ ((torsorTotalSpace H).obj y.base).X := l.fiber.down.as
    HEq (coconeDescentChi ρ X Z A c t l).base (s ≫ y.base.fiber.π ≫ eqToHom b).op := by
  intro y b s
  let q := coconeTorsor ρ X Z A c t
  let Q := (torsorTotalSpace H).obj y.base
  let ff := torsorLabelProjectionFullyFaithful H Q q.π
  let u : (actionLabelInvariantProjection H Q q.π (IsFppfGTorsor.actOver (G := H.X) (π := q.π))).obj
        (coconeLbl ρ X Z A c t (𝟙 q.E)) ⟶
      (actionLabelInvariantProjection H Q q.π (IsFppfGTorsor.actOver (G := H.X) (π := q.π))).obj l :=
    Quiver.Hom.op (Over.homMk s (by dsimp; rw [Category.id_comp]) :
      Over.mk (s ≫ q.π) ⟶ Over.mk (𝟙 q.E ≫ q.π))
  let a : coconeLbl ρ X Z A c t (𝟙 q.E) ⟶ l := ff.preimage u
  have ha : a.base.base = s.op :=
    congrArg (fun v => Quiver.Hom.op (Over.Hom.left (Quiver.Hom.unop v))) (ff.map_preimage u)
  refine heq_of_eq_comp_eqToHom (coconeEval_base ρ X Z A c t l).symm ?_
  change (coconeTorsorCover ρ X Z A c t PUnit.unit).op ≫
      (eqToHom (grothCast_mk _ (coconeEval_base ρ X Z A c t (coconeLbl ρ X Z A c t (𝟙 q.E))))).base ≫
      ((coconeEval ρ X Z A c t).map a).base =
    (s ≫ y.base.fiber.π ≫ eqToHom b).op ≫ eqToHom (coconeEval_base ρ X Z A c t l).symm
  rw [groth_eqToHom_base, coconeEval_map_base, ha, eqToHom_trans_assoc, eqToHom_refl,
    Category.id_comp, ← Category.assoc, ← op_comp]
  dsimp only [coconeTorsorCover, coconeTorsor, y]

omit [IsAffineHom H.X.hom] [Flat H.X.hom] [LocallyOfFinitePresentation H.X.hom] in
lemma coconeDescentChi_congr
    (t : (stackActionQuotientSlicePresentation H X
      (A.restrictGroup (yonedaGrp.map ρ))).1.CoGrothendieck)
    {l₁ l₂ : SchemeActionLabels H ((torsorTotalSpace H).obj ((coconePost ρ X Z A c).obj t).base)}
    (h : l₁ = l₂) :
    coconeDescentChi ρ X Z A c t l₁ ≫ eqToHom (congrArg (coconeEval ρ X Z A c t).obj h) =
      coconeDescentChi ρ X Z A c t l₂ := by
  subst h; simp

omit [IsAffineHom H.X.hom] [Flat H.X.hom] [LocallyOfFinitePresentation H.X.hom] in
private lemma coconeChiMor_m0
    (t : (stackActionQuotientSlicePresentation H X
      (A.restrictGroup (yonedaGrp.map ρ))).1.CoGrothendieck) :
    coconeChiMor ρ X Z A c t (coconeLbl ρ X Z A c t (𝟙 (coconeTorsor ρ X Z A c t).E)) =
      𝟙 (coconeLbl ρ X Z A c t (𝟙 (coconeTorsor ρ X Z A c t).E)) := by
  let q := coconeTorsor ρ X Z A c t
  let Q := (torsorTotalSpace H).obj ((coconePost ρ X Z A c).obj t).base
  let p := actionLabelInvariantProjection H Q q.π (IsFppfGTorsor.actOver (G := H.X) (π := q.π))
  let ff : p.FullyFaithful := torsorLabelProjectionFullyFaithful H Q q.π
  apply ff.map_injective
  dsimp only [coconeChiMor]
  rw [ff.map_preimage, p.map_id]
  apply Quiver.Hom.unop_inj
  apply Over.OverMorphism.ext
  rfl

omit [IsAffineHom H.X.hom] [Flat H.X.hom] [LocallyOfFinitePresentation H.X.hom] in
lemma coconeDescentChi_m0
    (t : (stackActionQuotientSlicePresentation H X
      (A.restrictGroup (yonedaGrp.map ρ))).1.CoGrothendieck) :
    coconeDescentChi ρ X Z A c t
      (coconeLbl ρ X Z A c t (𝟙 (coconeTorsor ρ X Z A c t).E)) =
    coconeDescentChi0 ρ X Z A c t ≫
      eqToHom (grothCast_mk _
        (coconeEval_base ρ X Z A c t (coconeLbl ρ X Z A c t (𝟙 (coconeTorsor ρ X Z A c t).E)))) :=
  (congrArg (fun k =>
      coconeDescentChi0 ρ X Z A c t ≫
        eqToHom (grothCast_mk _
          (coconeEval_base ρ X Z A c t (coconeLbl ρ X Z A c t (𝟙 (coconeTorsor ρ X Z A c t).E)))) ≫
        (coconeEval ρ X Z A c t).map k)
    (coconeChiMor_m0 ρ X Z A c t)).trans
    (congrArg (coconeDescentChi0 ρ X Z A c t ≫ ·)
      ((congrArg (eqToHom (grothCast_mk _
          (coconeEval_base ρ X Z A c t (coconeLbl ρ X Z A c t (𝟙 (coconeTorsor ρ X Z A c t).E)))) ≫ ·)
        ((coconeEval ρ X Z A c t).map_id _)).trans (Category.comp_id _)))

omit [IsAffineHom H.X.hom] [Flat H.X.hom] [LocallyOfFinitePresentation H.X.hom] in
lemma coconeDescentChi_label
    (t : (stackActionQuotientSlicePresentation H X
      (A.restrictGroup (yonedaGrp.map ρ))).1.CoGrothendieck)
    {l l' : SchemeActionLabels H ((torsorTotalSpace H).obj ((coconePost ρ X Z A c).obj t).base)}
    (a : l ⟶ l') :
    coconeDescentChi ρ X Z A c t l ≫ (coconeEval ρ X Z A c t).map a =
      coconeDescentChi ρ X Z A c t l' := by
  let q := coconeTorsor ρ X Z A c t
  let Q := (torsorTotalSpace H).obj ((coconePost ρ X Z A c).obj t).base
  let p := actionLabelInvariantProjection H Q q.π (IsFppfGTorsor.actOver (G := H.X) (π := q.π))
  let ff : p.FullyFaithful := torsorLabelProjectionFullyFaithful H Q q.π
  let m₀ := coconeLbl ρ X Z A c t (𝟙 q.E)
  let s : l.base.base.unop ⟶ q.E := l.fiber.down.as
  let s' : l'.base.base.unop ⟶ q.E := l'.fiber.down.as
  let g : l'.base.base.unop ⟶ l.base.base.unop := a.base.base.unop
  let f₁ : l'.base.base.unop ⟶ q.E := g ≫ s
  let f₂ : l'.base.base.unop ⟶ q.E := s'
  have h₁₂ : f₁ ≫ q.π = f₂ ≫ q.π := by
    have hw := Over.w (p.map a).unop
    change g ≫ s ≫ q.π = s' ≫ q.π at hw
    rw [Category.assoc]
    exact hw
  let q' : l'.base.base.unop ⟶ t.base := f₂ ≫ coconeTorsorCover ρ X Z A c t PUnit.unit
  have hf₁ : f₁ ≫ coconeTorsorCover ρ X Z A c t PUnit.unit = q' := by
    dsimp only [q', coconeTorsorCover]
    rw [← Category.assoc, h₁₂, Category.assoc]
  have hf₂ : f₂ ≫ coconeTorsorCover ρ X Z A c t PUnit.unit = q' := rfl
  let ε := ((coconeDescentEquiv ρ X Z A c t).counitIso.app
      (coconeDescentDatum ρ X Z A c t)).hom.hom PUnit.unit
  have hcomm := ((coconeDescentEquiv ρ X Z A c t).counitIso.app
      (coconeDescentDatum ρ X Z A c t)).hom.comm q' f₁ f₂ hf₁ hf₂
  change (Z.val.map f₁.op.toLoc).toFunctor.map ε ≫
      (coconePhi ρ X Z A c t f₁ f₂ h₁₂ ≫ inv (coconePhi ρ X Z A c t f₂ f₂ rfl)) =
    ((Z.val.mapComp' (coconeTorsorCover ρ X Z A c t PUnit.unit).op.toLoc f₁.op.toLoc q'.op.toLoc
        (by rw [← hf₁]; rfl)).inv.toNatTrans.app (coconeDescentObj ρ X Z A c t) ≫
      (Z.val.mapComp' (coconeTorsorCover ρ X Z A c t PUnit.unit).op.toLoc f₂.op.toLoc q'.op.toLoc
        (by rw [← hf₂]; rfl)).hom.toNatTrans.app (coconeDescentObj ρ X Z A c t)) ≫
      (Z.val.map f₂.op.toLoc).toFunctor.map ε at hcomm
  have hfib :
      (Z.val.mapComp' (coconeTorsorCover ρ X Z A c t PUnit.unit).op.toLoc f₁.op.toLoc q'.op.toLoc
          (by rw [← hf₁]; rfl)).hom.toNatTrans.app (coconeDescentObj ρ X Z A c t) ≫
        (Z.val.map f₁.op.toLoc).toFunctor.map ε ≫ coconePhi ρ X Z A c t f₁ f₂ h₁₂ =
      (Z.val.mapComp' (coconeTorsorCover ρ X Z A c t PUnit.unit).op.toLoc f₂.op.toLoc q'.op.toLoc
          (by rw [← hf₂]; rfl)).hom.toNatTrans.app (coconeDescentObj ρ X Z A c t) ≫
        (Z.val.map f₂.op.toLoc).toFunctor.map ε ≫ coconePhi ρ X Z A c t f₂ f₂ rfl := by
    have h1 := congrArg (fun k =>
      (Z.val.mapComp' (coconeTorsorCover ρ X Z A c t PUnit.unit).op.toLoc f₁.op.toLoc q'.op.toLoc
          (by rw [← hf₁]; rfl)).hom.toNatTrans.app (coconeDescentObj ρ X Z A c t) ≫
        k ≫ coconePhi ρ X Z A c t f₂ f₂ rfl) hcomm
    simp only [Category.assoc, IsIso.inv_hom_id, Category.comp_id,
      Cat.Hom.hom_inv_id_toNatTrans_app_assoc] at h1
    exact h1
  let χ₀ : (⟨op t.base, coconeDescentObj ρ X Z A c t⟩ : Z.val.Grothendieck) ⟶
      ⟨op q.E, coconeObjAt ρ X Z A c t m₀⟩ :=
    ⟨(coconeTorsorCover ρ X Z A c t PUnit.unit).op, ε⟩
  have hgroth : χ₀ ≫ coconeConjMap ρ X Z A c t (coconeLiftTo ρ X Z A c t f₁ f₂ h₁₂) =
      χ₀ ≫ coconeConjMap ρ X Z A c t (coconeLiftTo ρ X Z A c t f₂ f₂ rfl) := by
    refine groth_ext_of_grothFiber (f := q') ?_ ?_ ?_
    · change (coconeTorsorCover ρ X Z A c t PUnit.unit).op ≫
        (coconeConjMap ρ X Z A c t (coconeLiftTo ρ X Z A c t f₁ f₂ h₁₂)).base = q'.op
      rw [coconeConjMap_base, coconeLiftTo_base, ← op_comp, hf₁]
    · change (coconeTorsorCover ρ X Z A c t PUnit.unit).op ≫
        (coconeConjMap ρ X Z A c t (coconeLiftTo ρ X Z A c t f₂ f₂ rfl)).base = q'.op
      rw [coconeConjMap_base, coconeLiftTo_base, ← op_comp, hf₂]
    · rw [grothFiber_comp χ₀ (coconeConjMap ρ X Z A c t (coconeLiftTo ρ X Z A c t f₁ f₂ h₁₂))
          rfl ((coconeConjMap_base _ _ _ _ _ _ _).trans (coconeLiftTo_base _ _ _ _ _ _ _ _ _)) hf₁,
        grothFiber_comp χ₀ (coconeConjMap ρ X Z A c t (coconeLiftTo ρ X Z A c t f₂ f₂ rfl))
          rfl ((coconeConjMap_base _ _ _ _ _ _ _).trans (coconeLiftTo_base _ _ _ _ _ _ _ _ _)) hf₂]
      simp only [grothFiber, eqToHom_refl, Category.id_comp]
      exact hfib
  let u : coconeLbl ρ X Z A c t f₂ ⟶ l' :=
    ff.preimage (Quiver.Hom.op (Over.homMk (𝟙 l'.base.base.unop) (by dsimp; rw [Category.id_comp]) :
      Over.mk (s' ≫ q.π) ⟶ Over.mk (f₂ ≫ q.π)))
  let al : m₀ ⟶ l :=
    ff.preimage (Quiver.Hom.op (Over.homMk s (by dsimp; rw [Category.id_comp]) :
      Over.mk (s ≫ q.π) ⟶ Over.mk (𝟙 q.E ≫ q.π)))
  let al' : m₀ ⟶ l' :=
    ff.preimage (Quiver.Hom.op (Over.homMk s' (by dsimp; rw [Category.id_comp]) :
      Over.mk (s' ≫ q.π) ⟶ Over.mk (𝟙 q.E ≫ q.π)))
  have hL : coconeLiftTo ρ X Z A c t f₁ f₂ h₁₂ ≫ u = al ≫ a := by
    apply ff.map_injective
    rw [Functor.map_comp, Functor.map_comp, coconeLiftTo_map, ff.map_preimage, ff.map_preimage]
    apply Quiver.Hom.unop_inj
    apply Over.OverMorphism.ext
    change 𝟙 l'.base.base.unop ≫ g ≫ s = g ≫ s
    rw [Category.id_comp]
  have hR : coconeLiftTo ρ X Z A c t f₂ f₂ rfl ≫ u = al' := by
    apply ff.map_injective
    rw [Functor.map_comp, coconeLiftTo_map, ff.map_preimage, ff.map_preimage]
    apply Quiver.Hom.unop_inj
    apply Over.OverMorphism.ext
    exact Category.id_comp s'
  have hpost := congrArg (· ≫ eqToHom (grothCast_mk _ (coconeEval_base ρ X Z A c t (coconeLbl ρ X Z A c t f₂))) ≫
      (coconeEval ρ X Z A c t).map u) hgroth
  unfold coconeConjMap at hpost
  simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp,
    ← Functor.map_comp] at hpost
  rw [hL, hR, Functor.map_comp] at hpost
  simpa only [coconeDescentChi, coconeDescentChi0, coconeChiMor, χ₀, m₀, ε, q, Q, ff, s, s', al, al', Category.assoc] using hpost


omit [IsAffineHom H.X.hom] [Flat H.X.hom] [LocallyOfFinitePresentation H.X.hom] in
lemma coconeDescentMap_iff
    {t t' : (stackActionQuotientSlicePresentation H X
      (A.restrictGroup (yonedaGrp.map ρ))).1.CoGrothendieck}
    (m : t ⟶ t')
    (φ : coconeDescentObj ρ X Z A c t ⟶
      (Z.val.map m.base.op.toLoc).toFunctor.obj (coconeDescentObj ρ X Z A c t')) :
    φ = coconeDescentMap ρ X Z A c m ↔
      (⟨m.base.op, inv φ⟩ :
          (⟨op t'.base, coconeDescentObj ρ X Z A c t'⟩ : Z.val.Grothendieck) ⟶
          ⟨op t.base, coconeDescentObj ρ X Z A c t⟩) ≫
        coconeDescentChi ρ X Z A c t
          (coconeLbl ρ X Z A c t (𝟙 (coconeTorsor ρ X Z A c t).E)) ≫
        (coconeForgetLabels ρ Z).map
          ((CategoryTheory.Functor.Fiber.fiberInclusion.map
            ((coconePost ρ X Z A c).map m).fiber).app
            (coconeLbl ρ X Z A c t (𝟙 (coconeTorsor ρ X Z A c t).E))) =
      coconeDescentChi ρ X Z A c t'
        ((schemeActionLabelsMap H ((torsorTotalSpace H).map
          ((coconePost ρ X Z A c).map m).base)).obj
          (coconeLbl ρ X Z A c t (𝟙 (coconeTorsor ρ X Z A c t).E))) := by
  let qt := coconeTorsor ρ X Z A c t
  let qt' := coconeTorsor ρ X Z A c t'
  let fm := coconeTorsorMap ρ X Z A c m
  let lMap := schemeActionLabelsMap H ((torsorTotalSpace H).map ((coconePost ρ X Z A c).map m).base)
  let m₀t := coconeLbl ρ X Z A c t (𝟙 qt.E)
  let m₀t' := coconeLbl ρ X Z A c t' (𝟙 qt'.E)
  let εt := ((coconeDescentEquiv ρ X Z A c t).counitIso.app
      (coconeDescentDatum ρ X Z A c t)).hom.hom PUnit.unit
  let εt' := ((coconeDescentEquiv ρ X Z A c t').counitIso.app
      (coconeDescentDatum ρ X Z A c t')).hom.hom PUnit.unit
  let εt'inv := ((coconeDescentEquiv ρ X Z A c t').counitIso.app
      (coconeDescentDatum ρ X Z A c t')).inv.hom PUnit.unit
  have hεt'_inv : εt'inv = inv εt' := by
    apply IsIso.eq_inv_of_hom_inv_id
    exact congrArg (fun k => k.hom PUnit.unit)
      ((coconeDescentEquiv ρ X Z A c t').counitIso.app (coconeDescentDatum ρ X Z A c t')).hom_inv_id
  let v₀ : coconeObjAt ρ X Z A c t m₀t ⟶ coconeObjAt ρ X Z A c t' (lMap.obj m₀t) :=
    (Z.val.mapId ⟨op qt.E⟩).inv.toNatTrans.app (coconeObjAt ρ X Z A c t m₀t) ≫
      grothFiber (coconeConjV ρ X Z A c m m₀t) (coconeConjV_base ρ X Z A c m m₀t)
  let phiM : (Z.val.map fm.op.toLoc).toFunctor.obj (coconeObjAt ρ X Z A c t' m₀t') ⟶
      coconeObjAt ρ X Z A c t' (lMap.obj m₀t) :=
    coconePhi ρ X Z A c t' fm (𝟙 qt.E ≫ fm) (by rw [Category.id_comp])
  let q_base : qt.E ⟶ t'.base := coconeTorsorCover ρ X Z A c t PUnit.unit ≫ m.base
  have hw := coconeTorsorMap_comm ρ X Z A c m PUnit.unit
  have hw_loc : (coconeTorsorCover ρ X Z A c t' PUnit.unit).op.toLoc ≫ fm.op.toLoc = q_base.op.toLoc :=
    congrArg (fun k : qt.E ⟶ t'.base => k.op.toLoc) hw
  have hiso : (Z.val.isoMapOfCommSq (CommSq.mk hw).op.toLoc).inv.toNatTrans.app
        (coconeDescentObj ρ X Z A c t') =
      (Z.val.mapComp' (coconeTorsorCover ρ X Z A c t' PUnit.unit).op.toLoc fm.op.toLoc q_base.op.toLoc
        hw_loc).inv.toNatTrans.app (coconeDescentObj ρ X Z A c t') ≫
      (Z.val.mapComp' m.base.op.toLoc (coconeTorsorCover ρ X Z A c t PUnit.unit).op.toLoc q_base.op.toLoc
        rfl).hom.toNatTrans.app (coconeDescentObj ρ X Z A c t') := by
    have hsq := Z.val.isoMapOfCommSq_eq (CommSq.mk hw).op.toLoc q_base.op.toLoc rfl
    have hsq' := congrArg (fun e => e.inv.toNatTrans.app (coconeDescentObj ρ X Z A c t')) hsq
    simpa [Cat.Hom₂.comp_app] using hsq'
  have hiff1 : φ = coconeDescentMap ρ X Z A c m ↔
      (Z.val.map (coconeTorsorCover ρ X Z A c t PUnit.unit).op.toLoc).toFunctor.map φ =
        εt ≫ (v₀ ≫ inv phiM) ≫ (Z.val.map fm.op.toLoc).toFunctor.map εt'inv ≫
          (Z.val.isoMapOfCommSq (CommSq.mk hw).op.toLoc).inv.toNatTrans.app
            (coconeDescentObj ρ X Z A c t') := by
    constructor
    · intro h
      subst h
      unfold coconeDescentMap
      have hm := (coconeDescentEquiv ρ X Z A c t).fullyFaithfulFunctor.map_preimage
        (((coconeDescentEquiv ρ X Z A c t).counitIso.app (coconeDescentDatum ρ X Z A c t)).hom ≫
          coconeDescentHom ρ X Z A c m ≫
          (Pseudofunctor.DescentData.pullFunctor Z.val (coconeTorsorMap_comm ρ X Z A c m)).map
            ((coconeDescentEquiv ρ X Z A c t').counitIso.app (coconeDescentDatum ρ X Z A c t')).inv ≫
          ((Pseudofunctor.DescentData.toDescentDataCompPullFunctorIso Z.val
            (coconeTorsorMap_comm ρ X Z A c m)).app (coconeDescentObj ρ X Z A c t')).hom)
      exact congrArg (fun k => k.hom PUnit.unit) hm
    · intro h
      unfold coconeDescentMap
      apply (coconeDescentEquiv ρ X Z A c t).fullyFaithfulFunctor.map_injective
      rw [(coconeDescentEquiv ρ X Z A c t).fullyFaithfulFunctor.map_preimage]
      apply Pseudofunctor.DescentData.hom_ext
      intro ⟨⟩
      exact h
  rw [hiff1, hiso, hεt'_inv]
  have hiff2 :
      (Z.val.map (coconeTorsorCover ρ X Z A c t PUnit.unit).op.toLoc).toFunctor.map φ =
        εt ≫ (v₀ ≫ inv phiM) ≫ (Z.val.map fm.op.toLoc).toFunctor.map (inv εt') ≫
          (Z.val.mapComp' (coconeTorsorCover ρ X Z A c t' PUnit.unit).op.toLoc fm.op.toLoc q_base.op.toLoc
            hw_loc).inv.toNatTrans.app (coconeDescentObj ρ X Z A c t') ≫
          (Z.val.mapComp' m.base.op.toLoc (coconeTorsorCover ρ X Z A c t PUnit.unit).op.toLoc q_base.op.toLoc
            rfl).hom.toNatTrans.app (coconeDescentObj ρ X Z A c t') ↔
      (Z.val.mapComp' m.base.op.toLoc (coconeTorsorCover ρ X Z A c t PUnit.unit).op.toLoc q_base.op.toLoc
          rfl).hom.toNatTrans.app (coconeDescentObj ρ X Z A c t') ≫
        (Z.val.map (coconeTorsorCover ρ X Z A c t PUnit.unit).op.toLoc).toFunctor.map (inv φ) ≫
        εt ≫ v₀ =
      (Z.val.mapComp' (coconeTorsorCover ρ X Z A c t' PUnit.unit).op.toLoc fm.op.toLoc q_base.op.toLoc
          hw_loc).hom.toNatTrans.app (coconeDescentObj ρ X Z A c t') ≫
        (Z.val.map fm.op.toLoc).toFunctor.map εt' ≫ phiM := by
    let A₁ := (Z.val.map (coconeTorsorCover ρ X Z A c t PUnit.unit).op.toLoc).toFunctor.map φ
    let C₁ := (Z.val.mapComp' m.base.op.toLoc (coconeTorsorCover ρ X Z A c t PUnit.unit).op.toLoc q_base.op.toLoc rfl)
    let C₂ := (Z.val.mapComp' (coconeTorsorCover ρ X Z A c t' PUnit.unit).op.toLoc fm.op.toLoc q_base.op.toLoc hw_loc)
    let B₂ := (Z.val.map fm.op.toLoc).toFunctor.map εt'
    have hAinv : (Z.val.map (coconeTorsorCover ρ X Z A c t PUnit.unit).op.toLoc).toFunctor.map (inv φ) = inv A₁ :=
      Functor.map_inv _ _
    have hBinv : (Z.val.map fm.op.toLoc).toFunctor.map (inv εt') = inv B₂ :=
      Functor.map_inv _ _
    have hC2inv : C₂.inv.toNatTrans.app (coconeDescentObj ρ X Z A c t') =
        inv (C₂.hom.toNatTrans.app (coconeDescentObj ρ X Z A c t')) :=
      IsIso.eq_inv_of_hom_inv_id (Cat.Hom.hom_inv_id_toNatTrans_app C₂ _)
    change A₁ = εt ≫ (v₀ ≫ inv phiM) ≫ (Z.val.map fm.op.toLoc).toFunctor.map (inv εt') ≫
        C₂.inv.toNatTrans.app (coconeDescentObj ρ X Z A c t') ≫
        C₁.hom.toNatTrans.app (coconeDescentObj ρ X Z A c t') ↔
      C₁.hom.toNatTrans.app (coconeDescentObj ρ X Z A c t') ≫
        (Z.val.map (coconeTorsorCover ρ X Z A c t PUnit.unit).op.toLoc).toFunctor.map (inv φ) ≫
        εt ≫ v₀ =
      C₂.hom.toNatTrans.app (coconeDescentObj ρ X Z A c t') ≫ B₂ ≫ phiM
    rw [hAinv, hBinv, hC2inv, Category.assoc v₀ (inv phiM), ← Category.assoc εt v₀]
    exact iso_rearrange A₁ (C₁.hom.toNatTrans.app _) (εt ≫ v₀) phiM B₂ (C₂.hom.toNatTrans.app _)
  rw [hiff2]
  let lhsG : (⟨op t'.base, coconeDescentObj ρ X Z A c t'⟩ : Z.val.Grothendieck) ⟶
      ⟨op qt.E, coconeObjAt ρ X Z A c t' (lMap.obj m₀t)⟩ :=
    (⟨m.base.op, inv φ⟩ :
      (⟨op t'.base, coconeDescentObj ρ X Z A c t'⟩ : Z.val.Grothendieck) ⟶
      ⟨op t.base, coconeDescentObj ρ X Z A c t⟩) ≫
    (⟨(coconeTorsorCover ρ X Z A c t PUnit.unit).op, εt⟩ :
      (⟨op t.base, coconeDescentObj ρ X Z A c t⟩ : Z.val.Grothendieck) ⟶
      ⟨op qt.E, coconeObjAt ρ X Z A c t m₀t⟩) ≫
    coconeConjV ρ X Z A c m m₀t
  let rhsG : (⟨op t'.base, coconeDescentObj ρ X Z A c t'⟩ : Z.val.Grothendieck) ⟶
      ⟨op qt.E, coconeObjAt ρ X Z A c t' (lMap.obj m₀t)⟩ :=
    (⟨(coconeTorsorCover ρ X Z A c t' PUnit.unit).op, εt'⟩ :
      (⟨op t'.base, coconeDescentObj ρ X Z A c t'⟩ : Z.val.Grothendieck) ⟶
      ⟨op qt'.E, coconeObjAt ρ X Z A c t' m₀t'⟩) ≫
    coconeConjMap ρ X Z A c t' (coconeLiftTo ρ X Z A c t' fm (𝟙 qt.E ≫ fm) (by rw [Category.id_comp]))
  have hlhs_base : lhsG.base = q_base.op := by
    change m.base.op ≫ (coconeTorsorCover ρ X Z A c t PUnit.unit).op ≫ (coconeConjV ρ X Z A c m m₀t).base = q_base.op
    rw [coconeConjV_base]
    change m.base.op ≫ (coconeTorsorCover ρ X Z A c t PUnit.unit).op ≫ 𝟙 (op qt.E) = q_base.op
    rw [Category.comp_id, ← op_comp]
  have hrhs_base : rhsG.base = q_base.op := by
    change (coconeTorsorCover ρ X Z A c t' PUnit.unit).op ≫
      (coconeConjMap ρ X Z A c t'
        (coconeLiftTo ρ X Z A c t' fm (𝟙 qt.E ≫ fm) (by rw [Category.id_comp]))).base = q_base.op
    rw [coconeConjMap_base, coconeLiftTo_base, ← op_comp, hw]
  have hlhs_fib : grothFiber lhsG hlhs_base =
      (Z.val.mapComp' m.base.op.toLoc (coconeTorsorCover ρ X Z A c t PUnit.unit).op.toLoc q_base.op.toLoc
          rfl).hom.toNatTrans.app (coconeDescentObj ρ X Z A c t') ≫
        (Z.val.map (coconeTorsorCover ρ X Z A c t PUnit.unit).op.toLoc).toFunctor.map (inv φ) ≫
        εt ≫ v₀ := by
    let p12 : (⟨op t'.base, coconeDescentObj ρ X Z A c t'⟩ : Z.val.Grothendieck) ⟶
        ⟨op qt.E, coconeObjAt ρ X Z A c t m₀t⟩ :=
      (⟨m.base.op, inv φ⟩ : (⟨op t'.base, coconeDescentObj ρ X Z A c t'⟩ : Z.val.Grothendieck) ⟶
        ⟨op t.base, coconeDescentObj ρ X Z A c t⟩) ≫
      ⟨(coconeTorsorCover ρ X Z A c t PUnit.unit).op, εt⟩
    have hp12_base : p12.base = q_base.op := by
      change m.base.op ≫ (coconeTorsorCover ρ X Z A c t PUnit.unit).op = q_base.op
      rw [← op_comp]
    have h1 := grothFiber_comp_id p12 (coconeConjV ρ X Z A c m m₀t) hp12_base (coconeConjV_base ρ X Z A c m m₀t)
    have h2 := grothFiber_comp
      (⟨m.base.op, inv φ⟩ : (⟨op t'.base, coconeDescentObj ρ X Z A c t'⟩ : Z.val.Grothendieck) ⟶
        ⟨op t.base, coconeDescentObj ρ X Z A c t⟩)
      (⟨(coconeTorsorCover ρ X Z A c t PUnit.unit).op, εt⟩ :
        (⟨op t.base, coconeDescentObj ρ X Z A c t⟩ : Z.val.Grothendieck) ⟶
        ⟨op qt.E, coconeObjAt ρ X Z A c t m₀t⟩)
      rfl rfl rfl
    have heq : lhsG = p12 ≫ coconeConjV ρ X Z A c m m₀t := (Category.assoc _ _ _).symm
    refine (grothFiber_congr heq _ _).trans (h1.trans ?_)
    rw [h2]
    simp only [grothFiber, eqToHom_refl, Category.id_comp, Category.assoc, v₀]
    rfl
  have hrhs_fib : grothFiber rhsG hrhs_base =
      (Z.val.mapComp' (coconeTorsorCover ρ X Z A c t' PUnit.unit).op.toLoc fm.op.toLoc q_base.op.toLoc
          hw_loc).hom.toNatTrans.app (coconeDescentObj ρ X Z A c t') ≫
        (Z.val.map fm.op.toLoc).toFunctor.map εt' ≫ phiM := by
    have h := grothFiber_comp
      (⟨(coconeTorsorCover ρ X Z A c t' PUnit.unit).op, εt'⟩ :
        (⟨op t'.base, coconeDescentObj ρ X Z A c t'⟩ : Z.val.Grothendieck) ⟶
        ⟨op qt'.E, coconeObjAt ρ X Z A c t' m₀t'⟩)
      (coconeConjMap ρ X Z A c t' (coconeLiftTo ρ X Z A c t' fm (𝟙 qt.E ≫ fm) (by rw [Category.id_comp])))
      rfl ((coconeConjMap_base _ _ _ _ _ _ _).trans (coconeLiftTo_base _ _ _ _ _ _ _ _ _)) hw
    have hε : grothFiber
        (⟨(coconeTorsorCover ρ X Z A c t' PUnit.unit).op, εt'⟩ :
          (⟨op t'.base, coconeDescentObj ρ X Z A c t'⟩ : Z.val.Grothendieck) ⟶
          ⟨op qt'.E, coconeObjAt ρ X Z A c t' m₀t'⟩) rfl = εt' := by
      simp only [grothFiber, eqToHom_refl, Category.id_comp]
    rw [hε] at h
    exact h
  rw [← hlhs_fib, ← hrhs_fib]
  have hgroth_iff : grothFiber lhsG hlhs_base = grothFiber rhsG hrhs_base ↔ lhsG = rhsG :=
    ⟨fun h => groth_ext_of_grothFiber hlhs_base hrhs_base h, fun h => grothFiber_congr h _ _⟩
  rw [hgroth_iff]
  have hRHS_eq : coconeDescentChi ρ X Z A c t' (lMap.obj m₀t) =
      rhsG ≫ eqToHom (grothCast_mk _ (coconeEval_base ρ X Z A c t' (lMap.obj m₀t))) := by
    let Qt' := (torsorTotalSpace H).obj ((coconePost ρ X Z A c).obj t').base
    let ff' := torsorLabelProjectionFullyFaithful H Qt' qt'.π
    let a' : m₀t' ⟶ lMap.obj m₀t := coconeChiMor ρ X Z A c t' (lMap.obj m₀t)
    let b' : m₀t' ⟶ lMap.obj m₀t :=
      coconeLiftTo ρ X Z A c t' fm (𝟙 qt.E ≫ fm) (by rw [Category.id_comp])
    have hab : a' = b' := by
      apply ff'.map_injective
      dsimp only [a', coconeChiMor]
      rw [ff'.map_preimage, coconeLiftTo_map]
      apply Quiver.Hom.unop_inj
      apply Over.OverMorphism.ext
      exact Category.id_comp fm
    change coconeDescentChi0 ρ X Z A c t' ≫
        eqToHom (grothCast_mk _ (coconeEval_base ρ X Z A c t' m₀t')) ≫
        (coconeEval ρ X Z A c t').map a' =
      (coconeDescentChi0 ρ X Z A c t' ≫
        (eqToHom (grothCast_mk _ (coconeEval_base ρ X Z A c t' m₀t')) ≫
          (coconeEval ρ X Z A c t').map b' ≫
          eqToHom (grothCast_mk _ (coconeEval_base ρ X Z A c t' (lMap.obj m₀t))).symm)) ≫
        eqToHom (grothCast_mk _ (coconeEval_base ρ X Z A c t' (lMap.obj m₀t)))
    rw [hab, Category.assoc, Category.assoc, Category.assoc, eqToHom_trans, eqToHom_refl,
      Category.comp_id]
  have hLHS_eq :
      (⟨m.base.op, inv φ⟩ :
          (⟨op t'.base, coconeDescentObj ρ X Z A c t'⟩ : Z.val.Grothendieck) ⟶
          ⟨op t.base, coconeDescentObj ρ X Z A c t⟩) ≫
        coconeDescentChi ρ X Z A c t m₀t ≫
        (coconeForgetLabels ρ Z).map
          ((CategoryTheory.Functor.Fiber.fiberInclusion.map
            ((coconePost ρ X Z A c).map m).fiber).app m₀t) =
      lhsG ≫ eqToHom (grothCast_mk _ (coconeEval_base ρ X Z A c t' (lMap.obj m₀t))) := by
    rw [coconeDescentChi_m0]
    dsimp only [lhsG, coconeConjV, coconeDescentChi0, εt, m₀t, qt]
    simp only [Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]
  rw [hLHS_eq, hRHS_eq]
  exact ⟨fun h => congrArg (· ≫ _) h, fun h => (cancel_mono _).mp h⟩

omit [IsAffineHom H.X.hom] [Flat H.X.hom] [LocallyOfFinitePresentation H.X.hom] in
lemma coconeDescentMap_spec
    {t t' : (stackActionQuotientSlicePresentation H X
      (A.restrictGroup (yonedaGrp.map ρ))).1.CoGrothendieck}
    (m : t ⟶ t')
    (l : SchemeActionLabels H ((torsorTotalSpace H).obj ((coconePost ρ X Z A c).obj t).base)) :
    (⟨m.base.op, inv (coconeDescentMap ρ X Z A c m)⟩ :
        (⟨op t'.base, coconeDescentObj ρ X Z A c t'⟩ : Z.val.Grothendieck) ⟶
        ⟨op t.base, coconeDescentObj ρ X Z A c t⟩) ≫
      coconeDescentChi ρ X Z A c t l ≫
      (coconeForgetLabels ρ Z).map
        ((CategoryTheory.Functor.Fiber.fiberInclusion.map
          ((coconePost ρ X Z A c).map m).fiber).app l) =
    coconeDescentChi ρ X Z A c t'
      ((schemeActionLabelsMap H ((torsorTotalSpace H).map
        ((coconePost ρ X Z A c).map m).base)).obj l) := by
  let q := coconeTorsor ρ X Z A c t
  let Q := (torsorTotalSpace H).obj ((coconePost ρ X Z A c).obj t).base
  let ff := torsorLabelProjectionFullyFaithful H Q q.π
  let m₀ := coconeLbl ρ X Z A c t (𝟙 q.E)
  let s : l.base.base.unop ⟶ q.E := l.fiber.down.as
  let a : m₀ ⟶ l :=
    ff.preimage (Quiver.Hom.op (Over.homMk s (by dsimp; rw [Category.id_comp]) :
      Over.mk (s ≫ q.π) ⟶ Over.mk (𝟙 q.E ≫ q.π)))
  have hchi : coconeDescentChi ρ X Z A c t l =
      coconeDescentChi ρ X Z A c t m₀ ≫ (coconeEval ρ X Z A c t).map a :=
    (coconeDescentChi_label ρ X Z A c t a).symm
  let N := CategoryTheory.Functor.Fiber.fiberInclusion.map ((coconePost ρ X Z A c).map m).fiber
  let lMap := schemeActionLabelsMap H ((torsorTotalSpace H).map ((coconePost ρ X Z A c).map m).base)
  have hnat : (coconeEval ρ X Z A c t).map a ≫ (coconeForgetLabels ρ Z).map (N.app l) =
      (coconeForgetLabels ρ Z).map (N.app m₀) ≫ (coconeEval ρ X Z A c t').map (lMap.map a) := by
    have h := congrArg (coconeForgetLabels ρ Z).map
      (coconeTotal_fiber_naturality ((coconePost ρ X Z A c).map m) a)
    rw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp] at h
    exact h
  have h0 := (coconeDescentMap_iff ρ X Z A c m (coconeDescentMap ρ X Z A c m)).mp rfl
  let revM : (⟨op t'.base, coconeDescentObj ρ X Z A c t'⟩ : Z.val.Grothendieck) ⟶
      ⟨op t.base, coconeDescentObj ρ X Z A c t⟩ :=
    ⟨m.base.op, inv (coconeDescentMap ρ X Z A c m)⟩
  change revM ≫ coconeDescentChi ρ X Z A c t l ≫ (coconeForgetLabels ρ Z).map (N.app l) = _
  rw [hchi, Category.assoc (coconeDescentChi ρ X Z A c t m₀), hnat,
    ← Category.assoc (coconeDescentChi ρ X Z A c t m₀), ← Category.assoc revM, h0,
    coconeDescentChi_label]

omit [IsAffineHom H.X.hom] [Flat H.X.hom] [LocallyOfFinitePresentation H.X.hom] in
lemma coconeDescentMap_id
    (t : (stackActionQuotientSlicePresentation H X
      (A.restrictGroup (yonedaGrp.map ρ))).1.CoGrothendieck) :
    coconeDescentMap ρ X Z A c (𝟙 t) =
      (Z.val.mapId ⟨op t.base⟩).inv.toNatTrans.app (coconeDescentObj ρ X Z A c t) := by
  symm
  apply (coconeDescentMap_iff ρ X Z A c (𝟙 t) _).mpr
  have hinv : inv ((Z.val.mapId ⟨op t.base⟩).inv.toNatTrans.app (coconeDescentObj ρ X Z A c t)) =
      (Z.val.mapId ⟨op t.base⟩).hom.toNatTrans.app (coconeDescentObj ρ X Z A c t) :=
    IsIso.inv_eq_of_hom_inv_id (Cat.Hom.inv_hom_id_toNatTrans_app (Z.val.mapId ⟨op t.base⟩) _)
  have hidG : (⟨(Pseudofunctor.CoGrothendieck.Hom.base (𝟙 t)).op,
        inv ((Z.val.mapId ⟨op t.base⟩).inv.toNatTrans.app
          (coconeDescentObj ρ X Z A c t))⟩ :
      (⟨op t.base, coconeDescentObj ρ X Z A c t⟩ : Z.val.Grothendieck) ⟶
        ⟨op t.base, coconeDescentObj ρ X Z A c t⟩) =
      𝟙 (⟨op t.base, coconeDescentObj ρ X Z A c t⟩ : Z.val.Grothendieck) := by
    refine Pseudofunctor.Grothendieck.Hom.ext _ _ rfl ?_
    simp [hinv]
  rw [hidG, Category.id_comp]
  let q := coconeTorsor ρ X Z A c t
  let m₀ := coconeLbl ρ X Z A c t (𝟙 q.E)
  let lMap := schemeActionLabelsMap H ((torsorTotalSpace H).map ((coconePost ρ X Z A c).map (𝟙 t)).base)
  have hpost_id : (coconePost ρ X Z A c).map (𝟙 t) = 𝟙 ((coconePost ρ X Z A c).obj t) :=
    (coconePost ρ X Z A c).map_id t
  have htor_id : (torsorTotalSpace H).map ((coconePost ρ X Z A c).map (𝟙 t)).base = 𝟙 _ := by
    rw [hpost_id]
    exact (torsorTotalSpace H).map_id _
  have hl_eq : lMap.obj m₀ = m₀ := by
    dsimp only [lMap]
    rw [htor_id]
    change (⟨(yonedaGrp.obj H).singleObjSection.toFunctor.obj (op q.E), ⟨⟨𝟙 q.E ≫ 𝟙 q.E⟩⟩⟩ : _) = m₀
    simp only [Category.comp_id]
    rfl
  have hv_eq : (coconeForgetLabels ρ Z).map
        ((CategoryTheory.Functor.Fiber.fiberInclusion.map
          ((coconePost ρ X Z A c).map (𝟙 t)).fiber).app m₀) =
      eqToHom (congrArg (coconeEval ρ X Z A c t).obj hl_eq.symm) := by
    rw [coconeTotal_fiber_id_app _ hpost_id m₀ hl_eq, eqToHom_map]
  rw [hv_eq]
  exact coconeDescentChi_congr ρ X Z A c t hl_eq.symm

/-- `IsTorsorQuotientCoconeEvaluation` restated with `coconePost`, `coconeEval` and
`coconeForgetLabels` in place of the inline postcomposition functor and label-forgetting
functor of its definition. -/
lemma isTorsorQuotientCoconeEvaluation_coconePost_iff
    (d : (stackActionQuotientSlicePresentation H X
      (A.restrictGroup (yonedaGrp.map ρ))).1 ⟶ Z.val) :
    IsTorsorQuotientCoconeEvaluation ρ X Z A c d ↔
    ∃ χ : ∀ (t : (stackActionQuotientSlicePresentation H X
          (A.restrictGroup (yonedaGrp.map ρ))).1.CoGrothendieck)
        (l : SchemeActionLabels H
          ((torsorTotalSpace H).obj ((coconePost ρ X Z A c).obj t).base)),
      (⟨op ((Pseudofunctor.CoGrothendieck.map d).obj t).base,
        ((Pseudofunctor.CoGrothendieck.map d).obj t).fiber⟩ : Z.val.Grothendieck) ⟶
        (coconeEval ρ X Z A c t).obj l,
      (∀ (t : (stackActionQuotientSlicePresentation H X
            (A.restrictGroup (yonedaGrp.map ρ))).1.CoGrothendieck)
          (l : SchemeActionLabels H
            ((torsorTotalSpace H).obj ((coconePost ρ X Z A c).obj t).base)),
        let y := (coconePost ρ X Z A c).obj t
        let b : y.base.base = t.base := by
          show ((coconePost ρ X Z A c).obj t).base.base = t.base
          unfold coconePost
          exact CategoryTheory.Functor.congr_obj
            (stackActionQuotientSlicePresentation H X
              (A.restrictGroup (yonedaGrp.map ρ))).2.property t
        let s : l.base.base.unop ⟶ ((torsorTotalSpace H).obj y.base).X := l.fiber.down.as
        HEq (χ t l).base (s ≫ y.base.fiber.π ≫ eqToHom b).op) ∧
      (∀ (t : (stackActionQuotientSlicePresentation H X
            (A.restrictGroup (yonedaGrp.map ρ))).1.CoGrothendieck)
          {l l' : SchemeActionLabels H
            ((torsorTotalSpace H).obj ((coconePost ρ X Z A c).obj t).base)}
          (a : l ⟶ l'),
        χ t l ≫ (coconeEval ρ X Z A c t).map a = χ t l') ∧
      ∀ {t t' : (stackActionQuotientSlicePresentation H X
            (A.restrictGroup (yonedaGrp.map ρ))).1.CoGrothendieck}
          (m : t ⟶ t')
          (l : SchemeActionLabels H
            ((torsorTotalSpace H).obj ((coconePost ρ X Z A c).obj t).base)),
        (⟨((Pseudofunctor.CoGrothendieck.map d).map m).base.op,
          inv ((Pseudofunctor.CoGrothendieck.map d).map m).fiber⟩ :
          (⟨op ((Pseudofunctor.CoGrothendieck.map d).obj t').base,
            ((Pseudofunctor.CoGrothendieck.map d).obj t').fiber⟩ : Z.val.Grothendieck) ⟶
          ⟨op ((Pseudofunctor.CoGrothendieck.map d).obj t).base,
            ((Pseudofunctor.CoGrothendieck.map d).obj t).fiber⟩) ≫
          χ t l ≫ (coconeForgetLabels ρ Z).map
            ((CategoryTheory.Functor.Fiber.fiberInclusion.map
              ((coconePost ρ X Z A c).map m).fiber).app l) =
        χ t' ((schemeActionLabelsMap H ((torsorTotalSpace H).map
          ((coconePost ρ X Z A c).map m).base)).obj l) :=
  Iff.rfl

/-- The object of the postcomposition functor at `t` is the `restrictGroupHom`
postcomposition of the slice presentation functor at `t`. -/
lemma coconePost_obj
    (t : (stackActionQuotientSlicePresentation H X
      (A.restrictGroup (yonedaGrp.map ρ))).1.CoGrothendieck) :
    (coconePost ρ X Z A c).obj t =
      (stackActionQuotientTotalMap H
        (CoherentGroupPresheafAction.restrictGroupHom (yonedaGrp.map ρ)
          (A := A) (A' := trivialCoherentAction (yonedaGrp.obj G) Z.val) c)).obj
        ((stackActionQuotientSlicePresentation H X
          (A.restrictGroup (yonedaGrp.map ρ))).2.val.functor.obj t) := by
  simp [coconePost]

/-- The label-forgetting functor sends an object to the pair of its double base and
its fibre. -/
lemma coconeForgetLabels_obj
    (x : ((trivialCoherentAction (yonedaGrp.obj G) Z.val).restrictGroup
      (yonedaGrp.map ρ)).action.Grothendieck) :
    (coconeForgetLabels ρ Z).obj x = ⟨x.base.base, x.fiber⟩ := by
  simp [coconeForgetLabels]

/-- The single-arrow torsor cover at the unit point is the torsor projection followed
by the base equality. -/
lemma coconeTorsorCover_unit
    (t : (stackActionQuotientSlicePresentation H X
      (A.restrictGroup (yonedaGrp.map ρ))).1.CoGrothendieck) :
    coconeTorsorCover ρ X Z A c t PUnit.unit =
      (coconeTorsor ρ X Z A c t).π ≫
        eqToHom (congrArg (fun y => y.base.base) (coconePost_obj ρ X Z A c t)) ≫
        eqToHom (CategoryTheory.Functor.congr_obj
          (stackActionQuotientSlicePresentation H X
            (A.restrictGroup (yonedaGrp.map ρ))).2.property t) := by
  simp [coconeTorsorCover]

end DescentHelpers

end HodgeAtoms.Stack.TorsorCoconeDescent
