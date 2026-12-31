module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.scheme_action_equivariant_chow_stack
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_total_public.CoherentEquivariantMaps
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_total_public.coherentEquivariantMapsPrecomp
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_total_public.torsorTotalSpace
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_slice_map
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_unit
import HodgeAtoms.Nodes.Concepts.coherent_action_realization.api
import HodgeAtoms.Nodes.Concepts.torsor_total_space_cartesian_square
import HodgeAtoms.Nodes.«def».chow.scheme_action_equivariant_chow_stack.api
import HodgeAtoms.Nodes.«def».stack_layer.quotient_stack.hom
import HodgeAtoms.Nodes.«def».stack_layer.quotient_stack.pullback_object
import HodgeAtoms.Nodes.«def».stack_layer.scheme_action_equivariant_maps
import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_total_public.schemeActionLabelsMap
import TauCeti.CategoryTheory.Bicategory.Functor.LocallyDiscrete

public noncomputable section

open CategoryTheory Limits Opposite AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory
open TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped MonObj Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

attribute [local instance] instModObjOverSchemeSpecOfMkId_hodgeAtoms
set_option cleanup.letToHave false

universe u u₁ u₂ v₁ v₂

section StackActionHelpers

attribute [local instance] CategoryTheory.uliftCategory

/-- Composing a functor promotion with a promoted functor to `Cat` is the promotion of the
composite functor. -/
private theorem toPseudofunctor_comp_toPseudofunctor'_eq {C : Type u₁} [Category.{v₁} C]
    {D : Type u₂} [Category.{v₂} D] (f : C ⥤ D) (K : D ⥤ Cat.{u, u + 1}) :
    f.toPseudofunctor.comp K.toPseudofunctor' = (f ⋙ K).toPseudofunctor' := by
  rw [← CategoryTheory.Functor.toPseudofunctor_comp_id_eq_toPseudofunctor' K,
    ← CategoryTheory.Functor.toPseudofunctor_comp_id_eq_toPseudofunctor' (f ⋙ K)]
  have hext (P Q : LocallyDiscrete C ⥤ᵖ Cat.{u, u + 1})
      (h : P.toPrelaxFunctor = Q.toPrelaxFunctor) (hi : HEq P.mapId Q.mapId)
      (hc : HEq (@Pseudofunctor.mapComp _ _ _ _ P) (@Pseudofunctor.mapComp _ _ _ _ Q)) :
      P = Q := by
    cases P; cases Q; rw [@Pseudofunctor.mk.injEq]; exact ⟨h, hi, hc⟩
  apply hext
  · have prelaxExt (P Q : PrelaxFunctor (LocallyDiscrete C) Cat.{u, u + 1})
        (h : P.toPrelaxFunctorStruct.toPrefunctor = Q.toPrelaxFunctorStruct.toPrefunctor) :
        P = Q := by
      cases P with
      | mk ps pi pc =>
        cases Q with
        | mk qs qi qc =>
          cases ps; cases qs
          rw [@PrelaxFunctor.mk.injEq, @PrelaxFunctorStruct.mk.injEq]
          obtain rfl := h
          refine ⟨rfl, heq_of_eq ?_⟩
          funext a b x y w
          obtain rfl := LocallyDiscrete.eq_of_hom w
          rw [Subsingleton.elim w (CategoryStruct.id x)]
          exact (pi x).trans (qi x).symm
    exact prelaxExt _ _ rfl
  · apply heq_of_eq; funext a
    exact (CategoryTheory.Pseudofunctor.toPseudofunctor_comp_comp_mapId f K
      (𝟭 Cat.{u, u + 1}).toPseudofunctor' a).symm
  · apply heq_of_eq; funext a b c x y
    exact (CategoryTheory.Pseudofunctor.toPseudofunctor_comp_comp_mapComp f K
      (𝟭 Cat.{u, u + 1}).toPseudofunctor' x y).symm

/-- Pulling back `schemeActionPoints T X` along a group-scheme homomorphism `ρ : G ⟶ T` yields
`schemeActionPoints G X` for the scalar-restricted `G`-action on `X`. -/
private theorem schemeActionPoints_comp_grothendieckMap {S₀ : Scheme.{u}}
    (G T : Grp (Over S₀)) (X : Over S₀) [ModObj T.X X] (ρ : G ⟶ T) :
    letI : ModObj G.X X := Mod.scalarRestriction ρ.hom.hom X
    (Grothendieck.map (Functor.whiskerRight (yonedaGrp.map ρ)
      (forget₂ GrpCat MonCat ⋙ MonCat.toCat))).toPseudofunctor.comp
      (schemeActionPoints T X ⋙ discreteCat.{u, u + 1}).toPseudofunctor' =
      (schemeActionPoints G X ⋙ discreteCat.{u, u + 1}).toPseudofunctor' := by
  let : ModObj G.X X := Mod.scalarRestriction ρ.hom.hom X
  let f := Grothendieck.map (Functor.whiskerRight (yonedaGrp.map ρ)
    (forget₂ GrpCat MonCat ⋙ MonCat.toCat))
  have hfun : f ⋙ schemeActionPoints T X = schemeActionPoints G X := by
    refine CategoryTheory.Functor.ext (fun _ => rfl) (fun X₁ Y₁ α => ?_)
    apply ConcreteCategory.hom_ext
    intro q
    have hfib : (show Y₁.base.unop ⟶ T.X from (f.map α).fiber) =
        (show Y₁.base.unop ⟶ G.X from α.fiber) ≫ ρ.hom.hom := by
      have heq1 : ∀ (a b : SingleObj ((yonedaGrp.obj T).obj Y₁.base)) (e : a = b),
          (eqToHom e : a ⟶ b) = (1 : (yonedaGrp.obj T).obj Y₁.base) :=
        fun _ _ e => by subst e; rfl
      have hmap : (f.map α).fiber =
          eqToHom (by rfl) ≫
            ((Functor.whiskerRight (yonedaGrp.map ρ)
              (forget₂ GrpCat MonCat ⋙ MonCat.toCat)).app Y₁.base).toFunctor.map α.fiber :=
        Grothendieck.map_map_fiber _ α
      have hfib0 : (f.map α).fiber =
          ((yonedaGrp.map ρ).app Y₁.base).hom α.fiber * (1 : (yonedaGrp.obj T).obj Y₁.base) := by
        rw [hmap, SingleObj.comp_as_mul, heq1]
        rfl
      rw [mul_one, yonedaGrp_map_app] at hfib0
      exact hfib0
    change lift (show Y₁.base.unop ⟶ T.X from (f.map α).fiber) (α.base.unop ≫ q) ≫ γ[T.X, X] =
      lift (show Y₁.base.unop ⟶ G.X from α.fiber) (α.base.unop ≫ q) ≫ (ρ.hom.hom ▷ X) ≫ γ[T.X, X]
    rw [← Category.assoc, lift_whiskerRight, hfib]
  rw [toPseudofunctor_comp_toPseudofunctor'_eq,
    ← CategoryTheory.Functor.assoc f (schemeActionPoints T X) discreteCat.{u, u + 1}, hfun]

/-- Restricting the scheme-action equivariant Chow stack along a split-torus homomorphism
`ρ : GTor(r) ⟶ T` identifies its coherent action pseudofunctor with `schemeActionPoints`
for the scalar-restricted `GTor(r)`-action on `X`. -/
theorem schemeActionEquivariantChowStack_action_eq_schemeActionPoints {R : Type u} [CommRing R]
    (T : Grp (Over (Spec (CommRingCat.of R)))) [IsAffineHom T.X.hom] [Flat T.X.hom]
    [LocallyOfFinitePresentation T.X.hom] (X : Over (Spec (CommRingCat.of R))) [ModObj T.X X]
    [IsSeparated X.hom] [LocallyOfFiniteType X.hom] [QuasiCompact X.hom]
    {r : ℕ} (ρ : TauCeti.SplitTorus.groupScheme R (ULift.{u} (Fin r)) ⟶ T) :
    let G := TauCeti.SplitTorus.groupScheme R (ULift.{u} (Fin r))
    letI : ModObj G.X X := Mod.scalarRestriction ρ.hom.hom X
    (schemeActionEquivariantChowStack T X ρ).action.action =
      (schemeActionPoints G X ⋙ discreteCat.{u, u + 1}).toPseudofunctor' := by
  intro G
  rw [schemeActionEquivariantChowStack_action_action]
  exact schemeActionPoints_comp_grothendieckMap G T X ρ

/-- Universe-lifting functor from `Grothendieck (F ⋙ discreteCat.{u, u})` to
`((F ⋙ discreteCat.{u, u + 1}).toPseudofunctor').Grothendieck` for any presheaf `F`. -/
private def grothendieckDiscreteLift {D : Type*} [Category D] (F : D ⥤ Type u) :
    Grothendieck (F ⋙ discreteCat.{u, u}) ⥤
      ((F ⋙ discreteCat.{u, u + 1}).toPseudofunctor').Grothendieck where
  obj x := ⟨x.base, ⟨⟨x.fiber.down.as⟩⟩⟩
  map u := ⟨u.base, ⟨Discrete.eq_of_hom u.fiber⟩⟩
  map_id _ := by
    refine Pseudofunctor.Grothendieck.Hom.ext _ _ rfl ?_
    have hSub : ∀ (b : D) (x y : ((F ⋙ discreteCat.{u, u + 1}).toPseudofunctor').obj ⟨b⟩),
        Subsingleton (x ⟶ y) := fun _ _ _ => ⟨fun m₁ m₂ => by cases m₁; cases m₂; rfl⟩
    exact (hSub _ _ _).elim _ _
  map_comp _ _ := by
    refine Pseudofunctor.Grothendieck.Hom.ext _ _ rfl ?_
    have hSub : ∀ (b : D) (x y : ((F ⋙ discreteCat.{u, u + 1}).toPseudofunctor').obj ⟨b⟩),
        Subsingleton (x ⟶ y) := fun _ _ _ => ⟨fun m₁ m₂ => by cases m₁; cases m₂; rfl⟩
    exact (hSub _ _ _).elim _ _

/-- Extract the underlying morphism `p.base.base.unop ⟶ P` from a coherent equivariant map
into `schemeActionPoints G P`. -/
private def schemeActionAtPt {S₀ : Scheme.{u}} (G : Grp (Over S₀)) (P : Over S₀) [ModObj G.X P]
    {Q : Mod (Over S₀) G.X}
    (f : ((Functor.whiskeringRight (SchemeActionLabels G Q) _ _).obj
      (Pseudofunctor.Grothendieck.forget
        (schemeActionPoints G P ⋙ discreteCat.{u, u + 1}).toPseudofunctor')).Fiber
      (Grothendieck.forget (schemeActionPoints G Q.X ⋙ discreteCat.{u, u})))
    (p : SchemeActionLabels G Q) : p.base.base.unop ⟶ P :=
  eqToHom (congrArg (fun b : Grothendieck (deloopedPresheaf (yonedaGrp.obj G)) => b.base.unop)
    (CategoryTheory.Functor.congr_obj f.property p).symm) ≫ (f.val.obj p).fiber.down.as

/-- Equivariance of `schemeActionAtPt` along morphisms in `SchemeActionLabels G Q`. -/
private theorem schemeActionAtPt_map {S₀ : Scheme.{u}} (G : Grp (Over S₀)) (P : Over S₀)
    [ModObj G.X P] {Q : Mod (Over S₀) G.X}
    (f : ((Functor.whiskeringRight (SchemeActionLabels G Q) _ _).obj
      (Pseudofunctor.Grothendieck.forget
        (schemeActionPoints G P ⋙ discreteCat.{u, u + 1}).toPseudofunctor')).Fiber
      (Grothendieck.forget (schemeActionPoints G Q.X ⋙ discreteCat.{u, u})))
    {x y : SchemeActionLabels G Q} (u : x ⟶ y) :
    (show y.base.base.unop ⟶ G.X from u.base.fiber) •
      (u.base.base.unop ≫ schemeActionAtPt G P f x) = schemeActionAtPt G P f y := by
  let D := Grothendieck (deloopedPresheaf (yonedaGrp.obj G))
  have hx : (f.val.obj x).base = x.base := CategoryTheory.Functor.congr_obj f.property x
  have hy : (f.val.obj y).base = y.base := CategoryTheory.Functor.congr_obj f.property y
  have hm_base : (f.val.map u).base = eqToHom hx ≫ u.base ≫ eqToHom hy.symm :=
    CategoryTheory.Functor.congr_hom f.property u
  have hfib : (show (f.val.obj y).base.base.unop ⟶ G.X from (f.val.map u).base.fiber) •
      ((f.val.map u).base.base.unop ≫ (f.val.obj x).fiber.down.as) = (f.val.obj y).fiber.down.as :=
    Discrete.eq_of_hom (f.val.map u).fiber
  have hGen : ∀ {b₁ b₂ : D} (e₁ : b₁ = x.base) (e₂ : b₂ = y.base)
      (p₁ : b₁.base.unop ⟶ P) (p₂ : b₂.base.unop ⟶ P) (v : b₁ ⟶ b₂),
      v = eqToHom e₁ ≫ u.base ≫ eqToHom e₂.symm →
      (show b₂.base.unop ⟶ G.X from v.fiber) • (v.base.unop ≫ p₁) = p₂ →
      (show y.base.base.unop ⟶ G.X from u.base.fiber) •
        (u.base.base.unop ≫ eqToHom (congrArg (fun b : D => b.base.unop) e₁.symm) ≫ p₁) =
        eqToHom (congrArg (fun b : D => b.base.unop) e₂.symm) ≫ p₂ := by
    rintro _ _ rfl rfl p₁ p₂ _ rfl h
    have hv : (eqToHom rfl ≫ u.base ≫ eqToHom rfl : x.base ⟶ y.base) = u.base := by
      rw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]
    rw [hv] at h
    simpa only [eqToHom_refl, Category.id_comp] using h
  exact hGen hx hy (f.val.obj x).fiber.down.as (f.val.obj y).fiber.down.as (f.val.map u).base
    hm_base hfib

/-- Every value of `schemeActionAtPt G P f` is the pullback of its value at `𝟙 Q.X`. -/
private theorem schemeActionAtPt_eq {S₀ : Scheme.{u}} (G : Grp (Over S₀)) (P : Over S₀)
    [ModObj G.X P] {Q : Mod (Over S₀) G.X}
    (f : ((Functor.whiskeringRight (SchemeActionLabels G Q) _ _).obj
      (Pseudofunctor.Grothendieck.forget
        (schemeActionPoints G P ⋙ discreteCat.{u, u + 1}).toPseudofunctor')).Fiber
      (Grothendieck.forget (schemeActionPoints G Q.X ⋙ discreteCat.{u, u})))
    (p : SchemeActionLabels G Q) :
    schemeActionAtPt G P f p =
      p.fiber.down.as ≫ schemeActionAtPt G P f
        ⟨⟨op Q.X, SingleObj.star (((yonedaGrp.obj G).obj (op Q.X)) : Type u)⟩, ⟨⟨𝟙 Q.X⟩⟩⟩ := by
  let xId : SchemeActionLabels G Q :=
    ⟨⟨op Q.X, SingleObj.star (((yonedaGrp.obj G).obj (op Q.X)) : Type u)⟩, ⟨⟨𝟙 Q.X⟩⟩⟩
  let pf : p.base.base.unop ⟶ Q.X := p.fiber.down.as
  let uBase : xId.base ⟶ p.base := ⟨pf.op, (1 : p.base.base.unop ⟶ G.X)⟩
  let u : xId ⟶ p := ⟨uBase, ⟨by
    change (1 : p.base.base.unop ⟶ G.X) • (pf ≫ 𝟙 Q.X) = pf
    exact (congrArg ((1 : p.base.base.unop ⟶ G.X) • ·) (Category.comp_id pf)).trans
      (one_smul _ _)⟩⟩
  have h1 : (1 : p.base.base.unop ⟶ G.X) • (pf ≫ schemeActionAtPt G P f xId) =
      schemeActionAtPt G P f p := schemeActionAtPt_map G P f u
  rw [one_smul] at h1
  exact h1.symm

/-- Evaluation of a coherent equivariant map into `schemeActionPoints G P` as a `G`-equivariant
morphism `Q ⟶ P`. -/
private def schemeActionAtEv {S₀ : Scheme.{u}} (G : Grp (Over S₀)) (P : Over S₀) [ModObj G.X P]
    {Q : Mod (Over S₀) G.X}
    (f : ((Functor.whiskeringRight (SchemeActionLabels G Q) _ _).obj
      (Pseudofunctor.Grothendieck.forget
        (schemeActionPoints G P ⋙ discreteCat.{u, u + 1}).toPseudofunctor')).Fiber
      (Grothendieck.forget (schemeActionPoints G Q.X ⋙ discreteCat.{u, u}))) :
    Q ⟶ ({ X := P, mod := inferInstance } : Mod (Over S₀) G.X) :=
  let xId : SchemeActionLabels G Q :=
    ⟨⟨op Q.X, SingleObj.star (((yonedaGrp.obj G).obj (op Q.X)) : Type u)⟩, ⟨⟨𝟙 Q.X⟩⟩⟩
  { hom := schemeActionAtPt G P f xId
    isModHom := by
      let := Q.mod
      refine ⟨?_⟩
      let p₁ : SchemeActionLabels G Q :=
        ⟨⟨op (G.X ⊗ Q.X), SingleObj.star (((yonedaGrp.obj G).obj (op (G.X ⊗ Q.X))) : Type u)⟩,
          ⟨⟨snd G.X Q.X⟩⟩⟩
      let p₂ : SchemeActionLabels G Q :=
        ⟨⟨op (G.X ⊗ Q.X), SingleObj.star (((yonedaGrp.obj G).obj (op (G.X ⊗ Q.X))) : Type u)⟩,
          ⟨⟨γ[G.X, Q.X]⟩⟩⟩
      let uBase : p₁.base ⟶ p₂.base := ⟨𝟙 (op (G.X ⊗ Q.X)), fst G.X Q.X⟩
      let u : p₁ ⟶ p₂ := ⟨uBase, ⟨by
        change (fst G.X Q.X) • (𝟙 (G.X ⊗ Q.X) ≫ snd G.X Q.X) = γ[G.X, Q.X]
        rw [Category.id_comp]
        change lift (fst G.X Q.X) (snd G.X Q.X) ≫ γ[G.X, Q.X] = γ[G.X, Q.X]
        rw [lift_fst_snd, Category.id_comp]⟩⟩
      have h1 : (fst G.X Q.X) • (𝟙 (G.X ⊗ Q.X) ≫ schemeActionAtPt G P f p₁) =
          schemeActionAtPt G P f p₂ := schemeActionAtPt_map G P f u
      rw [Category.id_comp, schemeActionAtPt_eq G P f p₁, schemeActionAtPt_eq G P f p₂] at h1
      change γ[G.X, Q.X] ≫ schemeActionAtPt G P f xId =
        (G.X ◁ schemeActionAtPt G P f xId) ≫ γ[G.X, P]
      rw [← h1]
      change lift (fst G.X Q.X) (snd G.X Q.X ≫ schemeActionAtPt G P f xId) ≫ γ[G.X, P] =
        (G.X ◁ schemeActionAtPt G P f xId) ≫ γ[G.X, P]
      congr 1 }

/-- Evaluating the lifted equivariant map recovers the original `G`-equivariant morphism. -/
private theorem schemeActionAtEv_mk {S₀ : Scheme.{u}} (G : Grp (Over S₀)) (P : Over S₀)
    [ModObj G.X P] {Q : Mod (Over S₀) G.X}
    (a : Q ⟶ ({ X := P, mod := inferInstance } : Mod (Over S₀) G.X)) :
    schemeActionAtEv G P
      ⟨schemeActionLabelsMap G a ⋙ grothendieckDiscreteLift (schemeActionPoints G P), rfl⟩ = a := by
  apply Mod.Hom.ext
  change eqToHom (rfl : Q.X = Q.X) ≫ (𝟙 Q.X ≫ a.hom) = a.hom
  rw [eqToHom_refl, Category.id_comp, Category.id_comp]

/-- `schemeActionAtEv` is injective on objects. -/
private theorem schemeActionAtEv_inj {S₀ : Scheme.{u}} (G : Grp (Over S₀)) (P : Over S₀)
    [ModObj G.X P] {Q : Mod (Over S₀) G.X}
    {f₁ f₂ : ((Functor.whiskeringRight (SchemeActionLabels G Q) _ _).obj
      (Pseudofunctor.Grothendieck.forget
        (schemeActionPoints G P ⋙ discreteCat.{u, u + 1}).toPseudofunctor')).Fiber
      (Grothendieck.forget (schemeActionPoints G Q.X ⋙ discreteCat.{u, u}))}
    (hev : schemeActionAtEv G P f₁ = schemeActionAtEv G P f₂) : f₁ = f₂ := by
  let D := Grothendieck (deloopedPresheaf (yonedaGrp.obj G))
  let K₀ : LocallyDiscrete D ⥤ᵖ Cat.{u, u + 1} :=
    (schemeActionPoints G P ⋙ discreteCat.{u, u + 1}).toPseudofunctor'
  have hSubK : ∀ (b : D) (x y : K₀.obj ⟨b⟩), Subsingleton (x ⟶ y) :=
    fun _ _ _ => ⟨fun m₁ m₂ => by cases m₁; cases m₂; rfl⟩
  have hptEq : ∀ p : SchemeActionLabels G Q,
      schemeActionAtPt G P f₁ p = schemeActionAtPt G P f₂ p := fun p => by
    rw [schemeActionAtPt_eq G P f₁ p, schemeActionAtPt_eq G P f₂ p]
    exact congrArg (p.fiber.down.as ≫ ·) (congrArg Mod.Hom.hom hev)
  have hobj : ∀ p : SchemeActionLabels G Q, f₁.val.obj p = f₂.val.obj p := by
    intro p
    have hb₁ : (f₁.val.obj p).base = p.base := CategoryTheory.Functor.congr_obj f₁.property p
    have hb₂ : (f₂.val.obj p).base = p.base := CategoryTheory.Functor.congr_obj f₂.property p
    have hGen : ∀ (a₁ a₂ : K₀.Grothendieck) (e₁ : a₁.base = p.base) (e₂ : a₂.base = p.base),
        eqToHom (congrArg (fun b : D => b.base.unop) e₁.symm) ≫ a₁.fiber.down.as =
          eqToHom (congrArg (fun b : D => b.base.unop) e₂.symm) ≫ a₂.fiber.down.as →
        a₁ = a₂ := by
      rintro ⟨b₁, ⟨⟨z₁⟩⟩⟩ ⟨b₂, ⟨⟨z₂⟩⟩⟩ e₁ e₂ hz
      dsimp only at e₁ e₂
      subst e₁
      subst e₂
      simp only [eqToHom_refl] at hz
      have hz' : z₁ = z₂ :=
        (Category.id_comp (z₁ : p.base.base.unop ⟶ P)).symm.trans
          (hz.trans (Category.id_comp (z₂ : p.base.base.unop ⟶ P)))
      subst hz'
      rfl
    exact hGen (f₁.val.obj p) (f₂.val.obj p) hb₁ hb₂ (hptEq p)
  exact Subtype.ext (functor_eq_of_grothendieck_forget K₀
    (Grothendieck.forget (schemeActionPoints G Q.X ⋙ discreteCat.{u, u})) hSubK
    f₁.property f₂.property hobj)

/-- `schemeActionAtEv` is compatible with precomposition along `m : Q₁ ⟶ Q₂`. -/
private theorem schemeActionAtEv_precomp {S₀ : Scheme.{u}} (G : Grp (Over S₀)) (P : Over S₀)
    [ModObj G.X P]
    (hres : (yonedaGrp.obj G).singleObjSection.toFunctor.toPseudofunctor.comp
      (schemeActionPoints G P ⋙ discreteCat.{u, u + 1}).toPseudofunctor' =
      CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj P))
    {Q₁ Q₂ : Mod (Over S₀) G.X} (m : Q₁ ⟶ Q₂)
    (f : CoherentEquivariantMaps G
      { action := (schemeActionPoints G P ⋙ discreteCat.{u, u + 1}).toPseudofunctor'
        restrict := hres } Q₂) :
    schemeActionAtEv G P ((coherentEquivariantMapsPrecomp G
      { action := (schemeActionPoints G P ⋙ discreteCat.{u, u + 1}).toPseudofunctor'
        restrict := hres } m).obj f) = m ≫ schemeActionAtEv G P f := by
  let D := Grothendieck (deloopedPresheaf (yonedaGrp.obj G))
  let K₀ : LocallyDiscrete D ⥤ᵖ Cat.{u, u + 1} :=
    (schemeActionPoints G P ⋙ discreteCat.{u, u + 1}).toPseudofunctor'
  let A₀ : CoherentGroupPresheafAction (yonedaGrp.obj G)
      (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj P)) :=
    { action := K₀, restrict := hres }
  let xId : SchemeActionLabels G Q₁ :=
    ⟨⟨op Q₁.X, SingleObj.star (((yonedaGrp.obj G).obj (op Q₁.X)) : Type u)⟩, ⟨⟨𝟙 Q₁.X⟩⟩⟩
  apply Mod.Hom.ext
  let p : SchemeActionLabels G Q₂ := ⟨xId.base, ⟨⟨m.hom⟩⟩⟩
  have hp : schemeActionAtPt G P ((coherentEquivariantMapsPrecomp G A₀ m).obj f) xId =
      schemeActionAtPt G P f p := by
    have hGen : ∀ (a b : K₀.Grothendieck) (h : a = b) (ea : a.base = xId.base) (eb : b.base = p.base),
        eqToHom (congrArg (fun c : D => c.base.unop) ea.symm) ≫ a.fiber.down.as =
          eqToHom (congrArg (fun c : D => c.base.unop) eb.symm) ≫ b.fiber.down.as := by
      rintro a _ rfl ea eb; rfl
    have hObj : ((coherentEquivariantMapsPrecomp G A₀ m).obj f).val.obj xId = f.val.obj p := by
      change f.val.obj ⟨xId.base, ⟨⟨𝟙 Q₁.X ≫ m.hom⟩⟩⟩ = f.val.obj p
      rw [Category.id_comp]
    exact hGen _ _ hObj
      (CategoryTheory.Functor.congr_obj ((coherentEquivariantMapsPrecomp G A₀ m).obj f).property xId)
      (CategoryTheory.Functor.congr_obj f.property p)
  exact hp.trans (schemeActionAtPt_eq G P f p)

/-- Evaluation via `coherentEquivariantMap_at` agrees with pulling back `schemeActionAtEv`. -/
private theorem schemeActionAtEv_at {S₀ : Scheme.{u}} (G : Grp (Over S₀)) (P : Over S₀)
    [ModObj G.X P]
    (hres : (yonedaGrp.obj G).singleObjSection.toFunctor.toPseudofunctor.comp
      (schemeActionPoints G P ⋙ discreteCat.{u, u + 1}).toPseudofunctor' =
      CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj P))
    {Q : Mod (Over S₀) G.X} (U : Over S₀) (s : U ⟶ Q.X)
    (f : CoherentEquivariantMaps G
      { action := (schemeActionPoints G P ⋙ discreteCat.{u, u + 1}).toPseudofunctor'
        restrict := hres } Q) :
    ((eqToHom (congrArg (fun (K : LocallyDiscrete (Over S₀)ᵒᵖ ⥤ᵖ Cat.{u, u + 1}) =>
      K.obj ⟨op U⟩) (rfl : CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj P) =
        CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj P)))).toFunctor.obj
          (coherentEquivariantMap_at G
            { action := (schemeActionPoints G P ⋙ discreteCat.{u, u + 1}).toPseudofunctor'
              restrict := hres } Q U s f)).down.as =
      s ≫ (schemeActionAtEv G P f).hom := by
  let D := Grothendieck (deloopedPresheaf (yonedaGrp.obj G))
  let K₀ : LocallyDiscrete D ⥤ᵖ Cat.{u, u + 1} :=
    (schemeActionPoints G P ⋙ discreteCat.{u, u + 1}).toPseudofunctor'
  let b := (yonedaGrp.obj G).singleObjSection.toFunctor.obj (op U)
  let p : SchemeActionLabels G Q := ⟨b, ⟨⟨s⟩⟩⟩
  let xId : SchemeActionLabels G Q :=
    ⟨⟨op Q.X, SingleObj.star (((yonedaGrp.obj G).obj (op Q.X)) : Type u)⟩, ⟨⟨𝟙 Q.X⟩⟩⟩
  change _ = p.fiber.down.as ≫ schemeActionAtPt G P f xId
  rw [← schemeActionAtPt_eq G P f p]
  dsimp only [coherentEquivariantMap_at, schemeActionAtPt]
  have hcast : ∀ {a : D} (e : a = b) (z : K₀.obj ⟨a⟩),
      ((eqToHom (congrArg (fun (K : LocallyDiscrete (Over S₀)ᵒᵖ ⥤ᵖ Cat.{u, u + 1}) =>
        K.obj ⟨op U⟩) rfl)).toFunctor.obj
          ((eqToHom ((congrArg (fun c => K₀.obj ⟨c⟩) e).trans
            (congrArg (fun (K : LocallyDiscrete (Over S₀)ᵒᵖ ⥤ᵖ Cat.{u, u + 1}) =>
              K.obj ⟨op U⟩) hres))).toFunctor.obj z)).down.as =
      eqToHom (congrArg (fun c : D => c.base.unop) e.symm) ≫ z.down.as := by
    rintro _ rfl z
    simp only [eqToHom_refl]
    exact (Category.id_comp _).symm
  exact hcast (CategoryTheory.Functor.congr_obj f.property p) (f.val.obj p).fiber

/-- Full specification of `CoherentEquivariantMaps` for a represented scheme action, including
evaluation at an arbitrary section via `coherentEquivariantMap_at`. -/
theorem schemeAction_equivariantMaps_with_at {S₀ : Scheme.{u}} (G : Grp (Over S₀))
    (P : Over S₀) [ModObj G.X P]
    {F : LocallyDiscrete (Over S₀)ᵒᵖ ⥤ᵖ Cat.{u, u + 1}}
    (A : CoherentGroupPresheafAction (yonedaGrp.obj G) F)
    (rep : F = CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj P))
    (hA : A.action = (schemeActionPoints G P ⋙ discreteCat.{u, u + 1}).toPseudofunctor') :
    let Pmod : Mod (Over S₀) G.X := { X := P, mod := inferInstance }
    ∃ (mkEq : ∀ {Q : Mod (Over S₀) G.X}, (Q ⟶ Pmod) → CoherentEquivariantMaps G A Q)
      (ev : ∀ {Q : Mod (Over S₀) G.X}, CoherentEquivariantMaps G A Q → (Q ⟶ Pmod)),
      (∀ {Q : Mod (Over S₀) G.X} (a : Q ⟶ Pmod), ev (mkEq a) = a) ∧
      (∀ {Q : Mod (Over S₀) G.X} {f₁ f₂ : CoherentEquivariantMaps G A Q}, (f₁ ⟶ f₂) → ev f₁ = ev f₂) ∧
      (∀ {Q : Mod (Over S₀) G.X} {f₁ f₂ : CoherentEquivariantMaps G A Q}, ev f₁ = ev f₂ → f₁ = f₂) ∧
      (∀ {Q : Mod (Over S₀) G.X} {f₁ f₂ : CoherentEquivariantMaps G A Q}, Subsingleton (f₁ ⟶ f₂)) ∧
      (∀ {Q₁ Q₂ : Mod (Over S₀) G.X} (m : Q₁ ⟶ Q₂) (f : CoherentEquivariantMaps G A Q₂),
        ev ((coherentEquivariantMapsPrecomp G A m).obj f) = m ≫ ev f) ∧
      (∀ {Q : Mod (Over S₀) G.X} (U : Over S₀) (s : U ⟶ Q.X) (f : CoherentEquivariantMaps G A Q),
        ((eqToHom (congrArg (fun (K : LocallyDiscrete (Over S₀)ᵒᵖ ⥤ᵖ Cat.{u, u + 1}) =>
          K.obj ⟨op U⟩) rep)).toFunctor.obj
            (coherentEquivariantMap_at G A Q U s f)).down.as = s ≫ (ev f).hom) := by
  intro Pmod
  rcases A with ⟨act, hres⟩
  subst rep
  subst hA
  let A₀ : CoherentGroupPresheafAction (yonedaGrp.obj G)
      (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj P)) :=
    { action := (schemeActionPoints G P ⋙ discreteCat.{u, u + 1}).toPseudofunctor'
      restrict := hres }
  obtain ⟨_, ev₀, _, hev₀_hom, hev₀_inj, hSub₀, _⟩ := schemeAction_equivariantMaps_spec G P A₀ rfl
  exact ⟨fun {Q} a => ⟨schemeActionLabelsMap G a ⋙ grothendieckDiscreteLift (schemeActionPoints G P), rfl⟩,
    fun f => schemeActionAtEv G P f,
    fun a => schemeActionAtEv_mk G P a,
    fun α => congrArg (schemeActionAtEv G P) (hev₀_inj (hev₀_hom α)),
    fun hev => schemeActionAtEv_inj G P hev,
    fun {Q} {f₁ f₂} => hSub₀,
    fun m f => schemeActionAtEv_precomp G P hres m f,
    fun U s f => schemeActionAtEv_at G P hres U s f⟩

end StackActionHelpers

set_option backward.isDefEq.respectTransparency false in
/-- Morphisms in the Grothendieck construction of `quotientSlice G.X (Over.mk (𝟙 S))` are
uniquely determined by their base morphism and their induced map on torsor total spaces. -/
theorem torsor_coGrothendieck_hom_ext {S₀ : Scheme.{u}} (G : Grp (Over S₀))
    {x y : (quotientSlice G.X (Over.mk (𝟙 S₀))).CoGrothendieck}
    {m₁ m₂ : x ⟶ y} (hbase : m₁.base = m₂.base)
    (hu : ((torsorTotalSpace G).map m₁).hom = ((torsorTotalSpace G).map m₂).hom) :
    m₁ = m₂ := by
  rcases m₁ with ⟨b₁, f₁⟩
  rcases m₂ with ⟨b₂, f₂⟩
  dsimp only at hbase hu
  subst hbase
  congr 1
  apply QuotientStackHom.ext
  apply pullback.hom_ext
  · exact hu
  · exact f₁.overT.trans f₂.overT.symm

set_option backward.isDefEq.respectTransparency false in
/-- Given two `G`-torsors `x, y` over bases `x.base, y.base` mapping to a common target torsor `t`
via `ρ₁ : x ⟶ t` and `ρ₂ : y ⟶ t` over a base isomorphism `bIso : x.base ≅ y.base` with
`bIso.hom ≫ ρ₂.base = ρ₁.base`, there is a unique morphism `ψ : x ⟶ y` in `H.CoGrothendieck`
with `ψ.base = bIso.hom` and `ψ ≫ ρ₂ = ρ₁`. -/
theorem torsor_hom_of_common_target {S₀ : Scheme.{u}} (G : Grp (Over S₀))
    {x y t : (quotientSlice G.X (Over.mk (𝟙 S₀))).CoGrothendieck}
    (ρ₁ : x ⟶ t) (ρ₂ : y ⟶ t) (bIso : x.base ≅ y.base)
    (hb : bIso.hom ≫ ρ₂.base = ρ₁.base) :
    ∃ (ψ : x ⟶ y), ψ.base = bIso.hom ∧ ψ ≫ ρ₂ = ρ₁ := by
  let E := torsorTotalSpace G ⋙ Mod.forget (D := Over S₀) G.X
  have hsq₁ := torsorTotalSpaceCartesianSquare G ρ₁
  have hsq₂ := torsorTotalSpaceCartesianSquare G ρ₂
  let u₁ : x.fiber.E ⟶ t.fiber.E := ((torsorTotalSpace G).map ρ₁).hom
  let u₂ : y.fiber.E ⟶ t.fiber.E := ((torsorTotalSpace G).map ρ₂).hom
  have hcomm_hom : u₁ ≫ t.fiber.π = (x.fiber.π ≫ bIso.hom) ≫ ρ₂.base := by
    rw [Category.assoc, hb]
    exact hsq₁.w
  have hcomm_inv : u₂ ≫ t.fiber.π = (y.fiber.π ≫ bIso.inv) ≫ ρ₁.base := by
    rw [Category.assoc, ← hb, ← Category.assoc bIso.inv, Iso.inv_hom_id, Category.id_comp]
    exact hsq₂.w
  let u : x.fiber.E ⟶ y.fiber.E := hsq₂.lift u₁ (x.fiber.π ≫ bIso.hom) hcomm_hom
  let v : y.fiber.E ⟶ x.fiber.E := hsq₁.lift u₂ (y.fiber.π ≫ bIso.inv) hcomm_inv
  have hu_u₂ : u ≫ u₂ = u₁ := hsq₂.lift_fst _ _ _
  have hu_π : u ≫ y.fiber.π = x.fiber.π ≫ bIso.hom := hsq₂.lift_snd _ _ _
  have hv_u₁ : v ≫ u₁ = u₂ := hsq₁.lift_fst _ _ _
  have hv_π : v ≫ x.fiber.π = y.fiber.π ≫ bIso.inv := hsq₁.lift_snd _ _ _
  have huv : u ≫ v = 𝟙 x.fiber.E := by
    apply hsq₁.hom_ext
    · rw [Category.assoc, hv_u₁, hu_u₂, Category.id_comp]
    · rw [Category.assoc, hv_π, ← Category.assoc, hu_π, Category.assoc, Iso.hom_inv_id,
        Category.comp_id, Category.id_comp]
  have hvu : v ≫ u = 𝟙 y.fiber.E := by
    apply hsq₂.hom_ext
    · rw [Category.assoc, hu_u₂, hv_u₁, Category.id_comp]
    · rw [Category.assoc, hu_π, ← Category.assoc, hv_π, Category.assoc, Iso.inv_hom_id,
        Category.comp_id, Category.id_comp]
  have hu_mod : letI := x.fiber.act; letI := y.fiber.act; IsModHom G.X u := by
    let := x.fiber.act
    let := y.fiber.act
    let := t.fiber.act
    have : IsModHom G.X u₁ := ((torsorTotalSpace G).map ρ₁).isModHom
    have : IsModHom G.X u₂ := ((torsorTotalSpace G).map ρ₂).isModHom
    refine ⟨?_⟩
    apply hsq₂.hom_ext
    · rw [Category.assoc, hu_u₂, IsModHom.smul_hom (A := G.X) (f := u₁), Category.assoc]
      change (G.X ◁ u₁) ≫ γ[G.X, t.fiber.E] = (G.X ◁ u) ≫ γ[G.X, y.fiber.E] ≫ u₂
      rw [IsModHom.smul_hom (A := G.X) (f := u₂)]
      change (G.X ◁ u₁) ≫ γ[G.X, t.fiber.E] = (G.X ◁ u) ≫ (G.X ◁ u₂) ≫ γ[G.X, t.fiber.E]
      rw [← Category.assoc, ← MonoidalCategory.whiskerLeft_comp, hu_u₂]
    · have hxinv : γ[G.X, x.fiber.E] ≫ x.fiber.π = snd G.X x.fiber.E ≫ x.fiber.π :=
        x.fiber.isTorsor.actOver
      have hyinv : γ[G.X, y.fiber.E] ≫ y.fiber.π = snd G.X y.fiber.E ≫ y.fiber.π :=
        y.fiber.isTorsor.actOver
      rw [Category.assoc, hu_π, ← Category.assoc, hxinv, Category.assoc, Category.assoc, hyinv]
      change snd G.X x.fiber.E ≫ x.fiber.π ≫ bIso.hom = (G.X ◁ u) ≫ snd G.X y.fiber.E ≫ y.fiber.π
      rw [← Category.assoc (G.X ◁ u), whiskerLeft_snd, Category.assoc, hu_π]
  let Pby := QuotientStack.pullbackObj bIso.hom y.fiber
  let ku : x.fiber.E ⟶ Pby.E := pullback.lift u x.fiber.π hu_π
  let kv : Pby.E ⟶ x.fiber.E := pullback.fst y.fiber.π bIso.hom ≫ v
  have hku_iso : IsIso ku :=
    ⟨kv, by
      dsimp only [ku, kv]
      rw [← Category.assoc, pullback.lift_fst, huv],
    by
      dsimp only [ku, kv]
      apply pullback.hom_ext
      · rw [Category.assoc, pullback.lift_fst, Category.assoc, hvu, Category.comp_id, Category.id_comp]
      · rw [Category.assoc, pullback.lift_snd, Category.assoc, hv_π, Category.id_comp,
          pullback.condition_assoc, Iso.hom_inv_id, Category.comp_id]⟩
  have hku_mod : letI := x.fiber.act; letI := Pby.act; IsModHom G.X ku := by
    let := x.fiber.act
    let := y.fiber.act
    let : ModObj G.X (pullback y.fiber.π bIso.hom) := Pby.act
    have := hu_mod
    have : IsModHom G.X (pullback.fst y.fiber.π bIso.hom) :=
      torsorPullbackFst_isModHom G y.fiber bIso.hom
    refine ⟨?_⟩
    apply pullback.hom_ext
    · rw [Category.assoc, pullback.lift_fst, IsModHom.smul_hom (A := G.X) (f := u), Category.assoc]
      change (G.X ◁ u) ≫ γ[G.X, y.fiber.E] = (G.X ◁ ku) ≫ γ[G.X, Pby.E] ≫ pullback.fst y.fiber.π bIso.hom
      rw [IsModHom.smul_hom (A := G.X) (f := pullback.fst y.fiber.π bIso.hom)]
      change (G.X ◁ u) ≫ γ[G.X, y.fiber.E] =
        (G.X ◁ ku) ≫ (G.X ◁ pullback.fst y.fiber.π bIso.hom) ≫ γ[G.X, y.fiber.E]
      rw [← Category.assoc, ← MonoidalCategory.whiskerLeft_comp, pullback.lift_fst]
    · have hxinv : γ[G.X, x.fiber.E] ≫ x.fiber.π = snd G.X x.fiber.E ≫ x.fiber.π :=
        x.fiber.isTorsor.actOver
      have hpbyinv : γ[G.X, Pby.E] ≫ Pby.π = snd G.X Pby.E ≫ Pby.π :=
        Pby.isTorsor.actOver
      rw [Category.assoc, pullback.lift_snd, hxinv, Category.assoc]
      change snd G.X x.fiber.E ≫ x.fiber.π = (G.X ◁ ku) ≫ γ[G.X, Pby.E] ≫ Pby.π
      rw [hpbyinv, ← Category.assoc (G.X ◁ ku), whiskerLeft_snd, Category.assoc]
      change snd G.X x.fiber.E ≫ x.fiber.π = snd G.X x.fiber.E ≫ ku ≫ pullback.snd y.fiber.π bIso.hom
      rw [pullback.lift_snd]
  let k : x.fiber ⟶ Pby :=
    { u := ku
      overT := pullback.lift_snd u x.fiber.π hu_π
      equivariant := hku_mod
      isIso := hku_iso
      commutes := by
        apply Over.OverMorphism.ext
        exact (ku ≫ Pby.eps).w.trans x.fiber.eps.w.symm }
  let ψ : x ⟶ y := ⟨bIso.hom, k⟩
  have hψ_u : E.map ψ = u := by
    change ku ≫ pullback.fst y.fiber.π bIso.hom = u
    exact pullback.lift_fst u x.fiber.π hu_π
  refine ⟨ψ, rfl, torsor_coGrothendieck_hom_ext G hb ?_⟩
  change E.map (ψ ≫ ρ₂) = E.map ρ₁
  rw [Functor.map_comp, hψ_u]
  exact hu_u₂

end HodgeAtoms.Stack
