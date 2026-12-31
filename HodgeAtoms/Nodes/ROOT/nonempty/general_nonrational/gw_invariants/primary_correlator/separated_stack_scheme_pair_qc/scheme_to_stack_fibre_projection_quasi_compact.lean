module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.«def».stack_layer.alg_space_pullback
import HodgeAtoms.Nodes.«def».stack_layer.discrete_pseudofunctor_hom
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor
import HodgeAtoms.Nodes.«def».stack_layer.points.map
import HodgeAtoms.Nodes.«def».stack_layer.scheme_point
import HodgeAtoms.Nodes.«def».stack_layer.stack_two_fibre_products.is_stack_public.twoFibreProduct_map_obj_iso_hom
public import HodgeAtoms.Nodes.«def».stack_layer.quasi_compact_space_hom
import HodgeAtoms.Nodes.«def».stack_layer.quasi_compact_space_hom.compact_points
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.stackInGroupoidsCategory
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.str
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.isom_space

public section

open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

attribute [local instance] CategoryTheory.uliftCategory

set_option maxHeartbeats 400000 in
/-- A quasi-compact structure map into the base and quasi-compact relative isomorphism
projections make every represented fibre product with a scheme quasi-compact over that scheme. -/
@[blueprint "scheme_to_stack_fibre_projection_quasi_compact"]
theorem scheme_to_stack_fibre_projection_quasi_compact {B U T : Scheme.{u}} {Y : StackOver B}
    (hdiag : ∀ (S : Scheme.{u}) (x y : StackInGroupoids.Hom (schemeStack S) Y.X),
      Y.str ((x.app (.mk (op S))).toFunctor.obj
        (show ULift.{u + 1} (Discrete (S ⟶ S)) from ⟨⟨𝟙 S⟩⟩)) =
      Y.str ((y.app (.mk (op S))).toFunctor.obj
        (show ULift.{u + 1} (Discrete (S ⟶ S)) from ⟨⟨𝟙 S⟩⟩)) →
      ∀ R : SpaceRep x y, IsQuasiCompactHom R.isomToBase)
    (a : StackInGroupoids.Hom (schemeStack U) Y.X)
    (t : StackInGroupoids.Hom (schemeStack T) Y.X)
    (ha : QuasiCompact (Y.str ((a.app (.mk (op U))).toFunctor.obj
      (show ULift.{u + 1} (Discrete (U ⟶ U)) from ⟨⟨𝟙 U⟩⟩))))
    (R : SpaceRep a t) : IsQuasiCompactHom R.toBase := by
  classical
  intro V hV s
  -- Helpers for `Y.str` invariance under isomorphisms and pullback along scheme morphisms.
  have hstr_iso : ∀ {W : Scheme.{u}} {x y : Y.X.toSchPseudofunctor.obj (.mk (op W))},
      (x ≅ y) → Y.str x = Y.str y := fun {W} {x} {y} e =>
    Discrete.eq_of_hom ((Y.toBase.app (.mk (op W))).toFunctor.map e.hom)
  have hstr_app : ∀ {S₁ S₂ : Scheme.{u}}
      (p : StackInGroupoids.Hom (schemeStack S₂) Y.X) (g : S₁ ⟶ S₂),
      Y.str ((p.app (.mk (op S₁))).toFunctor.obj ⟨⟨g⟩⟩) =
        g ≫ Y.str ((p.app (.mk (op S₂))).toFunctor.obj ⟨⟨𝟙 S₂⟩⟩) := by
    intro S₁ S₂ p g
    let id2 : (schemeStack S₂).toSchPseudofunctor.obj (.mk (op S₂)) := ⟨⟨𝟙 S₂⟩⟩
    let e1 : ((p.app (.mk (op S₁))).toFunctor.obj ⟨⟨g⟩⟩) ≅
        (Y.X.toSchPseudofunctor.map g.op.toLoc).toFunctor.obj
          ((p.app (.mk (op S₂))).toFunctor.obj id2) :=
      (p.app (.mk (op S₁))).toFunctor.mapIso
          (eqToIso (show (⟨⟨g⟩⟩ : (schemeStack S₂).toSchPseudofunctor.obj (.mk (op S₁))) =
            ⟨⟨g ≫ 𝟙 S₂⟩⟩ by simp)) ≪≫
        (Cat.Hom.toNatIso (p.naturality g.op.toLoc)).app id2
    have h1 := hstr_iso e1
    have h2 : Y.str ((Y.X.toSchPseudofunctor.map g.op.toLoc).toFunctor.obj
        ((p.app (.mk (op S₂))).toFunctor.obj id2)) =
        g ≫ Y.str ((p.app (.mk (op S₂))).toFunctor.obj id2) := by
      have hnat := Discrete.eq_of_hom
        ((Cat.Hom.toNatIso (Y.toBase.naturality g.op.toLoc)).app
          ((p.app (.mk (op S₂))).toFunctor.obj id2)).hom
      exact hnat
    exact h1.trans h2
  -- Form `S = U ×_B V`, which is compact because `strU` is quasi-compact and `V` is affine.
  let strU : U ⟶ B := Y.str ((a.app (.mk (op U))).toFunctor.obj ⟨⟨𝟙 U⟩⟩)
  let strT : T ⟶ B := Y.str ((t.app (.mk (op T))).toFunctor.obj ⟨⟨𝟙 T⟩⟩)
  let strV : V ⟶ B := s ≫ strT
  let S : Scheme.{u} := pullback strU strV
  let pU : S ⟶ U := pullback.fst strU strV
  let pV : S ⟶ V := pullback.snd strU strV
  have hS_comp : CompactSpace S := by
    have : QuasiCompact pV := inferInstance
    exact QuasiCompact.compactSpace_of_compactSpace pV
  -- Pull `a` and `t` back to `S` via `pU` and `pV ≫ s`.
  let aS : StackInGroupoids.Hom (schemeStack S) Y.X :=
    (HodgeAtoms.Stack.ofPresheafHom (yoneda.map pU)).vcomp a
  let bS : StackInGroupoids.Hom (schemeStack S) Y.X :=
    (HodgeAtoms.Stack.ofPresheafHom (yoneda.map (pV ≫ s))).vcomp t
  have hstr_eq :
      Y.str ((aS.app (.mk (op S))).toFunctor.obj ⟨⟨𝟙 S⟩⟩) =
        Y.str ((bS.app (.mk (op S))).toFunctor.obj ⟨⟨𝟙 S⟩⟩) := by
    have haS : Y.str ((aS.app (.mk (op S))).toFunctor.obj ⟨⟨𝟙 S⟩⟩) = pU ≫ strU := by
      change Y.str ((a.app (.mk (op S))).toFunctor.obj ⟨⟨𝟙 S ≫ pU⟩⟩) = _
      rw [Category.id_comp, hstr_app a pU]
    have hbS : Y.str ((bS.app (.mk (op S))).toFunctor.obj ⟨⟨𝟙 S⟩⟩) = pV ≫ strV := by
      change Y.str ((t.app (.mk (op S))).toFunctor.obj ⟨⟨𝟙 S ≫ (pV ≫ s)⟩⟩) = _
      rw [Category.id_comp, hstr_app t (pV ≫ s), Category.assoc]
    rw [haS, hbS]
    exact pullback.condition
  -- Build a `SpaceRep aS bS` directly as a double pullback of `R.space`.
  let Q₁ : SchemePresheaf.{u} := pullback R.toSource (yoneda.map pU)
  let q₁R : Q₁ ⟶ R.space := pullback.fst R.toSource (yoneda.map pU)
  let q₁S : Q₁ ⟶ yoneda.obj S := pullback.snd R.toSource (yoneda.map pU)
  have hQ₁ : IsAlgebraicSpace Q₁ :=
    isAlgebraicSpace_pullback R.toSource (yoneda.map pU)
      R.isAlgebraicSpace (IsAlgebraicSpace.yoneda_obj S) (IsAlgebraicSpace.yoneda_obj U)
  let X_S : SchemePresheaf.{u} := pullback (q₁R ≫ R.toBase) (yoneda.map (pV ≫ s))
  let xQ₁ : X_S ⟶ Q₁ := pullback.fst (q₁R ≫ R.toBase) (yoneda.map (pV ≫ s))
  let xR : X_S ⟶ R.space := xQ₁ ≫ q₁R
  let xS₁ : X_S ⟶ yoneda.obj S := xQ₁ ≫ q₁S
  let xS₂ : X_S ⟶ yoneda.obj S := pullback.snd (q₁R ≫ R.toBase) (yoneda.map (pV ≫ s))
  have hX_S : IsAlgebraicSpace X_S :=
    isAlgebraicSpace_pullback (q₁R ≫ R.toBase) (yoneda.map (pV ≫ s))
      hQ₁ (IsAlgebraicSpace.yoneda_obj S) (IsAlgebraicSpace.yoneda_obj T)
  have hx_src : ∀ (b : Scheme.{u}ᵒᵖ) (x : X_S.obj b),
      ((R.equiv b).obj ⟨⟨xR.app b x⟩⟩).fst = ⟨⟨(xS₁.app b x : b.unop ⟶ S) ≫ pU⟩⟩ := by
    intro b x
    have h1 : (R.toSource.app b (xR.app b x) : b.unop ⟶ U) = (xS₁.app b x : b.unop ⟶ S) ≫ pU :=
      ConcreteCategory.congr_hom
        (NatTrans.congr_app (pullback.condition (f := R.toSource) (g := yoneda.map pU)) b)
        (xQ₁.app b x)
    exact ULift.ext (Discrete.ext h1)
  have hx_base : ∀ (b : Scheme.{u}ᵒᵖ) (x : X_S.obj b),
      ((R.equiv b).obj ⟨⟨xR.app b x⟩⟩).snd = ⟨⟨(xS₂.app b x : b.unop ⟶ S) ≫ (pV ≫ s)⟩⟩ := by
    intro b x
    have h1 : (R.toBase.app b (xR.app b x) : b.unop ⟶ T) = (xS₂.app b x : b.unop ⟶ S) ≫ (pV ≫ s) :=
      ConcreteCategory.congr_hom
        (NatTrans.congr_app (pullback.condition (f := q₁R ≫ R.toBase) (g := yoneda.map (pV ≫ s))) b)
        x
    exact ULift.ext (Discrete.ext h1)
  let equivObj : ∀ (b : Scheme.{u}ᵒᵖ), X_S.obj b →
      CategoricalPullback (aS.app ⟨b⟩).toFunctor (bS.app ⟨b⟩).toFunctor := fun b x =>
    let c := (R.equiv b).obj ⟨⟨xR.app b x⟩⟩
    let w₁ : b.unop ⟶ S := xS₁.app b x
    let w₂ : b.unop ⟶ S := xS₂.app b x
    { fst := ⟨⟨w₁⟩⟩
      snd := ⟨⟨w₂⟩⟩
      iso := (a.app ⟨b⟩).toFunctor.mapIso (eqToIso (hx_src b x).symm) ≪≫
        c.iso ≪≫ (t.app ⟨b⟩).toFunctor.mapIso (eqToIso (hx_base b x)) }
  let equivF : ∀ b : Scheme.{u}ᵒᵖ,
      (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} X_S).obj ⟨b⟩ ⥤
        CategoricalPullback (aS.app ⟨b⟩).toFunctor (bS.app ⟨b⟩).toFunctor := fun b =>
    { obj := fun x => equivObj b x.down.as
      map := fun {x y} f => eqToHom (congrArg (equivObj b) (Discrete.eq_of_hom f))
      map_id := fun x => by simp
      map_comp := fun f g => by simp }
  have hyon : ∀ {F : SchemePresheaf.{u}} {b : Scheme.{u}ᵒᵖ} (z : F.obj b),
      (yonedaEquiv.symm z).app b (𝟙 b.unop) = z := fun {F} {b} z => by
    change (F.map (𝟙 b.unop).op) z = z
    simp
  have hsub_cat : ∀ {F : SchemePresheaf.{u}} {b : Scheme.{u}ᵒᵖ}
      {x y : (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} F).obj ⟨b⟩} (m₁ m₂ : x ⟶ y), m₁ = m₂ := by
    intro F b x y m₁ m₂; cases m₁; cases m₂; rfl
  have hmap3_eq : ∀ {F : SchemePresheaf.{u}} {b : Scheme.{u}ᵒᵖ} {C : Type (u + 1)} [Category.{u} C]
      (G : (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} F).obj ⟨b⟩ ⥤ C)
      {x y z w y' z' : (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} F).obj ⟨b⟩}
      (f₁ : x ⟶ y) (f₂ : y ⟶ z) (f₃ : z ⟶ w)
      (g₁ : x ⟶ y') (g₂ : y' ⟶ z') (g₃ : z' ⟶ w),
      G.map f₁ ≫ G.map f₂ ≫ G.map f₃ = G.map g₁ ≫ G.map g₂ ≫ G.map g₃ := by
    intro F b C _ G x y z w y' z' f₁ f₂ f₃ g₁ g₂ g₃
    rw [← Functor.map_comp, ← Functor.map_comp, ← Functor.map_comp, ← Functor.map_comp]
    congr 1
    exact hsub_cat _ _
  have haS_map_eq : ∀ {b : Scheme.{u}ᵒᵖ} {x₁ x₂ : (schemeStack S).toSchPseudofunctor.obj ⟨b⟩}
      (h₁ : x₁ = x₂),
      (aS.app ⟨b⟩).toFunctor.map (eqToHom h₁) =
      (a.app ⟨b⟩).toFunctor.map (eqToHom (congrArg ((ofPresheafHom (yoneda.map pU)).app ⟨b⟩).toFunctor.obj h₁)) := by
    rintro b x _ rfl
    change (a.app ⟨b⟩).toFunctor.map (𝟙 _) = (a.app ⟨b⟩).toFunctor.map (𝟙 _)
    rfl
  have hbS_map_eq : ∀ {b : Scheme.{u}ᵒᵖ} {x₁ x₂ : (schemeStack S).toSchPseudofunctor.obj ⟨b⟩}
      (h₁ : x₁ = x₂),
      (bS.app ⟨b⟩).toFunctor.map (eqToHom h₁) =
      (t.app ⟨b⟩).toFunctor.map (eqToHom (congrArg ((ofPresheafHom (yoneda.map (pV ≫ s))).app ⟨b⟩).toFunctor.obj h₁)) := by
    rintro b x _ rfl
    change (t.app ⟨b⟩).toFunctor.map (𝟙 _) = (t.app ⟨b⟩).toFunctor.map (𝟙 _)
    rfl
  have hequiv_isEquiv : ∀ b : Scheme.{u}ᵒᵖ, (equivF b).IsEquivalence := by
    intro b
    have := R.isEquivalence b
    have : (equivF b).Full := by
      refine ⟨fun {x y} f => ?_⟩
      rcases x with ⟨⟨x⟩⟩
      rcases y with ⟨⟨y⟩⟩
      have hw₁ : (xS₁.app b x : b.unop ⟶ S) = xS₁.app b y := Discrete.eq_of_hom f.fst
      have hw₂ : (xS₂.app b x : b.unop ⟶ S) = xS₂.app b y := Discrete.eq_of_hom f.snd
      let cx := (R.equiv b).obj ⟨⟨xR.app b x⟩⟩
      let cy := (R.equiv b).obj ⟨⟨xR.app b y⟩⟩
      have hcx_fst : cx.fst = cy.fst := by rw [hx_src b x, hx_src b y, hw₁]
      have hcx_snd : cx.snd = cy.snd := by rw [hx_base b x, hx_base b y, hw₂]
      have hhom_c : cx ⟶ cy :=
        { fst := eqToHom hcx_fst
          snd := eqToHom hcx_snd
          w := by
            have hfw := f.w
            dsimp only [equivF, equivObj] at hfw
            have hffst : f.fst = eqToHom (show (⟨⟨(xS₁.app b x : b.unop ⟶ S)⟩⟩ :
                (schemeStack S).toSchPseudofunctor.obj ⟨b⟩) = ⟨⟨(xS₁.app b y : b.unop ⟶ S)⟩⟩ from
                ULift.ext (Discrete.ext hw₁)) := by
              cases f.fst; rfl
            have hfsnd : f.snd = eqToHom (show (⟨⟨(xS₂.app b x : b.unop ⟶ S)⟩⟩ :
                (schemeStack S).toSchPseudofunctor.obj ⟨b⟩) = ⟨⟨(xS₂.app b y : b.unop ⟶ S)⟩⟩ from
                ULift.ext (Discrete.ext hw₂)) := by
              cases f.snd; rfl
            rw [hffst, hfsnd] at hfw
            erw [haS_map_eq, hbS_map_eq] at hfw
            erw [Iso.trans_hom, Iso.trans_hom, Iso.trans_hom, Iso.trans_hom,
              Functor.mapIso_hom, Functor.mapIso_hom, Functor.mapIso_hom, Functor.mapIso_hom,
              eqToIso.hom, eqToIso.hom, eqToIso.hom, eqToIso.hom] at hfw
            have h1 := congrArg (fun φ => (a.app ⟨b⟩).toFunctor.map (eqToHom (hx_src b x)) ≫
              φ ≫ (t.app ⟨b⟩).toFunctor.map (eqToHom (hx_base b y).symm)) hfw
            have hl_a : (a.app ⟨b⟩).toFunctor.map (eqToHom (hx_src b x)) ≫
                (a.app ⟨b⟩).toFunctor.map (eqToHom (congrArg ((ofPresheafHom (yoneda.map pU)).app ⟨b⟩).toFunctor.obj
                  (show (⟨⟨(xS₁.app b x : b.unop ⟶ S)⟩⟩ : (schemeStack S).toSchPseudofunctor.obj ⟨b⟩) =
                    ⟨⟨(xS₁.app b y : b.unop ⟶ S)⟩⟩ from ULift.ext (Discrete.ext hw₁)))) ≫
                (a.app ⟨b⟩).toFunctor.map (eqToHom (hx_src b y).symm) =
                (a.app ⟨b⟩).toFunctor.map (eqToHom hcx_fst) := by
              erw [← Functor.map_comp, ← Functor.map_comp]
              congr 1
              exact hsub_cat _ _
            have hl_t : (t.app ⟨b⟩).toFunctor.map (eqToHom (hx_base b y)) ≫
                (t.app ⟨b⟩).toFunctor.map (eqToHom (hx_base b y).symm) = 𝟙 _ := by
              erw [← Functor.map_comp, eqToHom_trans, eqToHom_refl]
              exact CategoryTheory.Functor.map_id _ _
            have hr_a : (a.app ⟨b⟩).toFunctor.map (eqToHom (hx_src b x)) ≫
                (a.app ⟨b⟩).toFunctor.map (eqToHom (hx_src b x).symm) = 𝟙 _ := by
              erw [← Functor.map_comp, eqToHom_trans, eqToHom_refl]
              exact CategoryTheory.Functor.map_id _ _
            have hr_t : (t.app ⟨b⟩).toFunctor.map (eqToHom (hx_base b x)) ≫
                (t.app ⟨b⟩).toFunctor.map (eqToHom (congrArg ((ofPresheafHom (yoneda.map (pV ≫ s))).app ⟨b⟩).toFunctor.obj
                  (show (⟨⟨(xS₂.app b x : b.unop ⟶ S)⟩⟩ : (schemeStack S).toSchPseudofunctor.obj ⟨b⟩) =
                    ⟨⟨(xS₂.app b y : b.unop ⟶ S)⟩⟩ from ULift.ext (Discrete.ext hw₂)))) ≫
                (t.app ⟨b⟩).toFunctor.map (eqToHom (hx_base b y).symm) =
                (t.app ⟨b⟩).toFunctor.map (eqToHom hcx_snd) := by
              erw [← Functor.map_comp, ← Functor.map_comp]
              congr 1
              exact hsub_cat _ _
            calc (a.app ⟨b⟩).toFunctor.map (eqToHom hcx_fst) ≫ cy.iso.hom
                = ((a.app ⟨b⟩).toFunctor.map (eqToHom (hx_src b x)) ≫
                    (a.app ⟨b⟩).toFunctor.map (eqToHom (congrArg ((ofPresheafHom (yoneda.map pU)).app ⟨b⟩).toFunctor.obj
                      (show (⟨⟨(xS₁.app b x : b.unop ⟶ S)⟩⟩ : (schemeStack S).toSchPseudofunctor.obj ⟨b⟩) =
                        ⟨⟨(xS₁.app b y : b.unop ⟶ S)⟩⟩ from ULift.ext (Discrete.ext hw₁)))) ≫
                    (a.app ⟨b⟩).toFunctor.map (eqToHom (hx_src b y).symm)) ≫ cy.iso.hom ≫ 𝟙 _ := by
                  rw [hl_a, Category.comp_id]
              _ = (a.app ⟨b⟩).toFunctor.map (eqToHom (hx_src b x)) ≫
                    ((a.app ⟨b⟩).toFunctor.map (eqToHom (congrArg ((ofPresheafHom (yoneda.map pU)).app ⟨b⟩).toFunctor.obj
                      (show (⟨⟨(xS₁.app b x : b.unop ⟶ S)⟩⟩ : (schemeStack S).toSchPseudofunctor.obj ⟨b⟩) =
                        ⟨⟨(xS₁.app b y : b.unop ⟶ S)⟩⟩ from ULift.ext (Discrete.ext hw₁)))) ≫
                      ((a.app ⟨b⟩).toFunctor.map (eqToHom (hx_src b y).symm) ≫ cy.iso.hom ≫
                        (t.app ⟨b⟩).toFunctor.map (eqToHom (hx_base b y)))) ≫
                    (t.app ⟨b⟩).toFunctor.map (eqToHom (hx_base b y).symm) := by
                  rw [← hl_t]; simp only [Category.assoc]
              _ = (a.app ⟨b⟩).toFunctor.map (eqToHom (hx_src b x)) ≫
                    (((a.app ⟨b⟩).toFunctor.map (eqToHom (hx_src b x).symm) ≫ cx.iso.hom ≫
                      (t.app ⟨b⟩).toFunctor.map (eqToHom (hx_base b x))) ≫
                      (t.app ⟨b⟩).toFunctor.map (eqToHom (congrArg ((ofPresheafHom (yoneda.map (pV ≫ s))).app ⟨b⟩).toFunctor.obj
                        (show (⟨⟨(xS₂.app b x : b.unop ⟶ S)⟩⟩ : (schemeStack S).toSchPseudofunctor.obj ⟨b⟩) =
                          ⟨⟨(xS₂.app b y : b.unop ⟶ S)⟩⟩ from ULift.ext (Discrete.ext hw₂))))) ≫
                    (t.app ⟨b⟩).toFunctor.map (eqToHom (hx_base b y).symm) := h1
              _ = (𝟙 _ ≫ cx.iso.hom) ≫
                    ((t.app ⟨b⟩).toFunctor.map (eqToHom (hx_base b x)) ≫
                      (t.app ⟨b⟩).toFunctor.map (eqToHom (congrArg ((ofPresheafHom (yoneda.map (pV ≫ s))).app ⟨b⟩).toFunctor.obj
                        (show (⟨⟨(xS₂.app b x : b.unop ⟶ S)⟩⟩ : (schemeStack S).toSchPseudofunctor.obj ⟨b⟩) =
                          ⟨⟨(xS₂.app b y : b.unop ⟶ S)⟩⟩ from ULift.ext (Discrete.ext hw₂)))) ≫
                      (t.app ⟨b⟩).toFunctor.map (eqToHom (hx_base b y).symm)) := by
                  rw [← hr_a]; simp only [Category.assoc]
              _ = cx.iso.hom ≫ (t.app ⟨b⟩).toFunctor.map (eqToHom hcx_snd) := by
                  rw [Category.id_comp, hr_t] }
      have hr_eq : xR.app b x = xR.app b y :=
        Discrete.eq_of_hom ((R.equiv b).preimage hhom_c)
      have hq₁_eq : xQ₁.app b x = xQ₁.app b y := by
        apply yonedaEquiv.symm.injective
        apply pullback.hom_ext
        · apply yonedaEquiv.injective
          change q₁R.app b ((yonedaEquiv.symm (xQ₁.app b x)).app b (𝟙 b.unop)) =
            q₁R.app b ((yonedaEquiv.symm (xQ₁.app b y)).app b (𝟙 b.unop))
          rw [hyon, hyon]
          exact hr_eq
        · apply yonedaEquiv.injective
          change (q₁S.app b ((yonedaEquiv.symm (xQ₁.app b x)).app b (𝟙 b.unop)) : b.unop ⟶ S) =
            (q₁S.app b ((yonedaEquiv.symm (xQ₁.app b y)).app b (𝟙 b.unop)) : b.unop ⟶ S)
          rw [hyon, hyon]
          exact hw₁
      have hx_eq : (show (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} X_S).obj ⟨b⟩ from ⟨⟨x⟩⟩) =
          ⟨⟨y⟩⟩ := by
        apply ULift.ext
        apply Discrete.ext
        apply yonedaEquiv.symm.injective
        apply pullback.hom_ext
        · apply yonedaEquiv.injective
          change xQ₁.app b ((yonedaEquiv.symm x).app b (𝟙 b.unop)) =
            xQ₁.app b ((yonedaEquiv.symm y).app b (𝟙 b.unop))
          rw [hyon, hyon]
          exact hq₁_eq
        · apply yonedaEquiv.injective
          change (xS₂.app b ((yonedaEquiv.symm x).app b (𝟙 b.unop)) : b.unop ⟶ S) =
            (xS₂.app b ((yonedaEquiv.symm y).app b (𝟙 b.unop)) : b.unop ⟶ S)
          rw [hyon, hyon]
          exact hw₂
      refine ⟨eqToHom hx_eq, ?_⟩
      ext
      · cases ((equivF b).map (eqToHom hx_eq)).fst; cases f.fst; rfl
      · cases ((equivF b).map (eqToHom hx_eq)).snd; cases f.snd; rfl
    have : (equivF b).Faithful :=
      ⟨fun {x y} {f₁ f₂} _ => by cases f₁; cases f₂; rfl⟩
    have : (equivF b).EssSurj := by
      refine ⟨fun c => ?_⟩
      let w₁ : b.unop ⟶ S := c.fst.down.as
      let w₂ : b.unop ⟶ S := c.snd.down.as
      let cR : CategoricalPullback (a.app ⟨b⟩).toFunctor (t.app ⟨b⟩).toFunctor :=
        { fst := ⟨⟨w₁ ≫ pU⟩⟩
          snd := ⟨⟨w₂ ≫ (pV ≫ s)⟩⟩
          iso := c.iso }
      let r_obj := (R.equiv b).objPreimage cR
      let α : (R.equiv b).obj r_obj ≅ cR := (R.equiv b).objObjPreimageIso cR
      let r : R.space.obj b := r_obj.down.as
      have hsrc_r : (R.toSource.app b r : b.unop ⟶ U) = w₁ ≫ pU :=
        Discrete.eq_of_hom α.hom.fst
      have hbase_r : (R.toBase.app b r : b.unop ⟶ T) = w₂ ≫ (pV ≫ s) :=
        Discrete.eq_of_hom α.hom.snd
      let q₁_hom : yoneda.obj b.unop ⟶ Q₁ :=
        pullback.lift (yonedaEquiv.symm r) (yoneda.map w₁) (by
          apply yonedaEquiv.injective
          change (R.toSource.app b ((yonedaEquiv.symm r).app b (𝟙 b.unop)) : b.unop ⟶ U) =
            (𝟙 b.unop ≫ w₁) ≫ pU
          have hr0 : (yonedaEquiv.symm r).app b (𝟙 b.unop) = r := by simp [yonedaEquiv]
          rw [hr0, Category.id_comp]
          exact hsrc_r)
      let x_hom : yoneda.obj b.unop ⟶ X_S :=
        pullback.lift q₁_hom (yoneda.map w₂) (by
          apply yonedaEquiv.injective
          change (R.toBase.app b ((q₁_hom ≫ q₁R).app b (𝟙 b.unop)) : b.unop ⟶ T) =
            (𝟙 b.unop ≫ w₂) ≫ (pV ≫ s)
          have hq1 : (q₁_hom ≫ q₁R).app b (𝟙 b.unop) = r := by
            rw [pullback.lift_fst]
            simp [yonedaEquiv]
          rw [hq1, Category.id_comp]
          exact hbase_r)
      let x : X_S.obj b := x_hom.app b (𝟙 b.unop)
      have hxR : xR.app b x = r := by
        change (x_hom ≫ xQ₁ ≫ q₁R).app b (𝟙 b.unop) = r
        rw [pullback.lift_fst_assoc, pullback.lift_fst]
        simp [yonedaEquiv]
      have hxS₁ : (xS₁.app b x : b.unop ⟶ S) = w₁ := by
        change (x_hom ≫ xQ₁ ≫ q₁S).app b (𝟙 b.unop) = w₁
        rw [pullback.lift_fst_assoc, pullback.lift_snd]
        exact Category.id_comp w₁
      have hxS₂ : (xS₂.app b x : b.unop ⟶ S) = w₂ := by
        change (x_hom ≫ xS₂).app b (𝟙 b.unop) = w₂
        rw [pullback.lift_snd]
        exact Category.id_comp w₂
      refine ⟨⟨⟨x⟩⟩, ⟨?_⟩⟩
      refine CategoricalPullback.mkIso (eqToIso (ULift.ext (Discrete.ext hxS₁)))
        (eqToIso (ULift.ext (Discrete.ext hxS₂))) ?_
      have hαw := α.hom.w
      have hr_obj : (show (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} R.space).obj ⟨b⟩ from
          ⟨⟨xR.app b x⟩⟩) = r_obj := ULift.ext (Discrete.ext hxR)
      have heq_iso : ((R.equiv b).obj ⟨⟨xR.app b x⟩⟩).iso.hom =
          (a.app ⟨b⟩).toFunctor.map (eqToHom (congrArg (fun z => ((R.equiv b).obj z).fst) hr_obj)) ≫
            ((R.equiv b).obj r_obj).iso.hom ≫
            (t.app ⟨b⟩).toFunctor.map (eqToHom (congrArg (fun z => ((R.equiv b).obj z).snd) hr_obj.symm)) := by
        have : ∀ {z₁ z₂ : (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} R.space).obj ⟨b⟩}
            (hz : z₁ = z₂),
            ((R.equiv b).obj z₁).iso.hom =
              (a.app ⟨b⟩).toFunctor.map (eqToHom (congrArg (fun z => ((R.equiv b).obj z).fst) hz)) ≫
                ((R.equiv b).obj z₂).iso.hom ≫
                (t.app ⟨b⟩).toFunctor.map (eqToHom (congrArg (fun z => ((R.equiv b).obj z).snd) hz.symm)) := by
          rintro z₁ _ rfl; simp
        exact this hr_obj
      have hfa : (a.app ⟨b⟩).toFunctor.map (eqToHom (hx_src b x).symm) ≫
          (a.app ⟨b⟩).toFunctor.map (eqToHom (congrArg (fun z => ((R.equiv b).obj z).fst) hr_obj)) ≫
          (a.app ⟨b⟩).toFunctor.map α.hom.fst =
          (aS.app ⟨b⟩).toFunctor.map (eqToHom (show (⟨⟨(xS₁.app b x : b.unop ⟶ S)⟩⟩ :
            (schemeStack S).toSchPseudofunctor.obj ⟨b⟩) = ⟨⟨w₁⟩⟩ from ULift.ext (Discrete.ext hxS₁))) := by
        have hαfst : α.hom.fst = eqToHom (show ((R.equiv b).obj r_obj).fst = ⟨⟨w₁ ≫ pU⟩⟩ from
            ULift.ext (Discrete.ext hsrc_r)) := by
          cases α.hom.fst; rfl
        rw [hαfst]
        erw [haS_map_eq, ← Functor.map_comp, ← Functor.map_comp]
        congr 1
        exact hsub_cat _ _
      have hft : (t.app ⟨b⟩).toFunctor.map (eqToHom (congrArg (fun z => ((R.equiv b).obj z).snd) hr_obj.symm)) ≫
          (t.app ⟨b⟩).toFunctor.map (eqToHom (hx_base b x)) ≫
          (bS.app ⟨b⟩).toFunctor.map (eqToHom (show (⟨⟨(xS₂.app b x : b.unop ⟶ S)⟩⟩ :
            (schemeStack S).toSchPseudofunctor.obj ⟨b⟩) = ⟨⟨w₂⟩⟩ from ULift.ext (Discrete.ext hxS₂))) =
          (t.app ⟨b⟩).toFunctor.map α.hom.snd := by
        have hαsnd : α.hom.snd = eqToHom (show ((R.equiv b).obj r_obj).snd = ⟨⟨w₂ ≫ (pV ≫ s)⟩⟩ from
            ULift.ext (Discrete.ext hbase_r)) := by
          cases α.hom.snd; rfl
        rw [hαsnd]
        erw [hbS_map_eq, ← Functor.map_comp, ← Functor.map_comp]
        congr 1
        exact hsub_cat _ _
      have hmid : ((a.app ⟨b⟩).toFunctor.map (eqToHom (hx_src b x).symm) ≫
          (a.app ⟨b⟩).toFunctor.map (eqToHom (congrArg (fun z => ((R.equiv b).obj z).fst) hr_obj)) ≫
          ((R.equiv b).obj r_obj).iso.hom ≫
          (t.app ⟨b⟩).toFunctor.map (eqToHom (congrArg (fun z => ((R.equiv b).obj z).snd) hr_obj.symm)) ≫
          (t.app ⟨b⟩).toFunctor.map (eqToHom (hx_base b x))) ≫
          (bS.app ⟨b⟩).toFunctor.map (eqToHom (show (⟨⟨(xS₂.app b x : b.unop ⟶ S)⟩⟩ :
            (schemeStack S).toSchPseudofunctor.obj ⟨b⟩) = ⟨⟨w₂⟩⟩ from ULift.ext (Discrete.ext hxS₂))) =
          (aS.app ⟨b⟩).toFunctor.map (eqToHom (show (⟨⟨(xS₁.app b x : b.unop ⟶ S)⟩⟩ :
            (schemeStack S).toSchPseudofunctor.obj ⟨b⟩) = ⟨⟨w₁⟩⟩ from ULift.ext (Discrete.ext hxS₁))) ≫ c.iso.hom := by
        have hstep1 :
            ((a.app ⟨b⟩).toFunctor.map (eqToHom (hx_src b x).symm) ≫
              (a.app ⟨b⟩).toFunctor.map (eqToHom (congrArg (fun z => ((R.equiv b).obj z).fst) hr_obj)) ≫
              ((R.equiv b).obj r_obj).iso.hom ≫
              (t.app ⟨b⟩).toFunctor.map (eqToHom (congrArg (fun z => ((R.equiv b).obj z).snd) hr_obj.symm)) ≫
              (t.app ⟨b⟩).toFunctor.map (eqToHom (hx_base b x))) ≫
              (bS.app ⟨b⟩).toFunctor.map (eqToHom (show (⟨⟨(xS₂.app b x : b.unop ⟶ S)⟩⟩ :
                (schemeStack S).toSchPseudofunctor.obj ⟨b⟩) = ⟨⟨w₂⟩⟩ from ULift.ext (Discrete.ext hxS₂))) =
            (a.app ⟨b⟩).toFunctor.map (eqToHom (hx_src b x).symm) ≫
              (a.app ⟨b⟩).toFunctor.map (eqToHom (congrArg (fun z => ((R.equiv b).obj z).fst) hr_obj)) ≫
              (((R.equiv b).obj r_obj).iso.hom ≫ (t.app ⟨b⟩).toFunctor.map α.hom.snd) := by
          erw [Category.assoc, Category.assoc, Category.assoc, Category.assoc, hft]
          rfl
        rw [hstep1, ← hαw]
        simp only [← Category.assoc, hfa]
        rfl
      symm
      change ((a.app ⟨b⟩).toFunctor.map (eqToHom (hx_src b x).symm) ≫
          ((R.equiv b).obj ⟨⟨xR.app b x⟩⟩).iso.hom ≫
          (t.app ⟨b⟩).toFunctor.map (eqToHom (hx_base b x))) ≫
          (bS.app ⟨b⟩).toFunctor.map (eqToHom (show (⟨⟨(xS₂.app b x : b.unop ⟶ S)⟩⟩ :
            (schemeStack S).toSchPseudofunctor.obj ⟨b⟩) = ⟨⟨w₂⟩⟩ from ULift.ext (Discrete.ext hxS₂))) =
        (aS.app ⟨b⟩).toFunctor.map (eqToHom (show (⟨⟨(xS₁.app b x : b.unop ⟶ S)⟩⟩ :
          (schemeStack S).toSchPseudofunctor.obj ⟨b⟩) = ⟨⟨w₁⟩⟩ from ULift.ext (Discrete.ext hxS₁))) ≫ c.iso.hom
      rw [heq_iso]
      simpa only [Category.assoc] using hmid
    exact ⟨inferInstance, inferInstance, inferInstance⟩
  let R_S : SpaceRep aS bS :=
    { space := X_S
      isAlgebraicSpace := hX_S
      equiv := equivF
      isEquivalence := hequiv_isEquiv
      naturality := fun {b b'} u => NatIso.ofComponents (fun x =>
        let r := xR.app b x.down.as
        let η := (R.naturality u).app ⟨⟨r⟩⟩
        let e_src : (show (schemeStack S).toSchPseudofunctor.obj ⟨b'⟩ from
            ⟨⟨(xS₁.app b' (X_S.map u x.down.as) : b'.unop ⟶ S)⟩⟩) =
            ⟨⟨u.unop ≫ (xS₁.app b x.down.as : b.unop ⟶ S)⟩⟩ :=
          ULift.ext (Discrete.ext (ConcreteCategory.congr_hom (xS₁.naturality u) x.down.as))
        let e_base : (show (schemeStack S).toSchPseudofunctor.obj ⟨b'⟩ from
            ⟨⟨(xS₂.app b' (X_S.map u x.down.as) : b'.unop ⟶ S)⟩⟩) =
            ⟨⟨u.unop ≫ (xS₂.app b x.down.as : b.unop ⟶ S)⟩⟩ :=
          ULift.ext (Discrete.ext (ConcreteCategory.congr_hom (xS₂.naturality u) x.down.as))
        CategoricalPullback.mkIso (eqToIso e_src) (eqToIso e_base) (by
          have hr_nat : xR.app b' (X_S.map u x.down.as) = R.space.map u r :=
            ConcreteCategory.congr_hom (xR.naturality u) x.down.as
          have hηw := η.hom.w
          have h2a := twoFibreProduct_map_obj_iso_hom.{u, u + 1, u, u + 1} aS bS u (equivObj b x.down.as)
          have h2r := twoFibreProduct_map_obj_iso_hom.{u, u + 1, u, u + 1} a t u ((R.equiv b).obj ⟨⟨r⟩⟩)
          symm
          change (((equivF b').obj ⟨⟨X_S.map u x.down.as⟩⟩).iso.hom) ≫
            (bS.app ⟨b'⟩).toFunctor.map (eqToHom e_base) =
            (aS.app ⟨b'⟩).toFunctor.map (eqToHom e_src) ≫
            (((TauCeti.Stack.twoFiberProduct.{u + 1, u} aS bS).map u.toLoc).toFunctor.obj (equivObj b x.down.as)).iso.hom
          rw [h2a]
          have hηw' : ((R.equiv b').obj ⟨⟨R.space.map u r⟩⟩).iso.hom ≫
              (t.app ⟨b'⟩).toFunctor.map η.hom.snd =
              (a.app ⟨b'⟩).toFunctor.map η.hom.fst ≫
                (((TauCeti.Stack.twoFiberProduct.{u + 1, u} a t).map u.toLoc).toFunctor.obj ((R.equiv b).obj ⟨⟨r⟩⟩)).iso.hom :=
            hηw.symm
          rw [h2r] at hηw'
          have haS_nat : ∀ (w : b.unop ⟶ S),
              (aS.naturality u.toLoc).hom.toNatTrans.app (show (schemeStack S).toSchPseudofunctor.obj ⟨b⟩ from ⟨⟨w⟩⟩) =
              (a.app ⟨b'⟩).toFunctor.map (eqToHom (show ((ofPresheafHom (yoneda.map pU)).app ⟨b'⟩).toFunctor.obj
                  (((schemeStack S).toSchPseudofunctor.map u.toLoc).toFunctor.obj ⟨⟨w⟩⟩) =
                  ((schemeStack U).toSchPseudofunctor.map u.toLoc).toFunctor.obj ⟨⟨w ≫ pU⟩⟩ from
                  ULift.ext (Discrete.ext (Category.assoc u.unop w pU)))) ≫
                (a.naturality u.toLoc).hom.toNatTrans.app ⟨⟨w ≫ pU⟩⟩ := by
            intro w
            change (𝟙 _ ≫ (a.app ⟨b'⟩).toFunctor.map
                (((ofPresheafHom (yoneda.map pU)).naturality u.toLoc).hom.toNatTrans.app ⟨⟨w⟩⟩) ≫
                𝟙 _ ≫ (a.naturality u.toLoc).hom.toNatTrans.app ⟨⟨w ≫ pU⟩⟩ ≫ 𝟙 _) = _
            simp only [Category.id_comp]
            congr 1
            exact Category.comp_id _
          have hbS_nat_inv : ∀ (w : b.unop ⟶ S),
              (bS.naturality u.toLoc).inv.toNatTrans.app (show (schemeStack S).toSchPseudofunctor.obj ⟨b⟩ from ⟨⟨w⟩⟩) =
              (t.naturality u.toLoc).inv.toNatTrans.app ⟨⟨w ≫ (pV ≫ s)⟩⟩ ≫
                (t.app ⟨b'⟩).toFunctor.map (eqToHom (show ((schemeStack T).toSchPseudofunctor.map u.toLoc).toFunctor.obj
                    ⟨⟨w ≫ (pV ≫ s)⟩⟩ =
                    ((ofPresheafHom (yoneda.map (pV ≫ s))).app ⟨b'⟩).toFunctor.obj
                      (((schemeStack S).toSchPseudofunctor.map u.toLoc).toFunctor.obj ⟨⟨w⟩⟩) from
                    ULift.ext (Discrete.ext (Category.assoc u.unop w (pV ≫ s)).symm))) := by
            intro w
            change ((((𝟙 _ ≫ (t.naturality u.toLoc).inv.toNatTrans.app ⟨⟨w ≫ (pV ≫ s)⟩⟩) ≫ 𝟙 _) ≫
                (t.app ⟨b'⟩).toFunctor.map
                  (((ofPresheafHom (yoneda.map (pV ≫ s))).naturality u.toLoc).inv.toNatTrans.app ⟨⟨w⟩⟩)) ≫ 𝟙 _) = _
            simp only [Category.id_comp, Category.comp_id]
            congr 2
          have heq_r : ((R.equiv b').obj ⟨⟨xR.app b' (X_S.map u x.down.as)⟩⟩).iso.hom =
              (a.app ⟨b'⟩).toFunctor.map (eqToHom (by rw [hr_nat])) ≫
                ((R.equiv b').obj ⟨⟨R.space.map u r⟩⟩).iso.hom ≫
                (t.app ⟨b'⟩).toFunctor.map (eqToHom (by rw [hr_nat])) := by
            have : ∀ {z₁ z₂ : (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} R.space).obj ⟨b'⟩}
                (hz : z₁ = z₂),
                ((R.equiv b').obj z₁).iso.hom =
                  (a.app ⟨b'⟩).toFunctor.map (eqToHom (congrArg (fun z => ((R.equiv b').obj z).fst) hz)) ≫
                    ((R.equiv b').obj z₂).iso.hom ≫
                    (t.app ⟨b'⟩).toFunctor.map (eqToHom (congrArg (fun z => ((R.equiv b').obj z).snd) hz.symm)) := by
              rintro z₁ _ rfl; simp
            exact this (ULift.ext (Discrete.ext hr_nat))
          dsimp only [equivF, equivObj]
          erw [haS_nat, hbS_nat_inv]
          erw [Iso.trans_hom, Iso.trans_hom, Iso.trans_hom, Iso.trans_hom,
            Functor.mapIso_hom, Functor.mapIso_hom, Functor.mapIso_hom, Functor.mapIso_hom,
            eqToIso.hom, eqToIso.hom, eqToIso.hom, eqToIso.hom, heq_r]
          -- Naturality of `a.naturality` and `t.naturality` on the `eqToHom`s!
          have ha_nat_eq := (a.naturality u.toLoc).hom.toNatTrans.naturality (eqToHom (hx_src b x.down.as).symm)
          have ht_nat_eq := (t.naturality u.toLoc).inv.toNatTrans.naturality (eqToHom (hx_base b x.down.as))
          erw [haS_map_eq e_src, hbS_map_eq e_base]
          have h_map_comp_Y : (Y.X.toSchPseudofunctor.map u.toLoc).toFunctor.map
              ((a.app ⟨b⟩).toFunctor.map (eqToHom (hx_src b x.down.as).symm) ≫
                ((R.equiv b).obj ⟨⟨xR.app b x.down.as⟩⟩).iso.hom ≫
                (t.app ⟨b⟩).toFunctor.map (eqToHom (hx_base b x.down.as))) =
              (Y.X.toSchPseudofunctor.map u.toLoc).toFunctor.map ((a.app ⟨b⟩).toFunctor.map (eqToHom (hx_src b x.down.as).symm)) ≫
              (Y.X.toSchPseudofunctor.map u.toLoc).toFunctor.map ((R.equiv b).obj ⟨⟨xR.app b x.down.as⟩⟩).iso.hom ≫
              (Y.X.toSchPseudofunctor.map u.toLoc).toFunctor.map ((t.app ⟨b⟩).toFunctor.map (eqToHom (hx_base b x.down.as))) := by
            simp only [Functor.map_comp]
          erw [h_map_comp_Y]
          have h_t_comb : (t.app ⟨b'⟩).toFunctor.map (eqToHom (by rw [hr_nat]; rfl)) ≫
              (t.app ⟨b'⟩).toFunctor.map (eqToHom (hx_base b' (X_S.map u x.down.as))) ≫
              (t.app ⟨b'⟩).toFunctor.map (eqToHom (congrArg ((ofPresheafHom (yoneda.map (pV ≫ s))).app ⟨b'⟩).toFunctor.obj e_base)) =
              (t.app ⟨b'⟩).toFunctor.map η.hom.snd ≫
                (t.app ⟨b'⟩).toFunctor.map (((schemeStack T).toSchPseudofunctor.map u.toLoc).toFunctor.map (eqToHom (hx_base b x.down.as))) ≫
                (t.app ⟨b'⟩).toFunctor.map (eqToHom (show ((schemeStack T).toSchPseudofunctor.map u.toLoc).toFunctor.obj
                    ⟨⟨(xS₂.app b x.down.as : b.unop ⟶ S) ≫ (pV ≫ s)⟩⟩ =
                    ((ofPresheafHom (yoneda.map (pV ≫ s))).app ⟨b'⟩).toFunctor.obj
                      (((schemeStack S).toSchPseudofunctor.map u.toLoc).toFunctor.obj ⟨⟨(xS₂.app b x.down.as : b.unop ⟶ S)⟩⟩) from
                    ULift.ext (Discrete.ext (Category.assoc u.unop _ (pV ≫ s)).symm))) :=
            hmap3_eq (t.app ⟨b'⟩).toFunctor _ _ _ _ _ _
          have h_a_comb : (a.app ⟨b'⟩).toFunctor.map (eqToHom (hx_src b' (X_S.map u x.down.as)).symm) ≫
              (a.app ⟨b'⟩).toFunctor.map (eqToHom (by rw [hr_nat]; rfl)) ≫
              (a.app ⟨b'⟩).toFunctor.map η.hom.fst =
              (a.app ⟨b'⟩).toFunctor.map (eqToHom (congrArg ((ofPresheafHom (yoneda.map pU)).app ⟨b'⟩).toFunctor.obj e_src)) ≫
                (a.app ⟨b'⟩).toFunctor.map (eqToHom (show ((ofPresheafHom (yoneda.map pU)).app ⟨b'⟩).toFunctor.obj
                    (((schemeStack S).toSchPseudofunctor.map u.toLoc).toFunctor.obj ⟨⟨(xS₁.app b x.down.as : b.unop ⟶ S)⟩⟩) =
                    ((schemeStack U).toSchPseudofunctor.map u.toLoc).toFunctor.obj ⟨⟨(xS₁.app b x.down.as : b.unop ⟶ S) ≫ pU⟩⟩ from
                    ULift.ext (Discrete.ext (Category.assoc u.unop _ pU)))) ≫
                (a.app ⟨b'⟩).toFunctor.map (((schemeStack U).toSchPseudofunctor.map u.toLoc).toFunctor.map (eqToHom (hx_src b x.down.as).symm)) :=
            hmap3_eq (a.app ⟨b'⟩).toFunctor _ _ _ _ _ _
          erw [Category.assoc, Category.assoc, Category.assoc, Category.assoc, h_t_comb]
          have hchain : ∀ {C : Type (u + 1)} [Category.{u} C]
              {o0 o1 o2 o3 o4 o5 o6 o7 o8 o9 o10 o11 o12 o13 : C}
              (a₁ : o0 ⟶ o1) (a₂ : o1 ⟶ o2) (R_iso : o2 ⟶ o3) (t_η : o3 ⟶ o4) (t_u : o4 ⟶ o5) (t_assoc : o5 ⟶ o6)
              (a_η : o2 ⟶ o7) (a_nat' : o7 ⟶ o8) (Y_R : o8 ⟶ o9) (t_nat' : o9 ⟶ o4)
              (a_esrc : o0 ⟶ o10) (a_assoc : o10 ⟶ o11) (a_u : o11 ⟶ o7)
              (a_nat : o11 ⟶ o12) (Y_a : o12 ⟶ o8) (Y_t : o9 ⟶ o13) (t_nat : o13 ⟶ o5),
              R_iso ≫ t_η = a_η ≫ a_nat' ≫ Y_R ≫ t_nat' →
              a₁ ≫ a₂ ≫ a_η = a_esrc ≫ a_assoc ≫ a_u →
              a_u ≫ a_nat' = a_nat ≫ Y_a →
              Y_t ≫ t_nat = t_nat' ≫ t_u →
              a₁ ≫ a₂ ≫ R_iso ≫ t_η ≫ t_u ≫ t_assoc =
                a_esrc ≫ (a_assoc ≫ a_nat) ≫ (Y_a ≫ Y_R ≫ Y_t) ≫ t_nat ≫ t_assoc := by
            intro C _ o0 o1 o2 o3 o4 o5 o6 o7 o8 o9 o10 o11 o12 o13
              a₁ a₂ R_iso t_η t_u t_assoc a_η a_nat' Y_R t_nat' a_esrc a_assoc a_u a_nat Y_a Y_t t_nat
              h1 h2 h3 h4
            calc a₁ ≫ a₂ ≫ R_iso ≫ t_η ≫ t_u ≫ t_assoc
                = a₁ ≫ a₂ ≫ (R_iso ≫ t_η) ≫ t_u ≫ t_assoc := by simp only [Category.assoc]
              _ = a₁ ≫ a₂ ≫ (a_η ≫ a_nat' ≫ Y_R ≫ t_nat') ≫ t_u ≫ t_assoc := by rw [h1]
              _ = (a₁ ≫ a₂ ≫ a_η) ≫ a_nat' ≫ Y_R ≫ (t_nat' ≫ t_u) ≫ t_assoc := by simp only [Category.assoc]
              _ = (a_esrc ≫ a_assoc ≫ a_u) ≫ a_nat' ≫ Y_R ≫ (Y_t ≫ t_nat) ≫ t_assoc := by rw [h2, ← h4]
              _ = a_esrc ≫ a_assoc ≫ (a_u ≫ a_nat') ≫ Y_R ≫ Y_t ≫ t_nat ≫ t_assoc := by simp only [Category.assoc]
              _ = a_esrc ≫ a_assoc ≫ (a_nat ≫ Y_a) ≫ Y_R ≫ Y_t ≫ t_nat ≫ t_assoc := by rw [h3]
              _ = a_esrc ≫ (a_assoc ≫ a_nat) ≫ (Y_a ≫ Y_R ≫ Y_t) ≫ t_nat ≫ t_assoc := by simp only [Category.assoc]
          exact hchain _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hηw' h_a_comb ha_nat_eq ht_nat_eq)) (fun {x y} f => by
            rcases x with ⟨⟨x⟩⟩
            rcases y with ⟨⟨y⟩⟩
            rcases f with ⟨f⟩
            cases f
            have hsub : ∀ {A B : (schemeStack S).toSchPseudofunctor.obj ⟨b'⟩} (m₁ m₂ : A ⟶ B), m₁ = m₂ := by
              intro A B m₁ m₂; cases m₁; cases m₂; rfl
            ext
            · exact hsub _ _
            · exact hsub _ _) }
  -- Apply `hdiag` to `R_S` to get `CompactSpace (Points R_S.isomSpace)`.
  have hqc_S : IsQuasiCompactHom R_S.isomToBase := hdiag S aS bS hstr_eq R_S
  have hIsom_comp : CompactSpace (Points R_S.isomSpace) :=
    compactSpace_points_of_isQuasiCompactHom R_S.isomToBase hqc_S
  -- Map `R_S.isomSpace ⟶ pullback R.toBase (yoneda.map s)` and prove it is surjective on sections.
  let P : SchemePresheaf.{u} := pullback R.toBase (yoneda.map s)
  have htoSource : R_S.toSource = xS₁ := by
    ext b x; rfl
  have htoBase : R_S.toBase = xS₂ := by
    ext b x; rfl
  have heq_S : equalizer.ι R_S.toSource R_S.toBase ≫ xS₁ =
      equalizer.ι R_S.toSource R_S.toBase ≫ xS₂ := by
    rw [← htoSource, ← htoBase]
    exact equalizer.condition R_S.toSource R_S.toBase
  let φ : R_S.isomSpace ⟶ P :=
    pullback.lift (equalizer.ι R_S.toSource R_S.toBase ≫ xR)
      (equalizer.ι R_S.toSource R_S.toBase ≫ xS₂ ≫ yoneda.map pV) (by
        change (equalizer.ι R_S.toSource R_S.toBase ≫ xQ₁ ≫ q₁R) ≫ R.toBase =
          (equalizer.ι R_S.toSource R_S.toBase ≫ xS₂ ≫ yoneda.map pV) ≫ yoneda.map s
        rw [Category.assoc, Category.assoc, Category.assoc, Category.assoc, ← Functor.map_comp]
        exact whisker_eq (equalizer.ι R_S.toSource R_S.toBase)
          (pullback.condition (f := q₁R ≫ R.toBase) (g := yoneda.map (pV ≫ s))))
  have hφ_surj : Function.Surjective (Points.map φ) := by
    intro pt
    obtain ⟨⟨K, hK, p_pt⟩, rfl⟩ := Points.exists_rep pt
    let r : R.space.obj (op K) := (pullback.fst R.toBase (yoneda.map s)).app (op K) p_pt
    let v : K ⟶ V := (pullback.snd R.toBase (yoneda.map s)).app (op K) p_pt
    have hrv : (R.toBase.app (op K) r : K ⟶ T) = v ≫ s :=
      ConcreteCategory.congr_hom
        (NatTrans.congr_app (pullback.condition (f := R.toBase) (g := yoneda.map s)) (op K)) p_pt
    let u : K ⟶ U := R.toSource.app (op K) r
    have huv : u ≫ strU = v ≫ strV := by
      let c := (R.equiv (op K)).obj ⟨⟨r⟩⟩
      have h1 := hstr_app a u
      have h2 := hstr_app t (v ≫ s)
      have hc_fst : c.fst = ⟨⟨u⟩⟩ := rfl
      have hc_snd : c.snd = ⟨⟨v ≫ s⟩⟩ := ULift.ext (Discrete.ext hrv)
      have he : (a.app ⟨op K⟩).toFunctor.obj ⟨⟨u⟩⟩ ≅ (t.app ⟨op K⟩).toFunctor.obj ⟨⟨v ≫ s⟩⟩ :=
        (a.app ⟨op K⟩).toFunctor.mapIso (eqToIso hc_fst.symm) ≪≫ c.iso ≪≫
          (t.app ⟨op K⟩).toFunctor.mapIso (eqToIso hc_snd)
      calc u ≫ strU
          = Y.str ((a.app ⟨op K⟩).toFunctor.obj ⟨⟨u⟩⟩) := h1.symm
        _ = Y.str ((t.app ⟨op K⟩).toFunctor.obj ⟨⟨v ≫ s⟩⟩) := hstr_iso he
        _ = (v ≫ s) ≫ strT := h2
        _ = v ≫ strV := Category.assoc v s strT
    let w : K ⟶ S := pullback.lift u v huv
    have hwU : w ≫ pU = u := pullback.lift_fst u v huv
    have hwV : w ≫ pV = v := pullback.lift_snd u v huv
    let q₁_hom : yoneda.obj K ⟶ Q₁ :=
      pullback.lift (yonedaEquiv.symm r) (yoneda.map w) (by
        apply yonedaEquiv.injective
        change (R.toSource.app (op K) ((yonedaEquiv.symm r).app (op K) (𝟙 K)) : K ⟶ U) =
          (𝟙 K ≫ w) ≫ pU
        have hr0 : (yonedaEquiv.symm r).app (op K) (𝟙 K) = r := by simp [yonedaEquiv]
        rw [hr0, Category.id_comp, hwU])
    let x_hom : yoneda.obj K ⟶ X_S :=
      pullback.lift q₁_hom (yoneda.map w) (by
        apply yonedaEquiv.injective
        change (R.toBase.app (op K) ((q₁_hom ≫ q₁R).app (op K) (𝟙 K)) : K ⟶ T) =
          (𝟙 K ≫ w) ≫ (pV ≫ s)
        have hq1 : (q₁_hom ≫ q₁R).app (op K) (𝟙 K) = r := by
          rw [pullback.lift_fst]
          simp [yonedaEquiv]
        rw [hq1, Category.id_comp, ← Category.assoc, hwV]
        exact hrv)
    let eq_hom : yoneda.obj K ⟶ R_S.isomSpace :=
      equalizer.lift x_hom (by
        rw [htoSource, htoBase]
        simp [x_hom, xS₁, xS₂, xQ₁, q₁_hom, q₁S])
    let z : R_S.isomSpace.obj (op K) := eq_hom.app (op K) (𝟙 K)
    refine ⟨Points.mk ⟨K, hK, z⟩, ?_⟩
    rw [Points.map_mk]
    congr 1
    refine congrArg (FieldPoint.mk K hK) ?_
    have hhom_eq : eq_hom ≫ φ = yonedaEquiv.symm p_pt := by
      apply pullback.hom_ext
      · apply yonedaEquiv.injective
        change ((eq_hom ≫ φ) ≫ pullback.fst R.toBase (yoneda.map s)).app (op K) (𝟙 K) =
          (pullback.fst R.toBase (yoneda.map s)).app (op K) ((yonedaEquiv.symm p_pt).app (op K) (𝟙 K))
        rw [hyon]
        change (eq_hom ≫ φ ≫ pullback.fst R.toBase (yoneda.map s)).app (op K) (𝟙 K) = r
        dsimp only [φ]
        rw [pullback.lift_fst]
        change (eq_hom ≫ equalizer.ι R_S.toSource R_S.toBase ≫ xQ₁ ≫ q₁R).app (op K) (𝟙 K) = r
        dsimp only [SpaceRep.isomSpace, eq_hom]
        rw [equalizer.lift_ι_assoc, pullback.lift_fst_assoc, pullback.lift_fst]
        exact hyon r
      · apply yonedaEquiv.injective
        change ((eq_hom ≫ φ) ≫ pullback.snd R.toBase (yoneda.map s)).app (op K) (𝟙 K) =
          (pullback.snd R.toBase (yoneda.map s)).app (op K) ((yonedaEquiv.symm p_pt).app (op K) (𝟙 K))
        rw [hyon]
        change (eq_hom ≫ φ ≫ pullback.snd R.toBase (yoneda.map s)).app (op K) (𝟙 K) = v
        dsimp only [φ]
        rw [pullback.lift_snd]
        change (eq_hom ≫ equalizer.ι R_S.toSource R_S.toBase ≫ xS₂ ≫ yoneda.map pV).app (op K) (𝟙 K) = v
        dsimp only [SpaceRep.isomSpace, eq_hom]
        rw [equalizer.lift_ι_assoc, pullback.lift_snd_assoc]
        change (𝟙 K ≫ w) ≫ pV = v
        rw [Category.id_comp, hwV]
    have hpt_eq := congrArg (fun ψ => ψ.app (op K) (𝟙 K)) hhom_eq
    rw [hyon] at hpt_eq
    exact hpt_eq
  have hφ_cont : Continuous (Points.map φ) := by
    refine continuous_iSup_dom.2 fun K => continuous_iSup_dom.2 fun u => ?_
    rw [continuous_coinduced_dom]
    have hfun : (Points.map φ ∘ fun y : K => Points.map u (schemePoint K y)) =
        fun y : K => Points.map (u ≫ φ) (schemePoint K y) :=
      funext fun y => by
        change Points.map φ (Points.map u (schemePoint K y)) = Points.map (u ≫ φ) (schemePoint K y)
        simp only [schemePoint, Points.map_mk]
        rfl
    rw [hfun]
    exact continuous_iSup_rng (i := K)
      (continuous_iSup_rng (i := u ≫ φ) continuous_coinduced_rng)
  have hrange : Set.range (Points.map φ) = Set.univ := hφ_surj.range_eq
  exact ⟨hrange ▸ isCompact_range hφ_cont⟩

end HodgeAtoms.Stack
