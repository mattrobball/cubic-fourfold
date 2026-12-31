module

public meta import HodgeAtoms.Blueprint.Attr

public import HodgeAtoms.Nodes.Concepts.mixed_associated_bundle_quotient_chart
public import HodgeAtoms.Nodes.«def».chow.scheme_action_equivariant_chow_stack.api
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackFiniteLocallyFree_trans
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.linearized_coherent_sheaf
public import TauCeti.AlgebraicGeometry.VectorBundle.Rank

public section

open CategoryTheory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open scoped MonObj Bicategory Pseudofunctor.StrongTrans MonoidalCategory
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open HodgeAtoms.Stack

namespace HodgeAtoms

attribute [local instance] instModObjOverSchemeSpecOfMkId_hodgeAtoms
attribute [local irreducible] stackActionQuotientSlicePresentation
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

/-- A Cartesian line has the given linearization on torsor charts when its
chart identifications commute with base change and recover the linearization
under every change of section. -/
@[blueprint "contact_torsor_line"]
def ContactTorsorLine {Q : StackInGroupoids.{0}}
    {S₀ : Scheme.{0}} (G : Grp (Over S₀)) (X : Over S₀) [act : ModObj G.X X]
    (L : InvertibleSheaf X.left)
    (lin : @CoherentLinearizationGeneral S₀ G.X inferInstance X.left X.hom act L.obj)
    (R : Q.toSchPseudofunctor.CoGrothendieck ⥤
      (quotientSlice G.X (Over.mk (𝟙 S₀))).CoGrothendieck)
    (χ : R ⋙ totalProj _ ≅ Pseudofunctor.CoGrothendieck.forget Q.toSchPseudofunctor) (ev : ∀ x : Q.toSchPseudofunctor.CoGrothendieck,
      {s : (R.obj x).base ⟶ ((torsorTotalSpace G).obj (R.obj x)).X //
        s ≫ (torsorTotalProjection G).app (R.obj x) = 𝟙 _} → ((R.obj x).base ⟶ X))
    (B : StackFiniteLocallyFreeModule Q) : Prop :=
    letI : ModObj G.X (Over.mk X.hom) := act
    let E := torsorTotalSpace G ⋙ Mod.forget (D := Over S₀) G.X
    let Sec := fun x : Q.toSchPseudofunctor.CoGrothendieck =>
      {s : (R.obj x).base ⟶ ((torsorTotalSpace G).obj (R.obj x)).X //
        s ≫ (torsorTotalProjection G).app (R.obj x) = 𝟙 _}
    let f := fun x (s : Sec x) => χ.inv.app x ≫ (ev x s).left
      ∃ e : ∀ x (s : Sec x), (B.pullback x).obj ≅ (Scheme.Modules.pullback (f x s)).obj L.obj,
        (∀ {x y : Q.toSchPseudofunctor.CoGrothendieck} (k : x ⟶ y) (s : Sec x) (t : Sec y),
          s.val ≫ E.map (R.map k) = (R.map k).base ≫ t.val →
          ∃ h : k.base ≫ f y t = f x s,
            (stackFiniteLocallyFree_trans B k).hom.hom ≫ (e x s).hom =
              eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj k.base (B.pullback y)) ≫
              (Scheme.Modules.pullback k.base).map (e y t).hom ≫
              (Scheme.Modules.pullbackComp k.base (f y t)).hom.app L.obj ≫
              (Scheme.Modules.pullbackCongr h).hom.app L.obj) ∧
        ∀ x (s t : Sec x) (g : (R.obj x).base ⟶ G.X), g • s.val = t.val →
          let u := χ.inv.app x ≫ (CartesianMonoidalCategory.lift g (ev x s)).left
          let a := (ModObj.smul (M := G.X) (X := X)).left
          let p := (CartesianMonoidalCategory.snd G.X X).left
          ∃ (ha : u ≫ a = f x t) (hp : u ≫ p = f x s),
            (e x t).hom ≫ (Scheme.Modules.pullbackCongr ha.symm).hom.app L.obj ≫
              (Scheme.Modules.pullbackComp u a).inv.app L.obj ≫
              (Scheme.Modules.pullback u).map lin.pullbackIso.hom ≫
              (Scheme.Modules.pullbackComp u p).hom.app L.obj ≫
              (Scheme.Modules.pullbackCongr hp).hom.app L.obj = (e x s).hom

theorem contactTorsorLine_iff {Q : StackInGroupoids.{0}}
    {S₀ : Scheme.{0}} (G : Grp (Over S₀)) (X : Over S₀) [act : ModObj G.X X]
    (L : InvertibleSheaf X.left)
    (lin : @CoherentLinearizationGeneral S₀ G.X inferInstance X.left X.hom act L.obj)
    (R : Q.toSchPseudofunctor.CoGrothendieck ⥤
      (quotientSlice G.X (Over.mk (𝟙 S₀))).CoGrothendieck)
    (χ : R ⋙ totalProj _ ≅ Pseudofunctor.CoGrothendieck.forget Q.toSchPseudofunctor) (ev : ∀ x : Q.toSchPseudofunctor.CoGrothendieck,
      {s : (R.obj x).base ⟶ ((torsorTotalSpace G).obj (R.obj x)).X //
        s ≫ (torsorTotalProjection G).app (R.obj x) = 𝟙 _} → ((R.obj x).base ⟶ X))
    (B : StackFiniteLocallyFreeModule Q) :
    ContactTorsorLine (Q := Q) G X L lin R χ ev B ↔
    letI : ModObj G.X (Over.mk X.hom) := act
    let E := torsorTotalSpace G ⋙ Mod.forget (D := Over S₀) G.X
    let Sec := fun x : Q.toSchPseudofunctor.CoGrothendieck =>
      {s : (R.obj x).base ⟶ ((torsorTotalSpace G).obj (R.obj x)).X //
        s ≫ (torsorTotalProjection G).app (R.obj x) = 𝟙 _}
    let f := fun x (s : Sec x) => χ.inv.app x ≫ (ev x s).left
      ∃ e : ∀ x (s : Sec x), (B.pullback x).obj ≅ (Scheme.Modules.pullback (f x s)).obj L.obj,
        (∀ {x y : Q.toSchPseudofunctor.CoGrothendieck} (k : x ⟶ y) (s : Sec x) (t : Sec y),
          s.val ≫ E.map (R.map k) = (R.map k).base ≫ t.val →
          ∃ h : k.base ≫ f y t = f x s,
            (stackFiniteLocallyFree_trans B k).hom.hom ≫ (e x s).hom =
              eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj k.base (B.pullback y)) ≫
              (Scheme.Modules.pullback k.base).map (e y t).hom ≫
              (Scheme.Modules.pullbackComp k.base (f y t)).hom.app L.obj ≫
              (Scheme.Modules.pullbackCongr h).hom.app L.obj) ∧
        ∀ x (s t : Sec x) (g : (R.obj x).base ⟶ G.X), g • s.val = t.val →
          let u := χ.inv.app x ≫ (CartesianMonoidalCategory.lift g (ev x s)).left
          let a := (ModObj.smul (M := G.X) (X := X)).left
          let p := (CartesianMonoidalCategory.snd G.X X).left
          ∃ (ha : u ≫ a = f x t) (hp : u ≫ p = f x s),
            (e x t).hom ≫ (Scheme.Modules.pullbackCongr ha.symm).hom.app L.obj ≫
              (Scheme.Modules.pullbackComp u a).inv.app L.obj ≫
              (Scheme.Modules.pullback u).map lin.pullbackIso.hom ≫
              (Scheme.Modules.pullbackComp u p).hom.app L.obj ≫
              (Scheme.Modules.pullbackCongr hp).hom.app L.obj = (e x s).hom := Iff.rfl

end HodgeAtoms
