module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.linearized_coherent_sheaf

public section

open AlgebraicGeometry CategoryTheory MonoidalCategory
  CartesianMonoidalCategory Scheme.Modules
open scoped AlgebraicGeometry MonObj

namespace HodgeAtoms.CoherentLinearizationGeneral

/-- Cocycle law transport over equal morphisms: the cocycle law for a morphism
between pullbacks along `a` and `q` gives the cocycle law for a
heterogeneously equal morphism between pullbacks along equal morphisms `aY`
and `qY` for equal multiplication and factor morphisms. Stated and proved
over plain schemes only. -/
theorem cocycle_of_laws_eq {P X V : Scheme} {a q : P ⟶ X} {m b r : V ⟶ P}
    ⦃hma : m ≫ a = b ≫ a⦄ ⦃hbq : b ≫ q = r ≫ a⦄ ⦃hmq : m ≫ q = r ≫ q⦄
    {E : X.Modules} ⦃φ : (pullback a).obj E ⟶ (pullback q).obj E⦄
    (law : (pullbackComp m a).inv.app E ≫ (pullback m).map φ ≫
        (pullbackComp m q).hom.app E ≫ (pullbackCongr hmq).hom.app E =
      (pullbackCongr hma).hom.app E ≫ (pullbackComp b a).inv.app E ≫
        (pullback b).map φ ≫ (pullbackComp b q).hom.app E ≫
        (pullbackCongr hbq).hom.app E ≫ (pullbackComp r a).inv.app E ≫
        (pullback r).map φ ≫ (pullbackComp r q).hom.app E)
    (aY qY : P ⟶ X) (mY bY rY : V ⟶ P)
    (ha : a = aY) (hq : q = qY) (hm : m = mY) (hb : b = bY) (hr : r = rY)
    ⦃hmaY : mY ≫ aY = bY ≫ aY⦄ ⦃hbqY : bY ≫ qY = rY ≫ aY⦄
    ⦃hmqY : mY ≫ qY = rY ≫ qY⦄
    {N : X.Modules} ⦃θ : (pullback aY).obj N ⟶ (pullback qY).obj N⦄
    (hN : N = E) (hθ : HEq θ φ) :
    (pullbackComp mY aY).inv.app N ≫ (pullback mY).map θ ≫
        (pullbackComp mY qY).hom.app N ≫ (pullbackCongr hmqY).hom.app N =
      (pullbackCongr hmaY).hom.app N ≫ (pullbackComp bY aY).inv.app N ≫
        (pullback bY).map θ ≫ (pullbackComp bY qY).hom.app N ≫
        (pullbackCongr hbqY).hom.app N ≫ (pullbackComp rY aY).inv.app N ≫
        (pullback rY).map θ ≫ (pullbackComp rY qY).hom.app N := by
  subst ha
  subst hq
  subst hm
  subst hb
  subst hr
  subst hN
  obtain rfl := eq_of_heq hθ
  exact law

/-- A coherent linearization built from laws over variable action maps: given
morphisms `a`, `q`, `u`, `m`, `b`, `r` between the underlying schemes of the
group action, proven equal to the action, projection, unit, multiplication
and factor maps, and the five defining equations between them, a pullback
isomorphism `φ` over `a` and `q` satisfying the unit and cocycle laws over
these variables gives a coherent linearization, and every predicate of the
action maps and the isomorphism transfers from the variables to the
linearization. -/
theorem exists_of_laws
    {S : Scheme} {G : Over S} [GrpObj G]
    {X : Scheme} (p : X ⟶ S) [ModObj G (Over.mk p)]
    {E : X.Modules}
    {a q : (Over.forget S).obj (G ⊗ Over.mk p) ⟶ (Over.forget S).obj (Over.mk p)}
    {u : (Over.forget S).obj (Over.mk p) ⟶ (Over.forget S).obj (G ⊗ Over.mk p)}
    {m b r : (Over.forget S).obj ((G ⊗ G) ⊗ Over.mk p) ⟶
      (Over.forget S).obj (G ⊗ Over.mk p)}
    (ha : a = (Over.forget S).map (ModObj.smul (M := G) (X := Over.mk p)))
    (hq : q = (Over.forget S).map (snd G (Over.mk p)))
    (hu : u = (Over.forget S).map ((λ_ (Over.mk p)).inv ≫ (η[G] ▷ (Over.mk p))))
    (hm : m = (Over.forget S).map (μ[G] ▷ (Over.mk p)))
    (hb : b = (Over.forget S).map
      ((α_ G G (Over.mk p)).hom ≫ (G ◁ ModObj.smul (M := G) (X := Over.mk p))))
    (hr : r = (Over.forget S).map
      ((α_ G G (Over.mk p)).hom ≫ snd G (G ⊗ (Over.mk p))))
    (hua : u ≫ a = 𝟙 X) (huq : u ≫ q = 𝟙 X)
    (hma : m ≫ a = b ≫ a) (hbq : b ≫ q = r ≫ a) (hmq : m ≫ q = r ≫ q)
    (hE : SheafOfModules.IsCoherent E)
    (φ : (pullback a).obj E ≅ (pullback q).obj E)
    (unit : (pullbackId X).inv.app E ≫ (pullbackCongr hua.symm).hom.app E ≫
      (pullbackComp u a).inv.app E ≫ (pullback u).map φ.hom ≫
      (pullbackComp u q).hom.app E ≫ (pullbackCongr huq).hom.app E ≫
      (pullbackId X).hom.app E = 𝟙 E)
    (cocycle : (pullbackComp m a).inv.app E ≫ (pullback m).map φ.hom ≫
        (pullbackComp m q).hom.app E ≫ (pullbackCongr hmq).hom.app E =
      (pullbackCongr hma).hom.app E ≫ (pullbackComp b a).inv.app E ≫
        (pullback b).map φ.hom ≫ (pullbackComp b q).hom.app E ≫
        (pullbackCongr hbq).hom.app E ≫ (pullbackComp r a).inv.app E ≫
        (pullback r).map φ.hom ≫ (pullbackComp r q).hom.app E) :
    ∃ lin : CoherentLinearizationGeneral (G := G) p E,
      ∀ C : (∀ a q : (Over.forget S).obj (G ⊗ Over.mk p) ⟶
          (Over.forget S).obj (Over.mk p),
        ((pullback a).obj E ≅ (pullback q).obj E) → Prop),
        C a q φ →
        C ((Over.forget S).map (ModObj.smul (M := G) (X := Over.mk p)))
          ((Over.forget S).map (snd G (Over.mk p))) lin.pullbackIso := by
  subst ha
  subst hq
  subst hu
  subst hm
  subst hb
  subst hr
  refine ⟨⟨φ, hE, ?_, ?_⟩, fun _ h => h⟩
  · exact unit
  · exact cocycle_of_laws_eq cocycle _ _ _ _ _ rfl rfl rfl rfl rfl rfl (HEq.refl _)

/-- The laws of a coherent linearization over variable action maps: given a
coherent linearization and morphisms `a`, `q`, `u`, `m`, `b`, `r` between the
underlying schemes of the group action, proven equal to the action,
projection, unit, multiplication and factor maps, and the five defining
equations between them, its pullback isomorphism transfers to an isomorphism
over the variables satisfying the unit and cocycle laws over these variables,
and every predicate of the action maps and the linearization isomorphism
transfers to the variables. -/
theorem laws_of_eq
    {S : Scheme} {G : Over S} [GrpObj G]
    {X : Scheme} (p : X ⟶ S) [ModObj G (Over.mk p)]
    {E : X.Modules}
    {a q : (Over.forget S).obj (G ⊗ Over.mk p) ⟶ (Over.forget S).obj (Over.mk p)}
    {u : (Over.forget S).obj (Over.mk p) ⟶ (Over.forget S).obj (G ⊗ Over.mk p)}
    {m b r : (Over.forget S).obj ((G ⊗ G) ⊗ Over.mk p) ⟶
      (Over.forget S).obj (G ⊗ Over.mk p)}
    (ha : a = (Over.forget S).map (ModObj.smul (M := G) (X := Over.mk p)))
    (hq : q = (Over.forget S).map (snd G (Over.mk p)))
    (hu : u = (Over.forget S).map ((λ_ (Over.mk p)).inv ≫ (η[G] ▷ (Over.mk p))))
    (hm : m = (Over.forget S).map (μ[G] ▷ (Over.mk p)))
    (hb : b = (Over.forget S).map
      ((α_ G G (Over.mk p)).hom ≫ (G ◁ ModObj.smul (M := G) (X := Over.mk p))))
    (hr : r = (Over.forget S).map
      ((α_ G G (Over.mk p)).hom ≫ snd G (G ⊗ (Over.mk p))))
    (hua : u ≫ a = 𝟙 X) (huq : u ≫ q = 𝟙 X)
    (hma : m ≫ a = b ≫ a) (hbq : b ≫ q = r ≫ a) (hmq : m ≫ q = r ≫ q)
    (lin : CoherentLinearizationGeneral (G := G) p E) :
    ∃ φ : (pullback a).obj E ≅ (pullback q).obj E,
      (∀ C : (∀ a q : (Over.forget S).obj (G ⊗ Over.mk p) ⟶
          (Over.forget S).obj (Over.mk p),
        ((pullback a).obj E ≅ (pullback q).obj E) → Prop),
        C ((Over.forget S).map (ModObj.smul (M := G) (X := Over.mk p)))
          ((Over.forget S).map (snd G (Over.mk p))) lin.pullbackIso →
        C a q φ) ∧
      ((pullbackId X).inv.app E ≫ (pullbackCongr hua.symm).hom.app E ≫
        (pullbackComp u a).inv.app E ≫ (pullback u).map φ.hom ≫
        (pullbackComp u q).hom.app E ≫ (pullbackCongr huq).hom.app E ≫
        (pullbackId X).hom.app E = 𝟙 E) ∧
      ((pullbackComp m a).inv.app E ≫ (pullback m).map φ.hom ≫
          (pullbackComp m q).hom.app E ≫ (pullbackCongr hmq).hom.app E =
        (pullbackCongr hma).hom.app E ≫ (pullbackComp b a).inv.app E ≫
          (pullback b).map φ.hom ≫ (pullbackComp b q).hom.app E ≫
          (pullbackCongr hbq).hom.app E ≫ (pullbackComp r a).inv.app E ≫
          (pullback r).map φ.hom ≫ (pullbackComp r q).hom.app E) := by
  subst ha
  subst hq
  subst hu
  subst hm
  subst hb
  subst hr
  refine ⟨lin.pullbackIso, fun _ h => h, ?_, ?_⟩
  · exact lin.unit
  · exact cocycle_of_laws_eq lin.cocycle _ _ _ _ _ rfl rfl rfl rfl rfl rfl (HEq.refl _)

end HodgeAtoms.CoherentLinearizationGeneral
