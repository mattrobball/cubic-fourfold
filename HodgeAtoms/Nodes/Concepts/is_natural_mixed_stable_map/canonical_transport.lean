module

import HodgeAtoms.Nodes.Concepts.is_natural_mixed_stable_map.canonical_translation
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.is_natural_mixed_stable_map.mixed_canonical_twist
public import HodgeAtoms.Nodes.Concepts.is_natural_mixed_stable_map.translation_insert
import HodgeAtoms.Nodes.«def».stack_layer.equivariant_unit_functor

public noncomputable section

open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open scoped MonObj Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

attribute [local instance] instModObjOverSchemeSpecOfMkId_hodgeAtoms
set_option cleanup.letToHave false

/-- Transport the calculation to a given presentation with a comparison preserving vertical arrows. -/
theorem canonicalTorsorTranslation_of_comparison
    {S : Scheme.{0}} (G : Grp (Over S)) [IsCommMonObj G.X]
    {F' B' K : LocallyDiscrete Scheme.{0}ᵒᵖ ⥤ᵖ Cat.{0, 1}}
    (qL : F' ⟶ K) (cL : B' ⟶ K)
    {D₁ T_tot : Type*} [Category* D₁] [Category* T_tot]
    (σF : F'.CoGrothendieck ⥤ D₁)
    (σH : K.CoGrothendieck ⥤ (quotientSlice G.X (Over.mk (𝟙 S))).CoGrothendieck)
    (Mα : D₁ ⥤ (quotientSlice G.X (Over.mk (𝟙 S))).CoGrothendieck)
    (compQinv : σF ⋙ Mα ⟶ Pseudofunctor.CoGrothendieck.map qL ⋙ σH)
    (E_P : D₁ ⥤ T_tot) (U_tot : T_tot ⥤ (quotientSlice G.X (Over.mk (𝟙 S))).CoGrothendieck)
    (αinv : E_P ⋙ U_tot ⟶ Mα)
    (t : (quotientSlice G.X (Over.mk (𝟙 S))).CoGrothendieck)
    (toT : Pseudofunctor.CoGrothendieck.map cL ⋙ σH ⟶ (Functor.const _).obj t)
    (ρ : (Pseudofunctor.CoGrothendieck.map (TauCeti.Stack.twoFiberProduct.fst.{1, 0} qL cL) ⋙
        σF ⋙ E_P) ⋙ U_tot ⟶ (Functor.const _).obj t)
    (hρ : ρ = mixedCanonicalTorsorMapGen qL cL σF σH Mα compQinv E_P U_tot αinv t toT)
    (hv : ∀ (V : Scheme.{0}) {b c : K.obj ⟨op V⟩} (f : b ⟶ c),
      (totalProj (quotientSlice G.X (Over.mk (𝟙 S)))).IsHomLift (𝟙 V)
        (σH.map ((Pseudofunctor.CoGrothendieck.ι K V).map f)))
    (x : (TauCeti.Stack.twoFiberProduct.{1, 0} qL cL).CoGrothendieck)
    (e : ((cL.app ⟨op x.base⟩).toFunctor.obj x.fiber.snd) ≅
      ((cL.app ⟨op x.base⟩).toFunctor.obj x.fiber.snd)) :
    let H := quotientSlice G.X (Over.mk (𝟙 S))
    let cFst := Pseudofunctor.CoGrothendieck.map (TauCeti.Stack.twoFiberProduct.fst.{1, 0} qL cL)
    let cSnd := Pseudofunctor.CoGrothendieck.map (TauCeti.Stack.twoFiberProduct.snd.{1, 0} qL cL)
    let x' : (TauCeti.Stack.twoFiberProduct.{1, 0} qL cL).CoGrothendieck :=
      ⟨x.base, ⟨x.fiber.fst, x.fiber.snd, x.fiber.iso ≪≫ e⟩⟩
    let a := (E_P ⋙ U_tot).obj (σF.obj (cFst.obj x))
    let d := σH.obj ((Pseudofunctor.CoGrothendieck.map cL).obj (cSnd.obj x))
    let φ := σH.map ((Pseudofunctor.CoGrothendieck.ι K x.base).map e.hom)
    letI := t.fiber.act
    ∀ (u : d.base ⟶ G.X) (v : a.base ⟶ G.X) (ha : a.base.left = x.base)
      (hd : d.base.left = x.base),
      φ = (Pseudofunctor.CoGrothendieck.ι H d.base).map (torsorTranslationIso G d.fiber u).hom →
      eqToHom ha.symm ≫ v.left = eqToHom hd.symm ≫ u.left →
      (totalProj H).IsHomLift (𝟙 x.base) (αinv.app (σF.obj (cFst.obj x))) →
      (totalProj H).IsHomLift (𝟙 x.base) (compQinv.app (cFst.obj x)) →
      ((torsorTotalSpace G).map (ρ.app x')).hom =
        (a.fiber.π ≫ v) • (show a.fiber.E ⟶ t.fiber.E from
          ((torsorTotalSpace G).map (ρ.app x)).hom) := by
  subst ρ
  intro H cFst cSnd x' a d φ u v ha hd he hu h1 h2
  exact mixedCanonicalTorsorMapGen_translation G qL cL σF σH Mα compQinv E_P U_tot αinv t toT
    x e u v ha hd he hu h1 h2 (hv x.base x.fiber.iso.hom)

end HodgeAtoms.Stack
