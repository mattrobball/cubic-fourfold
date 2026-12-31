module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.trivial_action_translations
import HodgeAtoms.Nodes.«def».stack_layer.equivariant_unit_functor

/-! # Chosen translation endomorphisms on trivial torsors

Sealed choice of the translation endomorphism of a trivial `G`-torsor with an equivariant map
to a trivial action, together with its characterizing properties. -/

public noncomputable section

open CategoryTheory CategoryTheory.Functor Opposite AlgebraicGeometry
open CartesianMonoidalCategory MonoidalCategory
open scoped MonObj Bicategory Pseudofunctor.StrongTrans

set_option backward.isDefEq.respectTransparency false

universe u

namespace HodgeAtoms.Stack

variable {S : Scheme.{u}} {G : Grp (Over S)}
  {F : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1}}
  [IsAffineHom G.X.hom] [Flat G.X.hom] [LocallyOfFinitePresentation G.X.hom]

set_option quotPrecheck false in
local notation "TotalMaps" =>
  (Pseudofunctor.CoGrothendieck (strictPseudofunctor (trivialMapsDiagram G F (torsorTotalSpace G))))

set_option quotPrecheck false in
local notation "Maps" U:max =>
  (CoherentEquivariantMaps G (trivialCoherentAction (yonedaGrp.obj G) F)
    ((torsorTotalSpace G).obj ((trivialTorsorFunctor G).obj U)))

set_option quotPrecheck false in
local notation "unit" U:max =>
  (unitLabel (G := G) (Q := (torsorTotalSpace G).obj ((trivialTorsorFunctor G).obj U))
    ((trivialTorsorPointedFamily G).sec U))

/-- The chosen translation endomorphism of a trivial torsor with equivariant map `ψ` by a
group section `g`. -/
@[blueprint "trivial_action_translation_arrow"]
def translationArrow (hF : ∀ V : (Over S)ᵒᵖ, IsGroupoid (F.obj ⟨V⟩)) {U : Over S}
    (ψ : Maps U) (g : ((trivialTorsorFunctor G).obj U).base ⟶ G.X) :
    (⟨(trivialTorsorFunctor G).obj U, ψ⟩ : TotalMaps) ⟶ ⟨(trivialTorsorFunctor G).obj U, ψ⟩ :=
  (exists_translation hF ψ g).choose

/-- The translation arrow moves the unit section by `g`. -/
theorem translationArrow_sec (hF : ∀ V : (Over S)ᵒᵖ, IsGroupoid (F.obj ⟨V⟩)) {U : Over S}
    (ψ : Maps U) (g : ((trivialTorsorFunctor G).obj U).base ⟶ G.X) :
    (trivialTorsorPointedFamily G).sec U ≫
        ((torsorTotalSpace G).map (translationArrow hF ψ g).base).hom =
      g • (trivialTorsorPointedFamily G).sec U :=
  (exists_translation hF ψ g).choose_spec.1

/-- The translation arrow keeps the unit section and its value. -/
theorem translationArrow_sendsUnit (hF : ∀ V : (Over S)ᵒᵖ, IsGroupoid (F.obj ⟨V⟩)) {U : Over S}
    (ψ : Maps U) (g : ((trivialTorsorFunctor G).obj U).base ⟶ G.X) :
    SendsUnit (translationArrow hF ψ g) (unit U) (𝟙 _) (𝟙 _) :=
  (exists_translation hF ψ g).choose_spec.2

/-- The translation arrow lies over the identity of the base scheme. -/
theorem translationArrow_base_base (hF : ∀ V : (Over S)ᵒᵖ, IsGroupoid (F.obj ⟨V⟩)) {U : Over S}
    (ψ : Maps U) (g : ((trivialTorsorFunctor G).obj U).base ⟶ G.X) :
    (translationArrow hF ψ g).base.base = 𝟙 ((trivialTorsorFunctor G).obj U).base := by
  let x := (trivialTorsorFunctor G).obj U
  let sec := (trivialTorsorPointedFamily G).sec U
  have hπ : sec ≫ x.fiber.π = 𝟙 x.base := (trivialTorsorPointedFamily G).sec_π U
  have h1 : (sec ≫ ((torsorTotalSpace G).map (translationArrow hF ψ g).base).hom) ≫ x.fiber.π =
      (translationArrow hF ψ g).base.base := by
    rw [Category.assoc, torsorTotalSpace_map_π, ← Category.assoc, hπ, Category.id_comp]
  have h2 : (g • sec) ≫ x.fiber.π = 𝟙 x.base := by
    rw [Hom.smul_def, Category.assoc]
    erw [IsFppfGTorsor.actOver]
    rw [← Category.assoc, lift_snd, hπ]
  rw [← h1, translationArrow_sec, h2]

end HodgeAtoms.Stack
