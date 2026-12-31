module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Category.ModuleCat.Differentials.Presheaf
public import TauCeti.AlgebraicGeometry.Modules.Tilde.Pushforward
public import TauCeti.AlgebraicGeometry.Modules.Pullback.Basic
public import TauCeti.AlgebraicGeometry.Modules.Pullback.Sections
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.ExteriorPower.Basic
public import Mathlib.AlgebraicGeometry.Modules.Tilde
public import Mathlib.AlgebraicGeometry.Morphisms.OpenImmersion

public section

open CategoryTheory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open _root_.AlgebraicGeometry.Scheme.Modules (pullback)

namespace HodgeAtoms

universe u

/-- The section over the image of an affine open `a` given by an element of its ring. -/
noncomputable def affineChartSection {P : Scheme.{u}} {A : CommRingCat.{u}} (a : Spec A ⟶ P)
    [IsOpenImmersion a] (y : A) : Γ(P, a ''ᵁ ⊤) :=
  (a.appIso ⊤ ≪≫ Scheme.ΓSpecIso A).inv y

/-- A frame of a module on an affine open `a` sends the section `w` over that open to `1`. -/
def IsFrameOfSection {P : Scheme.{u}} {A : CommRingCat.{u}} (a : Spec A ⟶ P) [IsOpenImmersion a]
    {T : P.Modules} (t : (pullback a).obj T ≅ tilde (ModuleCat.of A A)) (w : Γ(T, a ''ᵁ ⊤)) : Prop :=
  t.hom.app ⊤ (a.pullbackSectionsLE T (a ''ᵁ ⊤) ⊤ (a.preimage_image_eq ⊤).ge w) =
    tilde.toOpen (ModuleCat.of A A) ⊤ (1 : A)

set_option quotPrecheck false in
/-- The structure map of differentials relative to `p`. -/
local notation "a[" p "]" =>
  InducedCategory.Hom.hom (((TopCat.Sheaf.pullbackPushforwardAdjunction CommRingCat (p).base).homEquiv
    (Scheme.sheaf _) (Scheme.sheaf _)).symm ⟨(p).c⟩)

/-- The sheaf of differentials of a morphism of schemes. -/
noncomputable abbrev relativeDifferentialSheaf {P S : Scheme.{u}} (p : P ⟶ S) : P.Modules :=
  (PresheafOfModules.sheafification (𝟙 P.ringCatSheaf.obj)).obj
    (PresheafOfModulesOfCommRing.DifferentialsConstruction.relativeDifferentials' a[p])

/-- The differential `dy` of a function on an affine open `a` of `P`, relative to `p`. -/
noncomputable def affineChartDifferential {P S : Scheme.{u}} (p : P ⟶ S) {A : CommRingCat.{u}}
    (a : Spec A ⟶ P) [IsOpenImmersion a] (y : A) :
    (relativeDifferentialSheaf p).val.obj (op (a ''ᵁ ⊤)) :=
  ((PresheafOfModulesOfCommRing.DifferentialsConstruction.derivation' a[p]).postcomp
    ((PresheafOfModules.sheafificationAdjunction (𝟙 P.ringCatSheaf.obj)).unit.app _)).d
      (X := op (a ''ᵁ ⊤)) (affineChartSection a y)

/-- The wedge `dy_1 ∧ … ∧ dy_n` of functions on an affine open `a` of `P`, relative to `p`. -/
noncomputable def affineChartWedge {P S : Scheme.{u}} (p : P ⟶ S) {A : CommRingCat.{u}}
    (a : Spec A ⟶ P) [IsOpenImmersion a] {n : ℕ} (y : Fin n → A) :
    ((SheafOfModules.exteriorPower P.sheaf n).obj (relativeDifferentialSheaf p)).val.obj
      (op (a ''ᵁ ⊤)) :=
  SheafOfModules.exteriorPowerMk (R := P.sheaf) (relativeDifferentialSheaf p) (op (a ''ᵁ ⊤))
    fun j => affineChartDifferential p a (y j)

/-- The canonical frame of the pullback of the structure sheaf to an affine scheme. -/
noncomputable def structureSheafFrame {C : Scheme.{u}} {B : Type u} [CommRing B]
    (k : Spec (CommRingCat.of B) ⟶ C) :
    (pullback k).obj (SheafOfModules.unit C.ringCatSheaf) ≅
      tilde (R := CommRingCat.of B) (ModuleCat.of B (ULift.{u} B)) :=
  Scheme.Modules.pullbackObjUnitIso k ≪≫ tildeSelf.symm ≪≫
    (tilde.functor (CommRingCat.of B)).mapIso
      (ULift.moduleEquiv.toModuleIso : ModuleCat.of B (ULift.{u} B) ≅ ModuleCat.of B B).symm

/-- The canonical isomorphism from the free module of rank one in the standard form to its lift. -/
noncomputable def tildeSelfULift (B : Type u) [CommRing B] :
    tilde (R := CommRingCat.of B) (ModuleCat.of B B) ≅
      tilde (R := CommRingCat.of B) (ModuleCat.of B (ULift.{u} B)) :=
  (tilde.functor (CommRingCat.of B)).mapIso
    (ULift.moduleEquiv.toModuleIso : ModuleCat.of B (ULift.{u} B) ≅ ModuleCat.of B B).symm

/-- The defining property of a frame that sends a section to `1`. -/
theorem isFrameOfSection_iff {P : Scheme.{u}} {A : CommRingCat.{u}} (a : Spec A ⟶ P)
    [IsOpenImmersion a] {T : P.Modules} (t : (pullback a).obj T ≅ tilde (ModuleCat.of A A))
    (w : Γ(T, a ''ᵁ ⊤)) :
    IsFrameOfSection a t w ↔
      t.hom.app ⊤ (a.pullbackSectionsLE T (a ''ᵁ ⊤) ⊤ (a.preimage_image_eq ⊤).ge w) =
        tilde.toOpen (ModuleCat.of A A) ⊤ (1 : A) :=
  (Iff.rfl)

/-- The section over an affine open given by an element of its ring. -/
theorem affineChartSection_eq {P : Scheme.{u}} {A : CommRingCat.{u}} (a : Spec A ⟶ P)
    [IsOpenImmersion a] (y : A) :
    affineChartSection a y = (a.appIso ⊤ ≪≫ Scheme.ΓSpecIso A).inv y :=
  (rfl)

/-- The differential of a function on an affine open. -/
theorem affineChartDifferential_eq {P S : Scheme.{u}} (p : P ⟶ S) {A : CommRingCat.{u}}
    (a : Spec A ⟶ P) [IsOpenImmersion a] (y : A) :
    affineChartDifferential p a y =
      ((PresheafOfModulesOfCommRing.DifferentialsConstruction.derivation' a[p]).postcomp
        ((PresheafOfModules.sheafificationAdjunction (𝟙 P.ringCatSheaf.obj)).unit.app _)).d
          (X := op (a ''ᵁ ⊤)) (affineChartSection a y) :=
  (rfl)

/-- The wedge of differentials of functions on an affine open. -/
theorem affineChartWedge_eq {P S : Scheme.{u}} (p : P ⟶ S) {A : CommRingCat.{u}}
    (a : Spec A ⟶ P) [IsOpenImmersion a] {n : ℕ} (y : Fin n → A) :
    affineChartWedge p a y =
      SheafOfModules.exteriorPowerMk (R := P.sheaf) (relativeDifferentialSheaf p) (op (a ''ᵁ ⊤))
        fun j => affineChartDifferential p a (y j) :=
  (rfl)

end HodgeAtoms
