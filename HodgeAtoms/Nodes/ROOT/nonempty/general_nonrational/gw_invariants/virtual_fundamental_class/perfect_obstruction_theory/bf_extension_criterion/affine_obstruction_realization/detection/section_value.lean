module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.affine_obstruction_realization.general_etale_ideal.naturality
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_foundations.inverse_image_sections_locally_pulled_back

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open CategoryTheory.Sheaf
open TauCeti.SheafOfModules (ringCatSheaf)
open HodgeAtoms.Nodes.«def».c.square_zero_thickening (IsSquareZeroThickening)

namespace HodgeAtoms.Stack

universe u w

local notation "O(" X ")" => ringCatSheaf (structureSheafCommRing (StackInGroupoids.toSchPseudofunctor (schemeStack X)))
local notation "I(" X ")" => schemeEtaleObj X (𝟙 X)
set_option quotPrecheck false in
local notation "Morph" i:max =>
  inducedEtaleRingedToposMorphism (schemeStackMap i) (schemeStack_isDeligneMumford _)
    (schemeStack_isDeligneMumford _)
set_option quotPrecheck false in
local notation "Struct" T:max => structureSheafCommRing (schemeStack T).toSchPseudofunctor

/-- Abstract section-value transfer for morphisms of sheaves of modules into unit ring sheaves:
chains an equality written with explicit `.hom` linear maps through a section value equality and
a pulled-back value equality into the concrete-category application form. -/
theorem sheafOfModules_section_value_chain
    {C₁ C₂ : Type w} [SmallCategory C₁] [SmallCategory C₂]
    {J₁ : GrothendieckTopology C₁} {J₂ : GrothendieckTopology C₂}
    [J₁.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [J₂.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    {A₁ B₁ : Sheaf J₁ CommRingCat.{w}} {A₂ B₂ : Sheaf J₂ CommRingCat.{w}}
    {φ₁ : A₁ ⟶ B₁} {φ₂ : A₂ ⟶ B₂}
    {M₁ : SheafOfModules.{w} (ringCatSheaf B₁)}
    {K₂ M₂ : SheafOfModules.{w} (ringCatSheaf B₂)}
    {g₁ : (SheafOfModules.restrictScalars
      ((sheafCompose J₁ (forget₂ CommRingCat RingCat.{w})).map φ₁)).obj M₁ ⟶
        SheafOfModules.unit (ringCatSheaf A₁)}
    {c : K₂ ⟶ M₂}
    {g₂ : (SheafOfModules.restrictScalars
      ((sheafCompose J₂ (forget₂ CommRingCat RingCat.{w})).map φ₂)).obj M₂ ⟶
        SheafOfModules.unit (ringCatSheaf A₂)}
    {X : C₁ᵒᵖ} {Y : C₂ᵒᵖ}
    {u : M₁.val.obj X} {w₀ : K₂.val.obj Y}
    (f : A₁.obj.obj X →+* A₂.obj.obj Y) {a₂ : A₁.obj.obj X} {b₂ : A₂.obj.obj Y}
    (h₁ : (g₂.val.app Y).hom ((c.val.app Y).hom w₀) = f ((g₁.val.app X).hom u))
    (h₂ : g₁.val.app X u = a₂)
    (h₃ : f a₂ = b₂) :
    g₂.val.app Y (c.val.app Y w₀) = b₂ :=
  h₁.trans ((congrArg f h₂).trans h₃)

set_option backward.isDefEq.respectTransparency false in
/-- In a commutative square of schemes, the pullback along the top map of the section given on the
source of the right hand map by a global function is the section given by the pulled back function. -/
theorem squareZero_pulledBack_terminal_value
    {T T' U U' : Scheme.{u}} {i : T ⟶ T'} {a : T ⟶ U} {b : T' ⟶ U'} {j : U ⟶ U'}
    (w : a ≫ j = i ≫ b)
    (p : ((Morph a).geometric.L.obj
      ((presheafToSheaf _ (Type (u + 1))).obj (yoneda.obj (I(U))))).obj.obj (op (I(T))))
    (pi : ((Morph i).geometric.L.obj
      ((presheafToSheaf _ (Type (u + 1))).obj (yoneda.obj (I(T'))))).obj.obj (op (I(T))))
    (pj : ((Morph j).geometric.L.obj
      ((presheafToSheaf _ (Type (u + 1))).obj (yoneda.obj (I(U'))))).obj.obj (op (I(U))))
    (z : Γ(U', ⊤))
    (y) (hy : y = cotangentPulledBackRingSections (Morph j).geometric (A := Struct U') (𝟙 _) pj
        (schemeEtaleRingEquiv U' (𝟙 U') z)) :
    cotangentPulledBackRingSections (Morph a).geometric
      (RingedToposMorphism.squareBaseRingMap (Morph j) (Morph i) (Morph b) (Morph a)
        (squareZeroSchemeEtaleSquare_exists w).choose).1 p y =
      cotangentPulledBackRingSections (Morph i).geometric (A := Struct T') (𝟙 _) pi
        (schemeEtaleRingEquiv T' (𝟙 T') (b.appTop z)) := by
  obtain ⟨pb⟩ := exists_terminalEtalePoint_of_schemeMap b
  have hs := squareBaseRingMap_pulledBackRingSections_terminal w pj p pb pi
    (schemeEtaleRingEquiv U' (𝟙 U') z)
  have hb : cotangentPulledBackRingSections (Morph b).geometric (Morph b).structureMap pb
      (schemeEtaleRingEquiv U' (𝟙 U') z) =
      schemeEtaleRingEquiv T' (𝟙 T') (b.appTop z) := by
    rw [(ringedInverseImage_sections_locally_pulledBack (Morph b).geometric (Struct U')).2]
    exact pulledBackRingSections_structureMap_terminal b pb z
  rw [hb] at hs
  exact (congrArg (cotangentPulledBackRingSections (Morph a).geometric
    (RingedToposMorphism.squareBaseRingMap (Morph j) (Morph i) (Morph b) (Morph a)
        (squareZeroSchemeEtaleSquare_exists w).choose).1 p) hy).trans hs

/-- Conormal evaluation on any section given by a global function. -/
theorem squareZero_coefficient_terminal_value
    {T T' U U' : Scheme.{u}} {i : T ⟶ T'} {a : T ⟶ U} {b : T' ⟶ U'} {j : U ⟶ U'}
    (hi : IsSquareZeroThickening i) (hj : IsSquareZeroThickening j)
    (w : a ≫ j = i ≫ b)
    [HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1} (O(U)))]
    [HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1} (O(T)))]
    (p : ((Morph a).geometric.L.obj
      ((presheafToSheaf _ (Type (u + 1))).obj (yoneda.obj (I(U))))).obj.obj (op (I(T))))
    (pi : ((Morph i).geometric.L.obj
      ((presheafToSheaf _ (Type (u + 1))).obj (yoneda.obj (I(T'))))).obj.obj (op (I(T))))
    (pj : ((Morph j).geometric.L.obj
      ((presheafToSheaf _ (Type (u + 1))).obj (yoneda.obj (I(U'))))).obj.obj (op (I(U))))
    (z : Γ(U', ⊤)) (x : (comparisonIdeal j).val.obj (op (I(U)))) :
    let mi := (cotangentSquareZeroKernel_existsUnique (Morph i).structureMap
      (squareZeroEtaleQuotient i hi).1 (squareZeroEtaleQuotient i hi).2).exists.choose
    let mj := (cotangentSquareZeroKernel_existsUnique (Morph j).structureMap
      (squareZeroEtaleQuotient j hj).1 (squareZeroEtaleQuotient j hj).2).exists.choose
    mj.val.app (op (I(U))) x =
      cotangentPulledBackRingSections (Morph j).geometric (A := Struct U') (𝟙 _) pj
        (schemeEtaleRingEquiv U' (𝟙 U') z) →
    mi.val.app (op (I(T))) ((squareZeroEtaleCoefficientMap hj hi w).val.app (op (I(T)))
      (modulePullbackPointValue (Morph a) (comparisonIdeal j) p x)) =
      cotangentPulledBackRingSections (Morph i).geometric (A := Struct T') (𝟙 _) pi
        (schemeEtaleRingEquiv T' (𝟙 T') (b.appTop z)) := by
  refine fun hx => ?_
  have hc := squareZeroEtaleCoefficientMap_sections hj hi w (I(U)) (I(T)) p x
  have hs := squareZero_pulledBack_terminal_value w p pi pj z _ rfl
  with_reducible exact sheafOfModules_section_value_chain.{u + 1} _ hc hx hs

end HodgeAtoms.Stack
