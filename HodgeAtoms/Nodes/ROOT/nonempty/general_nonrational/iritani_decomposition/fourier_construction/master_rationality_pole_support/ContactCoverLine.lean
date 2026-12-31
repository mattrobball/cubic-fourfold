module

public import HodgeAtoms.Nodes.«def».analytic_line_linearization
public import HodgeAtoms.Nodes.«def».iritani.torus_gromov_witten.standard_pair_charts

public noncomputable section

open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry
open scoped MonObj MonoidalCategory

namespace HodgeAtoms

attribute [local instance high] Pi.mulAction SubMulAction.mulAction
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))
local notation "T₀" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)

open Scheme.Modules CartesianMonoidalCategory MonoidalCategory

/-- Express the linearization using the underlying maps in the slice. -/
abbrev contactLineIso {H : Over S} [GrpObj H] (X : Over S) (act : ModObj H X)
    (L : InvertibleSheaf X.left)
    (lin : @CoherentLinearizationGeneral S H inferInstance X.left X.hom act L.obj) :
    letI := act
    (pullback (ModObj.smul (M := H) (X := X)).left).obj L.obj ≅
      (pullback (snd H X).left).obj L.obj :=
  letI : ModObj H (Over.mk X.hom) := act
  lin.pullbackIso

/-- Pointwise comparison along two choices of representative. -/
abbrev ContactOrbitComparison {I : Type} {D U X W H : Over S} (cover : U ⊗ X ⟶ W)
    (tr : I → (D ⟶ U) → (D ⟶ U)) (tx : I → (D ⟶ X) → (D ⟶ X)) (tg : I → (D ⟶ H))
    (M : W.left.Modules) (L : X.left.Modules)
    (a p : (H ⊗ X).left ⟶ X.left) (φ : (pullback a).obj L ≅ (pullback p).obj L) : Prop :=
    let q := (snd U X).left
    ∃ e : (pullback cover.left).obj M ≅ (pullback q).obj L,
      ∀ (t : I) (u : D ⟶ U) (x : D ⟶ X),
        ∀ (r r' : D.left ⟶ (U ⊗ X).left) (z : D.left ⟶ (H ⊗ X).left),
        r = (lift u x).left → r' = (lift (tr t u) (tx t x)).left →
        z = (lift (tg t) x).left →
        ∃ (hw : r' ≫ cover.left = r ≫ cover.left)
          (ha : r' ≫ q = z ≫ a) (hp : z ≫ p = r ≫ q),
          (pullback r').map e.hom ≫
            (pullbackComp r' q).hom.app L ≫ (pullbackCongr ha).hom.app L ≫
            (pullbackComp z a).inv.app L ≫ (pullback z).map φ.hom ≫
            (pullbackComp z p).hom.app L ≫ (pullbackCongr hp).hom.app L =
          (pullbackComp r' cover.left).hom.app M ≫ (pullbackCongr hw).hom.app M ≫
            (pullbackComp r cover.left).inv.app M ≫ (pullback r).map e.hom ≫
            (pullbackComp r q).hom.app L

/-- Translation on the orbit coordinates. -/
abbrev contactTranslatedU {s : ℕ} {U : Over S}
    (coordinates : ComplexPoint U ≃ₜ Units.nonZeroSubMul ℂ (Fin (s + 1) → ℂ))
    (t : ℂˣ) (u : ComplexPoint U) : ComplexPoint U :=
  coordinates.symm (t • coordinates u)

/-- Translation on the target points. -/
abbrev contactTranslatedX (X : Over S) (act : ModObj (T₀).X X) (t : ℂˣ) (x : ComplexPoint X) :
    ComplexPoint X :=
  letI := act
  letI : MulAction (𝟙_ (Over S) ⟶ (T₀).X) (ComplexPoint X) :=
    CategoryTheory.Hom.mulAction (𝟙_ (Over S))
  letI : MulAction ℂˣ (ComplexPoint X) :=
    MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
  t • x

/-- The acting point over the base. -/
abbrev contactTranslatedT (t : ℂˣ) : ComplexPoint (T₀).X :=
  toUnit (Over.mk (𝟙 S)) ≫ ClosedPointAction.pointsEquiv.symm t

/-- The pullback to the orbit cover is the original line, and the two
representatives of a point are related by its algebraic linearization. -/
abbrev ContactCoverLine
    (X : Over S) (act : ModObj (T₀).X X)
    (L : InvertibleSheaf X.left)
    (lin : @CoherentLinearizationGeneral S (T₀).X inferInstance X.left X.hom act L.obj)
    (s : ℕ) (U W : Over S)
    (coordinates : ComplexPoint U ≃ₜ Units.nonZeroSubMul ℂ (Fin (s + 1) → ℂ))
    (cover : U ⊗ X ⟶ W) (M : InvertibleSheaf W.left) : Prop :=
    letI := act
    ContactOrbitComparison (I := ℂˣ) (D := Over.mk (𝟙 S)) (H := (T₀).X) cover
      (contactTranslatedU coordinates) (contactTranslatedX X act) contactTranslatedT
      M.obj L.obj (ModObj.smul (M := (T₀).X) (X := X)).left (snd (T₀).X X).left
      (contactLineIso X act L lin)

end HodgeAtoms
