module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.master_rationality_pole_support.contact_mixed_chern
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.master_rationality_pole_support.contact_order_filtration
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.master_rationality_pole_support.contact_fixed_divisor_word

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.master_rationality_pole_support.contact_cap_zero_of_integral

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.master_rationality_pole_support.contact_power_frame_of_cartier
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.master_rationality_pole_support.contact_order_at_section

public noncomputable section

open AlgebraicGeometry AlgebraicTopology.Singular CategoryTheory Opposite TopologicalSpace
open HodgeAtoms.Stack TauCeti.AlgebraicGeometry
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open Scheme.Modules
open scoped MonObj MonoidalCategory

namespace HodgeAtoms

universe u

attribute [local instance] instModObjOverSchemeSpecOfMkId_hodgeAtoms
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))
local notation "T₀" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)


/-- Change the base by the actual equality of underlying test schemes. -/
theorem contact_family_over_test {E U W : Scheme.{u}} (h : U = E) {n : ℕ}
    (C : PointedPrestableFamily U n) (g : C.total ⟶ W)
    (idx : Fin n) (D : W.IdealSheafData) (k : ℕ)
    (he : ∀ t : U, HasContactOrderGe C idx g D k t ∧ ¬ HasContactOrderGe C idx g D (k+1) t) :
    ∃ (P : PointedPrestableFamily E n) (f : P.total ⟶ W),
      HEq P C ∧ HEq f g ∧
      ∀ z : E, HasContactOrderGe P idx f D k z ∧ ¬ HasContactOrderGe P idx f D (k+1) z := by
  subst U
  exact ⟨C, g, HEq.rfl, HEq.rfl, he⟩

/-- The pulled sections differ by a group element taking the second map
on the overlap to the first, constant along the fibres of the overlap. -/
abbrev ContactSectionChange (X : Over S) [ModObj (T).X X]
    (F : FppfSliceStack S) (A : CoherentGroupPresheafAction (yonedaGrp.obj T) F.val) :
    let Q := (stackActionQuotient T F A).X
    let P := stackActionQuotientSlicePresentation T F A
    let R := sliceExtensionTotalComparison P.1 ⋙ P.2.val.functor ⋙ Pseudofunctor.CoGrothendieck.forget _
    ∀ (y : Q.toSchPseudofunctor.CoGrothendieck),
    ((R.obj y).base ⟶ ((torsorTotalSpace T).obj (R.obj y)).X) →
    ∀ (w : Q.toSchPseudofunctor.CoGrothendieck), (w ⟶ y) → (w ⟶ y) →
    ∀ (V : Scheme.{0}), (w.base ⟶ V) → (V ⟶ X.left) → (V ⟶ X.left) → Prop := by
  intro Q P R y r w a b V t m₁ m₂
  let χ := (actionQuotientUnderlyingTestMarking T F A).val
  let E := (torsorTotalSpace T).obj (R.obj w)
  letI := E.mod
  exact ∃ (r₁ r₂ : (R.obj w).base ⟶ E.X) (g : (R.obj w).base ⟶ (T).X),
    r₁ ≫ (R.obj w).fiber.π = 𝟙 _ ∧ r₂ ≫ (R.obj w).fiber.π = 𝟙 _ ∧
    r₁ ≫ ((torsorTotalSpace T).map (R.map a)).hom = (R.map a).base ≫ r ∧
    r₂ ≫ ((torsorTotalSpace T).map (R.map b)).hom = (R.map b).base ≫ r ∧
    g • r₂ = r₁ ∧
    ∃ (π : V ⟶ w.base) (u : V ⟶ ((T).X ⊗ X).left), t ≫ π = 𝟙 _ ∧
      u ≫ (CartesianMonoidalCategory.fst (T).X X).left = π ≫ χ.inv.app w ≫ g.left ∧
      u ≫ (ModObj.smul (M := (T).X) (X := X)).left = m₁ ∧
      u ≫ (CartesianMonoidalCategory.snd (T).X X).left = m₂

end HodgeAtoms
