module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.separating_approximation.geometry
public noncomputable section
open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
local notation "S₀" => Spec (CommRingCat.of ℂ)
/-- The composite of two maps of stacks over the base. -/
local notation "cmp(" f "," g ";" X "," Z ")" =>
  ((show StackOver.toOver X ⟶ StackOver.toOver Z from f ≫ g) : StackOver.Hom X Z)
/-- Two maps of stacks are isomorphic. -/
local notation "Cell(" X "," Z ";" f "," g ")" => Nonempty (@Iso
  (StackInGroupoids.toSchPseudofunctor (StackOver.X X) ⟶ StackInGroupoids.toSchPseudofunctor (StackOver.X Z))
  Pseudofunctor.StrongTrans.homCategory f g)

/-- A family of sections of a vector bundle at an object of a stack that is a basis after every restriction. -/
def IsBundleFrame {X : StackInGroupoids.{0}} (E : StackFiniteLocallyFreeModule X) {r : ℕ}
    (x : Pseudofunctor.CoGrothendieck X.toSchPseudofunctor) (b : Fin r → E.carrier.val.obj (op x)) : Prop :=
  ∀ (y : Pseudofunctor.CoGrothendieck X.toSchPseudofunctor) (f : y ⟶ x),
    LinearIndependent Γ(y.base, ⊤) (fun i => (show E.carrier.val.obj (op y) from (E.carrier.val.map f.op).hom (b i))) ∧
      Submodule.span Γ(y.base, ⊤) (Set.range fun i => (show E.carrier.val.obj (op y) from (E.carrier.val.map f.op).hom (b i))) = ⊤

/-- The frames of the vector bundle `E` on `B` are represented by the scheme `R` over `B`. -/
def IsFrameScheme {B : StackOver S₀} (E : StackFiniteLocallyFreeModule B.X) (r : ℕ) (R : Over S₀)
    (x₀ : Pseudofunctor.CoGrothendieck B.X.toSchPseudofunctor) : Prop :=
  x₀.base = R.left ∧ ∃ b₀ : Fin r → E.carrier.val.obj (op x₀), IsBundleFrame E x₀ b₀ ∧
    ∀ (x : Pseudofunctor.CoGrothendieck B.X.toSchPseudofunctor) (b : Fin r → E.carrier.val.obj (op x)),
      IsBundleFrame E x b → ∃! f : x ⟶ x₀, ∀ i, (E.carrier.val.map f.op).hom (b₀ i) = b i

/-- Characterization of `IsBundleFrame` by its test data. -/
theorem isBundleFrame_iff {X : StackInGroupoids.{0}} (E : StackFiniteLocallyFreeModule X) {r : ℕ}
    (x : Pseudofunctor.CoGrothendieck X.toSchPseudofunctor) (b : Fin r → E.carrier.val.obj (op x)) :
    IsBundleFrame E x b ↔
  ∀ (y : Pseudofunctor.CoGrothendieck X.toSchPseudofunctor) (f : y ⟶ x),
    LinearIndependent Γ(y.base, ⊤) (fun i => (show E.carrier.val.obj (op y) from (E.carrier.val.map f.op).hom (b i))) ∧
      Submodule.span Γ(y.base, ⊤) (Set.range fun i => (show E.carrier.val.obj (op y) from (E.carrier.val.map f.op).hom (b i))) = ⊤ := Iff.rfl

/-- Characterization of `IsFrameScheme` by its test data. -/
theorem isFrameScheme_iff {B : StackOver S₀} (E : StackFiniteLocallyFreeModule B.X) (r : ℕ) (R : Over S₀)
    (x₀ : Pseudofunctor.CoGrothendieck B.X.toSchPseudofunctor) :
    IsFrameScheme E r R x₀ ↔
  x₀.base = R.left ∧ ∃ b₀ : Fin r → E.carrier.val.obj (op x₀), IsBundleFrame E x₀ b₀ ∧
    ∀ (x : Pseudofunctor.CoGrothendieck B.X.toSchPseudofunctor) (b : Fin r → E.carrier.val.obj (op x)),
      IsBundleFrame E x b → ∃! f : x ⟶ x₀, ∀ i, (E.carrier.val.map f.op).hom (b₀ i) = b i := Iff.rfl

end HodgeAtoms.Stack
