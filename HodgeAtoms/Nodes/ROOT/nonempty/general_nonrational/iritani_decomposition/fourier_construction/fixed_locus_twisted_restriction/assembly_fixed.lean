module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.assembly_tower
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.local_evaluation
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.ordering_charts
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.cycle_pieces

public noncomputable section
open AlgebraicGeometry AlgebraicTopology.Singular CategoryTheory CategoryTheory.Limits Opposite HodgeAtoms.Stack
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open scoped Classical Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.BigJAssembly
set_option quotPrecheck false
set_option cleanup.letToHave false
local notation "S" => Spec (CommRingCat.of ℂ)
local notation "Laur" => LaurentPolynomial ℂ
local notation "OnBase" X:max => StackOver.ofSlice (X).val (X).property.1 (X).property.2
local notation "K₁" => Localization (equivariantChowDenominators.{0} 1)
attribute [local instance] smallEtaleHasDerivedCategory

variable {r : Request}

local notation "pt₀" => (⟨schemeStack S, 𝟙 (schemeStack S).toSchPseudofunctor⟩ : StackOver S)
local notation "out(" Z ")" => (StackOver.Hom.mk' (Z).toBase (fun _ _ => rfl) : StackOver.Hom Z pt₀)

/-- Fixed obstruction theory, cone witness and integral on a component. -/
structure Fixed (R : StackOver S) (c : ConnectedComponents (StackPoints R.X)) where
  Z : StackOver S
  hZ : IsSeparatedDMFiniteType Z
  ι : StackOver.Hom Z R
  hi : IsStackConnectedComponentInclusion ι.left c
  hA : SmoothAlgebraicStackOfDimension pt₀ 0
  r₁ : ℕ
  r₀ : ℕ
  H : RelativePerfectObstructionTheory out(Z).left hZ.1 hA.1
  w : BehrendFantechiConeWitness (E := H) hZ hA out(Z) r₁ r₀
  v : rationalChowGroup Z.X (0 + (r₀ : ℤ) - r₁) →ₗ[ℚ] Laur

variable {R : StackOver S} {c : ConnectedComponents (StackPoints R.X)}

/-- The fixed virtual class. -/
def Fixed.V (f : Fixed R c) : rationalChowGroup f.Z.X (0 + (f.r₀ : ℤ) - f.r₁) :=
  behrendFantechiVirtualClass f.hZ f.hA out(f.Z) f.H f.w

/-- The inverse image used by the cycle partition. -/
structure Part (a : Tower r) (f : Fixed R c) (π : StackOver.Hom (OnBase a.X) R) where
  D : ClosedSubstack (OnBase a.X).X
  hD : ∀ (U : Scheme.{0}) (x : (OnBase a.X).X.toSchPseudofunctor.obj ⟨op U⟩),
    D.objects.prop ⟨op U⟩ x ↔ ∀ u : U,
      ConnectedComponents.mk (show StackPoints R.X from stackPointsMap π.left (StackPoints.ofObj x u)) = c
  hB : IsSeparatedDMFiniteType (D.toStackOver (OnBase a.X))
  ho : representableOpenImmersion (OnBase a.X).X.toSchPseudofunctor
    (D.toStackOver (OnBase a.X)).X.toSchPseudofunctor (D.inclusionOver (OnBase a.X)).left
  hp : IsProperMorphismDMStacks hB a.hX (D.inclusionOver (OnBase a.X))

variable {a : Tower r} {f : Fixed R c} {π : StackOver.Hom (OnBase a.X) R}

/-- A nonempty finite ordering cover split on an étale atlas. -/
structure Split (p : Part a f π) where
  q : StackOver.Hom (p.D.toStackOver (OnBase a.X)) f.Z
  comm : Nonempty (@Iso _ Pseudofunctor.StrongTrans.homCategory
    (q.left.vcomp f.ι.left) ((p.D.inclusionOver (OnBase a.X)).left.vcomp π.left))
  sq : IsTwoCartesian q.left (p.D.inclusionOver (OnBase a.X)).left f.ι.left π.left
  I : Type
  fin : Fintype I
  ne : Nonempty I
  U : Scheme.{0}
  b : StackInGroupoids.Hom (schemeStack U) f.Z.X
  et : IsRepresentableWith (HoldsViaSome @Etale) b
  surj : IsRepresentableWith (HoldsViaSome @Surjective) b
  rep : SpaceRep q.left b
  triv : Nonempty (Over.mk (yoneda.map (Sigma.desc fun _ : I => 𝟙 U)) ≅ Over.mk rep.toBase)
  proper : IsProperMorphismDMStacks p.hB f.hZ q
  flat : IsFlatMorphismDMStacks q.left
  pure : IsPureRelativeDimensionDMStacks q.left 0

variable {p : Part a f π}

/-- Compare the two classes on the actual open piece of the matching. -/
def Split.ClassEq (b : Split p) : Prop :=
  let B := p.D.toStackOver (OnBase a.X)
  let j := p.D.inclusionOver (OnBase a.X)
  let l := 0 + (f.r₀ : ℤ) - f.r₁
  ∃ hk : a.k = l,
    rationalChowReindex (X := B.X) hk (openChowRestriction p.hB a.hX j p.ho a.k a.V) =
    rationalChowReindex (X := B.X) (Int.add_zero l)
      (rationalChowFlatPullback p.hB f.hZ b.q b.flat 0 b.pure l f.V)

end HodgeAtoms.BigJAssembly
