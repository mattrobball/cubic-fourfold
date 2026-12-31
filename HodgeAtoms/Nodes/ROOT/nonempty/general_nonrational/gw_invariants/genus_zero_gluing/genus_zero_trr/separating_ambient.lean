module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.node_class
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.scheme_approximation
public import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.rational_section_pullback
public import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.first_chern_chow_operation
public import HodgeAtoms.Nodes.«def».chow.stack_rational_pushforward
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.expected_dimension_and_chow_degree.is_fundamental_rational_class

public section
open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans Classical
namespace HodgeAtoms
open Stack
set_option backward.isDefEq.respectTransparency false

set_option quotPrecheck false
local notation "H₂(" Y ")" =>
  AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint (SmoothProjectiveComplexVariety.over Y))
local notation "M(" Y "," n "," β ")" => stableMapDMRealization Y n β
local notation "Cell(" Y "," X ";" f "," g ")" => @Iso _
  (Pseudofunctor.StrongTrans.homCategory
    (F := StackInGroupoids.toSchPseudofunctor Y) (G := StackInGroupoids.toSchPseudofunctor X)) f g
/-- The composite of two maps of stacks over the base. -/
local notation "cmp(" f "," g ";" X "," Z ")" =>
  ((show StackOver.toOver X ⟶ StackOver.toOver Z from f ≫ g) : StackOver.Hom X Z)

/-- **A smoothing family with the divisor of the separating nodes.** The universal curve over the
stable maps with `s + 3` marks is embedded in a smoothing family over a smooth base. The stack `S` is
the open and closed part of the nodes of this family that separate the first mark from the next two.
On the base, the cotangent line at the first mark is represented by the image of `S`. -/
structure TrrSeparatingAmbient (Y : SmoothProjectiveComplexVariety) (β : H₂(Y)) (s : ℕ)
    (e : ∀ I : Finset (Fin s),
      OneNodeMarks (Fin.last (I.card + 1)) (0 : Fin (Iᶜ.card + 3)) ≃ Fin (s + 3))
    (hM : IsSeparatedDMFiniteType M(Y,(s + 3),β)) where
  /-- The universal curve. -/
  pres : StableMapMarkedCotangentPresentation Y (s + 3) β hM.1
  π : StackOver.Hom ⟨pres.U, pres.π.vcomp M(Y,(s + 3),β).toBase⟩ M(Y,(s + 3),β)
  π_eq : π.left = pres.π
  curveDM : IsSeparatedDMFiniteType ⟨pres.U, pres.π.vcomp M(Y,(s + 3),β).toBase⟩
  flat : IsFlatMorphismDMStacks π.left
  one : IsPureRelativeDimensionDMStacks π.left 1
  /-- The smoothing family. -/
  ambient : GWSmoothingAmbient π
  familyFlat : IsFlatMorphismDMStacks ambient.family.left
  familyOne : IsPureRelativeDimensionDMStacks ambient.family.left 1
  dim : ℤ
  smooth : SmoothAlgebraicStackOfDimension ambient.base dim
  approximations : HasSchemeApproximations ambient.family
  /-- The separating nodes. -/
  S : StackOver (Spec (.of ℂ))
  sepDM : IsSeparatedDMFiniteType S
  σ : StackOver.Hom S ambient.nodes
  closed : HodgeAtoms.Stack.IsClosedImmersion σ.left
  isOpen : representableOpenImmersion ambient.nodes.X.toSchPseudofunctor S.X.toSchPseudofunctor σ.left
  regular : IsStackRegularClosedImmersionOfCodimension 2 cmp(σ,ambient.inc;S,ambient.total).left
  proper : IsProperMorphismDMStacks sepDM ambient.baseDM
    cmp(cmp(σ,ambient.inc;S,ambient.total),ambient.family;S,ambient.base)
  separating : ∀ (K : Type) [Field K] [IsAlgClosed K] (k : Spec (.of K) ⟶ Spec (.of ℂ))
    (ν : StackOver.Hom (schemeOverStack (Over.mk k))
      ⟨pres.U, pres.π.vcomp M(Y,(s + 3),β).toBase⟩),
    (∃ w : StackOver.Hom (schemeOverStack (Over.mk k)) S,
      Nonempty (Cell((schemeOverStack (Over.mk k)).X, ambient.total.X;
        w.left.vcomp cmp(σ,ambient.inc;S,ambient.total).left, ν.left.vcomp ambient.toTotal.left))) ↔
    ∃ (I : Finset (Fin s)) (δ₁ δ₂ : H₂(Y))
      (x : StackOver.Hom (schemeOverStack (Over.mk k)) M(Y,(I.card + 2),δ₁))
      (y : StackOver.Hom (schemeOverStack (Over.mk k)) M(Y,(Iᶜ.card + 3),δ₂))
      (g : StackOver.Hom (schemeOverStack (Over.mk k)) M(Y,(s + 3),β))
      (G : OneNodeCutGluing Y (Fin.last (I.card + 1)) (0 : Fin (Iᶜ.card + 3)) (e I) x y g),
      G.IsNode pres ν.left
  /-- The cotangent line at the first mark, on the base of the smoothing family. -/
  line : SheafOfModules.{1} (structureSheaf ambient.base.X.toSchPseudofunctor)
  invertible : TauCeti.SheafOfModules.IsInvertible
    (R := structureSheaf ambient.base.X.toSchPseudofunctor) line
  line_iso : Nonempty (rationalSectionPullbackTarget ambient.toBase.left hM.1 ambient.baseDM.1 line ≅
    stableMapPsiPowerCotangentModule Y (s + 3) β hM.1
      (chosenStableMapMarkedCotangentPresentation Y (s + 3) β hM.1) 0)
  baseClass : rationalChowGroup ambient.base.X dim
  base_fundamental : IsFundamentalRationalClass ambient.base ambient.baseDM dim baseClass
  sepClass : rationalChowGroup S.X (dim - 1)
  sep_fundamental : IsFundamentalRationalClass S sepDM (dim - 1) sepClass
  divisor : firstChernChowOperation ambient.base ambient.baseDM line dim baseClass =
    chowProperPushforward ℂ (dim - 1) sepDM ambient.baseDM _ proper sepClass

end HodgeAtoms
