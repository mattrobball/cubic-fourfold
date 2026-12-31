module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.coincidence_triangle
import HodgeAtoms.Nodes.«def».stack_layer.scheme_stack.hom_schemeStack_eq_of_iso
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.instSubsingletonHom_CategoryObjLocallyDiscreteOppositeCatPre

public section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces DerivedCategory
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack
attribute [local instance] smallEtaleHasDerivedCategory
set_option backward.isDefEq.respectTransparency false

local notation "Cell(" Y "," X ";" f "," g ")" => @Iso _
  (Pseudofunctor.StrongTrans.homCategory
    (F := StackInGroupoids.toSchPseudofunctor Y) (G := StackInGroupoids.toSchPseudofunctor X)) f g
local notation "Mod[" X "]" => DifferentialStackModules X
local notation "SDM" T:max => algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj T)
local notation "deg(" X "," n ")" => singleFunctor (DifferentialStackModules X) n

/-- The triangle of a coincidence locus depends on the two maps to `Y` only up to isomorphism. The
complex `G` can be replaced by an isomorphic one, and the second lift stays the same. -/
theorem CoincidenceTriangle.exists_of_iso {Q W D : StackInGroupoids.{0}} {S Y : Scheme.{0}}
    {hW : IsDeligneMumford W} {hQ : IsDeligneMumford Q} {hD : IsAlgebraicStack D}
    {hS : IsAlgebraicStack (schemeStack S)} {p : StackInGroupoids.Hom W D}
    {E : RelativePerfectObstructionTheory p hW hD} {G G' : DerivedCategory Mod[Q]}
    {t₁ t₂ : StackInGroupoids.Hom W (schemeStack Y)} {y : StackInGroupoids.Hom (schemeStack Y) (schemeStack S)}
    {d : StackInGroupoids.Hom D (schemeStack S)} {g : StackInGroupoids.Hom Q W}
    {u : StackInGroupoids.Hom Q (schemeStack Y)}
    {ε₁ : Cell(Q, schemeStack Y; g.vcomp t₁, u)} {ε₂ : Cell(Q, schemeStack Y; g.vcomp t₂, u)}
    {d₁ : Cell(W, schemeStack S; t₁.vcomp y, p.vcomp d)}
    {d₂ : Cell(W, schemeStack S; t₂.vcomp y, p.vcomp d)}
    {A : RelativeDmCotangentPresentation y} {Ω : Mod[schemeStack Y]}
    {φ : (deg(schemeStack Y,0)).obj Ω ≅ A.cotangentObject (SDM Y) hS}
    (tri : CoincidenceTriangle hQ hS E G t₁ t₂ y d g u ε₁ ε₂ d₁ d₂ A φ)
    (ζ : G ≅ G') {s₁ s₂ : StackInGroupoids.Hom W (schemeStack Y)} (κ₁ : Nonempty (Cell(W, schemeStack Y; t₁, s₁)))
    (κ₂ : Nonempty (Cell(W, schemeStack Y; t₂, s₂)))
    (η₁ : Cell(Q, schemeStack Y; g.vcomp s₁, u)) (η₂ : Cell(Q, schemeStack Y; g.vcomp s₂, u))
    (c₁ : Cell(W, schemeStack S; s₁.vcomp y, p.vcomp d))
    (c₂ : Cell(W, schemeStack S; s₂.vcomp y, p.vcomp d)) :
    ∃ tri' : CoincidenceTriangle hQ hS E G' s₁ s₂ y d g u η₁ η₂ c₁ c₂ A φ,
      tri'.ω₂ = tri.ω₂ ∧ tri'.j = tri.j ≫ ζ.hom := by
  -- Two-cells between maps to a scheme stack are unique: the fibres are discrete.
  have hcell : ∀ {X : StackInGroupoids.{0}} {T : Scheme.{0}}
      {f g : StackInGroupoids.Hom X (schemeStack T)}
      (α β : Cell(X, schemeStack T; f, g)), α = β := by
    intro X T f g α β
    apply Iso.ext
    apply Pseudofunctor.StrongTrans.homCategory.ext
    intro b
    apply Cat.Hom₂.ext
    apply NatTrans.ext
    funext x
    obtain ⟨b⟩ := b
    exact (instSubsingletonHomαCategoryObjLocallyDiscreteOppositeCatPresheafPseudofunctorMkOp
      (T := b.unop) (F := yoneda.obj T)
      (M := (f.app (.mk b)).toFunctor.obj x)
      (N := (g.app (.mk b)).toFunctor.obj x)).elim _ _
  obtain ⟨κ₁⟩ := κ₁
  obtain ⟨κ₂⟩ := κ₂
  have hs₁ : t₁ = s₁ := hom_schemeStack_eq_of_iso κ₁
  have hs₂ : t₂ = s₂ := hom_schemeStack_eq_of_iso κ₂
  subst hs₁
  subst hs₂
  have hη₁ : η₁ = ε₁ := hcell η₁ ε₁
  have hη₂ : η₂ = ε₂ := hcell η₂ ε₂
  have hc₁ : c₁ = d₁ := hcell c₁ d₁
  have hc₂ : c₂ = d₂ := hcell c₂ d₂
  subst hη₁
  subst hη₂
  subst hc₁
  subst hc₂
  refine ⟨{ tri with j := tri.j ≫ ζ.hom, δ := ζ.inv ≫ tri.δ, triangle := ?_ },
    rfl, rfl⟩
  exact CategoryTheory.Pretriangulated.isomorphic_distinguished _ tri.triangle _
    (CategoryTheory.Pretriangulated.Triangle.isoMk _ _ (Iso.refl _) (Iso.refl _) ζ.symm
      (by simp) (by simp) (by simp))

end HodgeAtoms.Stack
