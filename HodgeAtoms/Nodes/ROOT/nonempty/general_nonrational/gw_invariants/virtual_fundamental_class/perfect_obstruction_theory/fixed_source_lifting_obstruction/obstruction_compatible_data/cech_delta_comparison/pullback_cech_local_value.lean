module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.fixed_source_lifting_obstruction.obstruction_compatible_data.cech_delta_comparison.degree_zero_restriction
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.fixed_source_lifting_obstruction.obstruction_compatible_data.cech_delta_comparison.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.fixed_source_lifting_obstruction.etale_chart_coefficient_base_change.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.fixed_source_lifting_obstruction.obstruction_class.with_terminal
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.fixed_source_lifting_obstruction.obstruction_class.chart_finite_products
import HodgeAtoms.Blueprint.Attr

public section

open CategoryTheory Limits Opposite AlgebraicGeometry
  TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces

namespace HodgeAtoms.Stack

open HodgeAtoms.PseudoTorsor

universe u

set_option quotPrecheck false

local notation "Et" X => schemeObjectSite (ofAlgSpace X).toSchPseudofunctor
local notation "Charts" X => InducedCategory (AlgebraicSpaceEtaleObject (ofAlgSpace X).toSchPseudofunctor)
  (fun A : SchemeChartEtaleObjectData (ofAlgSpace X).toSchPseudofunctor => A.object)

/-- The local value at the basepoint of the member `U i` of the image under `S.g` of a
degree-zero Čech cochain `t` of the Čech complex of the Čech presheaf of the resolution
`S`: the identity of `WithTerminal.incl.obj (U i)` lifted to the product over `Fin 1`,
mapped to the value at the product square of `S.X₃`, projected to the component over
`b = fun _ => i`. This is the atom appearing in the local equation for `qΓ` satisfied
by the arguments of `derivedCechClass_eq_delta_of_cech_lift`. -/
noncomputable abbrev localChainValueAtom
    {X₂ : AlgSpace.{u}}
    (S₂ : ShortComplex (Sheaf (Et X₂) AddCommGrpCat.{u + 1}))
    [HasFiniteProducts (WithTerminal (Charts X₂))]
    {ι₂ : Type u} (U₂ : ι₂ → Charts X₂) (i : ι₂)
    (t : ((cechComplexFunctor (WithTerminal.incl.obj ∘ U₂)).obj
        (HodgeAtoms.siteCechPresheaf.obj S₂.X₂)).X 0) :=
  (HodgeAtoms.siteCechPresheaf.obj S₂.X₃).map
    (Pi.lift (fun _ : Fin 1 => 𝟙 (WithTerminal.incl.obj (U₂ i)))).op
    (Pi.π (fun b : Fin 1 → ι₂ =>
      (HodgeAtoms.siteCechPresheaf.obj S₂.X₃).obj (op (∏ᶜ fun j : Fin 1 =>
        WithTerminal.incl.obj (U₂ (b j))))) (fun _ => i)
      (((cechComplexFunctor (WithTerminal.incl.obj ∘ U₂)).map
        (HodgeAtoms.siteCechPresheaf.map S₂.g)).f 0 t))

/-- On a product square `W` mapping to a member `U₂ β` of a cover of `X₂`, the restriction
to `p₁(W)` of the class on `X₁` obtained from the class of `qΓ` by pulling back along the
chart inverse image and mapping by `ψ.τ₃` is `ψ.τ₃` applied to the chart unit of the
restriction along `τ` of the local value of the image of the Čech zero-cochain `t` under
`S₂.g`. This is the local equation that the affine product squares satisfy for the inputs
of `derivedCechClass_eq_delta_of_cech_lift`; the only input from geometry is
`hZeroEquivGamma_map_pullback_restrict`. -/
theorem hZeroEquivGamma_map_pullback_restrict_localValue
    {X₁ X₂ : AlgSpace.{u}} (c : X₁ ⟶ X₂)
    [((etaleChartAbelianPullbackData X₁ X₂ c).inverseImage).Additive]
    [PreservesFiniteLimits (etaleChartAbelianPullbackData X₁ X₂ c).inverseImage]
    [PreservesFiniteColimits (etaleChartAbelianPullbackData X₁ X₂ c).inverseImage]
    [HasExt.{u + 1} (Sheaf (Et X₁) AddCommGrpCat.{u + 1})]
    [HasExt.{u + 1} (Sheaf (Et X₂) AddCommGrpCat.{u + 1})]
    [HasFiniteProducts (WithTerminal (Charts X₂))]
    (κ : (etaleChartAbelianPullbackData X₁ X₂ c).inverseImage.obj
        ((constantSheaf (Et X₂) AddCommGrpCat.{u + 1}).obj (AddCommGrpCat.of (ULift.{u + 1} ℤ))) ≅
      ((constantSheaf (Et X₁) AddCommGrpCat.{u + 1}).obj (AddCommGrpCat.of (ULift.{u + 1} ℤ))))
    (hκ : etaleChartIntegerUnitTarget X₁ X₂ c ≫
        (etaleChartAbelianPullbackData X₁ X₂ c).chartUnit
          ((constantSheaf (Et X₂) AddCommGrpCat.{u + 1}).obj (AddCommGrpCat.of (ULift.{u + 1} ℤ))) ≫
        Functor.whiskerLeft (inverseImageSquareCategory X₁ X₂ c).2.1.op κ.hom.hom =
      etaleChartIntegerUnitSource X₁ X₂ c)
    {S₂ : ShortComplex (Sheaf (Et X₂) AddCommGrpCat.{u + 1})}
    [Injective S₂.X₂]
    (_hS₂ : S₂.ShortExact)
    {S₁ : ShortComplex (Sheaf (Et X₁) AddCommGrpCat.{u + 1})}
    (ψ : S₂.map (etaleChartAbelianPullbackData X₁ X₂ c).inverseImage ⟶ S₁)
    {ι₂ : Type u} (U₂ : ι₂ → Charts X₂)
    (t : ((cechComplexFunctor (WithTerminal.incl.obj ∘ U₂)).obj
        (HodgeAtoms.siteCechPresheaf.obj S₂.X₂)).X 0)
    (qΓ : (Sheaf.Γ (Et X₂) AddCommGrpCat.{u + 1}).obj S₂.X₃)
    (hqΓ : ∀ i, S₂.X₃.ΓRes (op (U₂ i)) qΓ = localChainValueAtom S₂ U₂ i t)
    (D : Sheaf.H S₂.X₃ 0)
    (hD : hZeroEquivGamma.{u + 1, 0, u + 1, u + 1} S₂.X₃ D = qΓ)
    (W : (inverseImageSquareCategory X₁ X₂ c).1)
    (β : ι₂)
    (τ : ((inverseImageSquareCategory X₁ X₂ c).2.2).obj W ⟶ U₂ β) :
    S₁.X₃.ΓRes (op ((inverseImageSquareCategory X₁ X₂ c).2.1.obj W))
      (hZeroEquivGamma.{u + 1, 0, u + 1, u + 1} S₁.X₃
        (Sheaf.H.map ψ.τ₃ 0
          (Sheaf.H.pullback (etaleChartAbelianPullbackData X₁ X₂ c).inverseImage
            κ.inv S₂.X₃ 0 D))) =
    ψ.τ₃.hom.app (op ((inverseImageSquareCategory X₁ X₂ c).2.1.obj W))
      (((etaleChartAbelianPullbackData X₁ X₂ c).chartUnit S₂.X₃).app (op W)
        (S₂.X₃.obj.map τ.op (localChainValueAtom S₂ U₂ β t))) := by
  classical
  have key := hZeroEquivGamma_map_pullback_restrict c κ hκ ψ.τ₃ W D
  rw [hD] at key
  have hΓres := congrArg (fun f => (ConcreteCategory.hom f) qΓ)
    (Sheaf.ΓRes_map S₂.X₃ τ.op)
  rw [ConcreteCategory.comp_apply] at hΓres
  rw [← hΓres, hqΓ β] at key
  exact key

end HodgeAtoms.Stack
