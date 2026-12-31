module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.descended_moving_bundle.conormal_presents
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.descended_moving_bundle.dual_pullback
import HodgeAtoms.Nodes.«def».chow.virtual_localization.descended_moving_bundle.conormal_values
import HodgeAtoms.Nodes.«def».chow.virtual_localization.stack_conormal_surjection.composition

/-!
# The pullback of a value of a conormal surjection
-/

public section

open AlgebraicGeometry CategoryTheory Limits Opposite TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open TauCeti.SheafOfModules (ringCatSheaf)
open CategoryTheory.Pseudofunctor
open scoped Bicategory Pseudofunctor.StrongTrans MonObj

namespace HodgeAtoms

universe u

set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false
set_option quotPrecheck false
set_option autoImplicit false

variable {Z : StackInGroupoids.{u}} (N : StackFiniteLocallyFreeModule Z)

/-- The pullback along an arrow `e : x' ⟶ x`, with a Cartesian square of closed immersions, of a map from the
dual of `N` at `x` to the conormal sheaf at `x`. -/
noncomputable def conormalValue {x' x : Pseudofunctor.CoGrothendieck Z.toSchPseudofunctor} (e : x' ⟶ x)
    {T' T : Scheme.{u}} {i' : x'.base ⟶ T'} {i : x.base ⟶ T} [AlgebraicGeometry.IsClosedImmersion i']
    [AlgebraicGeometry.IsClosedImmersion i] {ρ : T' ⟶ T} (sq : IsPullback i' e.base ρ i)
    (q : (N.pullback x).dual.obj ⟶ i.conormal.obj) : (N.pullback x').dual.obj ⟶ i'.conormal.obj :=
  (dualPullbackIsoOfIso e.base (N.pullback x) (N.pullback x') (stackFiniteLocallyFree_trans N e)).inv ≫
    (Scheme.Modules.pullback e.base).map q ≫ conormalCartesianMap sq

/-- The defining formula of `conormalValue`. -/
theorem conormalValue_eq {x' x : Pseudofunctor.CoGrothendieck Z.toSchPseudofunctor} (e : x' ⟶ x)
    {T' T : Scheme.{u}} {i' : x'.base ⟶ T'} {i : x.base ⟶ T} [AlgebraicGeometry.IsClosedImmersion i']
    [AlgebraicGeometry.IsClosedImmersion i] {ρ : T' ⟶ T} (sq : IsPullback i' e.base ρ i)
    (q : (N.pullback x).dual.obj ⟶ i.conormal.obj) : conormalValue N e sq q =
  (dualPullbackIsoOfIso e.base (N.pullback x) (N.pullback x') (stackFiniteLocallyFree_trans N e)).inv ≫
    (Scheme.Modules.pullback e.base).map q ≫ conormalCartesianMap sq := by
  rfl

/-- Equal pullbacks stay equal after a further pullback. -/
theorem conormalValue_eq_of_comp
    {x'' x' x₁ x₂ : Pseudofunctor.CoGrothendieck Z.toSchPseudofunctor} (f : x'' ⟶ x')
    (g₁ : x' ⟶ x₁) (g₂ : x' ⟶ x₂) {T₁ T₂ T' T'' : Scheme.{u}} {i₁ : x₁.base ⟶ T₁}
    {i₂ : x₂.base ⟶ T₂} {i' : x'.base ⟶ T'} {i'' : x''.base ⟶ T''}
    [AlgebraicGeometry.IsClosedImmersion i₁] [AlgebraicGeometry.IsClosedImmersion i₂] [AlgebraicGeometry.IsClosedImmersion i']
    [AlgebraicGeometry.IsClosedImmersion i''] {r₁ : T' ⟶ T₁} {r₂ : T' ⟶ T₂} {r' : T'' ⟶ T'}
    (sq₁ : IsPullback i' g₁.base r₁ i₁) (sq₂ : IsPullback i' g₂.base r₂ i₂)
    (sq' : IsPullback i'' f.base r' i') {q₁ : (N.pullback x₁).dual.obj ⟶ i₁.conormal.obj}
    {q₂ : (N.pullback x₂).dual.obj ⟶ i₂.conormal.obj}
    (h : conormalValue N g₁ sq₁ q₁ = conormalValue N g₂ sq₂ q₂)
    (h₁ : x'' ⟶ x₁) (hh₁ : h₁ = f ≫ g₁) (h₂ : x'' ⟶ x₂) (hh₂ : h₂ = f ≫ g₂)
    {ρ₁ : T'' ⟶ T₁} {ρ₂ : T'' ⟶ T₂} (hρ₁ : ρ₁ = r' ≫ r₁) (hρ₂ : ρ₂ = r' ≫ r₂)
    (sq₁' : IsPullback i'' h₁.base ρ₁ i₁) (sq₂' : IsPullback i'' h₂.base ρ₂ i₂) :
    conormalValue N h₁ sq₁' q₁ = conormalValue N h₂ sq₂' q₂ := by
  rw [conormalValue_eq, conormalValue_eq] at h ⊢
  exact conormal_pullback_eq_of_comp N f g₁ g₂ sq₁ sq₂ sq' h h₁ hh₁ h₂ hh₂ hρ₁ hρ₂ sq₁' sq₂'

/-- Let `r : x ⟶ B` be an isomorphism of points over closed immersions and let `a : B ⟶ A`. If the
pullbacks to `x` of maps `qB` and `qA` to the conormal sheaves both agree with the pullback of a map at a
third point, then `qB` is the pullback of `qA` along `a`. -/
theorem conormalValue_eq_of_chain {x B A A₁ : Pseudofunctor.CoGrothendieck Z.toSchPseudofunctor} (r : x ⟶ B)
    (a : B ⟶ A) (σ₁ : x ⟶ A₁) (σ : x ⟶ A) (h : r ≫ a = σ) {Tx TB TA T₁ : Scheme.{u}} {ix : x.base ⟶ Tx}
    {iB : B.base ⟶ TB} {iA : A.base ⟶ TA} {i₁ : A₁.base ⟶ T₁} [AlgebraicGeometry.IsClosedImmersion ix]
    [AlgebraicGeometry.IsClosedImmersion iB] [AlgebraicGeometry.IsClosedImmersion iA] [AlgebraicGeometry.IsClosedImmersion i₁]
    {r' : Tx ⟶ TB} {a' : TB ⟶ TA} {σ₁' : Tx ⟶ T₁} {σ' : Tx ⟶ TA} [IsIso r'] [IsIso r.base]
    (h' : r' ≫ a' = σ') (sqB : IsPullback ix r.base r' iB)
    (sq : IsPullback iB a.base a' iA) (sq₁ : IsPullback ix σ₁.base σ₁' i₁)
    (sqA : IsPullback ix σ.base σ' iA) {qB : (N.pullback B).dual.obj ⟶ iB.conormal.obj}
    {qA : (N.pullback A).dual.obj ⟶ iA.conormal.obj} {q₁ : (N.pullback A₁).dual.obj ⟶ i₁.conormal.obj}
    (h₁ : conormalValue N r sqB qB = conormalValue N σ₁ sq₁ q₁)
    (h₂ : conormalValue N σ₁ sq₁ q₁ = conormalValue N σ sqA qA) : qB = conormalValue N a sq qA := by
  have h₃ := h₁.trans h₂
  rw [conormalValue_eq, conormalValue_eq] at h₃
  rw [conormalValue_eq]
  exact conormal_pullback_injective N r sqB (h₃.trans
    (dual_to_conormal_pullback_comp N r a sq sqB σ h.symm h'.symm sqA qA).symm)

end HodgeAtoms
