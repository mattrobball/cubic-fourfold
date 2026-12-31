module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.stacks_chow_homotopy_bridge
public import HodgeAtoms.Nodes.«def».chow.stack_chow_scheme_hom
public import HodgeAtoms.Nodes.«def».chow.stack_rational_flat_pullback
public import HodgeAtoms.Nodes.«def».chow.stack_rational_pushforward
public import HodgeAtoms.Nodes.«def».chow.deformation_specialization_exists_public.rationalChowReindex
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.equivariant_qcoh_derived_category
public import HodgeAtoms.Nodes.«def».chow.equivariant_chow_coefficient_ring_public.point_chow.scheme_fundamental
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
public import TauCeti.AlgebraicGeometry.Morphisms.PureRelativeDimension
public import StacksFrontier.AlgebraicGeometry.Chow.FlatPullback.GeneralRationalEquivalence
public import StacksFrontier.AlgebraicGeometry.Chow.BivariantComposition.ProperPushforwardDescent
import HodgeAtoms.Nodes.«def».chow.deformation_specialization_exists_public.rationalChowReindex.api
import HodgeAtoms.Nodes.«def».chow.principal_cartier_chow_intersection_public.gysin_scheme_push
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.divisor_equation.cycle_fiber_integral.stabilization_pullback_evaluation_cycle_helpers
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.divisor_equation.cycle_fiber_integral.nodal_curve_family_fiber_integral.fiber_point_reduction.point_dual_reduction.flat_pullback_tauCeti
import StacksFrontier.AlgebraicGeometry.Chow.Bivariant.CompositeCommuting

public section

open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open HodgeAtoms.Chow.StacksHomotopyBridge
open scoped TensorProduct

namespace HodgeAtoms

universe u

variable {K : Type u} [Field K]

local notation "C₀" => Stacks.Chow.fieldChowSituation K
local notation "φ(" Z ", " n ")" => LinearMap.baseChange ℚ (AddMonoidHom.toIntLinearMap
  (AddMonoidHom.comp (AddEquiv.toAddMonoidHom (tauCeti_chowEquiv (X := Comma.left Z) (Comma.hom Z) n))
    (chowGroupSchemeStackHom K (Comma.left Z) n)))

/-- Extending scalars to the rational numbers respects composition of homomorphisms. -/
theorem trrRational_comp {A B D : Type*} [AddCommGroup A] [AddCommGroup B] [AddCommGroup D]
    (g : B →+ D) (f : A →+ B) (x : ℚ ⊗[ℤ] A) :
    (g.comp f).toIntLinearMap.baseChange ℚ x =
      g.toIntLinearMap.lTensor ℚ (f.toIntLinearMap.lTensor ℚ x) :=
  LinearMap.lTensor_comp_apply ℚ g.toIntLinearMap f.toIntLinearMap x

/-- A commutative square of homomorphisms stays commutative over the rational numbers. -/
theorem trrRational_square {A B B' D : Type*} [AddCommGroup A] [AddCommGroup B]
    [AddCommGroup B'] [AddCommGroup D] (g : B →+ D) (f : A →+ B) (g' : B' →+ D) (f' : A →+ B')
    (h : ∀ a, g (f a) = g' (f' a)) (x : ℚ ⊗[ℤ] A) :
    g.toIntLinearMap.lTensor ℚ (f.toIntLinearMap.lTensor ℚ x) =
      g'.toIntLinearMap.baseChange ℚ (f'.toIntLinearMap.lTensor ℚ x) := by
  have e : g.comp f = g'.comp f' := AddMonoidHom.ext h
  rw [← trrRational_comp, e, trrRational_comp]
  rfl

/-- The comparison of the rational Chow group of a scheme stack with the Chow group of the
scheme sends the top class of an integral scheme to its fundamental class. -/
theorem trrScheme_top (Z : Over (Spec (.of K))) [IsLocallyNoetherian Z.left]
    [LocallyOfFiniteType Z.hom] [LocallyOfFiniteType (Z.left ↘ Spec (.of K))]
    [AlgebraicGeometry.IsIntegral Z.left] (n : ℕ) (hn : topologicalKrullDim Z.left = n)
    (hZ : IsSeparatedDMFiniteType (schemeOverStack Z)) :
    φ(Z, (n : ℤ)) (closedSubstackFundamentalChowClass (schemeOverStack Z) hZ
      (ClosedSubstack.top (schemeOverStack Z).X) n) =
      (1 : ℚ) ⊗ₜ[ℤ] Stacks.Chow.fundamentalChowClass C₀ Z.hom n := by
  let S := (exists_addEquiv_chowGroup_schemeStack K Z.left n).choose
  let T := tauCeti_chowEquiv (X := Z.left) Z.hom n
  let J := Stacks.Chow.chowGroupEquivOfIso C₀ Z.hom Z.hom (𝟙 Z.left) (Category.id_comp _) n
  let c := Stacks.Chow.fundamentalChowClass C₀ Z.hom n
  let w := (S.trans (T.trans J)).symm c
  have h : closedSubstackFundamentalChowClass (schemeOverStack Z) hZ
      (ClosedSubstack.top (schemeOverStack Z).X) n = (1 : ℚ) ⊗ₜ[ℤ] w :=
    schemeStack_fundamentalChowClass_of_iso Z Z (𝟙 Z.left) (Category.id_comp _) hZ n hn
  have hJ : J c = c := (Stacks.Chow.chowGroupEquivOfIso_apply _ _ _ _ _ _ _).trans
    (Stacks.Chow.chowPushforwardOfIso_fundamentalChowClass _ _ _ _ _ _)
  have hw : J (T (S w)) = J c := ((S.trans (T.trans J)).apply_symm_apply c).trans hJ.symm
  have hS : chowGroupSchemeStackHom K Z.left n w = S w :=
    DFunLike.congr_fun (chowGroupSchemeStackHom_eq_chosen_toAddMonoidHom K Z.left n) w
  refine (congrArg _ h).trans ((LinearMap.baseChange_tmul _ _ _).trans ?_)
  exact congrArg (fun t => (1 : ℚ) ⊗ₜ[ℤ] t) ((congrArg T hS).trans (J.injective hw))

/-- The comparison of rational Chow groups of scheme stacks with Chow groups of schemes
commutes with proper pushforward. -/
theorem trrScheme_push (X Z : Over (Spec (.of K)))
    [IsLocallyNoetherian X.left] [IsLocallyNoetherian Z.left]
    [LocallyOfFiniteType X.hom] [LocallyOfFiniteType (X.left ↘ Spec (.of K))]
    [LocallyOfFiniteType Z.hom] [LocallyOfFiniteType (Z.left ↘ Spec (.of K))]
    (f : X ⟶ Z) [IsProper f.left] (n : ℤ)
    (hX : IsSeparatedDMFiniteType (schemeOverStack X))
    (hZ : IsSeparatedDMFiniteType (schemeOverStack Z))
    (q : StackOver.Hom (schemeOverStack X) (schemeOverStack Z))
    (hq : q.left = schemeStackMap f.left) (hp : IsProperMorphismDMStacks hX hZ q)
    (z : rationalChowGroup (schemeOverStack X).X n) :
    φ(Z, n) (chowProperPushforward K n hX hZ q hp z) =
      (Stacks.Chow.properChowPushforward C₀ X.hom Z.hom f.left (Over.w f) n
        (Stacks.Chow.properPushforwardDescends _ _ _ _ _ _)).toIntLinearMap.baseChange ℚ
        (φ(X, n) z) := by
  have h := chowGroupSchemeStackHom_properPushforward K X Z f n hX hZ q hq hp z
  refine (trrRational_comp _ _ _).trans ((congrArg _ h).trans ?_)
  refine (trrRational_square _ _
    (Stacks.Chow.properChowPushforward C₀ X.hom Z.hom f.left (Over.w f) n
      (Stacks.Chow.properPushforwardDescends _ _ _ _ _ _))
    (tauCeti_chowEquiv (X := X.left) X.hom n).toAddMonoidHom
    (fun β => tauCeti_chowEquiv_map_proper f n β) _).trans ?_
  exact congrArg _ (trrRational_comp _ _ _).symm

/-- The comparison of rational Chow groups of scheme stacks with Chow groups of schemes
commutes with flat pullback, read in any equal degree. -/
theorem trrScheme_flat (X Z : Over (Spec (.of K)))
    [IsLocallyNoetherian X.left] [IsLocallyNoetherian Z.left]
    [LocallyOfFiniteType X.hom] [LocallyOfFiniteType (X.left ↘ Spec (.of K))]
    [LocallyOfFiniteType Z.hom] [LocallyOfFiniteType (Z.left ↘ Spec (.of K))]
    (f : X ⟶ Z) [Flat f.left] [LocallyOfFiniteType f.left] (d : ℕ)
    [PureRelativeDimension d f.left]
    (hrel : Stacks.AlgebraicGeometry.RelativeDimension f.left d) (n m : ℤ) (h : n + d = m)
    (hX : IsSeparatedDMFiniteType (schemeOverStack X))
    (hZ : IsSeparatedDMFiniteType (schemeOverStack Z))
    (g : StackOver.Hom (schemeOverStack X) (schemeOverStack Z))
    (hg : g.left = schemeStackMap f.left) (hf : IsFlatMorphismDMStacks g.left)
    (hd : IsPureRelativeDimensionDMStacks g.left d)
    (z : rationalChowGroup (schemeOverStack Z).X n) :
    φ(X, m) (rationalChowReindex h (rationalChowFlatPullback hX hZ g hf d hd n z)) =
      ((Stacks.Chow.chowGroupDegreeEquiv C₀ X.hom h).toAddMonoidHom.comp
        (Stacks.Chow.flatPullbackChowOfRelativeDimension C₀ X.hom Z.hom f.left (Over.w f) d
          hrel n)).toIntLinearMap.baseChange ℚ (φ(Z, n) z) := by
  subst h
  refine (congrArg _ (rationalChowReindex_rfl _)).trans ?_
  have h := chowGroupSchemeStackHom_flatPullback K f.left d n hX hZ g hg hf hd z
  refine (trrRational_comp _ _ _).trans ((congrArg _ h).trans ?_)
  refine (trrRational_square _ _
    ((Stacks.Chow.chowGroupDegreeEquiv C₀ X.hom (k := n + d) (l := n + d) rfl).toAddMonoidHom.comp
      (Stacks.Chow.flatPullbackChowOfRelativeDimension C₀ X.hom Z.hom f.left (Over.w f) d hrel n))
    (tauCeti_chowEquiv (X := Z.left) Z.hom n).toAddMonoidHom
    (fun β => (tauCeti_chowEquiv_flatPullback f.left d n β).trans
      (Stacks.Chow.chowGroupDegreeEquiv_self C₀ X.hom (k := n + d) rfl _).symm) _).trans ?_
  exact congrArg _ (trrRational_comp _ _ _).symm

/-- The comparison of the Chow group of a scheme stack with the Chow group of the scheme is
bijective, also over the rational numbers. -/
theorem trrScheme_equiv (Z : Over (Spec (.of K))) [IsLocallyNoetherian Z.left]
    [LocallyOfFiniteType Z.hom] [LocallyOfFiniteType (Z.left ↘ Spec (.of K))] (n : ℤ) :
    (∃ E : Stack.ChowGroup (schemeStack Z.left) n ≃+ Stacks.Chow.chowGroup C₀ Z.hom n,
      ∀ z, E z = tauCeti_chowEquiv (X := Z.left) Z.hom n (chowGroupSchemeStackHom K Z.left n z)) ∧
    Function.Injective φ(Z, n) := by
  let E := (exists_addEquiv_chowGroup_schemeStack K Z.left n).choose.trans
    (tauCeti_chowEquiv (X := Z.left) Z.hom n)
  have hE (z) : E z =
      tauCeti_chowEquiv (X := Z.left) Z.hom n (chowGroupSchemeStackHom K Z.left n z) :=
    congrArg (tauCeti_chowEquiv (X := Z.left) Z.hom n)
      (DFunLike.congr_fun (chowGroupSchemeStackHom_eq_chosen_toAddMonoidHom K Z.left n) z).symm
  refine ⟨⟨E, hE⟩, ?_⟩
  have e : (tauCeti_chowEquiv (X := Z.left) Z.hom n).toAddMonoidHom.comp
      (chowGroupSchemeStackHom K Z.left n) = E.toAddMonoidHom :=
    AddMonoidHom.ext fun z => (hE z).symm
  rw [e]
  exact (LinearEquiv.lTensor ℚ E.toIntLinearEquiv).injective

end HodgeAtoms
