module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.universal_cotangent_morphism_base_change
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.mixed_reduction.trace_normal
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.cotangent_pair
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.coinduced_module.squares
import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.is_representable_with_fst
import HodgeAtoms.Nodes.«def».chow.is_two_cartesian_swap
public noncomputable section
open CategoryTheory CategoryTheory.Sheaf MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal
open AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms
namespace Stack
set_option cleanup.letToHave false
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image

open HodgeAtoms.Nodes.«def».stack_layer.slice_extension

attribute [local instance] smallEtaleHasDerivedCategory _root_.Child1
attribute [local instance] derived_monoidal_structure derived_symmetric_monoidal_tensor

set_option backward.isDefEq.respectTransparency false

local notation "Ret[" X "]" => structureSheafCommRing (StackInGroupoids.toSchPseudofunctor X)
local notation "Der[" X "]" => DerivedCategory (DifferentialStackModules X)
local notation "E[" f "," hS "," hX "]" => inducedEtaleRingedToposMorphism f hS hX
local notation "Square[" Y ";" k "," p ";" f "," a "]" =>
  @HodgeAtoms.Stack.TwoCartesianSquareAt _ _ _ _ _ Y f a k p


/-- On any finite type separated DM test of the original universal curve,
the direct image mate is invertible and both normalized traces agree uniquely. -/
theorem nodalTraceBaseMate
    {U M : StackInGroupoids.{0}} (π : StackInGroupoids.Hom U M)
    (hU : IsDeligneMumford U) (hM : IsDeligneMumford M)
    {B C : StackInGroupoids.{0}} (p : StackInGroupoids.Hom M B)
    (q : StackInGroupoids.Hom C B) (p₀ : StackInGroupoids.Hom U C)
    (e₀ : @Iso _ (Pseudofunctor.StrongTrans.homCategory
      (F := U.toSchPseudofunctor) (G := B.toSchPseudofunctor)) (π.vcomp p) (p₀.vcomp q))
    (hB : IsAlgebraicStack B) (hC : IsAlgebraicStack C)
    (P : RelativeDmCotangentPresentation p) (P₀ : RelativeDmCotangentPresentation p₀)
    {tr : SchemeNodalTraceFamily.{0}} (system : NodalTraceDescentSystem tr)
    (hc : hasAffineNodalSchemeCharts π)
    (A : Der[U]) (d : A ⟶ P₀.cotangentObject hU hC)
    (c : (dmStackDerivedPullback π hM hU).obj (P.cotangentObject hM hB) ⟶
      P₀.cotangentObject hU hC)
    (φ : (unboundedTotalDirectImage E[π,hM,hU]).obj
      (A ⊗ (DerivedCategory.singleFunctor (DifferentialStackModules U) (-1)).obj
        (system.descent π hU hM hc).data.line) ⟶ P.cotangentObject hM hB)
    (hφ : UniversalCotangentMorphismBaseChange π hU hM p q p₀ e₀ hB hC P P₀ system hc A d c φ)
    (hs : ∀ (T : Scheme.{0}) (t : StackInGroupoids.Hom (schemeStack T) M),
      ∃ (R : SpaceRep π t) (C : Scheme.{0}), Nonempty (R.space ≅ yoneda.obj C))
    (htr : IsNormalizedSchemeTraceFamily tr)
    {tr' : SchemeNodalTraceFamily.{0}} (htr' : IsNormalizedSchemeTraceFamily tr')
    (system' : NodalTraceDescentSystem tr')
    {T : StackOver (Spec (.of ℂ))} {V : StackInGroupoids.{0}}
    (g : StackInGroupoids.Hom T.X M) (k : StackInGroupoids.Hom V U)
    (π' : StackInGroupoids.Hom V T.X) (sq : Square[V.toSchPseudofunctor; k, π'; π, g])
    (hT : IsSeparatedDMFiniteType T) (hV : IsDeligneMumford V) :
    ∃ hc' : hasAffineNodalSchemeCharts π',
      IsIso (nodalCartesianDerivedComparison sq hU hM hV hT.1
        (A ⊗ (DerivedCategory.singleFunctor (DifferentialStackModules U) (-1)).obj
          (system.descent π hU hM hc).data.line)) ∧
      let D₁ := (system'.descent π' hV hT.1 hc').data
      let D₂ := (system.descent π' hV hT.1 hc').data
      ∃! b : (DerivedCategory.singleFunctor (DifferentialStackModules V) (-1)).obj D₁.line ≅
            (DerivedCategory.singleFunctor (DifferentialStackModules V) (-1)).obj D₂.line,
        (unboundedTotalDirectImage E[π',hT.1,hV]).map b.hom ≫
          (D₂.trace ≫ (etaleDerivedTensorUnitIso T.X).inv) =
        (D₁.trace ≫ (etaleDerivedTensorUnitIso T.X).inv) := by
  have hs' : IsRepresentableWith (fun F _ _ => ∃ C : Scheme.{0}, Nonempty (F ≅ yoneda.obj C)) π :=
    ⟨U.isGroupoid, M.isGroupoid, hs⟩
  have hsq : IsTwoCartesian k π' π g := isTwoCartesian_of_squareAt sq
  have hr := isRepresentableWith_fst_of_isTwoCartesian (isTwoCartesian_swap hsq) hs'
  obtain ⟨hc', hi⟩ := universalCotangentBaseMate π hU hM p q p₀ e₀ hB hC P P₀ system hc
    A d c φ hφ g k π' sq hT.1 hV
  exact ⟨hc', hi, normalizedTraceIsoOfNodal (M := T) π' hV hT hr hc' htr' system' htr system⟩

end Stack
end HodgeAtoms
