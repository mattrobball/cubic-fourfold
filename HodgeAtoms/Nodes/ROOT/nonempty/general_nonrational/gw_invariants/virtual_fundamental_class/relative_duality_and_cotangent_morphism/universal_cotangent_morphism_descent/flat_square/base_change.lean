module

public meta import HodgeAtoms.Blueprint.Attr
public import StacksFrontier.CategoryTheory.TwoFibreProduct.SquareComparisonPaste
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.universal_cotangent_morphism_base_change.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.flat_square.comparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.universal_cotangent_morphism_base_change
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.square.charts_cartesian
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.square.pulled_cotangent_projection
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.square.nodal_cotangent_projection
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.square.composite_trace
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.square.pullback_monoidal
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.square.trace_unit
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.square.base_change_paste
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.square.composite
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.nodalCartesianTraceBaseChange.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.nodalCartesianDerivedComparison.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.shiftedLinePullback.finite_locally_free.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.representable_projection_descent.dm_derived_base_change_comparison_of_cell.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.obstruction_group_identification.nodal_scheme_charts_proper_flat_fp
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.two_cartesian_square_at.api
import TauCeti.Algebra.Category.ModuleCat.Sheaf.Invertible.FinitePresentation

public noncomputable section

namespace HodgeAtoms.Stack

open CategoryTheory CategoryTheory.Sheaf MonoidalCategory
open AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image

open Opposite Stacks.CategoryTheory.Limits.CategoricalPullback

attribute [local instance] HasDerivedCategory.standard _root_.Child1
attribute [local instance] derived_monoidal_structure derived_symmetric_monoidal_tensor

set_option backward.isDefEq.respectTransparency false

local notation "Ret[" X "]" => structureSheafCommRing (StackInGroupoids.toSchPseudofunctor X)
local notation "Der[" X "]" => DerivedCategory (DifferentialStackModules X)
local notation "E[" f "," hS "," hX "]" => inducedEtaleRingedToposMorphism f hS hX
local notation "Square[" Y ";" k "," p ";" f "," a "]" =>
  @HodgeAtoms.Stack.TwoCartesianSquareAt _ _ _ _ _ Y f a k p

local notation "fib[" f "," b "]" => Cat.Hom.toFunctor (Pseudofunctor.StrongTrans.app f b)
local notation "cell[" e "," b "]" => Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp e b)


/-- On a flat Cartesian square over which the family has affine nodal charts, invertibility of
the derived base change comparison for the source is enough for the composite cotangent morphism
to commute with every Cartesian base change. -/
theorem cotangentMorphismBaseChange_of_flatSquare
    {M U B C : StackInGroupoids.{0}}
    (hM : IsDeligneMumford M) (hU : IsDeligneMumford U)
    (hB : IsAlgebraicStack B) (hC : IsAlgebraicStack C)
    (p : StackInGroupoids.Hom M B) (q : StackInGroupoids.Hom C B)
    (π : StackInGroupoids.Hom U M) (p₀ : StackInGroupoids.Hom U C)
    (e₀ : @Iso _ (Pseudofunctor.StrongTrans.homCategory
      (F := U.toSchPseudofunctor) (G := B.toSchPseudofunctor)) (π.vcomp p) (p₀.vcomp q))
    (hq : IsRepresentableWith (HoldsViaSome @Flat) q)
    (hcart : ∀ Z : Scheme.{0},
      (squareComparison fib[π,⟨op Z⟩] fib[p₀,⟨op Z⟩] fib[p,⟨op Z⟩] fib[q,⟨op Z⟩]
        cell[e₀,⟨op Z⟩]).IsEquivalence)
    {tr : SchemeNodalTraceFamily.{0}} (system : NodalTraceDescentSystem tr)
    (hc : hasAffineNodalSchemeCharts π) :
    ∀ (P : RelativeDmCotangentPresentation p) (P₀ : RelativeDmCotangentPresentation p₀)
      (A : Der[U]) (d : A ⟶ P₀.cotangentObject hU hC),
      let c := (RelativeDmCotangentDescent hM hU hB hC p p₀ π q
        e₀ P P₀).val
      let K : Der[M] := P.cotangentObject hM hB
      let Lᵤ : Der[U] := P₀.cotangentObject hU hC
      let N := (system.descent π hU hM hc).data
      let H := (DerivedCategory.singleFunctor (DifferentialStackModules U) (-1)).obj N.line
      let trace : (unboundedTotalDirectImage E[π,hM,hU]).obj H ⟶ 𝟙_ Der[M] :=
        N.trace ≫ (etaleDerivedTensorUnitIso M).inv
      ∀ (hbc : IsIso c) (hproj : IsIso ((canonicalProjectionMorphism _ _ E[π,hM,hU]).1 H K)),
        let φ := @universalCotangentMorphismComposite U M π hU hM A H Lᵤ K d c hbc trace hproj
        (∀ {T V : StackInGroupoids.{0}} (g : StackInGroupoids.Hom T M)
          (k : StackInGroupoids.Hom V U) (π' : StackInGroupoids.Hom V T)
          (sq : Square[V.toSchPseudofunctor; k, π'; π, g])
          (hT : IsDeligneMumford T) (hV : IsDeligneMumford V),
          IsIso (nodalCartesianDerivedComparison sq hU hM hV hT (A ⊗ H))) →
        UniversalCotangentMorphismBaseChange π hU hM p q p₀ e₀
          hB hC P P₀ system hc A d c φ := by
  intro P P₀ A d c K Lᵤ N H trace hbc hproj φ hb
  apply (universalCotangentMorphismBaseChange_iff π hU hM p q p₀ e₀ hB hC P P₀ system hc A d c φ).mpr
  refine fun {T V} g k π' sq hT hV => ?_
  have hc' : hasAffineNodalSchemeCharts π' :=
    hasAffineNodalSchemeCharts_of_isTwoCartesian (π := π) (g := g) (k := k)
      ⟨sq.square, sq.apex_eq, sq.fst_heq, sq.snd_heq⟩
      (system.closed π g hU hM hT hc).2
  have hr := (nodalSchemeCharts_proper_flat_fp π' hV hT hc').2
  have hrep : IsRepresentableWith (fun _ _ _ => True) π' :=
    ⟨hr.1, hr.2.1, fun W m => (hr.2.2 W m).elim fun R _ => ⟨R, trivial⟩⟩
  refine ⟨hc', ?_⟩
  intro N' H' G J L R e θ c' γ' trace' ℓ b t
  letI : J.Braided := pullback_symmetric_monoidal _ _ E[k,hU,hV]
  haveI := N'.invertible
  haveI := N.invertible
  have hc₁ : IsIso c' := IsIso.comp_isIso' (show IsIso (θ.hom.app K) from inferInstance)
    (J.map_isIso c)
  have hp : IsIso γ' :=
    nodalPulledCotangentProjectionIso π' hV hT hrep hc' N'.line g hM hB P
  refine ⟨hc₁, hp, ?_⟩
  intro φ'
  have hℓ : IsIso ℓ := shiftedLinePullback_isIso_of_finiteLocallyFree E[k,hU,hV]
    N.line N'.line (system.lineBaseChange sq hU hM hV hT hc hc')
    ⟨inferInstance, inferInstance⟩
  have ht : IsIso t := by unfold t; infer_instance
  have heq : G.map φ = b ≫ R.map t ≫ φ' := by
    letI : G.Braided := pullback_symmetric_monoidal _ _ E[g,hM,hT]
    have htr := nodalTrace_tensorUnit_baseChange sq hU hM hV hT hc hc' system
    dsimp only at htr
    rw [nodalCartesianDerivedComparison_def, dmDerivedBaseChangeComparisonOfCell_eq,
      etaleStructureSheafPullback_tensorUnit] at htr
    unfold b
    rw [nodalCartesianDerivedComparison_def, dmDerivedBaseChangeComparisonOfCell_eq]
    refine @cotangentComposite_baseChange_of_trace U M V T π g k π' hU hM hV hT θ
      (cotangentSquarePullback_isMonoidal π g k π' e hU hM hT hV)
      A H Lᵤ H' K ℓ d c hbc trace trace' (Functor.Monoidal.εIso G).inv htr ?_ hproj hp
    exact (Iso.eq_inv_comp (Functor.Monoidal.μIso G (𝟙_ Der[M]) K)).mp
      (Functor.OplaxMonoidal.left_unitality_hom G K).symm
  refine ⟨hb g k π' sq hT hV, ht, heq, ?_⟩
  intro aB aC pT pV PT PV KT LV jT jV e' cT γT
  have hcT : IsIso cT :=
    cotangentPastedComparison_isIso_of_flatSquare hB hC p q π p₀ e₀ hq hcart
      g k π' sq hT hV aB aC
  have hpT : IsIso γT := nodalCotangentProjectionIso π' hV hT hrep hc' N'.line hB PT
  refine ⟨hcT, hpT, ?_⟩
  intro ψ
  have paste : c' ≫ jV = L.map jT ≫ cT :=
    cotangentDescent_baseChange_paste π hU hM p q p₀ e₀
      hB hC P P₀ g k π' e hT hV PT PV
  have post : φ' ≫ jT = ψ := by
    refine sqCompositePostcomp π' hV hT (J.obj A) H' (J.obj Lᵤ) LV (G.obj K) KT
      (J.map d) (J.map d ≫ jV) c' cT jT hp hpT trace' ?_
    apply (cancel_mono cT).mp
    rw [Category.assoc, ← paste, Category.assoc, IsIso.inv_hom_id_assoc,
      Category.assoc (J.map d ≫ jV), IsIso.inv_hom_id, Category.comp_id]
  rw [heq, Category.assoc, Category.assoc, post]

end HodgeAtoms.Stack
