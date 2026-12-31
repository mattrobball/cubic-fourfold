module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Quasicoherent
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_split_pullback_sections.relative_cech_identity_chart_comparison.chart_transport
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.affine_etale_object
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.TensorProduct.Monoidal
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.affine_pullback_sections.adjoint_scalar_sums
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.affine_pullback_sections.section_pair_evaluation
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.affine_pullback_sections.chart_sections_of_basis
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_split_pullback_sections.relative_cech_identity_chart_comparison.chart_function_linear

/-!
# Sections of `f_* f^* M` over an affine chart

Let `f : Y ⟶ X` be a morphism of Deligne-Mumford stacks and `s` a cartesian section pair from an
affine étale chart `W` of `Y` to an affine étale chart `V` of `X`. If endomorphisms `τ i` of the
structure sheaf of `Y` restrict over `W` to a basis of the functions over the functions on `V`,
then the sections over `V` of `f_* f^* M` are the finite sums of the values of the maps
`M ⟶ f_* f^* M` adjoint to multiplication by the `τ i`.
-/

public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Sheaf MonoidalCategory Opposite
open TauCeti.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms.Stack

universe u

/-- Let `f : Y ⟶ X` be a morphism of Deligne-Mumford stacks, `L` a left adjoint of the direct
image of modules along `f`, `M` a quasi-coherent module on `X`, `s` a cartesian section pair from an
affine étale chart `W` of `Y` to an affine étale chart `V` of `X`, and `τ i` endomorphisms of the
structure sheaf of `Y` whose values over `W` are functions `b i` forming a basis of the functions
on `W` over the functions on `V`. Every section over `V` of the direct image of `L M` is a unique
finite sum of values at sections of `M` over `V` of the adjoints of multiplication by `τ i`. -/
@[blueprint "chart_adjoint_scalar_sum_bijective"]
theorem chart_adjoint_scalar_sum_bijective {X Y : StackInGroupoids.{u}}
    (f : StackInGroupoids.Hom Y X) (hX : IsDeligneMumford X) (hY : IsDeligneMumford Y)
    {L : SheafOfModules.{u + 1} (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)) ⥤
      SheafOfModules.{u + 1} (ringCatSheaf (structureSheafCommRing Y.toSchPseudofunctor))}
    (a : L ⊣ moduleDirectImage (inducedEtaleRingedToposMorphism f hX hY))
    (M : SheafOfModules.{u + 1} (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)))
    (hM : M.IsQuasicoherent)
    (V : AlgebraicSpaceEtaleObject X.toSchPseudofunctor) (hV : IsAffineEtaleObject V)
    (W : AlgebraicSpaceEtaleObject Y.toSchPseudofunctor) (hW : IsAffineEtaleObject W)
    (s : (sectionPairPresheaf f V hX hY).obj (op W))
    (hcart : ∀ T : AlgebraicSpaceEtaleObject Y.toSchPseudofunctor,
      Function.Bijective (fun a : T ⟶ W => (sectionPairPresheaf f V hX hY).map a.op s))
    {I : Type (u + 1)}
    (τ : I → (𝟙_ (SheafOfModules.{u + 1}
        (ringCatSheaf (structureSheafCommRing Y.toSchPseudofunctor))) ⟶
      𝟙_ (SheafOfModules.{u + 1}
        (ringCatSheaf (structureSheafCommRing Y.toSchPseudofunctor)))))
    (b : I → globalFunctions W.V.obj)
    (hτ : ∀ i, chartRingSection Y W (b i) =
      (show (ringCatSheaf (structureSheafCommRing Y.toSchPseudofunctor)).obj.obj (op W) from
        (τ i).val.app (op W) (show (ringCatSheaf (structureSheafCommRing
          Y.toSchPseudofunctor)).obj.obj (op W) from 1)))
    (hb : Function.Bijective (fun r : I →₀ globalFunctions V.V.obj =>
      r.sum fun i a => globalFunctionsMap s.1.hom a * b i)) :
    Function.Bijective (fun m : I →₀ M.val.obj (op V) => m.sum fun i x =>
      (a.homEquiv M (L.obj M)
        ((λ_ (L.obj M)).inv ≫ (τ i ▷ L.obj M) ≫ (λ_ (L.obj M)).hom)).val.app (op V) x) := by
  refine adjoint_scalar_sum_bijective (inducedEtaleRingedToposMorphism f hX hY) a
    ((sectionPairsToEtaleInverseImage hX hY f V).hom.app (op W) s)
    (evaluateDirectImageSection_sectionPair_bijective f hX hY V W s hcart) M τ ?_
  refine (congrArg Function.Bijective (funext fun m => ?_)).mp
    (etaleSectionPullback_bijective_of_basis f hX hY M hM V hV W hW s b hb)
  exact Finsupp.sum_congr fun i _ => congrArg₂ (· • ·) (hτ i)
    (etaleSectionPullbackPub_eq_pointValue f hX hY M V W s (m i))

end HodgeAtoms.Stack
