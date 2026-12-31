module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».projective_variety
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.scheme_fixed_locus.fixed_point_functor
public import HodgeAtoms.Nodes.«def».iritani.master_blowup
public import HodgeAtoms.Nodes.«def».standard_projective_line_scaling_action.morphism_public.scalingActionEndpoint
public import HodgeAtoms.Nodes.«def».standard_projective_line_scaling_action_public.projectiveLineChartAction
public import HodgeAtoms.Nodes.«def».standard_projective_line_scaling_action_public.projectiveLineScalingProductAction
public import Hironaka.Scheme.BlowUp.Transform.Defs
public import Mathlib.Algebra.Category.Grp.Zero
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.CategoryTheory.Groupoid.Discrete
public import Mathlib.CategoryTheory.Sites.Abelian
public import Mathlib.CategoryTheory.Triangulated.HomologicalFunctor
public import Mathlib.Data.Int.Interval
public import Mathlib.Order.SuccPred.Fin
public import TauCeti.AlgebraicGeometry.Modules.GradedAlgebra.Sections
public import TauCeti.AlgebraicGeometry.Morphisms.SchemeTheoreticallyDominant
public import TauCeti.CategoryTheory.EquivalenceRelation
import Hironaka.Scheme.BlowUp.Glue.Global
import Hironaka.Scheme.BlowUp.InvertibleSheaf
import TauCeti.AlgebraicGeometry.IdealSheaf.Comap
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.torus_fixed_locus.off_exceptional_fixed_locus.fixed_locus_on_open_base.product_fixed_locus.endpoint_preimages
import HodgeAtoms.Nodes.«def».iritani.master_blowup.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.exceptional_hyperplane_classes.degeneration_geometry_exists.fixed_components_infinity_lift
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.exceptional_hyperplane_classes.degeneration_geometry_exists.fixed_components_strict_transform
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.exceptional_hyperplane_classes.degeneration_geometry_exists.fixed_components_closed_immersion
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.exceptional_hyperplane_classes.degeneration_geometry_exists.fixed_components_fixed_characterization

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory
open scoped AlgebraicGeometry MonObj
open TauCeti.AlgebraicGeometry

namespace HodgeAtoms

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T" => Grp.X (TauCeti.SplitTorus.groupScheme ℂ (Fin 1))

set_option quotPrecheck false

local notation "PL" => Over.mk (ProjectiveSpace.toBase (Fin 2) S)
local notation "Zov[" X "," I "]" => Over.mk ((I).subschemeι ≫ (X).hom)
local notation "Cn[" X "," I "]" => masterBlowupCentre X I
local notation "Bl[" X "," I "]" => Over.mk ((I).blowUpπ ≫ (X).hom)
local notation "φ[" X "," I "]" => (Over.homMk (I).blowUpπ rfl : Bl[X,I] ⟶ X)
local notation "slice[" X "," e "]" =>
  CartesianMonoidalCategory.lift (𝟙 X) (toUnit X ≫ e)
local notation "π[" I "]" =>
  ((I).comapIso (I).blowUpπ).hom ≫ pullback.snd (I).blowUpπ (I).subschemeι

/-- Given a torus action on the deformation blowup making the blowdown equivariant, and a map from `Z` onto the intersection of the exceptional divisor with the strict transform of `Z × P¹` lying over the zero slice, the infinity slice and the strict transform of the zero slice give components which together with that map form the closed immersion representing the torus fixed points. -/
@[blueprint "ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.exceptional_hyperplane_classes.degeneration_geometry_exists.fixed_components"]
theorem degenerationFixedComponents
    (X : Over S)
    (hX : «def.projective_variety» X.left X.hom)
    [ConnectedSpace X.left] [Smooth X.hom]
    (Z : X.left.IdealSheafData)
    [ConnectedSpace Z.subscheme] [IsIntegral Z.subscheme]
    [Smooth (Z.subschemeι ≫ X.hom)]
    (r : ℕ) (hr : 2 ≤ r)
    (hcodim : ∀ z : Z.subscheme, ∃ m : ℕ,
      (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (Z.subschemeι z)) :
    ∀ (act : ModObj T (Bl[X ⊗ PL, Cn[X,Z]])),
      (letI := act
       letI := projectiveLineScalingProductAction X
         (projectiveLineChartAction (k := ℂ) (index := Fin 1))
       IsModHom T (φ[X ⊗ PL, Cn[X,Z]])) →
      ∀ (cc : Zov[X,Z] ⟶ Bl[X ⊗ PL, Cn[X,Z]]),
      cc.left ≫ (Cn[X,Z]).blowUpπ =
        Z.subschemeι ≫ (slice[X, scalingActionEndpoint (B := S) (0 : Fin 2)]).left →
      ((Over.homMk Z.subschemeι rfl : Zov[X,Z] ⟶ X) ⊗ₘ 𝟙 PL).left.ker.strictTransform
          (Cn[X,Z]) ⊔ (Cn[X,Z]).exceptionalDivisor = cc.left.ker →
      ∃ (st : Z.blowUp ≅ ((slice[X, scalingActionEndpoint (B := S) (0 : Fin 2)]).left.ker.strictTransform
          (Cn[X,Z])).subscheme)
        (sp : Bl[X,Z] ⟶ Bl[X ⊗ PL, Cn[X,Z]])
        (_ : sp.left = st.hom ≫
          ((slice[X, scalingActionEndpoint (B := S) (0 : Fin 2)]).left.ker.strictTransform
            (Cn[X,Z])).subschemeι)
        (_ : (Cn[X,Z]).exceptionalDivisor.comap sp.left = Z.exceptionalDivisor)
        (_ : sp ≫ φ[X ⊗ PL, Cn[X,Z]] =
          φ[X,Z] ≫ slice[X, scalingActionEndpoint (B := S) (0 : Fin 2)])
        (inf : X ⟶ Bl[X ⊗ PL, Cn[X,Z]])
        (_ : inf ≫ φ[X ⊗ PL, Cn[X,Z]] = slice[X, scalingActionEndpoint (B := S) (1 : Fin 2)]),
        IsClosedImmersion (coprod.desc (coprod.desc inf sp) cc).left ∧
        ∀ (Q : Over S) (f : Q ⟶ Bl[X ⊗ PL, Cn[X,Z]]),
          letI := act
          f ∈ (fixedPointFunctor T (Bl[X ⊗ PL, Cn[X,Z]])).obj (Opposite.op Q) ↔
            ∃! g : Q ⟶ (X ⨿ Bl[X,Z]) ⨿ Zov[X,Z],
              g ≫ coprod.desc (coprod.desc inf sp) cc = f := by
  intro act hequiv cc hccφ hccker
  obtain ⟨inf, hinfφ, -⟩ := fixedComponentsInfinityLift X Z
  have hinf : inf ≫ φ[X ⊗ PL, Cn[X, Z]] =
      slice[X, scalingActionEndpoint (B := S) (1 : Fin 2)] := hinfφ
  obtain ⟨st, sp, hsp, hexc, hspφ⟩ := degenerationFixedComponents_strictTransform X Z
  refine ⟨st, sp, hsp, hexc, hspφ, inf, hinf, ?_, ?_⟩
  · exact degenerationFixedComponents_closedImmersion X Z st sp hsp hexc hspφ inf hinf cc
      hccφ hccker
  · intro Q f
    exact degenerationFixedComponents_fixedCharacterization X Z act hequiv cc hccφ hccker inf
      hinf sp hspφ Q f

end HodgeAtoms
