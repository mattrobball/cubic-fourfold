module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.master_blowup.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.exceptional_projective_bundle_geometry.exceptional_divisor_bundle.smooth_center_normal_cone.regular_immersion_conormal_algebra.regular_closed_immersion
public import TauCeti.AlgebraicGeometry.NormalCone.Basic
public import TauCeti.AlgebraicGeometry.IdealSheaf.Module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.compactified_cobordism.projective_bundle_map
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.scheme_fixed_locus.fixed_point_functor
public import Hironaka.Scheme.BlowUp.Transform.Defs
public import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Invertible
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.Basic
public import TauCeti.AlgebraicGeometry.LineBundle.Pullback
public import TauCeti.AlgebraicGeometry.Modules.Pullback.Sections
public import HodgeAtoms.Nodes.«def».iritani.master_exceptional_proj
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.schemeTautologicalO1
public import HodgeAtoms.Nodes.«def».standard_projective_line_scaling_action_public.projectiveLineScalingProductAction
public import HodgeAtoms.Nodes.«def».standard_projective_line_scaling_action_public.standardProjectiveLineScalingAction

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory
open scoped AlgebraicGeometry MonObj
open TauCeti.AlgebraicGeometry

namespace HodgeAtoms

set_option quotPrecheck false

local notation "Pline[" S "]" => Over.mk (ProjectiveSpace.toBase (Fin 2) S)
local notation "zero[" S "]" => scalingActionEndpoint (B := S) (0 : Fin 2)
local notation "infinity[" S "]" => scalingActionEndpoint (B := S) (1 : Fin 2)
local notation "Z[" X "," I "]" => Over.mk ((I).subschemeι ≫ (X).hom)
local notation "C[" X "," I "]" => masterBlowupCentre X I
local notation "Bl[" X "," I "]" => Over.mk ((I).blowUpπ ≫ (X).hom)
local notation "W[" X "," I "]" => masterBlowup X I
local notation "φ[" X "," I "]" => (Over.homMk (I).blowUpπ rfl : Bl[X,I] ⟶ X)
local notation "slice[" X "," e "]" =>
  CartesianMonoidalCategory.lift (𝟙 X) (toUnit X ≫ e)
local notation "π[" X "," I "]" => (masterExceptionalProj X I).left

set_option maxHeartbeats 1200000 in
set_option backward.isDefEq.respectTransparency.types false in
/-- The algebraic geometry of the deformation to the normal cone over a base scheme.
The supplied group action is identified with the base change of the integral standard
scaling action. The component embeddings and exceptional data refer to the canonical
blowups of a regular center and of its image in the zero slice. -/
@[blueprint "ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry"]
structure degenerationGeometry {S : Scheme} (X : Over S) (I : X.left.IdealSheafData)
    (model : (Σ T : Grp (Over S), ModObj T.X Pline[S]) := standardProjectiveLineScalingAction S) where
  scaling_standard :
    { e : model.1 ≅ (standardProjectiveLineScalingAction S).1 //
      (e.hom.hom.hom ▷ Pline[S]) ≫ (standardProjectiveLineScalingAction S).2.smul = model.2.smul }
  centerRegular : IsRegularClosedImmersion I.subschemeι
  /-- The action on the blowup lifting the specified product action. -/
  action : ModObj model.1.X W[X,I]
  blowdown_equivariant :
    letI := action
    letI := projectiveLineScalingProductAction X model.2
    IsModHom model.1.X (masterBlowupBlowdown X I)
  /-- The center of the deformation blowup identified with the original center. -/
  centerIso : C[X,I].subscheme ≅ I.subscheme
  centerIso_over :
    centerIso.hom ≫ I.subschemeι ≫ (slice[X,zero[S]]).left = C[X,I].subschemeι
  /-- Quasi-coherence of the conormal sheaf and its sum with the trivial summand. -/
  conormalQC : (Scheme.Hom.conormal I.subschemeι).obj.IsQuasicoherent
  sumQC : (biprod (C := I.subscheme.Modules) (Scheme.Hom.conormal I.subschemeι).obj (𝟙_ I.subscheme.Modules)).IsQuasicoherent
  unitQC : (𝟙_ I.subscheme.Modules).IsQuasicoherent
  ordinaryExceptional :
    I.exceptionalDivisor.subscheme ≅ @Scheme.Modules.projectiveBundle _
      (Scheme.Hom.conormal I.subschemeι).obj conormalQC
  ordinaryExceptional_over :
    ordinaryExceptional.hom ≫ @Scheme.Modules.projectiveBundleπ _
      (Scheme.Hom.conormal I.subschemeι).obj conormalQC = π[X,I]
  deformationExceptional :
    C[X,I].exceptionalDivisor.subscheme ≅ @Scheme.Modules.projectiveBundle _
      (biprod (C := I.subscheme.Modules) (Scheme.Hom.conormal I.subschemeι).obj (𝟙_ I.subscheme.Modules)) sumQC
  deformationExceptional_over :
    deformationExceptional.hom ≫ @Scheme.Modules.projectiveBundleπ _
      (biprod (C := I.subscheme.Modules) (Scheme.Hom.conormal I.subschemeι).obj (𝟙_ I.subscheme.Modules)) sumQC =
        π[X ⊗ Pline[S], C[X,I]] ≫ centerIso.hom
  /-- The zero section given by the projection of the dual normal bundle onto the trivial line. -/
  unitProjectiveBundle :
    IsIso (@Scheme.Modules.projectiveBundleπ _ (𝟙_ I.subscheme.Modules) unitQC)
  zeroSection : I.subscheme ⟶ C[X,I].exceptionalDivisor.subscheme
  zeroSection_trivial_summand :
    let F : I.subscheme.Modules :=
      biprod (C := I.subscheme.Modules) (Scheme.Hom.conormal I.subschemeι).obj (𝟙_ I.subscheme.Modules)
    let O := 𝟙_ I.subscheme.Modules
    letI := sumQC
    letI := unitQC
    letI := unitProjectiveBundle
    let q : ((Scheme.Modules.pullback (𝟙 I.subscheme)).obj F) ⟶ O :=
      (Scheme.Modules.pullbackId I.subscheme).hom.app F ≫ biprod.snd
    letI : Epi q := by dsimp [q]; infer_instance
    zeroSection ≫ deformationExceptional.hom =
      inv O.projectiveBundleπ ≫ Scheme.Modules.projectiveBundleMap (𝟙 I.subscheme) F O q
  /-- The special fiber component is the strict transform of the zero slice. -/
  strictTransform :
    I.blowUp ≅ ((slice[X,zero[S]]).left.ker.strictTransform C[X,I]).subscheme
  special : Bl[X,I] ⟶ W[X,I]
  special_eq :
    special.left ≫ eqToHom (masterBlowup_left X I) = strictTransform.hom ≫
      ((slice[X,zero[S]]).left.ker.strictTransform C[X,I]).subschemeι
  special_exceptional :
    (C[X,I].exceptionalDivisor.comap (special.left ≫ eqToHom (masterBlowup_left X I))) =
      I.exceptionalDivisor
  special_over : special ≫ masterBlowupBlowdown X I = φ[X,I] ≫ slice[X,zero[S]]
  infinityComponent : X ⟶ W[X,I]
  infinity_over : infinityComponent ≫ masterBlowupBlowdown X I = slice[X,infinity[S]]
  centerComponent : Z[X,I] ⟶ W[X,I]
  center_eq :
    centerComponent.left ≫ eqToHom (masterBlowup_left X I) =
      zeroSection ≫ C[X,I].exceptionalDivisor.subschemeι
  center_over :
    centerComponent.left ≫ (masterBlowupBlowdown X I).left =
      I.subschemeι ≫ (slice[X,zero[S]]).left
  center_intersection :
    let ZP := ((Over.homMk I.subschemeι rfl : Z[X,I] ⟶ X) ⊗ₘ 𝟙 Pline[S]).left.ker
    ZP.strictTransform C[X,I] ⊔ C[X,I].exceptionalDivisor =
      (centerComponent.left ≫ eqToHom (masterBlowup_left X I)).ker
  /-- The three components together are the closed subscheme representing fixed points. -/
  fixed_closed :
    IsClosedImmersion (coprod.desc (coprod.desc infinityComponent special) centerComponent).left
  fixed_universal :
    ∀ (Q : Over S) (f : Q ⟶ W[X,I]),
      letI := action
      f ∈ (fixedPointFunctor model.1.X W[X,I]).obj (Opposite.op Q) ↔
        ∃! g : Q ⟶ (X ⨿ Bl[X,I]) ⨿ Z[X,I],
          g ≫ coprod.desc (coprod.desc infinityComponent special) centerComponent = f
  ordinaryCartier : I.exceptionalDivisor.IsEffectiveCartier
  deformationCartier : C[X,I].exceptionalDivisor.IsEffectiveCartier
  /-- The comparison of the restricted Cartier line with the universal degree-one line. -/
  ordinaryTautologicalIso :
    (InvertibleSheaf.pullback ordinaryExceptional.hom).obj
      (HodgeAtoms.Stack.schemeTautologicalO1
        (⟨(Scheme.Hom.conormal I.subschemeι).obj, conormalQC⟩ :
          TauCeti.AlgebraicGeometry.QuasicoherentSheaf I.subscheme)) ≅
    (InvertibleSheaf.pullback I.exceptionalDivisor.subschemeι).obj
      ordinaryCartier.toInvertibleSheaf
  /-- The corresponding comparison for the deformation exceptional divisor. -/
  deformationTautologicalIso :
    (InvertibleSheaf.pullback deformationExceptional.hom).obj
      (HodgeAtoms.Stack.schemeTautologicalO1
        (⟨(biprod (C := I.subscheme.Modules) (Scheme.Hom.conormal I.subschemeι).obj (𝟙_ I.subscheme.Modules) :
          I.subscheme.Modules), sumQC⟩ :
          TauCeti.AlgebraicGeometry.QuasicoherentSheaf I.subscheme)) ≅
    (InvertibleSheaf.pullback (C[X,I]).exceptionalDivisor.subschemeι).obj
      deformationCartier.toInvertibleSheaf
  /-- The exceptional divisor is invariant scheme-theoretically for the lifted action. -/
  deformationInvariant :
    let W := W[X,I]
    let E := C[X,I].exceptionalDivisor
    letI := action
    E.comap ((ModObj.smul (M := model.1.X) (X := W)).left ≫ eqToHom (masterBlowup_left X I)) =
      E.comap ((snd model.1.X W).left ≫ eqToHom (masterBlowup_left X I))
  /-- The exceptional divisor inherits its action from the same action on the blowup. -/
  exceptionalAction :
    ModObj model.1.X (Over.mk (C[X,I].exceptionalDivisor.subschemeι ≫
      (C[X,I]).blowUpπ ≫ (X ⊗ Pline[S]).hom))
  exceptional_equivariant :
    letI := exceptionalAction
    letI := action
    IsModHom model.1.X (masterBlowupExceptionalι X I)







end HodgeAtoms
