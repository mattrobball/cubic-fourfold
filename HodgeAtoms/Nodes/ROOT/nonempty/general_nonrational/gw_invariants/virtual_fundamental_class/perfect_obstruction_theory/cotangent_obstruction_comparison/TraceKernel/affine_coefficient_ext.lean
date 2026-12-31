module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.fixed_source_lifting_obstruction.obstruction_compatible_data.coefficient_map_core
import TauCeti.AlgebraicGeometry.Modules.Tilde.Basic
import StacksFrontier.AlgebraicGeometry.Modules.QuasicoherentPullbackScheme

public import HodgeAtoms.Nodes.change.«6113a417b8fdb56890825452».construction_public.schemeDifferentialPair
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.universal_stable_map_curve_relative_differential_sheaf_public.sheafDifferentialPair_universal

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.TraceKernel.affine_chart_ext
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.TraceKernel.chart_ext
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.TraceKernel.pullback_generator
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.TraceKernel.affine_coefficient_key
import TauCeti.AlgebraicGeometry.Modules.Pullback.Sections
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.fixed_source_lifting_obstruction.derivation_value
public noncomputable section

open CategoryTheory Limits MonoidalClosed Opposite AlgebraicGeometry
  TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
  HodgeAtoms.Nodes.«def».c.square_zero_thickening

namespace HodgeAtoms.Stack

universe u

set_option quotPrecheck false


local notation "Et" X => schemeObjectSite (ofAlgSpace X).toSchPseudofunctor
local notation "Charts" X => InducedCategory (AlgebraicSpaceEtaleObject (ofAlgSpace X).toSchPseudofunctor)
  (fun A : SchemeChartEtaleObjectData (ofAlgSpace X).toSchPseudofunctor => A.object)
local notation "O" X => (⟨_, chartRealizationStructureRingPresheaf_isSheaf X⟩ : Sheaf (Et X) RingCat)

set_option backward.isDefEq.respectTransparency false

/-- Two coefficient sections on a scheme chart agree if their derivation values
agree on every affine subchart, for every local function whose domain contains
the image of the subchart. -/
theorem traceKernel_affine_coefficient_ext {S Y T : Scheme.{u}} (q : Y ⟶ S) (b : T ⟶ S)
    {X : AlgSpace.{u}} (π : X ⟶ AlgSpace.ofScheme.obj T)
    (f : X ⟶ AlgSpace.ofScheme.obj Y)
    (hf : f ≫ AlgSpace.ofScheme.map q = π ≫ AlgSpace.ofScheme.map b)
    (J : T.Modules) (hJ : J.IsQuasicoherent) (A : Charts X) :
    let N := (SheafOfModules.toSheaf (O X)).obj
      (coefficientSheaf q b J hJ X (π ≫ AlgSpace.ofScheme.map b) π rfl f hf)
    ∀ D E : N.obj.obj (op A),
    (∀ (B : Charts X) (m : B ⟶ A) (_aff : IsAffine B.U)
      (W : Y.Opens) (hw : ⊤ ≤ (schemeChartToBase B (ofPresheafHom f.hom)) ⁻¹ᵁ W) (x : Γ(Y,W)),
      derivationValue q b X π f hf J hJ B (N.obj.map m.op D) W hw x =
        derivationValue q b X π f hf J hJ B (N.obj.map m.op E) W hw x) → D = E := by
  intro N D E h
  refine traceKernel_chart_section_ext q b π f hf J hJ A D E ?_
  intro W x z
  apply traceKernel_open_chart_test A _ _
  intro B aff hB
  let Dch := Over.mk (AlgSpace.ofScheme.preimage
    (B.left.chart.inv ≫ B.hom.hom.φ ≫ A.chart.hom))
  let fB := schemeChartToBase B.left (ofPresheafHom f.hom)
  have hfB : ⊤ ≤ fB ⁻¹ᵁ W := by
    dsimp only [fB]
    rw [← chartRealizationRestrictionBaseCompatibility _ Y (op A) (op B.left)
      B.hom.op (ofPresheafHom f.hom)]
    exact hB
  have hz := traceKernel_pullback_generator (schemeChartToBase A (ofPresheafHom f.hom))
    (schemeDifferentialPair q).1 Dch fB
    (chartRealizationRestrictionBaseCompatibility _ Y (op A) (op B.left)
      B.hom.op (ofPresheafHom f.hom)) W
    ((schemeChartToBase A (ofPresheafHom f.hom)) ⁻¹ᵁ W) le_rfl hB
    ((schemeDifferentialPair q).2.d x)
  let y := Dch.hom.pullbackSectionsLE
    ((Scheme.Modules.pullback (schemeChartToBase A (ofPresheafHom f.hom))).obj
      (schemeDifferentialPair q).1)
    ((schemeChartToBase A (ofPresheafHom f.hom)) ⁻¹ᵁ W) ⊤ hB z
  have hvD := coefficientChartSection_indexed_of_evaluation q J hJ X π f A _ _
    (coefficientChartEquiv_eval q b J hJ X (π ≫ AlgSpace.ofScheme.map b) π rfl f hf A D) B y
  have hvE := coefficientChartSection_indexed_of_evaluation q J hJ X π f A _ _
    (coefficientChartEquiv_eval q b J hJ X (π ≫ AlgSpace.ofScheme.map b) π rfl f hf A E) B y
  have hx := h B.left B.hom aff W hfB x
  have keyD := traceKernel_affine_coefficient_key q b π f hf J hJ A B.left B.hom W hfB x D
  have keyE := traceKernel_affine_coefficient_key q b π f hf J hJ A B.left B.hom W hfB x E
  rw [Scheme.Hom.pullbackSectionsLE_self (schemeChartToBase A (ofPresheafHom f.hom)),
    Scheme.Hom.pullbackSections_apply (schemeChartToBase A (ofPresheafHom f.hom))] at hz
  erw [← Scheme.Hom.pullbackSectionsLE_naturality,
    ← Scheme.Hom.pullbackSectionsLE_naturality, hvD, hvE]
  dsimp only [y, z]
  erw [hz, keyD, keyE]
  exact congrArg _ hx

end HodgeAtoms.Stack
