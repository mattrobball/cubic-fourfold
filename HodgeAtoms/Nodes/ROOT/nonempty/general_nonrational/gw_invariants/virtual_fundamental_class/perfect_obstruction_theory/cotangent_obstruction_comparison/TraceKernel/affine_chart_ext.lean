module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.fixed_source_lifting_obstruction.obstruction_compatible_data.coefficient_map_core
import TauCeti.AlgebraicGeometry.Modules.Tilde.Basic
import StacksFrontier.AlgebraicGeometry.Modules.QuasicoherentPullbackScheme

public import HodgeAtoms.Nodes.change.«6113a417b8fdb56890825452».construction_public.schemeDifferentialPair
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.universal_stable_map_curve_relative_differential_sheaf_public.sheafDifferentialPair_universal

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.TraceKernel.chart_ext
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.TraceKernel.pullback_generator
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.TraceKernel.chart_curry_over
import TauCeti.AlgebraicGeometry.Modules.Pullback.Sections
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


open MonoidalCategory
open TauCeti.SheafOfModules (ringCatSheaf)

set_option backward.isDefEq.respectTransparency false

/-- Two maps on the chart differential module agree if they agree on the
pullback of each differential to every affine chart lying over its domain. -/
theorem traceKernel_chart_affine_ext {S Y T : Scheme.{u}} (q : Y ⟶ S) (b : T ⟶ S)
    {X : AlgSpace.{u}} (π : X ⟶ AlgSpace.ofScheme.obj T)
    (f : X ⟶ AlgSpace.ofScheme.obj Y)
    (hf : f ≫ AlgSpace.ofScheme.map q = π ≫ AlgSpace.ofScheme.map b)
    (J : T.Modules) (hJ : J.IsQuasicoherent) :
    let RC : Sheaf (Et X) CommRingCat.{u + 1} :=
      ⟨chartRealizationStructureRingPresheaf (ofAlgSpace X).toSchPseudofunctor,
        (Presheaf.isSheaf_iff_isSheaf_comp _ _ (forget₂ CommRingCat RingCat.{u + 1})).2
          (chartRealizationStructureRingPresheaf_isSheaf X)⟩
    let Ω : SheafOfModules.{u+1} (ringCatSheaf RC) := quasiCoherentPullback X Y f
      (schemeDifferentialPair q).1 (schemeDifferentialPair_isQuasicoherent q)
    let M : SheafOfModules.{u+1} (ringCatSheaf RC) := quasiCoherentPullback X T π J hJ
    ∀ (φ ψ : Ω ⟶ M),
      (∀ (A : Charts X) (_aff : IsAffine A.U) (W : Y.Opens) (x : Γ(Y,W)),
        let a := schemeChartToBase A (ofPresheafHom f.hom)
        ∀ (h : ⊤ ≤ a ⁻¹ᵁ W),
        let z := a.pullbackSectionsLE (schemeDifferentialPair q).1 W ⊤ h ((schemeDifferentialPair q).2.d x)
        (φ.val.app (op A) (ULift.up z)).down = (ψ.val.app (op A) (ULift.up z)).down) →
      φ = ψ := by
  intro RC Ω M φ ψ h
  let δ := curry ((ρ_ Ω).hom ≫ ψ)
  have he := traceKernel_chart_differentials_ext q b π f hf J hJ φ δ
  suffices φ = (ρ_ Ω).inv ≫ Ω ◁ δ ≫ (ihom.ev Ω).app M by
    rw [← MonoidalClosed.uncurry_eq] at this
    dsimp only [δ] at this
    rwa [MonoidalClosed.uncurry_curry, Iso.inv_hom_id_assoc] at this
  apply he
  intro A e a W x z
  apply traceKernel_open_chart_test A _ _
  intro B aff hB
  let D := Over.mk (AlgSpace.ofScheme.preimage
    (B.left.chart.inv ≫ B.hom.hom.φ ≫ A.chart.hom))
  let fB := schemeChartToBase B.left (ofPresheafHom f.hom)
  have hfB : ⊤ ≤ fB ⁻¹ᵁ W := by
    dsimp only [fB]
    rw [← chartRealizationRestrictionBaseCompatibility _ Y (op A) (op B.left)
      B.hom.op (ofPresheafHom f.hom)]
    exact hB
  have hz := traceKernel_pullback_generator a (schemeDifferentialPair q).1 D fB
    (chartRealizationRestrictionBaseCompatibility _ Y (op A) (op B.left)
      B.hom.op (ofPresheafHom f.hom)) W (a ⁻¹ᵁ W) le_rfl hB ((schemeDifferentialPair q).2.d x)
  have hv := traceKernel_chart_curry_over q b J hJ X (π ≫ AlgSpace.ofScheme.map b) π rfl f hf A
  let y := D.hom.pullbackSectionsLE ((Scheme.Modules.pullback a).obj (schemeDifferentialPair q).1)
    (a ⁻¹ᵁ W) ⊤ hB z
  erw [← Scheme.Hom.pullbackSectionsLE_naturality, ← Scheme.Hom.pullbackSectionsLE_naturality,
    hv φ B y, hv ψ B y]
  have hx := h B.left aff W x hfB
  rw [Scheme.Hom.pullbackSectionsLE_self a, Scheme.Hom.pullbackSections_apply a] at hz
  dsimp only [y, z]
  erw [hz, hx]

end HodgeAtoms.Stack
