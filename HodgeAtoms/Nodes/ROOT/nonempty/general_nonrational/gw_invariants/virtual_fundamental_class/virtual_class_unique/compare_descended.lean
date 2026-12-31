module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.stable_map_obstruction_complex_with
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.cotangent_morphism_descent_on_square.api

public noncomputable section

namespace HodgeAtoms.Stack

open CategoryTheory CategoryTheory.Sheaf AlgebraicGeometry MonoidalCategory
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image

attribute [local instance] _root_.Child1
attribute [local instance] derived_monoidal_structure derived_symmetric_monoidal_tensor

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 512
set_option quotPrecheck false

local notation "SDM" T => algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj T)
local notation "Modules" X => DifferentialStackModules X

set_option cleanup.letToHave false in
local notation "Ret[" X "]" => structureSheafCommRing (StackInGroupoids.toSchPseudofunctor X)

/-- Extract universal base change and the projection formula for a second atlas
from the descent clause, keeping the composite at the selected triple. -/
theorem CotangentMorphismDescentOnSquare.baseChange_at
    {Y S : Scheme.{0}} (y : Y ⟶ S) [Smooth y]
    {M U B C : StackInGroupoids.{0}} (p : StackInGroupoids.Hom M B)
    (q : StackInGroupoids.Hom C B) (π : StackInGroupoids.Hom U M)
    (ρ : StackInGroupoids.Hom U C)
    (e : @Iso _ (Pseudofunctor.StrongTrans.homCategory
      (F := U.toSchPseudofunctor) (G := B.toSchPseudofunctor)) (π.vcomp p) (ρ.vcomp q))
    (hM : IsDeligneMumford M) (hU : IsDeligneMumford U)
    (hB : IsAlgebraicStack B) (hC : IsAlgebraicStack C)
    (hρ : IsRepresentableWith (fun _ _ _ => True) ρ)
    (h : StackInGroupoids.Hom C (schemeStack S))
    (F : StackInGroupoids.Hom U (schemeStack Y))
    (eF : @Iso _ (Pseudofunctor.StrongTrans.homCategory
      (F := U.toSchPseudofunctor) (G := (schemeStack S).toSchPseudofunctor))
      (F.vcomp (schemeStackMap y)) (ρ.vcomp h))
    {tr : SchemeNodalTraceFamily.{0}} (s : NodalTraceDescentSystem tr)
    (hc : hasAffineNodalSchemeCharts π)
    (hdesc : CotangentMorphismDescentOnSquare y p q π ρ e hM hU hB hC (SDM Y) (SDM S)
      hρ h F eF s hc)
    (a a' : SmoothAtlas B.toSchPseudofunctor) (b : SmoothAtlas C.toSchPseudofunctor)
    (t : SmoothAtlas (schemeStack S).toSchPseudofunctor) :
    let Ω := (sheafDifferentialPair
      (inducedEtaleRingedToposMorphism (schemeStackMap y) (SDM S) (SDM Y)).structureMap).1
    let A := (DerivedCategory.singleFunctor (Modules U) 0).obj (dmModulePullbackObj (SDM Y) hU F Ω)
    let I := RelativeDmCotangentPresentation.ofSmoothAtlas (f := p) hM hB a
    let I' := RelativeDmCotangentPresentation.ofSmoothAtlas (f := p) hM hB a'
    let L := RelativeDmCotangentPresentation.ofSmoothAtlas (f := ρ) hU hC b
    let c := (RelativeDmCotangentDescent hM hU hB hC p ρ π q e I L).val
    let d := (smoothTargetRelativeDifferential y (SDM Y) (SDM S) t hU hC ρ hρ b h F eF).val
    let D := (s.descent π hU hM hc).data
    let H := (DerivedCategory.singleFunctor (Modules U) (-1)).obj D.line
    let trace := @NodalTraceData.trace U M π hU hM tr D ≫ (etaleDerivedTensorUnitIso M).inv
    ∀ (hbc : IsIso c) (hproj : IsIso ((canonicalProjectionMorphism (Ret[M]) (Ret[U])
      (inducedEtaleRingedToposMorphism π hM hU)).1 H (I.cotangentObject hM hB))),
    IsIso ((canonicalProjectionMorphism (Ret[M]) (Ret[U])
      (inducedEtaleRingedToposMorphism π hM hU)).1 H (I'.cotangentObject hM hB)) ∧
    UniversalCotangentMorphismBaseChange π hU hM p q ρ e hB hC I L s hc A d c
      (@universalCotangentMorphismComposite U M π hU hM A H
        (L.cotangentObject hU hC) (I.cotangentObject hM hB) d c hbc trace hproj) := by
  have desc := (cotangentMorphismDescentOnSquare_iff y p q π ρ e hM hU hB hC (SDM Y) (SDM S)
    hρ h F eF s hc).mp hdesc
  exact desc.2.elim fun _ hh => hh.elim fun hp base =>
    fun _ _ => ⟨hp a', base.2.1 a b t⟩

end HodgeAtoms.Stack
