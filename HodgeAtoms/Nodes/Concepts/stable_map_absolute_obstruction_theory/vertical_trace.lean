module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.rational_fourfolds_property.isomorphism_invariance.transport_data.stable_map_virtual_class_target_iso.pot_transport_arrow
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.virtual_class_unique.universal_cotangent_composite_transport
public noncomputable section

namespace HodgeAtoms.Stack

open CategoryTheory CategoryTheory.Limits CategoryTheory.Sheaf AlgebraicGeometry Opposite
open MonoidalCategory MonoidalClosed Bicategory
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image

attribute [local instance] _root_.Child1
attribute [local instance] derived_monoidal_structure derived_symmetric_monoidal_tensor
attribute [local instance] smallEtaleHasDerivedCategory
attribute [local irreducible] instCategoryDerivedCategory

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 512
set_option cleanup.letToHave false
set_option quotPrecheck false

local notation "SDM" T => algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj T)
local notation "Modules" X => DifferentialStackModules X
local notation "Ret[" X "]" => structureSheafCommRing (StackInGroupoids.toSchPseudofunctor X)
local notation "Der[" X "]" => DerivedCategory (DifferentialStackModules X)
local notation "Cell(" Y "," X ";" f "," g ")" => @Iso _
  (Pseudofunctor.StrongTrans.homCategory
    (F := StackInGroupoids.toSchPseudofunctor Y) (G := StackInGroupoids.toSchPseudofunctor X)) f g


/-- Present the given stable map obstruction morphism using any isomorphic
dualizing pair with compatible trace on the same universal curve. -/
theorem verticalPOTTraceTransport
    {Y S : Scheme.{0}} (y : Y ⟶ S) [Smooth y]
    (baseDim : ℤ) (M : StackOver S)
    {B C U : StackInGroupoids.{0}}
    (p : StackInGroupoids.Hom M.X B) (q : StackInGroupoids.Hom C B)
    (π : StackInGroupoids.Hom U M.X) (ρ : StackInGroupoids.Hom U C)
    (eComm : Cell(U, B; π.vcomp p, ρ.vcomp q))
    {isTargetLift : StackInGroupoids.Hom C (schemeStack S) →
      StackInGroupoids.Hom U (schemeStack Y) → Prop}
    (D : StableMapRelativePOTData (U := U) y baseDim M p q π ρ eComm isTargetLift) :
    let Ω := (sheafDifferentialPair
      (inducedEtaleRingedToposMorphism (schemeStackMap y) (SDM S) (SDM Y)).structureMap).1
    let A := (DerivedCategory.singleFunctor (Modules U) 0).obj
      ((Sheaf.modulePullback (Ret[schemeStack Y]) (Ret[U])
        (inducedEtaleRingedToposMorphism D.F (SDM Y) D.hU)).obj Ω)
    let traceData := (D.system.descent π D.hU D.hM D.hc).data
    let H := (DerivedCategory.singleFunctor (Modules U) (-1)).obj traceData.line
    let R := unboundedTotalDirectImage (inducedEtaleRingedToposMorphism π D.hM D.hU)
    let tr := @NodalTraceData.trace U M.X π D.hU D.hM D.tr traceData ≫
      (etaleDerivedTensorUnitIso M.X).inv
    ∀ (H' : Der[U]) (tr' : R.obj H' ⟶ 𝟙_ Der[M.X]) (b : H ≅ H'),
      R.map b.hom ≫ tr' = tr →
    let E := (unboundedTotalDirectImage (inducedEtaleRingedToposMorphism π D.hM D.hU)).obj (A ⊗ H')
    let I := RelativeDmCotangentPresentation.ofSmoothAtlas (f := p) D.hM D.hB D.a
    let Iρ := RelativeDmCotangentPresentation.ofSmoothAtlas (f := ρ) D.hU D.hC D.a'
    let c := (RelativeDmCotangentDescent D.hM D.hU D.hB D.hC p ρ π q eComm I Iρ).val
    ∃ (hbc : IsIso c)
      (hproj : IsIso ((canonicalProjectionMorphism (Ret[M.X]) (Ret[U])
        (inducedEtaleRingedToposMorphism π D.hM D.hU)).1 H' (I.cotangentObject D.hM D.hB))),
      let φ := @universalCotangentMorphismComposite U M.X π D.hU D.hM A H'
        (Iρ.cotangentObject D.hU D.hC) (I.cotangentObject D.hM D.hB)
        (smoothTargetRelativeDifferential y (SDM Y) (SDM S)
          D.aS D.hU D.hC ρ D.hρ D.a' D.h D.F D.eF).val
        c hbc
        tr' hproj
      ∃ (hPres : D.pot.presentation = I)
        (eE : DerivedCategory.Q.obj D.pot.resolution ≅ E),
        eE.hom ≫ φ = D.pot.morphism ≫
          eqToHom (congrArg (fun P => P.cotangentObject D.hM D.hB) hPres) := by
  intro Ω A td H R tr H' tr' b hb E I Iρ c
  obtain ⟨ic, ig, hI, j, hj⟩ := (targetIso_obs_extract y baseDim M p q π ρ eComm D).2
  let K := I.cotangentObject D.hM D.hB
  let X := Iρ.cotangentObject D.hU D.hC
  let γ := canonicalProjectionMorphism (Ret[M.X]) (Ret[U])
    (inducedEtaleRingedToposMorphism π D.hM D.hU)
  have ic' : IsIso c := ic
  have ig₀ : IsIso (γ.1 H K) := ig
  have ig' : IsIso (γ.1 H' K) := by
    have h := γ.2.2.1 b.hom K
    have hs : IsIso (tensorHom (R.map b.hom) (𝟙 K) ≫ γ.1 H' K) := by
      rw [← h]
      infer_instance
    exact IsIso.of_isIso_comp_left (tensorHom (R.map b.hom) (𝟙 K)) _
  let d := (smoothTargetRelativeDifferential y (SDM Y) (SDM S)
    D.aS D.hU D.hC ρ D.hρ D.a' D.h D.F D.eF).val
  let J := R.mapIso (tensorIso (Iso.refl A) b)
  refine ⟨ic', ig', hI, j ≪≫ J, ?_⟩
  have h := universalCotangentMorphismComposite_transport π D.hU D.hM A A H H' X X K
    (Iso.refl A) b (Iso.refl X) d d c c tr tr' (by simp) (by simp) hb
  rw [Iso.trans_hom, Category.assoc]
  exact (congrArg (j.hom ≫ ·) h).trans hj

end HodgeAtoms.Stack
