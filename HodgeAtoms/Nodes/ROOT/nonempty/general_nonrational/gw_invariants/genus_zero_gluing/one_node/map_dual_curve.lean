module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.map_duality
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.map_arrow
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.bf_square_zero_lift_naturality

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.map_dual_apply
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.rational_fourfolds_property.isomorphism_invariance.transport_data.stable_map_virtual_class_target_iso.smooth_factor
import HodgeAtoms.Nodes.Concepts.dm_cotangent_comparison_change_source
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.map_arrow.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.stable_map_obstruction_complex_with.api

public noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open CategoryTheory CategoryTheory.Sheaf MonoidalCategory
open AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image

namespace HodgeAtoms.Stack

attribute [local instance] smallEtaleHasDerivedCategory _root_.Child1
attribute [local instance] derived_monoidal_structure derived_symmetric_monoidal_tensor

local notation "D[" X "]" => DerivedCategory (DifferentialStackModules X)
local notation "Ret[" X "]" => structureSheafCommRing (StackInGroupoids.toSchPseudofunctor X)
local notation "Cell(" Y "," X ";" f "," g ")" => @Iso _
  (Pseudofunctor.StrongTrans.homCategory
    (F := StackInGroupoids.toSchPseudofunctor Y) (G := StackInGroupoids.toSchPseudofunctor X)) f g
set_option quotPrecheck false
local notation "R*(" f "," hS "," hX ")" =>
  unboundedTotalDirectImage (inducedEtaleRingedToposMorphism f hS hX)
local notation "adj(" f "," hS "," hX ")" =>
  DerivedPullbackDirectImageAdjunctionData.derivedAdj (derivedPullbackDirectImageAdjunction _ _
    (inducedEtaleRingedToposMorphism f hS hX))

local notation "SDM" T:max =>
  algebraicSpace_isDeligneMumford (Spaces.AlgSpace.ofScheme.obj T)

/-- A factorization of the differential for one presentation induces a coefficient isomorphism for any other presentation of the same cotangent object. -/
theorem mapDualCoefficient
    {C D : Type*} [Category* C] [Category* D] (L : C ⥤ D)
    {K A B : C} {N W : D} (φ : K ≅ A) (w : A ≅ B) (i : N ≅ L.obj B)
    (g : N ⟶ W) (x : L.obj B ⟶ W) (z : L.obj A ⟶ W)
    (hg : i.hom ≫ x = g) (hw : L.map w.hom ≫ x = z) :
    ∃ j : L.obj K ≅ N, j.hom ≫ g = L.map φ.hom ≫ z := by
  refine ⟨L.mapIso (φ ≪≫ w) ≪≫ i.symm,?_⟩
  change (L.map (φ.hom ≫ w.hom) ≫ i.inv) ≫ g = _
  rw [← hg,Category.assoc,i.inv_hom_id_assoc,L.map_comp,Category.assoc,hw]

/-- The obstruction arrow of a family identifies with the dual tangent pushforward and recovers the cotangent descent differential on pulling back to the curve. -/
theorem mapDualCurveArrow {Y S : Scheme.{0}} {y : Y ⟶ S} [Smooth y]
    {M U B C : StackInGroupoids.{0}} {p : StackInGroupoids.Hom M B}
    {q : StackInGroupoids.Hom C B} {π : StackInGroupoids.Hom U M} {ρ : StackInGroupoids.Hom U C}
    {e : Cell(U, B; π.vcomp p, ρ.vcomp q)} {hM : IsDeligneMumford M} {hB : IsAlgebraicStack B}
    {h : StackInGroupoids.Hom C (schemeStack S)} {F : StackInGroupoids.Hom U (schemeStack Y)}
    {P : RelativeDmCotangentPresentation p} {E : D[M]} {φ : E ⟶ P.cotangentObject hM hB}
    (harr : IsMapObstructionArrow y p q π ρ e hM hB h F P φ) (hU : IsDeligneMumford U)
    (hπ : IsProperNodalFamily π) (hS : IsAlgebraicStack (schemeStack S))
    (A : RelativeDmCotangentPresentation (schemeStackMap y))
    {K : D[schemeStack Y]} (hK : IsBundleComplex K)
    (φY : K ≅ A.cotangentObject (SDM Y) hS) :
    let V := (dmStackDerivedPullback F (SDM Y) hU).obj (complexDual K)
    ∀ [hχ : IsIso (dualPullback hM hU π ((R*(π,hM,hU)).obj V))],
    ∃ (hC : IsAlgebraicStack C)
      (eF : Cell(U, schemeStack S; F.vcomp (schemeStackMap y), ρ.vcomp h))
      (Q : RelativeDmCotangentPresentation ρ)
      (hbc : IsIso (RelativeDmCotangentDescent hM hU hB hC p ρ π q e P Q).val)
      (Θ : E ≅ complexDual ((R*(π,hM,hU)).obj V)),
      pullbackToDual hU (SDM Y) F K ≫ complexDualMap ((adj(π,hM,hU)).counit.app V) ≫
        inv (dualPullback hM hU π ((R*(π,hM,hU)).obj V)) ≫
          (dmStackDerivedPullback π hM hU).map (Θ.inv ≫ φ) =
          (dmStackDerivedPullback F (SDM Y) hU).map φY.hom ≫
            (RelativeDmCotangentDescent (SDM Y) hU hS hC (schemeStackMap y) ρ F h eF A Q).val ≫
              inv (RelativeDmCotangentDescent hM hU hB hC p ρ π q e P Q).val := by
  intro V hχ
  rw [isMapObstructionArrow_iff] at harr
  obtain ⟨hU',hC,hρ,eF,tr,system,hc,a,a',aS,hnorm,_,hstable⟩ := harr
  have hs := (stableMapObstructionComplexWith_iff y p q π ρ e hM hU' hB hC hρ h F eF
    system hc (fun condition => condition a a' aS)
    (fun _ I E' ψ => ∃ (hP : P = I) (i : E ≅ E'),
      i.hom ≫ ψ = φ ≫ eqToHom (congrArg (fun R => R.cotangentObject hM hB) hP))
    (fun _ P => P)).mp hstable
  obtain ⟨_,_,_,hbc,hproj,hP,i,hi⟩ := hs
  subst P
  rw [eqToHom_refl,Category.comp_id] at hi
  let I := RelativeDmCotangentPresentation.ofSmoothAtlas (f := p) hM hB a
  let Q := RelativeDmCotangentPresentation.ofSmoothAtlas (f := ρ) hU hC a'
  let J := RelativeDmCotangentPresentation.ofSmoothAtlas (f := schemeStackMap y) (SDM Y) hS aS
  obtain ⟨l,hl⟩ := smoothTargetRelativeDifferential_factor y (SDM Y) (SDM S) aS hU hC ρ hρ a' h F eF
  have hw := dmCotangentComparisonChangeSource (SDM Y) hU hS hC F h eF A J Q
  obtain ⟨j,hj⟩ := mapDualCoefficient (dmStackDerivedPullback F (SDM Y) hU) φY
    (dmCotangentIdentitySquareIso (SDM Y) hS (schemeStackMap y) A J) l _ _ _ hl hw
  obtain ⟨Θ,hΘ⟩ := mapDualOnCurve hU hM hπ I hB F hK hnorm system hc j _ _ hj
    (RelativeDmCotangentDescent hM hU hB hC p ρ π q e I Q).val φ i hi
  refine ⟨hC,eF,Q,hbc,Θ,?_⟩
  rw [Category.assoc] at hΘ
  exact hΘ

end HodgeAtoms.Stack
