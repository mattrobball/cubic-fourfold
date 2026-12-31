module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.curve_recovery
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.trace_with_recovery
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.prestable_theory
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.recovery_change
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.rational_fourfolds_property.isomorphism_invariance.transport_data.stable_map_virtual_class_target_iso.smooth_factor
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.curve_comparison
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.stable_map_obstruction_complex_with.api
public section

set_option autoImplicit false
set_option cleanup.letToHave false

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

/-- An isomorphism inserted between two maps and its inverse cancel. -/
theorem bigJFixed_recovery_cancel {C E : Type*} [Category* C] [Category* E] (G : C ⥤ E) {X Y : C}
    (φ : X ≅ Y) {A B : E} (w : A ⟶ G.obj Y) (d : G.obj Y ⟶ B) :
    (w ≫ (G.mapIso φ.symm).hom) ≫ G.map φ.hom ≫ d = w ≫ d := by
  simp [← Functor.map_comp_assoc]

/-- An equation that ends with the inverse of a comparison map passes along an equality of the
objects compared. -/
theorem bigJFixed_recovery_cast {ι C E : Type*} [Category* C] [Category* E] (cot : ι → C)
    (G : C ⥤ E) {T : E} (c : ∀ P, G.obj (cot P) ⟶ T) {P P' : ι} (hp : P = P') {A V : C}
    (t : A ⟶ V) (f : V ⟶ cot P) {X₀ X₁ X₂ : E} (a : X₀ ⟶ X₁) (a' : X₁ ⟶ X₂) (a'' : X₂ ⟶ G.obj A)
    {Y₀ : E} (b : X₀ ⟶ Y₀) (b' : Y₀ ⟶ T) (h' : IsIso (c P'))
    (h : a ≫ a' ≫ a'' ≫ G.map (t ≫ f ≫ eqToHom (congrArg cot hp)) =
      b ≫ b' ≫ @inv _ _ _ _ (c P') h') :
    ∃ h₀ : IsIso (c P), a ≫ a' ≫ a'' ≫ G.map (t ≫ f) = b ≫ b' ≫ @inv _ _ _ _ (c P) h₀ := by
  subst hp
  exact ⟨h',by simpa only [eqToHom_refl,Category.comp_id] using h⟩

/-- The pairing of the obstruction theory of stable maps with the direct image on the curve: every
relative theory of stable maps is recovered from its universal map on the curve. -/
theorem bigJFixed_obstruction_recovery
    {Y S : Scheme.{0}} {y : Y ⟶ S} [Smooth y]
    {baseDim : ℤ} {M : StackOver S}
    {B C U : StackInGroupoids.{0}}
    {p : StackInGroupoids.Hom M.X B} {q : StackInGroupoids.Hom C B}
    {π : StackInGroupoids.Hom U M.X} {ρ : StackInGroupoids.Hom U C}
    {eComm : Cell(U, B; π.vcomp p, ρ.vcomp q)}
    {isTargetLift : StackInGroupoids.Hom C (schemeStack S) →
      StackInGroupoids.Hom U (schemeStack Y) → Prop}
    (D : StableMapRelativePOTData (U := U) y baseDim M p q π ρ eComm isTargetLift)
    (hπ : IsProperNodalFamily π)
    (A : RelativeDmCotangentPresentation (schemeStackMap y))
    {K : D[schemeStack Y]} (hK : IsBundleComplex K)
    (φY : K ≅ A.cotangentObject (SDM Y) (SDM S).isAlgebraicStack) :
    ∃ Θ, bigJFixed_curve_recovery D A φY Θ := by
  let A' := RelativeDmCotangentPresentation.ofSmoothAtlas (f := schemeStackMap y)
    (SDM Y) (SDM S).isAlgebraicStack D.aS
  let φ' := φY ≪≫ dmCotangentIdentitySquareIso (SDM Y) (SDM S).isAlgebraicStack (schemeStackMap y) A A'
  let Q := RelativeDmCotangentPresentation.ofSmoothAtlas (f := ρ) D.hU D.hC D.a'
  have hObs := (stableMapObstructionComplexWith_iff y p q π ρ eComm
    D.hM D.hU D.hB D.hC D.hρ D.h D.F D.eF D.system D.hc _ _).mp D.valid.2.2.2.2.2
  obtain ⟨hbc, hproj, hp, i, hi⟩ := hObs.2.2.2
  obtain ⟨w, hw⟩ := smoothTargetRelativeDifferential_factor y (SDM Y) (SDM S) D.aS D.hU D.hC
    ρ D.hρ D.a' D.h D.F D.eF
  let j := w ≪≫ (dmStackDerivedPullback D.F (SDM Y) D.hU).mapIso φ'.symm
  have hj : j.hom ≫ (dmStackDerivedPullback D.F (SDM Y) D.hU).map φ'.hom ≫
      (RelativeDmCotangentDescent (SDM Y) D.hU (SDM S).isAlgebraicStack D.hC
        (schemeStackMap y) ρ D.F D.h D.eF A' Q).val =
      (smoothTargetRelativeDifferential y (SDM Y) (SDM S) D.aS D.hU D.hC ρ D.hρ D.a' D.h D.F D.eF).val := by
    refine Eq.trans ?_ hw
    exact bigJFixed_recovery_cancel (dmStackDerivedPullback D.F (SDM Y) D.hU) φ' w.hom _
  obtain ⟨Θ,_,⟨hχ,hr⟩,_⟩ := bigJFixed_trace_with_recovery D.hU hπ (SDM S).isAlgebraicStack
    D.b D.valid.2.1 A' hK φ' D.hC D.eF Q D.valid.2.2.2.1 D.system D.hc j _ hj i hi
  refine ⟨Θ,bigJFixed_recovery_change D A A' φY Θ ((bigJFixed_curve_recovery_iff ..).mpr ?_)⟩
  intro Q' c₀ V
  obtain ⟨h₀,h⟩ := bigJFixed_recovery_cast
    (fun P : RelativeDmCotangentPresentation p => P.cotangentObject D.hM D.hB)
    (dmStackDerivedPullback π D.hM D.hU)
    (fun P => (RelativeDmCotangentDescent D.hM D.hU D.hB D.hC p ρ π q eComm P Q).val) hp
    Θ.inv D.pot.morphism _ _ _ _ _ hbc hr
  exact ⟨h₀,hχ,h⟩

/-- The centre: every prestable theory of a fixed target is recovered from its universal map. -/
theorem bigJFixed_centre_recovery {F : SmoothProjectiveComplexVariety} {m : ℕ}
    {β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint F.over)}
    (T : PrestableTheory F m β) (A : RelativeDmCotangentPresentation (schemeStackMap F.structureMap))
    {K : D[schemeStack F.scheme]} (hK : IsBundleComplex K)
    (φ : K ≅ A.cotangentObject (SDM F.scheme) (SDM (Spec (CommRingCat.of ℂ))).isAlgebraicStack) :
    ∃ Θ, bigJFixed_curve_recovery T.theory A φ Θ :=
  bigJFixed_obstruction_recovery T.theory (bigJFixed_universal_nodal T) A hK φ

end HodgeAtoms.Stack
