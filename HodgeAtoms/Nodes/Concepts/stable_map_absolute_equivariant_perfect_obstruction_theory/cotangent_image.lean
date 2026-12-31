module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.universal_cotangent_morphism_base_change
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.image_descent
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.transport
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_quotient_derived_pullback_descent_public.IsEquivariantDerivedHom
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_quotient_derived_pullback_descent_public.IsEquivariantDerivedHom.api

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.stable_map_relative_pot_on_slice
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.stable_map_obstruction_complex_with.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.virtual_class_unique.compare_descended
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.perfect_amplitude_qc_bounded
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_projection_formula_public.IsDmSmallQcoh.api
public noncomputable section
open CategoryTheory CategoryTheory.Sheaf MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal
open AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms

universe u

set_option cleanup.letToHave false
variable {S : Scheme.{u}} {G : Over S} [GrpObj G] {M : StackOver S}
variable {actM : DmStackGroupAction (G := G) M.X M.toBase}

variable (hM : IsDeligneMumford M.X)
variable (hGM : IsDeligneMumford (groupSchemeActionProduct G M).X)
attribute [local instance] smallEtaleHasDerivedCategory _root_.Child1
set_option backward.isDefEq.respectTransparency false
attribute [-instance] HodgeAtoms.Stack.smallSheafModuleDerivedCategory_dm_derived_base_change_comparison
attribute [local irreducible] instCategoryDerivedCategory

open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image

/-- Pull the source descent of an equivariant map across an isomorphism. -/
theorem transportedDescent_arrow
    (hW : IsDeligneMumford (tripDom (G := G) M.toBase))
    {E₁ W K : DerivedCategory.{u+1} (DifferentialStackModules M.X)}
    (dL : EquivariantActionGroupoidDescent S G hM actM K
      hGM (smallEtaleHasDerivedCategory _) hW (smallEtaleHasDerivedCategory _))
    (e : E₁ ≅ W) (φ : W ⟶ K) (f : E₁ ⟶ K) (hf : e.hom ≫ φ = f)
    (hw : ∃ dW : EquivariantActionGroupoidDescent S G hM actM W
      hGM (smallEtaleHasDerivedCategory _) hW (smallEtaleHasDerivedCategory _),
      IsEquivariantDerivedHom hM actM dW dL φ) :
    ∃ dE : EquivariantActionGroupoidDescent S G hM actM E₁
      hGM (smallEtaleHasDerivedCategory _) hW (smallEtaleHasDerivedCategory _),
      IsEquivariantDerivedHom hM actM dE dL f := by
  obtain ⟨dW, he⟩ := hw
  obtain ⟨dE, hd⟩ := exists_transportedDescent hM actM dW e
  refine ⟨dE, ?_⟩
  rw [isEquivariantDerivedHom_iff] at he ⊢
  rw [← hf, hd, Functor.map_comp, Category.assoc, he]
  simp only [Iso.trans_hom, Functor.mapIso_hom, Iso.symm_hom, Category.assoc,
    ← Functor.map_comp, Iso.inv_hom_id_assoc]

namespace Stack
attribute [local instance] derived_monoidal_structure derived_symmetric_monoidal_tensor
open TauCeti.AlgebraicGeometry.Spaces
set_option quotPrecheck false
local notation "SDM" T => algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj T)
local notation "Modules" X => DifferentialStackModules X
local notation "Ret[" X "]" => structureSheafCommRing (StackInGroupoids.toSchPseudofunctor X)
local notation "Cell(" Y "," X ";" f "," g ")" => @Iso _
  (Pseudofunctor.StrongTrans.homCategory
    (F := StackInGroupoids.toSchPseudofunctor Y) (G := StackInGroupoids.toSchPseudofunctor X)) f g

/-- Transfer a factorization with a dependent property along equality of its target index. -/
theorem exists_arrow_eqToHom {C : Type*} [Category* C] {I : Type*} (L : I → C)
    {V W : C} (e : V ≅ W) {i j : I} (h : i = j)
    (f : V ⟶ L i) (Q : ∀ k : I, (W ⟶ L k) → Prop) (g : W ⟶ L j)
    (he : e.hom ≫ g = f ≫ eqToHom (congrArg L h)) (hg : Q j g) :
    ∃ t : W ⟶ L i, e.hom ≫ t = f ∧ Q i t := by
  subst j
  exact ⟨g, by simpa using he, hg⟩

/-- Extract the base change law for the actual chosen cotangent presentation,
the perfect direct image, and the identifying isomorphism of its resolution. -/
theorem stableMapPOT_baseChangeData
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
      (dmModulePullbackObj (SDM Y) D.hU D.F Ω)
    let traceData := (D.system.descent π D.hU D.hM D.hc).data
    let H := (DerivedCategory.singleFunctor (Modules U) (-1)).obj traceData.line
    let E := (unboundedTotalDirectImage (inducedEtaleRingedToposMorphism π D.hM D.hU)).obj (A ⊗ H)

    let I := D.pot.presentation
    let Iρ := RelativeDmCotangentPresentation.ofSmoothAtlas (f := ρ) D.hU D.hC D.a'
    let c := (RelativeDmCotangentDescent D.hM D.hU D.hB D.hC p ρ π q eComm I Iρ).val
    let d := (smoothTargetRelativeDifferential y (SDM Y) (SDM S)
      D.aS D.hU D.hC ρ D.hρ D.a' D.h D.F D.eF).val
    IsDmSmallQcoh D.hM E ∧
      ∃ (φ : E ⟶ I.cotangentObject D.hM D.hB)
        (eE : DerivedCategory.Q.obj D.pot.resolution ≅ E),
        eE.hom ≫ φ = D.pot.morphism ∧
        UniversalCotangentMorphismBaseChange π D.hU D.hM p q ρ eComm D.hB D.hC
          I Iρ D.system D.hc A d c φ := by
  intro Ω A traceData H E
  have hObs := (stableMapObstructionComplexWith_iff y p q π ρ eComm
    D.hM D.hU D.hB D.hC D.hρ D.h D.F D.eF D.system D.hc _ _).mp D.valid.2.2.2.2.2
  obtain ⟨hbc, hproj, hp, eE, he⟩ := hObs.2.2.2
  have hb := (CotangentMorphismDescentOnSquare.baseChange_at y p q π ρ eComm
    D.hM D.hU D.hB D.hC D.hρ D.h D.F D.eF D.system D.hc hObs.1
    D.a D.a D.a' D.aS hbc hproj).2
  have hq : IsDmSmallQcoh D.hM E :=
    (isDmSmallQcoh_iff D.hM E).mpr (perfectAmplitudeComplex_qc_bounded D.hM E hObs.2.2.1).1
  let Iρ := RelativeDmCotangentPresentation.ofSmoothAtlas (f := ρ) D.hU D.hC D.a'
  let d := (smoothTargetRelativeDifferential y (SDM Y) (SDM S)
    D.aS D.hU D.hC ρ D.hρ D.a' D.h D.F D.eF).val
  let Q := fun (I : RelativeDmCotangentPresentation p) (φ : E ⟶ I.cotangentObject D.hM D.hB) =>
    UniversalCotangentMorphismBaseChange π D.hU D.hM p q ρ eComm D.hB D.hC
      I Iρ D.system D.hc A d
      (RelativeDmCotangentDescent D.hM D.hU D.hB D.hC p ρ π q eComm I Iρ).val φ
  obtain ⟨φ, hφ⟩ := exists_arrow_eqToHom
    (fun I : RelativeDmCotangentPresentation p => I.cotangentObject D.hM D.hB)
    eE hp D.pot.morphism Q _ he hb
  exact ⟨hq, φ, eE, hφ⟩

end Stack
end HodgeAtoms
