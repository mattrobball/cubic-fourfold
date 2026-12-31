module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stack_tautological_line_subbundle
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.schemeTautologicalIncl.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part2.flf_dual_pullback_helpers
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part2.scheme_tautological_line_basechange_alpha_stepA
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part2.scheme_tautological_line_basechange_alpha_stepB
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part2.scheme_tautological_line_basechange_alpha_stepC
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part2.scheme_tautological_line_basechange_alpha_stepD
public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Opposite
open scoped MonoidalCategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u
/-- A contravariant functor applied to a composite of four morphisms: if each of the four
factors commutes with the next comparison map, then the composite does. -/
private theorem dualFunctor_map_four_steps {A B : Type*} [Category A] [Category B]
    (Δ : Aᵒᵖ ⥤ B) {X0 X1 X2 X3 X4 : A} {a1 : X0 ⟶ X1} {a2 : X1 ⟶ X2} {a3 : X2 ⟶ X3}
    {a4 : X3 ⟶ X4} {W V1 V2 V3 V4 U : B} {p : Δ.obj (op X0) ⟶ W}
    {q1 : Δ.obj (op X1) ⟶ V1} {r1 : V1 ⟶ W} {q2 : Δ.obj (op X2) ⟶ V2} {r2 : V2 ⟶ V1}
    {q3 : Δ.obj (op X3) ⟶ V3} {s3 : V3 ⟶ V4} {r3 : V4 ⟶ V2}
    {q4 : Δ.obj (op X4) ⟶ U} {s4 : U ⟶ V4}
    (hA : Δ.map a1.op ≫ p = q1 ≫ r1) (hB : Δ.map a2.op ≫ q1 = q2 ≫ r2)
    (hC : Δ.map a3.op ≫ q2 = q3 ≫ s3 ≫ r3) (hD : Δ.map a4.op ≫ q3 ≫ s3 = q4 ≫ s4)
    {α : X0 ⟶ X4} {β : V4 ⟶ W} (hα : α = a1 ≫ a2 ≫ a3 ≫ a4) (hβ : β = r3 ≫ r2 ≫ r1) :
    Δ.map α.op ≫ p = q4 ≫ s4 ≫ β := by
  subst hα hβ
  simp only [op_comp, Functor.map_comp, Category.assoc]
  rw [hA, reassoc_of% hB, reassoc_of% hC, reassoc_of% hD]

/-- The dual of the canonical identification `f^* π^* E ≅ π'^* E'` of a commutative square
of schemes, compared with the dual pullback comparisons. -/
private theorem dualFunctor_map_pullback_square {P Q R S : Scheme.{u}} (f : P ⟶ Q)
    (π : Q ⟶ R) (π' : P ⟶ S) (g : S ⟶ R) (hsq : f ≫ π = π' ≫ g)
    (E : FiniteLocallyFreeSheaf R) (E' : FiniteLocallyFreeSheaf S)
    (ε : (FiniteLocallyFreeSheaf.pullback g).obj E ≅ E') :
    FiniteLocallyFreeSheaf.dualFunctor.map
          ((FiniteLocallyFreeSheaf.pullbackComp f π).app E ≪≫
            finiteLocallyFreePullbackCongr hsq E ≪≫
            ((FiniteLocallyFreeSheaf.pullbackComp π' g).app E).symm ≪≫
            (FiniteLocallyFreeSheaf.pullback π').mapIso ε).hom.op ≫
        (FiniteLocallyFreeSheaf.pullbackDualIso f
          ((FiniteLocallyFreeSheaf.pullback π).obj E)).inv ≫
        (FiniteLocallyFreeSheaf.pullback f).map
          (FiniteLocallyFreeSheaf.pullbackDualIso π E).inv =
      (FiniteLocallyFreeSheaf.pullbackDualIso π' E').inv ≫
        (FiniteLocallyFreeSheaf.pullback π').map
          (FiniteLocallyFreeSheaf.pullbackDualIso g E ≪≫
            (FiniteLocallyFreeSheaf.dualFunctor.mapIso ε.op).symm).inv ≫
        ((FiniteLocallyFreeSheaf.pullbackComp π' g).app E.dual ≪≫
          finiteLocallyFreePullbackCongr hsq.symm E.dual ≪≫
          ((FiniteLocallyFreeSheaf.pullbackComp f π).app E.dual).symm).hom :=
  dualFunctor_map_four_steps FiniteLocallyFreeSheaf.dualFunctor
    (schemeTautologicalLineBaseChange_alphaStepA f π E)
    (schemeTautologicalLineBaseChange_alphaStepB hsq E)
    (schemeTautologicalLineBaseChange_alphaStepC π' g E)
    (schemeTautologicalLineBaseChange_alphaStepD π' g E E' ε)
    rfl rfl

/-- Dualizing the canonical identification `α : f^* π^* E ≅ π'^* E'` and composing with the
dual pullback comparisons gives the inverse dual pullback comparison on `π'` followed by the
pullback of the inverse dual test-module isomorphism and the canonical identification `β`
of pulled-back dual test modules. -/
@[blueprint "scheme_tautological_line_basechange_alpha_dual"]
theorem schemeTautologicalLineBaseChange_alphaDual
    {T' T : Scheme.{u}} (g : T' ⟶ T)
    (E : FiniteLocallyFreeSheaf T) (E' : FiniteLocallyFreeSheaf T')
    (ε : (FiniteLocallyFreeSheaf.pullback g).obj E ≅ E') :
    let D := dualQuasicoherent E
    let D' := dualQuasicoherent E'
    let e : (Scheme.Modules.pullback g).obj D.obj ≅ D'.obj :=
      eqToIso (FiniteLocallyFreeSheaf.pullback_obj_obj g E.dual).symm ≪≫
        (Scheme.Modules.isFiniteLocallyFree T').ι.mapIso
          (FiniteLocallyFreeSheaf.pullbackDualIso g E ≪≫
            (FiniteLocallyFreeSheaf.dualFunctor.mapIso ε.op).symm)
    let f : Scheme.Modules.projectiveBundle (D'.obj : T'.Modules) ⟶
        Scheme.Modules.projectiveBundle (D.obj : T.Modules) :=
      @Scheme.Modules.projectiveBundleMap.{u} T T' g D.obj D'.obj D.property D'.property
        e.hom (@IsIso.epi_of_iso _ _ _ _ e.hom (Iso.isIso_hom e))
    let π := Scheme.Modules.projectiveBundleπ (D.obj : T.Modules)
    let π' := Scheme.Modules.projectiveBundleπ (D'.obj : T'.Modules)
    let hsq : f ≫ π = π' ≫ g := (projectiveBundleMap_ofIso_isPullback g D.obj D'.obj e).w
    let α : (FiniteLocallyFreeSheaf.pullback f).obj
          ((FiniteLocallyFreeSheaf.pullback π).obj E) ≅
        (FiniteLocallyFreeSheaf.pullback π').obj E' :=
      (FiniteLocallyFreeSheaf.pullbackComp f π).app E ≪≫
        finiteLocallyFreePullbackCongr hsq E ≪≫
        ((FiniteLocallyFreeSheaf.pullbackComp π' g).app E).symm ≪≫
        (FiniteLocallyFreeSheaf.pullback π').mapIso ε
    let eFLF : (FiniteLocallyFreeSheaf.pullback g).obj E.dual ≅ E'.dual :=
      FiniteLocallyFreeSheaf.pullbackDualIso g E ≪≫
        (FiniteLocallyFreeSheaf.dualFunctor.mapIso ε.op).symm
    let β : (FiniteLocallyFreeSheaf.pullback π').obj ((FiniteLocallyFreeSheaf.pullback g).obj E.dual) ≅
        (FiniteLocallyFreeSheaf.pullback f).obj ((FiniteLocallyFreeSheaf.pullback π).obj E.dual) :=
      (FiniteLocallyFreeSheaf.pullbackComp π' g).app E.dual ≪≫
        finiteLocallyFreePullbackCongr hsq.symm E.dual ≪≫
        ((FiniteLocallyFreeSheaf.pullbackComp f π).app E.dual).symm
    FiniteLocallyFreeSheaf.dualFunctor.map α.hom.op ≫
        (FiniteLocallyFreeSheaf.pullbackDualIso f
          ((FiniteLocallyFreeSheaf.pullback π).obj E)).inv ≫
        (FiniteLocallyFreeSheaf.pullback f).map (FiniteLocallyFreeSheaf.pullbackDualIso π E).inv =
      (FiniteLocallyFreeSheaf.pullbackDualIso π' E').inv ≫
        (FiniteLocallyFreeSheaf.pullback π').map eFLF.inv ≫ β.hom := by
  intro D D' e f π π' hsq α eFLF β
  exact dualFunctor_map_pullback_square f π π' g hsq E E' ε

end HodgeAtoms.Stack
