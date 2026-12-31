module

public meta import HodgeAtoms.Blueprint.Attr

public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_derived_weight_decomposition_public.CochainPresentationCompatSquare
public import HodgeAtoms.Nodes.Concepts.dm_stack_module_linearization
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.dm_derived_action_descent_public.EquivariantActionGroupoidDescent
public import HodgeAtoms.Nodes.«def».stack_layer.relative_perfect_obstruction_theory_public.smallEtaleHasDerivedCategory
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_derived_weight_decomposition_public.CochainPresentationCompatSquare.api

import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.dm_derived_action_descent.equality_iso_refl.api
import HodgeAtoms.Nodes.Concepts.dm_stack_action_pullbacks_public.dmModulePullback.api

public noncomputable section

open CategoryTheory Limits MonoidalCategory Opposite
open AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open TauCeti.SheafOfModules (ringCatSheaf)
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image
open scoped Bicategory MonObj Pseudofunctor.StrongTrans

namespace HodgeAtoms

universe u

set_option backward.isDefEq.respectTransparency false

set_option warn.classDefReducibility false in
attribute [local instance] HodgeAtoms.Stack.smallEtaleHasDerivedCategory _root_.Child1
attribute [local instance] derived_monoidal_structure derived_symmetric_monoidal_tensor

/-- Reindex a compatible presentation along an equality of the action map with
another map, in particular with the projection for a trivial action. -/
theorem cochain_trivialActionDescentAut_eq
    {S : Scheme.{u}} {G : Over S} [GrpObj G]
    {X : StackInGroupoids.{u}} {toBase : StackInGroupoids.Hom X (schemeStack S)}
    (hX : IsDeligneMumford X)
    (action : DmStackGroupAction (S := S) (G := G) X toBase)
    (hProd : IsDeligneMumford (groupSchemeActionProduct G ⟨X, toBase⟩).X)
    {hDerivedProd : HasDerivedCategory.{u + 1}
      (DifferentialStackModules (groupSchemeActionProduct G ⟨X, toBase⟩).X)}
    (hTriple : IsDeligneMumford (tripDom (S := S) (G := G) toBase))
    {hDerivedTriple : HasDerivedCategory.{u + 1}
      (DifferentialStackModules (tripDom (S := S) (G := G) toBase))}
    {K : DerivedCategory.{u + 1} (DifferentialStackModules X)}
    (desc : EquivariantActionGroupoidDescent S G hX action K hProd hDerivedProd
      hTriple hDerivedTriple)
    (complex : CochainComplex (DifferentialStackModules X) ℤ)
    (lin : ∀ n : ℤ, DmStackModuleLinearization S G hX action hProd hTriple (complex.X n))
    (diff_eq : ∀ n : ℤ,
      (dmModulePullback (groupSchemeActionProjectionPseudofunctor G ⟨X, toBase⟩) hX hProd).map
          (complex.d n (n + 1)) ≫ (lin (n + 1)).lin.hom =
        (lin n).lin.hom ≫ (dmModulePullback action.smul hX hProd).map (complex.d n (n + 1)))
    (iso : DerivedCategory.Q.obj complex ≅ K)
    (hCompat : CochainPresentationCompatSquare hX action hProd hTriple desc complex lin diff_eq iso)
    (g : StackInGroupoids.Hom (groupSchemeActionProduct G ⟨X, toBase⟩).X X)
    (e : action.smul = g) :
       letI := hDerivedProd
       let P := (groupSchemeActionProduct G ⟨X, toBase⟩).X
       let RX := structureSheafCommRing X.toSchPseudofunctor
       let RP := structureSheafCommRing P.toSchPseudofunctor
       let p : StackInGroupoids.Hom P X := groupSchemeActionProjectionPseudofunctor G ⟨X, toBase⟩
       let pTopos := inducedEtaleRingedToposMorphism p hX hProd
       let aTopos := inducedEtaleRingedToposMorphism g hX hProd
       let F := dmModulePullback p hX hProd
       let A := dmModulePullback g hX hProd
       letI : F.Additive := by
         unfold F dmModulePullback
         exact (Sheaf.modulePullback_preserves_kflat_and_quasi_iso RX RP pTopos).choose
       letI : A.Additive := by
         unfold A dmModulePullback
         exact (Sheaf.modulePullback_preserves_kflat_and_quasi_iso RX RP aTopos).choose
       let cP := (Sheaf.ringedToposPullbackCochainComparison RX RP pTopos).app complex
       let cA := (Sheaf.ringedToposPullbackCochainComparison RX RP aTopos).app complex
       let LP := Sheaf.ringedToposTotalLeftPullback RX RP pTopos
       let LA := Sheaf.ringedToposTotalLeftPullback RX RP aTopos
       let dHom : LP.obj K ⟶ LA.obj K := by
         dsimp only [LP, LA, pTopos, aTopos, p, RX, RP, P]
         exact desc.descentIso.hom ≫
           (dmStackDerivedPullbackEqualityAppIso action.smul g e hX hProd K).hom
       ∃ α : (F.mapHomologicalComplex (ComplexShape.up ℤ)).obj complex ⟶
             (A.mapHomologicalComplex (ComplexShape.up ℤ)).obj complex,
         (∀ n, α.f n = (lin n).lin.hom ≫
           (dmModulePullbackCongr hX hProd e).hom.app (complex.X n)) ∧
         (let compare : _ := by
            have h := α
            unfold F A dmModulePullback at h
            exact h
          LP.map iso.hom ≫ dHom ≫ LA.map iso.inv ≫ cA =
            cP ≫ (DerivedCategory.Q (C := DifferentialStackModules P)).map compare) := by
  subst g
  letI := hDerivedProd
  refine ⟨{ f := fun n => (lin n).lin.hom
            comm' := fun i j hij => by
              change i + 1 = j at hij
              subst j
              exact (diff_eq i).symm }, ?_, ?_⟩
  · intro n
    rw [dmModulePullbackCongr_hom_app]
    exact (Category.comp_id _).symm
  · simp only [dmStackDerivedPullbackEqualityAppIso_rfl, Iso.refl_hom, Category.comp_id]
    exact (CochainPresentationCompatSquare_iff hX action hProd hTriple desc complex lin
      diff_eq iso).mp hCompat

end HodgeAtoms
