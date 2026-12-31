module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».SchemeDerivedStructureSheafUnit
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_trace_base_change
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.derivedHomExtOfAffineCover
import HodgeAtoms.Nodes.«def».SchemeModuleDerivedPullbackComposition_public.derivedPullbackComp
import StacksFrontier.AlgebraicGeometry.RegularSequence.ExtLocalToGlobal
import StacksFrontier.Topology.Sheaves.Cohomology.DerivedCategory.SelfExtOnACollectionOfOpens

public section

open CategoryTheory AlgebraicGeometry
open _root_.AlgebraicGeometry.Scheme.Modules (derivedStructureSheaf derivedPullbackStructureSheafIso)

namespace HodgeAtoms

universe u

attribute [local instance] HasDerivedCategory.standard
attribute [local instance] _root_.HodgeAtoms.nodalTracePullbackHasLeftDerivedFunctor

local notation "L[" f "]" => Functor.totalLeftDerived
  (Functor.mapHomologicalComplex (Scheme.Modules.pullback f) (ComplexShape.up ℤ) ⋙
    DerivedCategory.Q) DerivedCategory.Q (HomologicalComplex.quasiIso _ (ComplexShape.up ℤ))

/-- Endomorphisms of the derived unit can be tested on an affine open cover. -/
theorem derivedStructureSheaf_end_ext {S : Scheme.{u}}
    (e : derivedStructureSheaf S ⟶ derivedStructureSheaf S)
    (he : ∀ x : S, ∃ (A : CommRingCat.{u}) (a : Spec A ⟶ S) (_ : IsOpenImmersion a)
      (y : Spec A), a y = x ∧ L[a].map e = 𝟙 _) :
    e = 𝟙 _ := by
  let G : ∀ {A : CommRingCat.{u}}, (Spec A ⟶ S) → Prop :=
    fun {A} a => IsOpenImmersion a ∧ L[a].map e = 𝟙 _
  refine HodgeAtoms.derivedHom_ext_of_affine_cover (P := S)
    (K := derivedStructureSheaf S) (L := derivedStructureSheaf S) G ?_ ?_ ?_ ?_ e (𝟙 _) ?_
  · intro A a ha
    exact ha.1
  · intro x
    obtain ⟨A, a, ha, y, hay, hmap⟩ := he x
    exact ⟨A, a, y, ⟨ha, hmap⟩, hay⟩
  · intro A A' a j hj ha
    refine ⟨?_, ?_⟩
    · exact @AlgebraicGeometry.IsOpenImmersion.comp _ _ _ j a hj ha.1
    let iso := Scheme.Modules.derivedPullbackComp j a
    have hnat := iso.hom.naturality e
    have hF : (L[a] ⋙ L[j]).map e = 𝟙 ((L[a] ⋙ L[j]).obj (derivedStructureSheaf S)) := by
      change L[j].map (L[a].map e) = 𝟙 (L[j].obj (L[a].obj (derivedStructureSheaf S)))
      rw [ha.2, CategoryTheory.Functor.map_id]
    have hEq : iso.hom.app (derivedStructureSheaf S) ≫
        (L[j ≫ a]).map e = iso.hom.app (derivedStructureSheaf S) := by
      rw [← hnat, hF, Category.id_comp]
    simpa [Category.assoc, Iso.inv_hom_id_app] using
      congrArg (fun f => iso.inv.app (derivedStructureSheaf S) ≫ f) hEq
  · intro A a ha n hn
    let iso := derivedPullbackStructureSheafIso a
    have hsingle : Subsingleton (ShiftedHom (derivedStructureSheaf (Spec A))
        (derivedStructureSheaf (Spec A)) n) :=
      Stacks.SheafOfModules.subsingleton_shiftedHom_single_of_neg
        (SheafOfModules.unit (Spec A).ringCatSheaf)
        (SheafOfModules.unit (Spec A).ringCatSheaf) n hn
    exact Stacks.DerivedGlueing.subsingleton_shiftedHom_of_iso iso iso n hsingle
  · intro A a ha
    rw [ha.2, CategoryTheory.Functor.map_id]

end HodgeAtoms
