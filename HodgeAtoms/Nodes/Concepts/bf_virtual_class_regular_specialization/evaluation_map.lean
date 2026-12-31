module

public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.chart_evaluation
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_finite_locally_free_to_etale_map.api
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackFiniteLocallyFree_toEtaleSection.api

public section

open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

set_option backward.isDefEq.respectTransparency false in
/-- Reading the étale map on the identity component of compatible families
recovers the original carrier map. -/
theorem regularSpecialization_chartEvalMap {X S : StackInGroupoids.{0}}
    {p : X.toSchPseudofunctor ⟶ S.toSchPseudofunctor} (c : RelativeConeEmbeddingChart p)
    {L₀ L : StackFiniteLocallyFreeModule X} (g : L₀.carrier ⟶ L.carrier) :
    let Z := (normalSheafChartEtaleObject c).object
    let j := Functor.elementsMk Z.V.obj (op c.U) (𝟙 c.U)
    let D := SheafOfModules.restrictScalars (structureSheafComparison X).hom
    ∀ (e : (D.obj (stackFiniteLocallyFree_toEtale L)).val.obj (op Z) ≃+ L.carrier.val.obj (op c.point))
      (f : (D.obj (stackFiniteLocallyFree_toEtale L₀)).val.obj (op Z) ≃+ L₀.carrier.val.obj (op c.point)),
      (∀ t : ModuleCat.sectionsSubmodule (etaleSectionsFunctor L.carrier Z),
        e (stackFiniteLocallyFree_toEtaleSection L (op Z) t) = t.1 j) →
      (∀ t : ModuleCat.sectionsSubmodule (etaleSectionsFunctor L₀.carrier Z),
        f (stackFiniteLocallyFree_toEtaleSection L₀ (op Z) t) = t.1 j) →
      ∀ b, e ((D.map (stackFiniteLocallyFree_toEtaleMap g)).val.app (op Z) b) =
        g.val.app (op c.point) (f b) := by
  intro Z j D e f he hf b
  obtain ⟨s, hs⟩ := (stackFiniteLocallyFree_toEtaleSection_bijective L₀ (op Z)).surjective b
  let t := ((stackFiniteLocallyFree_toEtalePresheafMap g).app (op Z)).hom s
  have h := stackFiniteLocallyFree_toEtaleMap_section g (op Z) s t
    (fun i => (stackFiniteLocallyFree_toEtalePresheafMap_app_apply g (op Z) s i).symm)
  rw [← hs, hf]
  exact (congrArg e h).trans ((he t).trans (stackFiniteLocallyFree_toEtalePresheafMap_app_apply g (op Z) s j))

/-- A perfect pairing transported by additive coordinates compatible with
the same scalar isomorphism remains perfect and retains its values. -/
theorem regularSpecialization_dualCoordinates {R S A B M N : Type*}
    [CommRing R] [CommRing S] [AddCommGroup A] [AddCommGroup B]
    [AddCommGroup M] [AddCommGroup N] [Module R A] [Module S B] [Module R M] [Module S N]
    (k : R ≃+* S) (a : A ≃+ B) (b : M ≃+ N)
    (ha : ∀ (r : R) x, a (r • x) = k r • a x)
    (hb : ∀ (r : R) x, b (r • x) = k r • b x) (l : M ≃ₗ[R] Module.Dual R A) :
    ∃ j : N ≃ₗ[S] Module.Dual S B, ∀ x y, j (b x) (a y) = k (l x y) := by
  have hk := RingHomInvPair.of_ringEquiv k
  have hk' := RingHomInvPair.of_ringEquiv_symm k
  let u : A ≃ₛₗ[(k : R →+* S)] B := { a with map_smul' := ha }
  let v : M ≃ₛₗ[(k : R →+* S)] N := { b with map_smul' := hb }
  let w : R ≃ₛₗ[(k : R →+* S)] S := { k.toAddEquiv with map_smul' := map_mul k }
  let g : Module.Dual R A ≃ₛₗ[(k : R →+* S)] Module.Dual S B := u.arrowCongr w
  let j : N ≃ₗ[S] Module.Dual S B := v.symm.trans (l.trans g)
  refine ⟨j, fun x y => ?_⟩
  change w (l (v.symm (v x)) (u.symm (u y))) = _
  rw [v.symm_apply_apply, u.symm_apply_apply]
  rfl

end HodgeAtoms.Stack
