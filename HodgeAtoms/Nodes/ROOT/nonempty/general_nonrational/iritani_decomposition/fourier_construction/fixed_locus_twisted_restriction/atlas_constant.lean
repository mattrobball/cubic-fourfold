module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.atlas_relation
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.definition_bundle_public.dmFiniteTypeProperStacks
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.definition_bundle_public.dmFiniteTypeProperStacks.api
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.atlas_str
import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.atlas_point_bridge
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.algebraic_stack_local_on_base.atlas_geometric_lifts
import TauCeti.AlgebraicGeometry.RationalPoint.Image
public section
open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms
set_option backward.isDefEq.respectTransparency false
/-- The values on rational objects descend from open neighbourhoods of an atlas. -/
theorem bigJFixed_atlas_constant {K : Type} [Field K] [IsAlgClosed K]
    (X : StackOver (Spec (.of K))) [ConnectedSpace (StackPoints X.X)]
    (A : SmoothAtlas X.X.toSchPseudofunctor) [LocallyOfFiniteType (X.atlasStr A)]
    (P : X.X.toSchPseudofunctor.obj ⟨op (Spec (.of K))⟩ → Prop)
    (inv : ∀ {a b}, (a ≅ b) → (P a ↔ P b)) :
    let S := Spec (.of K)
    let im := fun a : S ⟶ A.U => (A.map.app ⟨op S⟩).toFunctor.obj
      (show ULift.{1} (Discrete (S ⟶ A.U)) from ⟨⟨a⟩⟩)
    let y := IsLocalRing.closedPoint K
    (∀ x : A.U, ∃ (O : Set A.U), IsOpen O ∧ x ∈ O ∧
      ∃ k : Prop, ∀ a : S ⟶ A.U, a ≫ X.atlasStr A = 𝟙 S → a y ∈ O → (P (im a) ↔ k)) →
    ∀ a b, X.str a = 𝟙 S → X.str b = 𝟙 S → (P a ↔ P b) := by
  intro S im y loc
  let π := StackPoints.ofScheme (X := X.X) A.map
  obtain ⟨_,openπ,sur⟩ := points_atlas_and_space_agreement.2 A
  choose O opn mem k val using loc
  obtain ⟨W,f,g,sm,cover,iso⟩ := bigJFixed_atlas_relation A
  have : LocallyOfFiniteType (g ≫ X.atlasStr A) := inferInstance
  have same {u v : A.U} {x z : A.U} (hu : x ∈ O u) (hv : z ∈ O v) (eq : π x = π z) :
      k u = k v := by
    obtain ⟨w,hw,hw'⟩ := cover x z eq
    have hO := ((opn u).preimage f.continuous).inter ((opn v).preimage g.continuous)
    obtain ⟨s,hs,hx,hz⟩ := hO.isLocallyClosed.exists_rationalPoint_mem (g ≫ X.atlasStr A)
      ⟨w,show f w ∈ O u by rw [hw]; exact hu,show g w ∈ O v by rw [hw']; exact hv⟩
    obtain ⟨e⟩ := iso S s
    have hg : (s ≫ g) ≫ X.atlasStr A = 𝟙 S := (Category.assoc ..).trans hs
    have hf : (s ≫ f) ≫ X.atlasStr A = 𝟙 S := by
      rw [← StacksBridge.str_atlasMap X A,StacksBridge.str_eq_of_hom X e.hom,
        StacksBridge.str_atlasMap X A,hg]
    exact propext ((val u _ hf hx).symm.trans ((inv e).trans (val v _ hg hz)))
  choose lift hl using (show Function.Surjective π from sur)
  let L := k ∘ lift
  have lc : IsLocallyConstant L := by
    intro T
    apply isOpen_iff_forall_mem_open.mpr
    intro p hp
    refine ⟨π '' O (lift p),?_,openπ _ (opn _),lift p,mem _,hl p⟩
    rintro q ⟨z,hz,hq⟩
    change k (lift q) ∈ T
    rw [same (mem (lift q)) hz ((hl q).trans hq.symm)]
    exact hp
  have eq (a) (ha : X.str a = 𝟙 S) : ∃ p, P a ↔ L p := by
    obtain ⟨t,⟨e⟩⟩ := A.lift_geometricPoint K a
    have ht : t ≫ X.atlasStr A = 𝟙 S :=
      (StacksBridge.str_atlasMap X A S t).symm.trans ((StacksBridge.str_eq_of_hom X e.hom).trans ha)
    refine ⟨π (t y),(inv e).symm.trans ((val _ t ht (mem _)).trans ?_)⟩
    exact iff_of_eq (same (mem (t y)) (mem _) (hl _).symm)
  intro a b ha hb
  obtain ⟨p,hp⟩ := eq a ha
  obtain ⟨q,hq⟩ := eq b hb
  exact hp.trans ((iff_of_eq (lc.apply_eq_of_preconnectedSpace p q)).trans hq.symm)
end HodgeAtoms
