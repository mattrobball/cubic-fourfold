module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.atlas_constant
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.definition_bundle_public.dmFiniteTypeProperStacks.api
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1
import StacksFrontier.AlgebraicGeometry.Topologies.BigSites.VCoveringRefinement
import StacksFrontier.AlgebraicGeometry.Chow.RelativeCycles.SmoothSupportSpecialization
import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.atlas_point_bridge
import Mathlib.AlgebraicGeometry.GammaSpecAdjunction
import TauCeti.AlgebraicGeometry.RationalPoint.Image
public section
open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms
set_option backward.isDefEq.respectTransparency false
/-- Testing on connected affine families suffices for constancy on a stack. -/
theorem bigJFixed_stack_constant {K : Type} [Field K] [IsAlgClosed K]
    (X : StackOver (Spec (.of K))) [ConnectedSpace (StackPoints X.X)]
    (hX : dmFiniteTypeProperStacks.IsFiniteTypeStack X)
    (P : X.X.toSchPseudofunctor.obj ⟨op (Spec (.of K))⟩ → Prop)
    (inv : ∀ {a b}, (a ≅ b) → (P a ↔ P b)) :
    let S := Spec (.of K)
    let F := X.X.toSchPseudofunctor
    (∀ (R : Type) [CommRing R] [IsNoetherianRing R] [ConnectedSpace (Spec (.of R))]
      (x : F.obj ⟨op (Spec (.of R))⟩) [LocallyOfFiniteType (X.str x)]
      (u v : S ⟶ Spec (.of R)), u ≫ X.str x = 𝟙 S → v ≫ X.str x = 𝟙 S →
      P ((F.map u.op.toLoc).toFunctor.obj x) → P ((F.map v.op.toLoc).toFunctor.obj x)) →
    ∀ a b, X.str a = 𝟙 S → X.str b = 𝟙 S → (P a ↔ P b) := by
  intro S F test
  obtain ⟨_,A,_,ht⟩ := (dmFiniteTypeProperStacks_isFiniteTypeStack_iff X).mp hX
  have : LocallyOfFiniteType (X.atlasStr A) := ht
  have : IsLocallyNoetherian A.U := LocallyOfFiniteType.isLocallyNoetherian (X.atlasStr A)
  apply bigJFixed_atlas_constant X A P inv
  intro a
  let i := A.U.affineCover.idx a
  obtain ⟨b, hb⟩ := A.U.affineCover.covers a
  let W := A.U.affineCover.X i
  let j : W ⟶ A.U := A.U.affineCover.f i
  have : IsLocallyNoetherian W := isLocallyNoetherian_of_isOpenImmersion j
  have hc := Stacks.Chow.isOpen_connectedComponent_of_isLocallyNoetherian (Y := W) b
  let C : W.Opens := ⟨connectedComponent b, hc⟩
  have hC : IsAffine C.toScheme :=
    Stacks.AlgebraicGeometry.isAffine_of_isClopen C ⟨isClosed_connectedComponent, hc⟩
  have hconn : ConnectedSpace C.toScheme :=
    isConnected_iff_connectedSpace.mp (isConnected_connectedComponent (x := b))
  let e := C.toScheme.isoSpec
  let R := Γ(C.toScheme, ⊤)
  let f : Spec R ⟶ A.U := e.inv ≫ C.ι ≫ j
  have : IsOpenImmersion f := inferInstance
  have : ConnectedSpace (Spec (.of ↥R)) := (Scheme.homeoOfIso e).connectedSpace_iff.mp hconn
  have : IsNoetherianRing ↥R := isLocallyNoetherian_Spec.mp (LocallyOfFiniteType.isLocallyNoetherian f)
  have ha : a ∈ Set.range f := by
    let c : C.toScheme := ⟨b,mem_connectedComponent⟩
    refine ⟨e.hom c,?_⟩
    change (e.hom ≫ e.inv ≫ C.ι ≫ j) c = a
    rw [e.hom_inv_id_assoc]
    exact hb
  let x := (A.map.app ⟨op (Spec R)⟩).toFunctor.obj
    (show ULift.{1} (Discrete (Spec R ⟶ A.U)) from ⟨⟨f⟩⟩)
  have hx : X.str x = f ≫ X.atlasStr A := StacksBridge.str_atlasMap X A _ f
  have : LocallyOfFiniteType (X.str x) := by rw [hx]; infer_instance
  obtain ⟨u,hu,_⟩ := isClosed_univ.isLocallyClosed.exists_rationalPoint_mem (X.str x)
    Set.univ_nonempty
  refine ⟨_,f.isOpenEmbedding.isOpen_range,ha,P ((F.map u.op.toLoc).toFunctor.obj x),?_⟩
  intro r hr h
  have sub : Set.range r ⊆ Set.range f := by
    rintro _ ⟨y,rfl⟩
    rw [show y = IsLocalRing.closedPoint K from Subsingleton.elim _ _]
    exact h
  let v := IsOpenImmersion.lift f r sub
  have hv : v ≫ f = r := IsOpenImmersion.lift_fac f r sub
  have hv' : v ≫ X.str x = 𝟙 S := by rw [hx,← Category.assoc,hv,hr]
  rw [← hv]
  refine (inv ((Cat.Hom.toNatIso (A.map.naturality v.op.toLoc)).app
    (show ULift.{1} (Discrete (Spec R ⟶ A.U)) from ⟨⟨f⟩⟩))).trans ?_
  exact ⟨test R x v u hv' hu,test R x u v hu hv'⟩
end HodgeAtoms
