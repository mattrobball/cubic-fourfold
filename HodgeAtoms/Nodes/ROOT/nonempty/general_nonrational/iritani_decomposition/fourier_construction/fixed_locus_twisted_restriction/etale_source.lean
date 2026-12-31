module
public import Mathlib.Basic.Complex.Basic
import Mathlib.Analysis.Complex.Polynomial.Basic
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.atlas_constant
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.definition_bundle_public.dmFiniteTypeProperStacks.api
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1
import StacksFrontier.AlgebraicGeometry.Topologies.BigSites.VCoveringRefinement
import StacksFrontier.AlgebraicGeometry.Chow.RelativeCycles.SmoothSupportSpecialization
import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.atlas_point_bridge
import Mathlib.AlgebraicGeometry.GammaSpecAdjunction
import TauCeti.AlgebraicGeometry.RationalPoint.Image
import HodgeAtoms.Nodes.def.stack_layer.users.normal_cone.algebraic_stack_local_on_base.atlas_geometric_lifts
import HodgeAtoms.Nodes.def.stack_layer.representable_with.api
import HodgeAtoms.Nodes.def.stack_layer.holds_via_some_etale_presentation.api
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.etale_topology
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.child4
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composition_representable_etale
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.scheme_stack_map_representable_etale
public import HodgeAtoms.Nodes.def.chow.principal_cartier_chow_intersection
import HodgeAtoms.Nodes.def.stack_layer.users.dm_stacks.chart_local_dvr.chart_locally_of_finite_type
public section
open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms
/-- Connected affine étale neighbourhoods through complex objects. -/
theorem bigJFixed_etale_source (X : StackOver (Spec (.of ℂ))) (hX : IsSeparatedDMFiniteType X)
    (z : X.X.toSchPseudofunctor.obj ⟨op (Spec (.of ℂ))⟩) :
    let S := Spec (.of ℂ)
    ∃ (D : Type) (_ : CommRing D) (_ : IsNoetherianRing D) (_ : ConnectedSpace (Spec (.of D)))
      (q : StackInGroupoids.Hom (schemeStack (Spec (.of D))) X.X),
      IsRepresentableWith (HoldsViaSome @Etale) q ∧
      LocallyOfFiniteType (X.str ((q.app ⟨op (Spec (.of D))⟩).toFunctor.obj
        (show ULift.{1} (Discrete (Spec (.of D) ⟶ Spec (.of D))) from ⟨⟨𝟙 _⟩⟩))) ∧
      ∃ v : S ⟶ Spec (.of D), Nonempty ((q.app ⟨op S⟩).toFunctor.obj
        (show ULift.{1} (Discrete (S ⟶ Spec (.of D))) from ⟨⟨v⟩⟩) ≅ z) := by
  intro S
  obtain ⟨U,p,hp,hs⟩ := hX.1.exists_etale_atlas
  have sm : IsRepresentableWith (HoldsViaSome @Smooth) p := by
    obtain ⟨h₁,h₂,h₃⟩ := (isRepresentableWith_iff _).mp hp
    refine (isRepresentableWith_iff _).mpr ⟨h₁,h₂,fun V v => ?_⟩
    obtain ⟨R,hR⟩ := h₃ V v
    obtain ⟨r,hr⟩ := (holdsViaSome_iff_exists _).mp hR
    exact ⟨R,(holdsViaSome_iff_exists _).mpr ⟨r, by infer_instance⟩⟩
  let A : SmoothAtlas X.X.toSchPseudofunctor := ⟨U,p,sm,hs⟩
  obtain ⟨r,⟨l⟩⟩ := A.lift_geometricPoint ℂ z
  let a := r (IsLocalRing.closedPoint ℂ)
  have ht := IntegralSubstack.chart_locallyOfFiniteType X hX.2.2 U p hp
  have : IsLocallyNoetherian A.U := LocallyOfFiniteType.isLocallyNoetherian (X.str ((p.app ⟨op U⟩).toFunctor.obj ⟨⟨𝟙 U⟩⟩))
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
  have sub : Set.range r ⊆ Set.range f := by
    rintro _ ⟨y,rfl⟩
    rw [show y = IsLocalRing.closedPoint ℂ from Subsingleton.elim _ _]
    exact ha
  let v := IsOpenImmersion.lift f r sub
  have hv : v ≫ f = r := IsOpenImmersion.lift_fac f r sub
  let q := (schemeStackMap f).vcomp p
  have hq := compositionRepresentableEtale _ _ (schemeStackMap_representableEtale f) hp
  refine ⟨↥R, inferInstance, inferInstance, inferInstance, q, hq,
    IntegralSubstack.chart_locallyOfFiniteType X hX.2.2 _ q hq, v, ?_⟩
  change Nonempty ((p.app ⟨op S⟩).toFunctor.obj
    (show ULift.{1} (Discrete (S ⟶ U)) from ⟨⟨v ≫ f⟩⟩) ≅ z)
  rw [hv]
  exact ⟨l⟩
end HodgeAtoms
