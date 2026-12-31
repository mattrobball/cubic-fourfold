module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».qrr_flow.grr.boundary_postcomp.api
public import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.fiber_core_public.mk
import HodgeAtoms.Nodes.«def».qrr_flow.grr.boundary_postcomp.iff.api
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.str_app
import HodgeAtoms.Nodes.Concepts.stable_map_quotient_marked_line_public.class_zero_trivial

public import HodgeAtoms.Nodes.«def».qrr_flow.grr.postcomp_slice
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.homological_degree_substack.arbitrary_base_change
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.universal_curve_evaluations_and_forgetting.forgetful_morphism.degree_specialization.api
import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.is_prestack_public.g_eq_of_hom
public section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms
open Stack
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
local notation "B₀" => Spec (CommRingCat.of ℂ)
local notation "H₂(" Y ")" =>
  AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint (SmoothProjectiveComplexVariety.over Y))
local notation "M(" Y "," n "," β ")" => stableMapDMRealization Y n β
local notation "D(" Y "," n "," β ")" => (degreeStableMapProperty Y n β).fullsubcategory

variable {Y A : SmoothProjectiveComplexVariety} {β : H₂(Y)} {δ : H₂(A)}
  {n : ℕ} {j : Y.over ⟶ A.over}

/-- A family of marked maps on a connected base has exactly one integral homology degree. -/
theorem qrrConnectedDegree (Y : SmoothProjectiveComplexVariety) (n : ℕ)
    (T : Over B₀) [ConnectedSpace T.left]
    (ξ : (markedMapSlicePseudofunctor Y.structureMap n).obj ⟨op T⟩) :
    ∃! b : H₂(Y), (markedMapDegreeObjectProperty Y.structureMap n b).prop ⟨op T⟩ ξ := by
  let U := markedMapDescendedDegreeOpen Y.structureMap n T ξ
  obtain ⟨hc,hd,hu,_⟩ := (arbitraryBaseStableMapHomologicalDegreeSubstack_baseChange.{0} Y n).2.2 T ξ
  obtain ⟨t⟩ := (inferInstance : Nonempty T.left)
  obtain ⟨b,hb⟩ := Set.mem_iUnion.mp (hu.symm ▸ Set.mem_univ t :
    t ∈ ⋃ b, (U b : Set T.left))
  have hi : AlgebraicGeometry.IsClosedImmersion (U b).ι := (hc b).2.1
  have hcl : IsClopen (U b : Set T.left) :=
    ⟨by simpa using (U b).ι.isClosedEmbedding.isClosed_range, (U b).isOpen⟩
  refine ⟨b, ?_, ?_⟩
  · change U b = ⊤
    exact TopologicalSpace.Opens.ext (hcl.eq_univ ⟨t,hb⟩)
  · intro a ha
    change U a = ⊤ at ha
    by_contra h
    exact Set.disjoint_left.mp (hd h) (show t ∈ U a by rw [ha]; exact Set.mem_univ _) hb

/-- On a connected test scheme, isomorphic postcompositions through a closed target embedding have equal source classes, even when the embedding is not injective on homology. -/
theorem qrrPostcompDegree [AlgebraicGeometry.IsClosedImmersion j.left] {γ : H₂(Y)}
    {p : StackOver.Hom M(Y,n,β) M(A,n,δ)} {q : StackOver.Hom M(Y,n,γ) M(A,n,δ)}
    (hp : QrrFlowGRRPostcomp j p) (hq : QrrFlowGRRPostcomp j q)
    {T : Scheme.{0}} [ConnectedSpace T]
    (x : M(Y,n,β).X.toSchPseudofunctor.obj ⟨op T⟩)
    (y : M(Y,n,γ).X.toSchPseudofunctor.obj ⟨op T⟩)
    (e : (p.left.app ⟨op T⟩).toFunctor.obj x ≅ (q.left.app ⟨op T⟩).toFunctor.obj y) :
    β = γ := by
  have := degreeStableMapProperty_isClosed Y n β
  have := degreeStableMapProperty_isClosed Y n γ
  have := degreeStableMapProperty_isClosed A n δ
  obtain ⟨g,ξ,rfl⟩ := exists_inclFibre_obj_eq (F := D(Y,n,β)) x
  obtain ⟨g',η,rfl⟩ := exists_inclFibre_obj_eq (F := D(Y,n,γ)) y
  obtain ⟨u,hu,⟨i⟩⟩ := qrrSlicePostcomp hp (Over.mk g) ξ
  obtain ⟨v,hv,⟨k⟩⟩ := qrrSlicePostcomp hq (Over.mk g') η
  let l := (eqToIso hu.symm) ≪≫ e ≪≫ eqToIso hv
  have he : g = g' := SliceExtension.g_eq_of_hom l.hom
  subst g'
  let b := (inclFibre (F := D(A,n,δ)) T g).preimageIso l
  let t := qrrPostcompTarget Y A j (Over.mk g)
  have : AlgebraicGeometry.IsClosedImmersion t := qrrPostcompTarget_isClosedImmersion Y A j _
  let P := PrestableMap.postcompFunctor (n := n) t (qrrPostcompTarget_snd Y A j (Over.mk g))
  let a : ξ.obj.of.obj ≅ η.obj.of.obj := P.preimageIso (i.symm ≪≫ asIso b.hom.hom.iso.hom.hom ≪≫ k)
  let d : ξ.obj ≅ η.obj := Core.isoMk (ObjectProperty.isoMk _ a)
  have hγ := degreeStableMapProperty_degree (Y := Y) (n := n) (β := γ) η.property
  have hi := ((arbitraryBaseStableMapHomologicalDegreeSubstack_baseChange.{0} Y n).1 γ).choose_spec.1
  have cl := hi.isClosedUnderIsomorphisms ⟨op (Over.mk g)⟩
  have : ConnectedSpace (Over.mk g).left := inferInstanceAs (ConnectedSpace T)
  exact (qrrConnectedDegree Y n (Over.mk g) ξ.obj).unique
    (degreeStableMapProperty_degree (Y := Y) (n := n) (β := β) ξ.property)
    (ObjectProperty.prop_of_iso _ d.symm hγ)

end HodgeAtoms
