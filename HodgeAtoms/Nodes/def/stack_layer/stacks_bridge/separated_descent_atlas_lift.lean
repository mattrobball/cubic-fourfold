module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.atlas_str
public import HodgeAtoms.Nodes.«def».stack_layer.smooth_atlas
import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.atlas_point_local_lift
import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.atlas_point_bridge
import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.separated_descent_cover_isom_pointwise
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.homOfEq
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
import StacksFrontier.AlgebraicGeometry.Topologies.Fppf.ContainingSet
import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.Cat

public section

open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry

namespace HodgeAtoms.Stack.StacksBridge

universe u

attribute [local instance] CategoryTheory.uliftCategory

/-- The structure map of the value of `t : h_T ⟶ 𝒳` at `h : V ⟶ T` is `h` followed by the
structure map of the value of `t` at the identity of `T`. -/
private theorem str_app_eq {S : Scheme.{u}} (𝒳 : StackOver S) {T : Scheme.{u}}
    (t : StackInGroupoids.Hom (schemeStack T) 𝒳.X) {V : Scheme.{u}} (h : V ⟶ T) :
    𝒳.str ((t.app (.mk (op V))).toFunctor.obj (mapObj h)) =
      h ≫ 𝒳.str ((t.app (.mk (op T))).toFunctor.obj (mapObj (𝟙 T))) := by
  rw [mapObj_eq, mapObj_eq]
  let x : (schemeStack T).toSchPseudofunctor.obj (.mk (op V)) :=
    show ULift.{u + 1} (Discrete (V ⟶ T)) from ⟨⟨h⟩⟩
  let x₀ : (schemeStack T).toSchPseudofunctor.obj (.mk (op T)) :=
    show ULift.{u + 1} (Discrete (T ⟶ T)) from ⟨⟨𝟙 T⟩⟩
  have e : x ⟶ ((schemeStack T).toSchPseudofunctor.map h.op.toLoc).toFunctor.obj x₀ :=
    homOfEq (yoneda.obj T) (Category.comp_id h).symm
  refine (str_eq_of_hom 𝒳 ((t.app (.mk (op V))).toFunctor.map e)).trans ?_
  refine (str_eq_of_hom 𝒳 ((Cat.Hom.toNatIso (t.naturality h.op.toLoc)).hom.app _)).trans ?_
  exact str_pullback 𝒳 h _

/-- Two objects `a`, `b` of `𝒳` over a scheme `T` with the same structure map to `S` lift, after
an étale surjective base change `e : T' ⟶ T`, to a point `φ` of the self-fibre product
`A.U ×_S A.U` of a smooth atlas: `a|_{T'}` and `b|_{T'}` are isomorphic to the images under the
atlas map of the two components of `φ`. -/
@[blueprint "def.stack_layer.stacks_bridge.separated_descent_atlas_lift"]
theorem exists_etale_cover_atlas_pair {S : Scheme.{u}} (𝒳 : StackOver S)
    (A : SmoothAtlas 𝒳.X.toSchPseudofunctor) {T : Scheme.{u}}
    (a b : StackInGroupoids.Hom (schemeStack T) 𝒳.X)
    (hab : 𝒳.str ((a.app (.mk (op T))).toFunctor.obj
        (show ULift.{u + 1} (Discrete (T ⟶ T)) from ⟨⟨𝟙 T⟩⟩)) =
      𝒳.str ((b.app (.mk (op T))).toFunctor.obj
        (show ULift.{u + 1} (Discrete (T ⟶ T)) from ⟨⟨𝟙 T⟩⟩))) :
    ∃ (T' : Scheme.{u}) (e : T' ⟶ T) (φ : T' ⟶ pullback (𝒳.atlasStr A) (𝒳.atlasStr A)),
      Etale e ∧ Surjective e ∧
      Nonempty ((a.app (.mk (op T'))).toFunctor.obj
          (show ULift.{u + 1} (Discrete (T' ⟶ T)) from ⟨⟨e⟩⟩) ≅
        (A.map.app (.mk (op T'))).toFunctor.obj
          (show ULift.{u + 1} (Discrete (T' ⟶ A.U)) from ⟨⟨φ ≫ pullback.fst _ _⟩⟩)) ∧
      Nonempty ((b.app (.mk (op T'))).toFunctor.obj
          (show ULift.{u + 1} (Discrete (T' ⟶ T)) from ⟨⟨e⟩⟩) ≅
        (A.map.app (.mk (op T'))).toFunctor.obj
          (show ULift.{u + 1} (Discrete (T' ⟶ A.U)) from ⟨⟨φ ≫ pullback.snd _ _⟩⟩)) := by
  -- lift `a` étale locally to the atlas
  obtain ⟨B₁, hB₁⟩ := Stacks.AlgebraicGeometry.BigFppfSite.exists_containing ({T} : Set Scheme.{u})
  obtain ⟨T₁, e₁, s₁, -, he₁, hs₁, ⟨i₁⟩⟩ := exists_etale_local_lift_atlas B₁ A (hB₁ T rfl) a
  -- then lift `b` restricted to `T₁`
  obtain ⟨B₂, hB₂⟩ := Stacks.AlgebraicGeometry.BigFppfSite.exists_containing ({T₁} : Set Scheme.{u})
  obtain ⟨T', e₂, s₂, -, he₂, hs₂, ⟨i₂⟩⟩ := exists_etale_local_lift_atlas B₂ A (hB₂ T₁ rfl)
    ((HodgeAtoms.schemeStackMap e₁).vcomp b)
  -- the value of `a` at `e₂ ≫ e₁` is the atlas value at `e₂ ≫ s₁`
  let ia : (a.app (.mk (op T'))).toFunctor.obj
        (show ULift.{u + 1} (Discrete (T' ⟶ T)) from ⟨⟨e₂ ≫ e₁⟩⟩) ≅
      (A.map.app (.mk (op T'))).toFunctor.obj
        (show ULift.{u + 1} (Discrete (T' ⟶ A.U)) from ⟨⟨e₂ ≫ s₁⟩⟩) := by
    simpa only [mapObj_eq] using
      transpIso (α := a) (β := A.map) e₂ (p := e₁) (q := s₁) (by
        simpa only [mapObj_eq] using i₁)
  let ib : (b.app (.mk (op T'))).toFunctor.obj
        (show ULift.{u + 1} (Discrete (T' ⟶ T)) from ⟨⟨e₂ ≫ e₁⟩⟩) ≅
      (A.map.app (.mk (op T'))).toFunctor.obj
        (show ULift.{u + 1} (Discrete (T' ⟶ A.U)) from ⟨⟨s₂⟩⟩) := i₂
  -- the two atlas points have the same structure map to `S`
  have hw : (e₂ ≫ s₁) ≫ 𝒳.atlasStr A = s₂ ≫ 𝒳.atlasStr A := by
    rw [← str_atlasMap 𝒳 A T' (e₂ ≫ s₁), ← str_atlasMap 𝒳 A T' s₂,
      ← str_eq_of_hom 𝒳 ia.hom, ← str_eq_of_hom 𝒳 ib.hom, ← mapObj_eq (e₂ ≫ e₁),
      str_app_eq 𝒳 a, str_app_eq 𝒳 b, mapObj_eq, hab]
  haveI : Etale e₁ := he₁
  haveI : Etale e₂ := he₂
  haveI : Surjective e₁ := hs₁
  haveI : Surjective e₂ := hs₂
  refine ⟨T', e₂ ≫ e₁, pullback.lift (e₂ ≫ s₁) s₂ hw, inferInstance, inferInstance, ?_, ?_⟩
  · rw [pullback.lift_fst]
    exact ⟨ia⟩
  · rw [pullback.lift_snd]
    exact ⟨ib⟩

end HodgeAtoms.Stack.StacksBridge
