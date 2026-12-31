module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.node_class
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.node_class.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.presentation_points
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.presentation_curve_maps
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.stable_curve
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.separating_cuts_class
import HodgeAtoms.Nodes.«def».qrr_flow.tautological_point.point_iso.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.forgetting.stable_map_psi_power.presentation.api
import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.is_prestack_public.g_eq_of_hom
import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.is_prestack_public.inclFibre

public section
open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms
open Stack
set_option backward.isDefEq.respectTransparency false

local notation "S₀" => Spec (CommRingCat.of ℂ)
local notation "H₂(" Y ")" =>
  AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint (SmoothProjectiveComplexVariety.over Y))
local notation "M(" Y "," n "," β ")" => stableMapDMRealization Y n β
local notation "fam(" f "," Y "," n "," β ")" =>
  Pseudofunctor.CoGrothendieck.map (Over.Hom.left f) ⋙ stableMapFamily Y n β
set_option quotPrecheck false
/-- The functor of a map of stacks on the objects over a scheme. -/
local notation "at(" f "," T ")" => Cat.Hom.toFunctor (Pseudofunctor.StrongTrans.app f ⟨op T⟩)
/-- The family of stable maps of an object over the scheme `T`. -/
local notation "map(" Y "," n "," β ";" T "," m ")" => CategoryTheory.Functor.obj (stableMapFamily Y n β)
  (CategoryTheory.Functor.obj (Pseudofunctor.CoGrothendieck.ι (StackInGroupoids.toSchPseudofunctor (StackOver.X M(Y,n,β))) T) m)
/-- The map of curves of an arrow of stable maps over the scheme `T`. -/
local notation "arr(" Y "," n "," β ";" T "," θ ")" => markedMapCurveMap (CategoryTheory.Functor.map (stableMapFamily Y n β)
  (CategoryTheory.Functor.map (Pseudofunctor.CoGrothendieck.ι (StackInGroupoids.toSchPseudofunctor (StackOver.X M(Y,n,β))) T) θ))

/-- Isomorphisms in the universe lift come from the category. -/
theorem nonempty_iso_of_objUp {C : Cat.{0, 1}} {a b : C}
    (h : Nonempty (@Iso (catULift.{1}.obj C) _ (ULiftHom.objUp.{1, 1} a) (ULiftHom.objUp.{1, 1} b))) :
    Nonempty (a ≅ b) :=
  ⟨(ULiftHom.down : ULiftHom.{1} C ⥤ C).mapIso h.some⟩

/-- **Points of the universal curve.** Two objects of the universal curve that are the points `s` and `s'` of the
curves of two stable maps are isomorphic exactly when an isomorphism of the stable maps carries `s` to `s'`. -/
theorem universalCurve_iso_iff {Y : SmoothProjectiveComplexVariety} {k : ℕ} {β : H₂(Y)}
    {hM : IsDeligneMumford M(Y,k,β).X} (U : StableMapMarkedCotangentPresentation Y k β hM) (T : Scheme.{0})
    (m m' : M(Y,k,β).X.toSchPseudofunctor.obj ⟨op T⟩)
    (s : T ⟶ (map(Y,k,β;T,m)).fiber.of.obj.curve.total) (s' : T ⟶ (map(Y,k,β;T,m')).fiber.of.obj.curve.total)
    (hs : ∃ h, s ≫ (map(Y,k,β;T,m)).fiber.of.obj.curve.toBase = eqToHom h)
    (hs' : ∃ h, s' ≫ (map(Y,k,β;T,m')).fiber.of.obj.curve.toBase = eqToHom h)
    (w w' : U.U.toSchPseudofunctor.obj ⟨op T⟩)
    (hw : letI := degreeStableMapProperty_isClosed Y k β
      ∀ (t : T ⟶ S₀) (ξ : (degreeStableMapProperty Y k β).fullsubcategory.obj ⟨op (Over.mk t)⟩)
      (_ : m = SliceExtension.mk (F := (degreeStableMapProperty Y k β).fullsubcategory) t ξ)
      (r : T ⟶ ξ.obj.of.obj.curve.total) (hr : r ≫ ξ.obj.of.obj.curve.toBase = 𝟙 T) (_ : HEq r s),
      Nonempty ((ULiftHom.objUp.{1, 1} w : (U.U.toSchPseudofunctor.comp catULift.{1}).obj ⟨op T⟩) ≅
        (U.eU.app ⟨op T⟩).toFunctor.obj (SliceExtension.mk (F := (tautologicalCurve Y k β).1) t
          (tautologicalCurvePoint Y k β (Over.mk t) (ULiftHom.objUp.{1, 1} ξ) r hr))))
    (hw' : letI := degreeStableMapProperty_isClosed Y k β
      ∀ (t : T ⟶ S₀) (ξ : (degreeStableMapProperty Y k β).fullsubcategory.obj ⟨op (Over.mk t)⟩)
      (_ : m' = SliceExtension.mk (F := (degreeStableMapProperty Y k β).fullsubcategory) t ξ)
      (r : T ⟶ ξ.obj.of.obj.curve.total) (hr : r ≫ ξ.obj.of.obj.curve.toBase = 𝟙 T) (_ : HEq r s'),
      Nonempty ((ULiftHom.objUp.{1, 1} w' : (U.U.toSchPseudofunctor.comp catULift.{1}).obj ⟨op T⟩) ≅
        (U.eU.app ⟨op T⟩).toFunctor.obj (SliceExtension.mk (F := (tautologicalCurve Y k β).1) t
          (tautologicalCurvePoint Y k β (Over.mk t) (ULiftHom.objUp.{1, 1} ξ) r hr)))) :
    Nonempty (w ≅ w') ↔ ∃ θ : m ≅ m', s ≫ arr(Y,k,β;T,θ.hom) = s' := by
  let _ := degreeStableMapProperty_isClosed Y k β
  obtain ⟨t, η, rfl⟩ := presentationPoints_decomp (Y := Y) (n := k) (β := β) T m
  obtain ⟨t', η', rfl⟩ := presentationPoints_decomp (Y := Y) (n := k) (β := β) T m'
  obtain ⟨_, hb⟩ := hs
  obtain ⟨_, hb'⟩ := hs'
  have hs : s ≫ η.obj.of.obj.curve.toBase = 𝟙 T := hb
  have hs' : s' ≫ η'.obj.of.obj.curve.toBase = 𝟙 T := hb'
  obtain ⟨a⟩ := (nonempty_iso_uliftHom_iff ((U.U.toSchPseudofunctor.comp catULift.{1}).obj ⟨op T⟩)).1
    (hw t η rfl s hs HEq.rfl)
  obtain ⟨a'⟩ := (nonempty_iso_uliftHom_iff ((U.U.toSchPseudofunctor.comp catULift.{1}).obj ⟨op T⟩)).1
    (hw' t' η' rfl s' hs' HEq.rfl)
  let E := (U.eU.app ⟨op T⟩).toFunctor
  have hE : E.IsEquivalence := U.eU_isEquivalence T
  constructor
  · intro hw₁
    obtain ⟨c⟩ := nonempty_iso_objUp hw₁
    let d' := E.preimageIso (a.symm ≪≫ c ≪≫ a')
    have ht : t = t' := Stack.SliceExtension.g_eq_of_hom d'.hom
    subst ht
    obtain ⟨θ, h₁⟩ := (tautologicalCurvePoint_iso_iff Y k β (Over.mk t) η η' s hs s' hs').1
      ⟨(inclFibre (F := (tautologicalCurve Y k β).1) T t).preimageIso d'⟩
    refine ⟨(inclFibre (F := (degreeStableMapProperty Y k β).fullsubcategory) T t).mapIso θ, ?_⟩
    exact (congrArg (s ≫ ·) (qrrFlowGRRVerticalCurve (Y := Y) (n := k) (β := β) T t η η' θ.hom)).trans h₁
  · rintro ⟨θ, hθ⟩
    have ht : t = t' := Stack.SliceExtension.g_eq_of_hom θ.hom
    subst ht
    let F := inclFibre (F := (degreeStableMapProperty Y k β).fullsubcategory) T t
    let θ' : η ≅ η' := F.preimageIso θ
    have hθ' : F.map θ'.hom = θ.hom := F.map_preimage θ.hom
    rw [← hθ'] at hθ
    have h₁ := (congrArg (s ≫ ·) (qrrFlowGRRVerticalCurve (Y := Y) (n := k) (β := β) T t η η' θ'.hom)).symm.trans hθ
    obtain ⟨l⟩ := (tautologicalCurvePoint_iso_iff Y k β (Over.mk t) η η' s hs s' hs').2 ⟨θ', h₁⟩
    exact nonempty_iso_of_objUp ⟨a ≪≫
      E.mapIso ((inclFibre (F := (tautologicalCurve Y k β).1) T t).mapIso l) ≪≫ a'.symm⟩

variable {Y : SmoothProjectiveComplexVariety} {β₁ β₂ β : H₂(Y)} {n₁ n₂ k : ℕ} {i₁ : Fin n₁} {i₂ : Fin n₂}
  {e : OneNodeMarks i₁ i₂ ≃ Fin k} {Q : StackOver S₀} {x : StackOver.Hom Q M(Y,n₁,β₁)}
  {y : StackOver.Hom Q M(Y,n₂,β₂)} {g : StackOver.Hom Q M(Y,k,β)}

/-- The point of gluing, as a map from the test scheme, is a point of the glued curve over the test scheme. -/
theorem OneNodeCutGluing.node_toBase (G : OneNodeCutGluing Y i₁ i₂ e x y g) (T : Scheme.{0})
    (z : Q.X.toSchPseudofunctor.obj ⟨op T⟩) :
    ∃ h, (eqToHom (stableMapFamily_base _).symm ≫ (fam(x,Y,n₁,β₁).obj ⟨T, z⟩).fiber.of.obj.curve.marking i₁ ≫
      (G.glue ⟨T, z⟩).left) ≫ (fam(g,Y,k,β).obj ⟨T, z⟩).fiber.of.obj.curve.toBase = eqToHom h := by
  obtain ⟨h, hh⟩ := G.baseLeft ⟨T, z⟩
  refine ⟨(stableMapFamily_base _).symm.trans h, ?_⟩
  rw [Category.assoc, Category.assoc, (G.glue ⟨T, z⟩).left_base, hh,
    PointedPrestableFamily.marking_comp_toBase_assoc, eqToHom_trans]

/-- **The node as a point of the universal curve.** The nodes of two gluings give isomorphic objects of the universal
curve exactly when an isomorphism of the glued stable maps carries one node to the other. -/
theorem OneNodeCutGluing.IsNode.nonempty_iso_iff {β₁' β₂' : H₂(Y)} {n₁' n₂' : ℕ} {i₁' : Fin n₁'} {i₂' : Fin n₂'}
    {e' : OneNodeMarks i₁' i₂' ≃ Fin k} {Q' : StackOver S₀} {x' : StackOver.Hom Q' M(Y,n₁',β₁')}
    {y' : StackOver.Hom Q' M(Y,n₂',β₂')} {g' : StackOver.Hom Q' M(Y,k,β)} {G : OneNodeCutGluing Y i₁ i₂ e x y g}
    {G' : OneNodeCutGluing Y i₁' i₂' e' x' y' g'} {hM : IsDeligneMumford M(Y,k,β).X}
    {U : StableMapMarkedCotangentPresentation Y k β hM} {ν : StackInGroupoids.Hom Q.X U.U}
    {ν' : StackInGroupoids.Hom Q'.X U.U} (h : G.IsNode U ν) (h' : G'.IsNode U ν') (T : Scheme.{0})
    (z : Q.X.toSchPseudofunctor.obj ⟨op T⟩) (z' : Q'.X.toSchPseudofunctor.obj ⟨op T⟩) :
    Nonempty (at(ν,T).obj z ≅ at(ν',T).obj z') ↔
      ∃ θ : at(g.left,T).obj z ≅ at(g'.left,T).obj z',
        (eqToHom (stableMapFamily_base _).symm ≫ (fam(x,Y,n₁,β₁).obj ⟨T, z⟩).fiber.of.obj.curve.marking i₁ ≫
          (G.glue ⟨T, z⟩).left) ≫ arr(Y,k,β;T,θ.hom) =
        eqToHom (stableMapFamily_base _).symm ≫ (fam(x',Y,n₁',β₁').obj ⟨T, z'⟩).fiber.of.obj.curve.marking i₁' ≫
          (G'.glue ⟨T, z'⟩).left := by
  refine universalCurve_iso_iff U T _ _ _ _ (G.node_toBase T z) (G'.node_toBase T z') _ _ ?_ ?_
  · intro t ξ hm r hr hrs
    exact h.point (Over.mk t) z ξ hm r hr (hrs.trans (eqToHom_comp_heq _ _))
  · intro t ξ hm r hr hrs
    exact h'.point (Over.mk t) z' ξ hm r hr (hrs.trans (eqToHom_comp_heq _ _))

end HodgeAtoms
