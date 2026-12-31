module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.stable_curve
public import HodgeAtoms.Nodes.«def».qrr_flow.tautological_point
import HodgeAtoms.Nodes.«def».qrr_flow.tautological_point.section.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.separating_postcomp.section_iso

public section
open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open CategoryTheory.Pseudofunctor (CoGrothendieck)
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms
open Stack HodgeAtoms.Nodes.«def».stack_layer.slice_extension
set_option backward.isDefEq.respectTransparency false

local notation "H₂(" Y ")" =>
  AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint (SmoothProjectiveComplexVariety.over Y))
local notation "M(" Y "," n "," β ")" => stableMapDMRealization Y n β
/-- The object `x` over the scheme `T`, in the total category. -/
local notation "at(" T "," x ")" => CoGrothendieck.mk T x
set_option quotPrecheck false in
/-- The value of a map of stacks at an object over `T`. -/
local notation "val(" f "," T "," x ")" =>
  (Cat.Hom.toFunctor (Pseudofunctor.StrongTrans.app f ⟨op T⟩)).obj x
set_option quotPrecheck false in
/-- The value of an arrow between maps of stacks at an object over `T`. -/
local notation "cell(" c "," T "," x ")" =>
  (Cat.Hom₂.toNatTrans (Pseudofunctor.StrongTrans.Modification.app (Pseudofunctor.StrongTrans.Hom.as c) ⟨op T⟩)).app x

/-- **Points of the universal curve are sections of the curves.** In a presentation of the universal curve, an object is
the point given by a stable map and a section of its curve if and only if its section is the given one, up to an
isomorphism of stable maps. -/
theorem nonempty_tautologicalCurvePoint_iso_iff {Y : SmoothProjectiveComplexVariety} {n : ℕ} {β : H₂(Y)}
    {hY : IsDeligneMumford M(Y,n,β).X} (V : StableMapMarkedCotangentPresentation Y n β hY)
    (A : SectionStack (stableMapCurve Y n β) stableMapCurveBase stableMapCurve_isPullback
      (U := V.U.toSchPseudofunctor) V.π)
    [(degreeStableMapProperty Y n β).IsClosedUnderMapObj]
    (hA : ∀ (T : Scheme.{0}) (g : T ⟶ Spec (.of ℂ))
        (η : (degreeStableMapProperty Y n β).fullsubcategory.obj ⟨op (Over.mk g)⟩) (u : V.U.toSchPseudofunctor.obj ⟨op T⟩)
        (x : (tautologicalCurve Y n β).1.obj ⟨op (Over.mk g)⟩)
        (_ : (V.eU.app ⟨op T⟩).toFunctor.obj ((inclFibre (F := (tautologicalCurve Y n β).1) T g).obj x) ≅
          ULiftHom.objUp.{1,1} u)
        (φ : @Iso ((degreeStableMapProperty Y n β).fullsubcategory.obj ⟨op (Over.mk g)⟩) _
          (ULiftHom.objDown.{1,1} x.fst) η)
        (r : T ⟶ η.obj.of.obj.curve.total)
        (_ : r = yoneda.preimage (x.snd.val.section_.hom ≫ x.iso.inv.hom.iso.hom.1.left.hom) ≫ φ.hom.hom.iso.hom.hom.curve.hom),
        let m : M(Y,n,β).X.toSchPseudofunctor.obj ⟨op T⟩ := (inclFibre (F := (degreeStableMapProperty Y n β).fullsubcategory) T g).obj η
        ∃ α : m ≅ (V.π.app ⟨op T⟩).toFunctor.obj u,
          (show T ⟶ (stableMapCurve Y n β).obj at(T,m) from r) ≫
            (stableMapCurve Y n β).map ((CoGrothendieck.ι _ T).map α.hom) = (A.point at(T,u)).1)
    (T : Scheme.{0}) (g : T ⟶ Spec (.of ℂ)) (ξ : (degreeStableMapProperty Y n β).fullsubcategory.obj ⟨op (Over.mk g)⟩)
    (s : T ⟶ ξ.obj.of.obj.curve.total) (hs : s ≫ ξ.obj.of.obj.curve.toBase = 𝟙 T)
    (z : V.U.toSchPseudofunctor.obj ⟨op T⟩) :
    let m : M(Y,n,β).X.toSchPseudofunctor.obj ⟨op T⟩ :=
      (inclFibre (F := (degreeStableMapProperty Y n β).fullsubcategory) T g).obj ξ
    Nonempty ((ULiftHom.objUp.{1, 1} z : (V.U.toSchPseudofunctor.comp catULift.{1}).obj ⟨op T⟩) ≅
      (V.eU.app ⟨op T⟩).toFunctor.obj ((inclFibre (F := (tautologicalCurve Y n β).1) T g).obj
        (tautologicalCurvePoint Y n β (Over.mk g) (ULiftHom.objUp.{1, 1} ξ) s hs))) ↔
    ∃ θ : m ≅ val(V.π,T,z), (show T ⟶ (stableMapCurve Y n β).obj at(T,m) from s) ≫
      (stableMapCurve Y n β).map ((CoGrothendieck.ι _ T).map θ.hom) = (A.point at(T,z)).1 := by
  intro m
  obtain ⟨e, he⟩ := tautologicalCurvePoint_section Y n β (Over.mk g) (ULiftHom.objUp.{1, 1} ξ) s hs
  generalize tautologicalCurvePoint Y n β (Over.mk g) (ULiftHom.objUp.{1, 1} ξ) s hs = x at e he ⊢
  let ε : @Iso ((degreeStableMapProperty Y n β).fullsubcategory.obj ⟨op (Over.mk g)⟩) _
      (ULiftHom.objDown.{1,1} x.fst) ξ :=
    { hom := e.hom.down
      inv := e.inv.down
      hom_inv_id := congrArg ULift.down e.hom_inv_id
      inv_hom_id := congrArg ULift.down e.inv_hom_id }
  constructor
  · rintro ⟨i⟩
    let i' : @Iso ((V.U.toSchPseudofunctor.comp catULift.{1}).obj ⟨op T⟩) _
        ((V.eU.app ⟨op T⟩).toFunctor.obj ((inclFibre (F := (tautologicalCurve Y n β).1) T g).obj x))
        (ULiftHom.objUp.{1, 1} z) :=
      { hom := i.inv.down
        inv := i.hom.down
        hom_inv_id := congrArg ULift.down i.inv_hom_id
        inv_hom_id := congrArg ULift.down i.hom_inv_id }
    obtain ⟨α, hα⟩ := hA T g ξ z x i' ε s he.symm
    exact ⟨α, hα⟩
  · rintro ⟨θ, hθ⟩
    obtain ⟨α, hα⟩ := hA T g ξ _ x (Iso.refl _) ε s he.symm
    obtain ⟨i⟩ := A.nonempty_iso_of_point_eq T m s _ z α hα θ hθ
    exact ⟨{ hom := ⟨⟨i.hom⟩⟩
             inv := ⟨⟨i.inv⟩⟩
             hom_inv_id := congrArg (fun k => ULift.up (ULift.up k)) i.hom_inv_id
             inv_hom_id := congrArg (fun k => ULift.up (ULift.up k)) i.inv_hom_id }⟩

end HodgeAtoms
