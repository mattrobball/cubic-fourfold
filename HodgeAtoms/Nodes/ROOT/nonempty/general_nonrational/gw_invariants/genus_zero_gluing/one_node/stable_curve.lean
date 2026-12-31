module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.stable_family
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.marked_map_total
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.section_points
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.forgetting.stable_map_psi_power.presentation
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.presentation_points
import HodgeAtoms.Nodes.Concepts.coherent_action_realization.api

public noncomputable section
open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open CategoryTheory.Pseudofunctor (CoGrothendieck)
open scoped Bicategory Pseudofunctor.StrongTrans
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
namespace HodgeAtoms
open Stack
set_option backward.isDefEq.respectTransparency false

variable (Y : SmoothProjectiveComplexVariety) (n : ℕ)
  (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))

/-- The object `x` over the scheme `T`, in the total category. -/
local notation "at(" T "," x ")" => CoGrothendieck.mk T x

/-- The curves of the stable maps over all test schemes, with the maps of curves of all arrows. -/
abbrev stableMapCurve :
    CoGrothendieck (stableMapDMRealization Y n β).X.toSchPseudofunctor ⥤ Scheme.{0} where
  obj z := ((stableMapFamily Y n β).obj z).fiber.of.obj.curve.total
  map f := markedMapCurveMap ((stableMapFamily Y n β).map f)
  map_id z := by rw [CategoryTheory.Functor.map_id, markedMapCurveMap_id]
  map_comp f g := by rw [CategoryTheory.Functor.map_comp, markedMapCurveMap_comp]

variable {Y n β}

/-- The base of the stable map carried by an object over a scheme is that scheme. -/
theorem stableMapFamily_base (z : CoGrothendieck (stableMapDMRealization Y n β).X.toSchPseudofunctor) :
    ((stableMapFamily Y n β).obj z).base.left = z.base := z.fiber.2

/-- The curve of a stable map over the test scheme. -/
abbrev stableMapCurveBase (z : CoGrothendieck (stableMapDMRealization Y n β).X.toSchPseudofunctor) :
    (stableMapCurve Y n β).obj z ⟶ z.base :=
  ((stableMapFamily Y n β).obj z).fiber.of.obj.curve.toBase ≫ eqToHom (stableMapFamily_base z)

private theorem isPullback_of_base {X X' S S' T T' : Scheme.{0}} {k : X ⟶ X'} {p : X ⟶ S}
    {p' : X' ⟶ S'} {g : S ⟶ S'} (h : IsPullback k p p' g) (e : S = T) (e' : S' = T') {f : T ⟶ T'}
    (hf : eqToHom e.symm ≫ g ≫ eqToHom e' = f) :
    IsPullback k (p ≫ eqToHom e) (p' ≫ eqToHom e') f := by
  subst e e' hf
  simpa using h

/-- The maps of curves are cartesian over the maps of test schemes. -/
theorem stableMapCurve_isPullback
    {z w : CoGrothendieck (stableMapDMRealization Y n β).X.toSchPseudofunctor} (f : z ⟶ w) :
    IsPullback ((stableMapCurve Y n β).map f) (stableMapCurveBase z) (stableMapCurveBase w) f.base :=
  isPullback_of_base (markedMapCurveMap_cartesian ((stableMapFamily Y n β).map f)).1 _ _ (by
    let := degreeStableMapProperty_isClosed Y n β
    exact sliceExtensionTotalComparison_map_base_left
      (degreeStableMapProperty Y n β).fullsubcategory f)

/-- The marks of a stable map as sections of its curve. -/
abbrev stableMapCurveMark (b : Fin n)
    (z : CoGrothendieck (stableMapDMRealization Y n β).X.toSchPseudofunctor) :
    (sectionPresheaf (stableMapCurve Y n β) stableMapCurveBase stableMapCurve_isPullback).obj (op z) :=
  ⟨eqToHom (stableMapFamily_base z).symm ≫
    ((stableMapFamily Y n β).obj z).fiber.of.obj.curve.marking b, by
    rw [Category.assoc, ← Category.assoc (PointedPrestableFamily.marking _ _),
      PointedPrestableFamily.marking_comp_toBase, Category.id_comp, eqToHom_trans, eqToHom_refl]⟩

private theorem comp_eqToHom_eq_id {X S T : Scheme.{0}} {s : T ⟶ X} {p : X ⟶ S} (e : S = T)
    (h : ∃ h, s ≫ p = eqToHom h) : s ≫ p ≫ eqToHom e = 𝟙 _ := by
  obtain ⟨h, e'⟩ := h
  rw [← Category.assoc, e', eqToHom_trans, eqToHom_refl]

private theorem eq_eqToHom_of_comp {X S T : Scheme.{0}} {s : T ⟶ X} {p : X ⟶ S} (e : S = T)
    (h : s ≫ p ≫ eqToHom e = 𝟙 _) : s ≫ p = eqToHom e.symm := by
  subst e
  simpa using h

/-- The stack presenting the universal curve is the stack of sections of the curves, and its marks
are the marks of the curves. -/
theorem exists_presentation_sections {hM : IsDeligneMumford (stableMapDMRealization Y n β).X}
    (p : StableMapMarkedCotangentPresentation Y n β hM) :
    letI := degreeStableMapProperty_isClosed Y n β
    ∃ A : SectionStack (stableMapCurve Y n β) stableMapCurveBase stableMapCurve_isPullback
        (U := p.U.toSchPseudofunctor) p.π,
      (∀ (T : Scheme.{0}) (m : (stableMapDMRealization Y n β).X.toSchPseudofunctor.obj ⟨op T⟩)
        (b : Fin n) (θ : m ≅ (p.π.app ⟨op T⟩).toFunctor.obj (((p.σ b).app ⟨op T⟩).toFunctor.obj m)),
        (stableMapCurveMark b at(T,m)).1 ≫
            (stableMapCurve Y n β).map ((CoGrothendieck.ι _ T).map θ.hom) =
          (A.point at(T,((p.σ b).app ⟨op T⟩).toFunctor.obj m)).1) ∧
      ∀ (T : Scheme.{0}) (g : T ⟶ Spec (.of ℂ))
        (η : (degreeStableMapProperty Y n β).fullsubcategory.obj ⟨op (Over.mk g)⟩) (u : p.U.toSchPseudofunctor.obj ⟨op T⟩)
        (x : (tautologicalCurve Y n β).1.obj ⟨op (Over.mk g)⟩)
        (_ : (p.eU.app ⟨op T⟩).toFunctor.obj ((inclFibre (F := (tautologicalCurve Y n β).1) T g).obj x) ≅
          ULiftHom.objUp.{1,1} u)
        (φ : @Iso ((degreeStableMapProperty Y n β).fullsubcategory.obj ⟨op (Over.mk g)⟩) _
          (ULiftHom.objDown.{1,1} x.fst) η)
        (r : T ⟶ η.obj.of.obj.curve.total)
        (_ : r = yoneda.preimage (x.snd.val.section_.hom ≫ x.iso.inv.hom.iso.hom.1.left.hom) ≫ φ.hom.hom.iso.hom.hom.curve.hom),
        let m : (stableMapDMRealization Y n β).X.toSchPseudofunctor.obj ⟨op T⟩ := (inclFibre (F := (degreeStableMapProperty Y n β).fullsubcategory) T g).obj η
        ∃ α : m ≅ (p.π.app ⟨op T⟩).toFunctor.obj u,
          (show T ⟶ (stableMapCurve Y n β).obj at(T,m) from r) ≫
            (stableMapCurve Y n β).map ((CoGrothendieck.ι _ T).map α.hom) = (A.point at(T,u)).1 := by
  obtain ⟨a, h₁, h₂, h₃, h₄, h₅, h₆⟩ := presentation_points p
  obtain ⟨A, hA⟩ := exists_sectionStack_of_points (stableMapCurve Y n β) stableMapCurveBase
    stableMapCurve_isPullback p.π a (fun w => comp_eqToHom_eq_id _ (h₁ w)) h₂ h₃
    (fun T m s hs => h₄ T m s ⟨_, eq_eqToHom_of_comp _ hs⟩)
  refine ⟨A, fun T m b θ => ?_, fun T g η u x eu φ r hr => ?_⟩
  · obtain ⟨_, hb⟩ := h₅ T m b θ
    exact hb.trans (hA _).symm
  · obtain ⟨α, hα⟩ := h₆ T g η u x eu φ r hr
    exact ⟨α, hα.trans (hA _).symm⟩

end HodgeAtoms
