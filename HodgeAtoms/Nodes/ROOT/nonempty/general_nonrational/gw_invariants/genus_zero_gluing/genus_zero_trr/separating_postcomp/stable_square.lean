module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».qrr_flow.grr.boundary_postcomp
public import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.stable_curve
import HodgeAtoms.Nodes.«def».qrr_flow.grr.boundary_postcomp.iff.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.separating_postcomp.section_family
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.forgetting.stable_map_psi_power.presentation.intro.api

public section
open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open CategoryTheory.Pseudofunctor (CoGrothendieck)
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms
open Stack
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

/-- Composition with a map `j` of targets gives natural isomorphisms from the curves of the stable maps to `Y` to the
curves of the composite stable maps, compatible with the bases, the marks and the maps to the target. -/
theorem exists_curve_iso_of_postcomp {Y A : SmoothProjectiveComplexVariety} (j : Y.over ⟶ A.over) {n : ℕ} {β : H₂(Y)}
    {d : H₂(A)} (g : StackOver.Hom M(Y,n,β) M(A,n,d)) (hg : QrrFlowGRRPostcomp j g) :
    ∃ l : ∀ z, (stableMapCurve Y n β).obj z ⟶ (stableMapCurve A n d).obj ((CoGrothendieck.map g.left).obj z),
      (∀ z, IsIso (l z)) ∧
      (∀ z w (f : z ⟶ w), (stableMapCurve Y n β).map f ≫ l w =
        l z ≫ (stableMapCurve A n d).map ((CoGrothendieck.map g.left).map f)) ∧
      (∀ z, l z ≫ stableMapCurveBase ((CoGrothendieck.map g.left).obj z) =
        stableMapCurveBase z ≫ eqToHom (coGrothendieckMap_obj_base g.left z).symm) ∧
      (∀ i z, (stableMapCurveMark i z).1 ≫ l z = eqToHom (coGrothendieckMap_obj_base g.left z).symm ≫
        (stableMapCurveMark i ((CoGrothendieck.map g.left).obj z)).1) ∧
      ∀ z, l z ≫ ((stableMapFamily A n d).obj ((CoGrothendieck.map g.left).obj z)).fiber.of.obj.map ≫
          pullback.fst A.structureMap ((stableMapFamily A n d).obj ((CoGrothendieck.map g.left).obj z)).base.hom =
        ((stableMapFamily Y n β).obj z).fiber.of.obj.map ≫
          pullback.fst Y.structureMap ((stableMapFamily Y n β).obj z).base.hom ≫ j.left := by
  have base {X X' S S' T T' : Scheme.{0}} (c : X ⟶ X') (p : X ⟶ S) (p' : X' ⟶ S') (h : S = S') (e : S = T)
      (e' : S' = T') (k : T = T') (H : c ≫ p' = p ≫ eqToHom h) :
      c ≫ p' ≫ eqToHom e' = (p ≫ eqToHom e) ≫ eqToHom k := by
    subst h e e'
    simpa using H
  have mark {X X' S S' T T' : Scheme.{0}} (c : X ⟶ X') (m : S ⟶ X) (m' : S' ⟶ X') (h : S = S') (e : S = T)
      (e' : S' = T') (k : T = T') (H : m ≫ c = eqToHom h ≫ m') :
      (eqToHom e.symm ≫ m) ≫ c = eqToHom k ≫ eqToHom e'.symm ≫ m' := by
    subst h e e'
    simpa using H
  obtain ⟨c, b, hb, h₁, h₂, h₃, h₄⟩ := of_functor_comp_values (CoGrothendieck.map g.left) (stableMapFamily A n d)
    (fun R r => ∃ (c : ∀ z, ((stableMapFamily Y n β).obj z).fiber.of.obj.curve.total ≅ (R z).fiber.of.obj.curve.total)
      (b : ∀ z, ((stableMapFamily Y n β).obj z).base ≅ (R z).base),
      (∀ z, ∃ h, (b z).hom.left = eqToHom h) ∧
      (∀ z, (c z).hom ≫ (R z).fiber.of.obj.curve.toBase =
        ((stableMapFamily Y n β).obj z).fiber.of.obj.curve.toBase ≫ (b z).hom.left) ∧
      (∀ z i, ((stableMapFamily Y n β).obj z).fiber.of.obj.curve.marking i ≫ (c z).hom =
        (b z).hom.left ≫ (R z).fiber.of.obj.curve.marking i) ∧
      (∀ z, (c z).hom ≫ (R z).fiber.of.obj.map ≫ pullback.fst A.structureMap (R z).base.hom =
        ((stableMapFamily Y n β).obj z).fiber.of.obj.map ≫
          pullback.fst Y.structureMap ((stableMapFamily Y n β).obj z).base.hom ≫ j.left) ∧
      (∀ z w (f : z ⟶ w), (c z).hom ≫ markedMapCurveMap (r z w f) =
        markedMapCurveMap ((stableMapFamily Y n β).map f) ≫ (c w).hom)) ((qrrFlowGRRPostcomp_iff j g).1 hg)
  refine ⟨fun z => (c z).hom, fun z => (c z).isIso_hom, fun z w f => (h₄ z w f).symm, fun z => ?_, fun i z => ?_, h₃⟩
  · obtain ⟨h, e⟩ := hb z
    exact base _ _ _ h (stableMapFamily_base z)
      (stableMapFamily_base ((CoGrothendieck.map g.left).obj z)) (coGrothendieckMap_obj_base g.left z).symm ((h₁ z).trans (congrArg (_ ≫ ·) e))
  · obtain ⟨h, e⟩ := hb z
    exact mark _ _ _ h (stableMapFamily_base z)
      (stableMapFamily_base ((CoGrothendieck.map g.left).obj z)) (coGrothendieckMap_obj_base g.left z).symm ((h₂ z i).trans (congrArg (· ≫ _) e))

end HodgeAtoms
