module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.separating_postcomp
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.separating_postcomp.section_family
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.stable_curve
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.separating_postcomp.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.separating_postcomp.stable_points
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.separating_postcomp.section_transport
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.presentation_points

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

/-- A map of universal curves that sends the point of a stable map to `Y` given by a section to the point of the image
stable map given by the image section is the map given by composition with `j`. -/
theorem isCurvePostcomp_of_points {Y A : SmoothProjectiveComplexVariety} (j : Y.over ⟶ A.over) {n : ℕ} {β : H₂(Y)}
    {d : H₂(A)} (g : StackOver.Hom M(Y,n,β) M(A,n,d))
    [(degreeStableMapProperty Y n β).IsClosedUnderMapObj] [(degreeStableMapProperty A n d).IsClosedUnderMapObj]
    (l : ∀ z, (stableMapCurve Y n β).obj z ⟶ (stableMapCurve A n d).obj ((CoGrothendieck.map g.left).obj z))
    (iso : ∀ z, IsIso (l z))
    (nat : ∀ z w (f : z ⟶ w), (stableMapCurve Y n β).map f ≫ l w =
      l z ≫ (stableMapCurve A n d).map ((CoGrothendieck.map g.left).map f))
    (hl : ∀ z, l z ≫ stableMapCurveBase ((CoGrothendieck.map g.left).obj z) =
      stableMapCurveBase z ≫ eqToHom (coGrothendieckMap_obj_base g.left z).symm)
    (hk : ∀ i z, (stableMapCurveMark i z).1 ≫ l z = eqToHom (coGrothendieckMap_obj_base g.left z).symm ≫
      (stableMapCurveMark i ((CoGrothendieck.map g.left).obj z)).1)
    (ht : ∀ z, l z ≫ ((stableMapFamily A n d).obj ((CoGrothendieck.map g.left).obj z)).fiber.of.obj.map ≫
          pullback.fst A.structureMap ((stableMapFamily A n d).obj ((CoGrothendieck.map g.left).obj z)).base.hom =
        ((stableMapFamily Y n β).obj z).fiber.of.obj.map ≫
          pullback.fst Y.structureMap ((stableMapFamily Y n β).obj z).base.hom ≫ j.left)
    (hB : ∀ z, ∃ h, eqToHom h ≫ ((stableMapFamily A n d).obj ((CoGrothendieck.map g.left).obj z)).base.hom =
      ((stableMapFamily Y n β).obj z).base.hom)
    {hY : IsDeligneMumford M(Y,n,β).X} {hA : IsDeligneMumford M(A,n,d).X}
    (V : StableMapMarkedCotangentPresentation Y n β hY) (W : StableMapMarkedCotangentPresentation A n d hA)
    (A₁ : SectionStack (stableMapCurve Y n β) stableMapCurveBase stableMapCurve_isPullback
      (U := V.U.toSchPseudofunctor) V.π)
    (p₁ : ∀ (T : Scheme.{0}) (g : T ⟶ Spec (.of ℂ))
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
            (stableMapCurve Y n β).map ((CoGrothendieck.ι _ T).map α.hom) = (A₁.point at(T,u)).1)
    (A₂ : SectionStack (stableMapCurve A n d) stableMapCurveBase stableMapCurve_isPullback
      (U := W.U.toSchPseudofunctor) W.π)
    (p₂ : ∀ (T : Scheme.{0}) (g : T ⟶ Spec (.of ℂ))
        (η : (degreeStableMapProperty A n d).fullsubcategory.obj ⟨op (Over.mk g)⟩) (u : W.U.toSchPseudofunctor.obj ⟨op T⟩)
        (x : (tautologicalCurve A n d).1.obj ⟨op (Over.mk g)⟩)
        (_ : (W.eU.app ⟨op T⟩).toFunctor.obj ((inclFibre (F := (tautologicalCurve A n d).1) T g).obj x) ≅
          ULiftHom.objUp.{1,1} u)
        (φ : @Iso ((degreeStableMapProperty A n d).fullsubcategory.obj ⟨op (Over.mk g)⟩) _
          (ULiftHom.objDown.{1,1} x.fst) η)
        (r : T ⟶ η.obj.of.obj.curve.total)
        (_ : r = yoneda.preimage (x.snd.val.section_.hom ≫ x.iso.inv.hom.iso.hom.1.left.hom) ≫ φ.hom.hom.iso.hom.hom.curve.hom),
        let m : M(A,n,d).X.toSchPseudofunctor.obj ⟨op T⟩ := (inclFibre (F := (degreeStableMapProperty A n d).fullsubcategory) T g).obj η
        ∃ α : m ≅ (W.π.app ⟨op T⟩).toFunctor.obj u,
          (show T ⟶ (stableMapCurve A n d).obj at(T,m) from r) ≫
            (stableMapCurve A n d).map ((CoGrothendieck.ι _ T).map α.hom) = (A₂.point at(T,u)).1)
    (b : V.U.toSchPseudofunctor ⟶ W.U.toSchPseudofunctor)
    (c : b ≫ (show W.U.toSchPseudofunctor ⟶ M(A,n,d).X.toSchPseudofunctor from W.π) ≅
        (show V.U.toSchPseudofunctor ⟶ M(Y,n,β).X.toSchPseudofunctor from V.π) ≫ g.left)
    (hp : ∀ (T : Scheme.{0}) (x : V.U.toSchPseudofunctor.obj ⟨op T⟩),
        (A₁.point at(T,x)).1 ≫ l at(T,val(V.π,T,x)) ≫
          (stableMapCurve A n d).map ((CoGrothendieck.ι M(A,n,d).X.toSchPseudofunctor T).map cell(c.inv,T,x)) =
            (A₂.point at(T,val(b,T,x))).1) :
    IsCurvePostcomp j V W b := by
  rw [isCurvePostcomp_iff]
  intro T z ξ s hs hz
  obtain ⟨θ, hθ⟩ := (nonempty_tautologicalCurvePoint_iso_iff V A₁ p₁ T.left T.hom ξ s hs z).1 hz
  let m : M(Y,n,β).X.toSchPseudofunctor.obj ⟨op T.left⟩ :=
    (inclFibre (F := (degreeStableMapProperty Y n β).fullsubcategory) T.left T.hom).obj ξ
  let γ : val(g.left,T.left,val(V.π,T.left,z)) ≅ val(W.π,T.left,val(b,T.left,z)) :=
    { hom := cell(c.inv,T.left,z)
      inv := cell(c.hom,T.left,z)
      hom_inv_id := congrArg (fun k => cell(k,T.left,z)) c.inv_hom_id
      inv_hom_id := congrArg (fun k => cell(k,T.left,z)) c.hom_inv_id }
  have point := transport_point_of_curve_maps g.left (stableMapCurve Y n β) (stableMapCurve A n d) l nat T.left θ γ s _ _
    hθ (hp T.left z)
  have main : ∀ (m' : M(A,n,d).X.toSchPseudofunctor.obj ⟨op T.left⟩) (g' : T.left ⟶ Spec (.of ℂ))
      (ξ' : (degreeStableMapProperty A n d).fullsubcategory.obj ⟨op (Over.mk g')⟩)
      (_ : m' = (inclFibre (F := (degreeStableMapProperty A n d).fullsubcategory) T.left g').obj ξ')
      (l' : (stableMapCurve Y n β).obj at(T.left,m) ⟶ (stableMapCurve A n d).obj at(T.left,m')) (_ : IsIso l')
      (_ : l' ≫ stableMapCurveBase at(T.left,m') = stableMapCurveBase at(T.left,m) ≫ 𝟙 T.left)
      (_ : ∀ i, (stableMapCurveMark i at(T.left,m)).1 ≫ l' = 𝟙 T.left ≫ (stableMapCurveMark i at(T.left,m')).1)
      (_ : l' ≫ ((stableMapFamily A n d).obj at(T.left,m')).fiber.of.obj.map ≫
          pullback.fst A.structureMap ((stableMapFamily A n d).obj at(T.left,m')).base.hom =
        ξ.obj.of.obj.map ≫ pullback.fst Y.structureMap T.hom ≫ j.left)
      (_ : ∃ h, eqToHom h ≫ ((stableMapFamily A n d).obj at(T.left,m')).base.hom = T.hom)
      (θ' : m' ≅ val(W.π,T.left,val(b,T.left,z)))
      (_ : (show T.left ⟶ (stableMapCurve Y n β).obj at(T.left,m) from s) ≫ l' ≫
        (stableMapCurve A n d).map ((CoGrothendieck.ι _ T.left).map θ'.hom) = (A₂.point at(T.left,val(b,T.left,z))).1),
      ∃ (ξ' : (degreeStableMapProperty A n d).fullsubcategory.obj ⟨op T⟩)
        (c : ξ.obj.of.obj.curve.total ≅ ξ'.obj.of.obj.curve.total)
        (hc : c.hom ≫ ξ'.obj.of.obj.curve.toBase = ξ.obj.of.obj.curve.toBase),
        (∀ i, ξ.obj.of.obj.curve.marking i ≫ c.hom = ξ'.obj.of.obj.curve.marking i) ∧
        c.hom ≫ ξ'.obj.of.obj.map ≫ pullback.fst A.structureMap T.hom =
          ξ.obj.of.obj.map ≫ pullback.fst Y.structureMap T.hom ≫ j.left ∧
        Nonempty ((ULiftHom.objUp.{1, 1} val(b,T.left,z) :
            (W.U.toSchPseudofunctor.comp catULift.{1}).obj ⟨op T.left⟩) ≅
          (W.eU.app ⟨op T.left⟩).toFunctor.obj ((inclFibre (F := (tautologicalCurve A n d).1) T.left T.hom).obj
            (tautologicalCurvePoint A n d T (ULiftHom.objUp.{1, 1} ξ') (s ≫ c.hom)
              ((Category.assoc _ _ _).trans ((congrArg (s ≫ ·) hc).trans hs))))) := by
    rintro _ g' ξ' rfl l' _ h₁ h₂ h₃ ⟨h, h₄⟩ θ' h₅
    have hg : g' = T.hom := (Category.id_comp _).symm.trans h₄
    subst hg
    have hc : l' ≫ ξ'.obj.of.obj.curve.toBase = ξ.obj.of.obj.curve.toBase :=
      (congrArg (l' ≫ ·) (Category.comp_id _).symm).trans (h₁.trans ((Category.comp_id _).trans (Category.comp_id _)))
    refine ⟨ξ', @asIso _ _ _ _ l' ‹_›, hc, fun i => ?_, h₃, ?_⟩
    · exact (congrArg (· ≫ l') (Category.id_comp _).symm).trans ((h₂ i).trans ((Category.id_comp _).trans (Category.id_comp _)))
    · exact (nonempty_tautologicalCurvePoint_iso_iff W A₂ p₂ T.left T.hom ξ' (s ≫ l') _ val(b,T.left,z)).2
        ⟨θ', (Category.assoc _ _ _).trans h₅⟩
  obtain ⟨g', ξ', e⟩ := presentationPoints_decomp (Y := A) (n := n) (β := d) T.left val(g.left,T.left,m)
  exact main _ g' ξ' e (l at(T.left,m)) (iso _) (hl _) (fun i => hk i _) (ht at(T.left,m)) (hB at(T.left,m)) _ point

end HodgeAtoms
