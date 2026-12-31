module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.node_class
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.stable_curve
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.marks_open
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.node_class.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.presentation_points
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.separating_postcomp.stable_points
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.separating_point.section_value

public section
open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open CategoryTheory.Pseudofunctor (CoGrothendieck)
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms
open Stack HodgeAtoms.Nodes.«def».stack_layer.slice_extension
set_option backward.isDefEq.respectTransparency false

local notation "S₀" => Spec (CommRingCat.of ℂ)
local notation "H₂(" Y ")" =>
  AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint (SmoothProjectiveComplexVariety.over Y))
local notation "M(" Y "," n "," β ")" => stableMapDMRealization Y n β
local notation "fam(" f "," Y "," n "," β ")" =>
  Pseudofunctor.CoGrothendieck.map (Over.Hom.left f) ⋙ stableMapFamily Y n β
/-- The object `x` over the scheme `T`, in the total category. -/
local notation "at(" T "," x ")" => CoGrothendieck.mk T x
set_option quotPrecheck false
/-- The value of a map of stacks at an object over `T`. -/
local notation "val(" f "," T "," x ")" =>
  (Cat.Hom.toFunctor (Pseudofunctor.StrongTrans.app f ⟨op T⟩)).obj x
/-- The value of an arrow between maps of stacks at an object over `T`. -/
local notation "cell(" c "," T "," x ")" =>
  (Cat.Hom₂.toNatTrans (Pseudofunctor.StrongTrans.Modification.app (Pseudofunctor.StrongTrans.Hom.as c) ⟨op T⟩)).app x

variable {Y : SmoothProjectiveComplexVariety} {β₁ β₂ β : H₂(Y)} {n₁ n₂ k : ℕ} {i₁ : Fin n₁} {i₂ : Fin n₂}
  {e : OneNodeMarks i₁ i₂ ≃ Fin k} {Q : StackOver S₀} {x : StackOver.Hom Q M(Y,n₁,β₁)}
  {y : StackOver.Hom Q M(Y,n₂,β₂)} {g : StackOver.Hom Q M(Y,k,β)}
/-- The node of a gluing at the object `z`, as a point of the glued curve over the test scheme. -/
local notation "node(" G "," T "," z ")" =>
  (stableMapCurveMark i₁ ((CoGrothendieck.map (Over.Hom.left x)).obj (CoGrothendieck.mk T z))).1 ≫
    OneNodeGlued.left (OneNodeCutGluing.glue G (CoGrothendieck.mk T z))

/-- The nodes of a gluing commute with the maps of curves. -/
theorem OneNodeCutGluing.node_natural (G : OneNodeCutGluing Y i₁ i₂ e x y g) {T W : Scheme.{0}}
    {z : Q.X.toSchPseudofunctor.obj ⟨op T⟩} {w : Q.X.toSchPseudofunctor.obj ⟨op W⟩} (f : at(T,z) ⟶ at(W,w)) :
    node(G,T,z) ≫ (stableMapCurve Y k β).map ((CoGrothendieck.map g.left).map f) = f.base ≫ node(G,W,w) := by
  have m := stableMapCurveMark_natural i₁ ((CoGrothendieck.map x.left).map f)
  refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (G.left_comm f)).trans ?_)
  exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ (G.glue at(W,w)).left) m).trans (Category.assoc _ _ _))

/-- The node of a gluing is a section of the glued curve. -/
theorem OneNodeCutGluing.node_base (G : OneNodeCutGluing Y i₁ i₂ e x y g) (T : Scheme.{0})
    (z : Q.X.toSchPseudofunctor.obj ⟨op T⟩) :
    node(G,T,z) ≫ stableMapCurveBase ((CoGrothendieck.map g.left).obj at(T,z)) = 𝟙 T := by
  obtain ⟨h, hh⟩ := G.baseLeft at(T,z)
  have l := (G.glue at(T,z)).left_base
  rw [hh] at l
  have key {A B C D X : Scheme.{0}} (p : A = B) (q : A = C) (r : C = B) {m : A ⟶ X} {b : X ⟶ A} {v : X ⟶ D}
      {b' : D ⟶ C} (h₁ : m ≫ b = 𝟙 A) (h₂ : v ≫ b' = b ≫ eqToHom q) :
      ((eqToHom p.symm ≫ m) ≫ v) ≫ b' ≫ eqToHom r = 𝟙 B := by
    subst p q
    simp only [eqToHom_refl, Category.comp_id, Category.id_comp, Category.assoc] at h₂ ⊢
    rw [h₂, h₁]
  exact key (stableMapFamily_base ((CoGrothendieck.map x.left).obj at(T,z))) h
    (stableMapFamily_base ((CoGrothendieck.map g.left).obj at(T,z)))
    (PointedPrestableFamily.marking_comp_toBase _ _) l

/-- The identity of a stable map acts on the points of its curve as the identity. -/
theorem stableMapCurve_map_of_id {Y : SmoothProjectiveComplexVariety} {n : ℕ} {β : H₂(Y)} {T : Scheme.{0}}
    (m : M(Y,n,β).X.toSchPseudofunctor.obj ⟨op T⟩) (s : T ⟶ (stableMapCurve Y n β).obj at(T,m)) :
    s ≫ (stableMapCurve Y n β).map ((CoGrothendieck.ι _ T).map (Iso.refl m).hom) = s :=
  (congrArg (s ≫ ·) ((congrArg (stableMapCurve Y n β).map (CategoryTheory.Functor.map_id (CoGrothendieck.ι _ T) m)).trans
    (CategoryTheory.Functor.map_id _ _))).trans (Category.comp_id _)

/-- Equal objects of the stack of stable maps have the same curve, so a point can be carried by an isomorphism. -/
theorem stableMapCurve_map_of_heq {Y : SmoothProjectiveComplexVariety} {n : ℕ} {β : H₂(Y)} {T : Scheme.{0}}
    {m m' u : M(Y,n,β).X.toSchPseudofunctor.obj ⟨op T⟩} (h : m' = m) (r : m' ≅ u)
    (s : T ⟶ (stableMapCurve Y n β).obj at(T,m)) (s' : T ⟶ (stableMapCurve Y n β).obj at(T,m')) (hs : HEq s s')
    {p : T ⟶ (stableMapCurve Y n β).obj at(T,u)}
    (hp : s' ≫ (stableMapCurve Y n β).map ((CoGrothendieck.ι _ T).map r.hom) = p) :
    ∃ r' : m ≅ u, s ≫ (stableMapCurve Y n β).map ((CoGrothendieck.ι _ T).map r'.hom) = p := by
  subst h
  obtain rfl := eq_of_heq hs
  exact ⟨r, hp⟩

/-- The stack presenting the universal curve is the stack of sections of the curves of stable maps, and its objects are
the points given by stable maps and sections. -/
theorem exists_presentation_sections_iff {hM : IsDeligneMumford M(Y,k,β).X}
    (V : StableMapMarkedCotangentPresentation Y k β hM) [(degreeStableMapProperty Y k β).IsClosedUnderMapObj] :
    ∃ A : SectionStack (stableMapCurve Y k β) stableMapCurveBase stableMapCurve_isPullback
      (U := V.U.toSchPseudofunctor) V.π,
      ∀ (T : Scheme.{0}) (g : T ⟶ S₀) (ξ : (degreeStableMapProperty Y k β).fullsubcategory.obj ⟨op (Over.mk g)⟩)
      (s : T ⟶ ξ.obj.of.obj.curve.total) (hs : s ≫ ξ.obj.of.obj.curve.toBase = 𝟙 T)
      (z : V.U.toSchPseudofunctor.obj ⟨op T⟩),
      let m : M(Y,k,β).X.toSchPseudofunctor.obj ⟨op T⟩ :=
        (inclFibre (F := (degreeStableMapProperty Y k β).fullsubcategory) T g).obj ξ
      Nonempty ((ULiftHom.objUp.{1, 1} z : (V.U.toSchPseudofunctor.comp catULift.{1}).obj ⟨op T⟩) ≅
        (V.eU.app ⟨op T⟩).toFunctor.obj ((inclFibre (F := (tautologicalCurve Y k β).1) T g).obj
          (tautologicalCurvePoint Y k β (Over.mk g) (ULiftHom.objUp.{1, 1} ξ) s hs))) ↔
      ∃ θ : m ≅ val(V.π,T,z), (show T ⟶ (stableMapCurve Y k β).obj at(T,m) from s) ≫
        (stableMapCurve Y k β).map ((CoGrothendieck.ι _ T).map θ.hom) = (A.point at(T,z)).1 := by
  obtain ⟨A, -, hA⟩ := exists_presentation_sections V
  exact ⟨A, fun T g ξ s hs z => nonempty_tautologicalCurvePoint_iso_iff V A hA T g ξ s hs z⟩

/-- **The node of a gluing at one object.** If every object of a stack has an arrow to the object `o`, then a map to the
universal curve is the node of a gluing if it is so at `o`: the section it defines there is the point where the two pieces
are glued. -/
theorem OneNodeCutGluing.isNode_of_arrows (G : OneNodeCutGluing Y i₁ i₂ e x y g)
    {hM : IsDeligneMumford M(Y,k,β).X} (V : StableMapMarkedCotangentPresentation Y k β hM)
    (A : SectionStack (stableMapCurve Y k β) stableMapCurveBase stableMapCurve_isPullback
      (U := V.U.toSchPseudofunctor) V.π)
    [(degreeStableMapProperty Y k β).IsClosedUnderMapObj]
    (hA : ∀ (T : Scheme.{0}) (g : T ⟶ S₀) (ξ : (degreeStableMapProperty Y k β).fullsubcategory.obj ⟨op (Over.mk g)⟩)
      (s : T ⟶ ξ.obj.of.obj.curve.total) (hs : s ≫ ξ.obj.of.obj.curve.toBase = 𝟙 T)
      (z : V.U.toSchPseudofunctor.obj ⟨op T⟩),
      let m : M(Y,k,β).X.toSchPseudofunctor.obj ⟨op T⟩ :=
        (inclFibre (F := (degreeStableMapProperty Y k β).fullsubcategory) T g).obj ξ
      Nonempty ((ULiftHom.objUp.{1, 1} z : (V.U.toSchPseudofunctor.comp catULift.{1}).obj ⟨op T⟩) ≅
        (V.eU.app ⟨op T⟩).toFunctor.obj ((inclFibre (F := (tautologicalCurve Y k β).1) T g).obj
          (tautologicalCurvePoint Y k β (Over.mk g) (ULiftHom.objUp.{1, 1} ξ) s hs))) ↔
      ∃ θ : m ≅ val(V.π,T,z), (show T ⟶ (stableMapCurve Y k β).obj at(T,m) from s) ≫
        (stableMapCurve Y k β).map ((CoGrothendieck.ι _ T).map θ.hom) = (A.point at(T,z)).1)
    (ν : StackInGroupoids.Hom Q.X V.U)
    (c : (show Q.X.toSchPseudofunctor ⟶ M(Y,k,β).X.toSchPseudofunctor from g.left) ≅ ν.vcomp V.π)
    {W : Scheme.{0}} (o : Q.X.toSchPseudofunctor.obj ⟨op W⟩)
    (a : ∀ (T : Scheme.{0}) (z : Q.X.toSchPseudofunctor.obj ⟨op T⟩), Nonempty (at(T,z) ⟶ at(W,o)))
    (h : node(G,W,o) ≫ (stableMapCurve Y k β).map ((CoGrothendieck.ι _ W).map cell(c.hom,W,o)) =
        (A.point at(W,val(ν,W,o))).1) : G.IsNode V ν := by
  refine G.isNode_of_point V ν ⟨c.symm⟩ fun T z ξ hξ s hs hs' => ?_
  obtain ⟨a⟩ := a T.left z
  have p := SectionStack.point_eq_of_arrow (π := V.π) (ν := ν) c A a node(G,T.left,z) node(G,W,o)
    (G.node_base _ _) (G.node_natural a) h
  let r' : val(g.left,T.left,z) ≅ val(V.π,T.left,val(ν,T.left,z)) :=
    @asIso _ _ _ _ cell(c.hom,T.left,z) (((M(Y,k,β).X.isGroupoid _).all_isIso) _)
  obtain ⟨θ, hθ⟩ := stableMapCurve_map_of_heq hξ r' s node(G,T.left,z)
    (hs'.trans ((eqToHom_comp_heq _ _).symm.trans (heq_of_eq (Category.assoc _ _ _).symm))) p
  exact (hA T.left T.hom ξ s hs _).2 ⟨θ, hθ⟩

/-- Every map to a scheme `W` has an arrow to the identity of `W` in the total category of the stack of `W`. -/
theorem schemeStack_arrow_id {W T : Scheme.{0}} (z : (schemeStack W).toSchPseudofunctor.obj ⟨op T⟩) :
    Nonempty ((at(T,z) : CoGrothendieck (schemeStack W).toSchPseudofunctor) ⟶ at(W,⟨⟨𝟙 W⟩⟩)) := by
  obtain ⟨⟨f⟩⟩ := z
  exact ⟨⟨f, eqToHom (congrArg (fun q : T ⟶ W => (⟨⟨q⟩⟩ : (schemeStack W).toSchPseudofunctor.obj ⟨op T⟩))
    (Category.comp_id f).symm)⟩⟩

/-- **The node of a gluing over a scheme.** Over a scheme `W`, a map to the universal curve is the node of a gluing if it
is so at the identity of `W`: the section it defines there is the point where the two pieces are glued. -/
theorem OneNodeCutGluing.isNode_of_value_id {W : Scheme.{0}} {r : W ⟶ S₀}
    {x : StackOver.Hom (schemeOverStack (Over.mk r)) M(Y,n₁,β₁)}
    {y : StackOver.Hom (schemeOverStack (Over.mk r)) M(Y,n₂,β₂)}
    {g : StackOver.Hom (schemeOverStack (Over.mk r)) M(Y,k,β)} (G : OneNodeCutGluing Y i₁ i₂ e x y g)
    {hM : IsDeligneMumford M(Y,k,β).X} (V : StableMapMarkedCotangentPresentation Y k β hM)
    (A : SectionStack (stableMapCurve Y k β) stableMapCurveBase stableMapCurve_isPullback
      (U := V.U.toSchPseudofunctor) V.π)
    [(degreeStableMapProperty Y k β).IsClosedUnderMapObj]
    (hA : ∀ (T : Scheme.{0}) (g : T ⟶ S₀) (ξ : (degreeStableMapProperty Y k β).fullsubcategory.obj ⟨op (Over.mk g)⟩)
      (s : T ⟶ ξ.obj.of.obj.curve.total) (hs : s ≫ ξ.obj.of.obj.curve.toBase = 𝟙 T)
      (z : V.U.toSchPseudofunctor.obj ⟨op T⟩),
      let m : M(Y,k,β).X.toSchPseudofunctor.obj ⟨op T⟩ :=
        (inclFibre (F := (degreeStableMapProperty Y k β).fullsubcategory) T g).obj ξ
      Nonempty ((ULiftHom.objUp.{1, 1} z : (V.U.toSchPseudofunctor.comp catULift.{1}).obj ⟨op T⟩) ≅
        (V.eU.app ⟨op T⟩).toFunctor.obj ((inclFibre (F := (tautologicalCurve Y k β).1) T g).obj
          (tautologicalCurvePoint Y k β (Over.mk g) (ULiftHom.objUp.{1, 1} ξ) s hs))) ↔
      ∃ θ : m ≅ val(V.π,T,z), (show T ⟶ (stableMapCurve Y k β).obj at(T,m) from s) ≫
        (stableMapCurve Y k β).map ((CoGrothendieck.ι _ T).map θ.hom) = (A.point at(T,z)).1)
    (ν : StackInGroupoids.Hom (schemeOverStack (Over.mk r)).X V.U)
    (c : (show (schemeOverStack (Over.mk r)).X.toSchPseudofunctor ⟶ M(Y,k,β).X.toSchPseudofunctor from g.left) ≅
      ν.vcomp V.π)
    (h : let o : (schemeOverStack (Over.mk r)).X.toSchPseudofunctor.obj ⟨op W⟩ := ⟨⟨𝟙 W⟩⟩
      ((stableMapCurveMark i₁ ((CoGrothendieck.map (Over.Hom.left x)).obj at(W,o))).1 ≫ (G.glue at(W,o)).left) ≫ (stableMapCurve Y k β).map ((CoGrothendieck.ι _ W).map cell(c.hom,W,o)) =
        (A.point at(W,val(ν,W,o))).1) : G.IsNode V ν := by
  exact G.isNode_of_arrows V A hA ν c _ (fun _ z => schemeStack_arrow_id z) h

/-- A section of the curve of a stable map is a section of the curve of an object over a slice. -/
theorem exists_slice_section [(degreeStableMapProperty Y k β).IsClosedUnderMapObj] {T : Scheme.{0}}
    (m : M(Y,k,β).X.toSchPseudofunctor.obj ⟨op T⟩)
    (n : T ⟶ (stableMapCurve Y k β).obj at(T,m)) (hn : n ≫ stableMapCurveBase at(T,m) = 𝟙 T) :
    ∃ (t : T ⟶ S₀) (ξ : (degreeStableMapProperty Y k β).fullsubcategory.obj ⟨op (Over.mk t)⟩)
      (s : T ⟶ ξ.obj.of.obj.curve.total), s ≫ ξ.obj.of.obj.curve.toBase = 𝟙 T ∧ HEq s n ∧
      m = (inclFibre (F := (degreeStableMapProperty Y k β).fullsubcategory) T t).obj ξ := by
  obtain ⟨t, ξ, rfl⟩ := presentationPoints_decomp (Y := Y) (n := k) (β := β) T m
  exact ⟨t, ξ, n, (congrArg (n ≫ ·) (Category.comp_id _)).symm.trans hn, HEq.rfl, rfl⟩

/-- At every object, the node of a gluing is the section that its map to the universal curve defines. -/
theorem OneNodeCutGluing.IsNode.exists_value_iso {G : OneNodeCutGluing Y i₁ i₂ e x y g}
    {hM : IsDeligneMumford M(Y,k,β).X} {V : StableMapMarkedCotangentPresentation Y k β hM}
    {ν : StackInGroupoids.Hom Q.X V.U} (h : G.IsNode V ν)
    (A : SectionStack (stableMapCurve Y k β) stableMapCurveBase stableMapCurve_isPullback
      (U := V.U.toSchPseudofunctor) V.π)
    [(degreeStableMapProperty Y k β).IsClosedUnderMapObj]
    (hA : ∀ (T : Scheme.{0}) (g : T ⟶ S₀) (ξ : (degreeStableMapProperty Y k β).fullsubcategory.obj ⟨op (Over.mk g)⟩)
      (s : T ⟶ ξ.obj.of.obj.curve.total) (hs : s ≫ ξ.obj.of.obj.curve.toBase = 𝟙 T)
      (z : V.U.toSchPseudofunctor.obj ⟨op T⟩),
      let m : M(Y,k,β).X.toSchPseudofunctor.obj ⟨op T⟩ :=
        (inclFibre (F := (degreeStableMapProperty Y k β).fullsubcategory) T g).obj ξ
      Nonempty ((ULiftHom.objUp.{1, 1} z : (V.U.toSchPseudofunctor.comp catULift.{1}).obj ⟨op T⟩) ≅
        (V.eU.app ⟨op T⟩).toFunctor.obj ((inclFibre (F := (tautologicalCurve Y k β).1) T g).obj
          (tautologicalCurvePoint Y k β (Over.mk g) (ULiftHom.objUp.{1, 1} ξ) s hs))) ↔
      ∃ θ : m ≅ val(V.π,T,z), (show T ⟶ (stableMapCurve Y k β).obj at(T,m) from s) ≫
        (stableMapCurve Y k β).map ((CoGrothendieck.ι _ T).map θ.hom) = (A.point at(T,z)).1)
    (T : Scheme.{0}) (z : Q.X.toSchPseudofunctor.obj ⟨op T⟩) :
    ∃ θ : val(g.left,T,z) ≅ val(V.π,T,val(ν,T,z)),
      node(G,T,z) ≫ (stableMapCurve Y k β).map ((CoGrothendieck.ι _ T).map θ.hom) =
        (A.point at(T,val(ν,T,z))).1 := by
  obtain ⟨t, ξ, s, hs, hs', e⟩ := exists_slice_section _ node(G,T,z) (G.node_base T z)
  have p := h.point (Over.mk t) z ξ e s hs
    (hs'.trans ((heq_of_eq (Category.assoc _ _ _)).trans (eqToHom_comp_heq _ _)))
  obtain ⟨θ, hθ⟩ := (hA T t ξ s hs _).1 p
  exact stableMapCurve_map_of_heq e.symm θ _ s hs'.symm hθ

end HodgeAtoms
