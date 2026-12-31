module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.node_class
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.node_class.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.matching_open
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.separating_cuts_class

public section
open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms
open Stack
set_option backward.isDefEq.respectTransparency false

local notation "S₀" => Spec (CommRingCat.of ℂ)
local notation "H₂(" Y ")" =>
  AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint (SmoothProjectiveComplexVariety.over Y))
local notation "M(" Y "," n "," β ")" => stableMapDMRealization Y n β
local notation "Fam(" Y "," n ")" =>
  Pseudofunctor.CoGrothendieck (markedMapSlicePseudofunctor (SmoothProjectiveComplexVariety.structureMap Y) n)
local notation "fam(" f "," Y "," n "," β ")" =>
  Pseudofunctor.CoGrothendieck.map (Over.Hom.left f) ⋙ stableMapFamily Y n β
set_option quotPrecheck false
/-- The functor of a map of stacks on the objects over a scheme. -/
local notation "at(" f "," T ")" => Cat.Hom.toFunctor (Pseudofunctor.StrongTrans.app f ⟨op T⟩)

/-- Maps of curves that commute with the arrows of a stack commute with the arrows of any stack over it. -/
theorem curveMap_comm_pull {Y : SmoothProjectiveComplexVariety} {n m : ℕ}
    {F G H H' : LocallyDiscrete Scheme.{0}ᵒᵖ ⥤ᵖ Cat.{0, 1}} (σ : F ⟶ G) (α : G ⟶ H) (α' : G ⟶ H')
    (Φ : Pseudofunctor.CoGrothendieck H ⥤ Fam(Y,n)) (Φ' : Pseudofunctor.CoGrothendieck H' ⥤ Fam(Y,m))
    (L : ∀ z, ((Pseudofunctor.CoGrothendieck.map α ⋙ Φ).obj z).fiber.of.obj.curve.total ⟶
      ((Pseudofunctor.CoGrothendieck.map α' ⋙ Φ').obj z).fiber.of.obj.curve.total)
    (h : ∀ {z w} (f : z ⟶ w), L z ≫ markedMapCurveMap ((Pseudofunctor.CoGrothendieck.map α' ⋙ Φ').map f) =
      markedMapCurveMap ((Pseudofunctor.CoGrothendieck.map α ⋙ Φ).map f) ≫ L w)
    {z w : Pseudofunctor.CoGrothendieck F} (f : z ⟶ w) :
    L ((Pseudofunctor.CoGrothendieck.map σ).obj z) ≫
        markedMapCurveMap ((Pseudofunctor.CoGrothendieck.map (σ ≫ α') ⋙ Φ').map f) =
      markedMapCurveMap ((Pseudofunctor.CoGrothendieck.map (σ ≫ α) ⋙ Φ).map f) ≫
        L ((Pseudofunctor.CoGrothendieck.map σ).obj w) := by
  have h₁ : (Pseudofunctor.CoGrothendieck.map (σ ≫ α') ⋙ Φ').map f =
      (Pseudofunctor.CoGrothendieck.map α' ⋙ Φ').map ((Pseudofunctor.CoGrothendieck.map σ).map f) :=
    congrArg Φ'.map (coGrothendieck_map_comp_map σ α' f)
  have h₂ : (Pseudofunctor.CoGrothendieck.map (σ ≫ α) ⋙ Φ).map f =
      (Pseudofunctor.CoGrothendieck.map α ⋙ Φ).map ((Pseudofunctor.CoGrothendieck.map σ).map f) :=
    congrArg Φ.map (coGrothendieck_map_comp_map σ α f)
  exact (congrArg (fun t => L ((Pseudofunctor.CoGrothendieck.map σ).obj z) ≫ markedMapCurveMap t) h₁).trans
    ((h ((Pseudofunctor.CoGrothendieck.map σ).map f)).trans
      (congrArg (fun t => markedMapCurveMap t ≫ L ((Pseudofunctor.CoGrothendieck.map σ).obj w)) h₂.symm))

variable {Y : SmoothProjectiveComplexVariety} {β₁ β₂ β : H₂(Y)} {n₁ n₂ k : ℕ}
  {i₁ : Fin n₁} {i₂ : Fin n₂} {e : OneNodeMarks i₁ i₂ ≃ Fin k} {P Q : StackOver S₀}
  {x : StackOver.Hom Q M(Y,n₁,β₁)} {y : StackOver.Hom Q M(Y,n₂,β₂)} {g : StackOver.Hom Q M(Y,k,β)}

/-- The maps of the first pieces of a gluing, pulled back along a map of stacks, commute with all arrows. -/
theorem OneNodeCutGluing.left_comm_pull (G : OneNodeCutGluing Y i₁ i₂ e x y g) (s : StackOver.Hom P Q)
    {x' : StackOver.Hom P M(Y,n₁,β₁)} {g' : StackOver.Hom P M(Y,k,β)} (hx : x'.left = s.left ≫ x.left)
    (hg : g'.left = s.left ≫ g.left)
    (L : ∀ z, (fam(x',Y,n₁,β₁).obj z).fiber.of.obj.curve.total ⟶ (fam(g',Y,k,β).obj z).fiber.of.obj.curve.total)
    (hL : ∀ z, HEq (L z) (G.glue ((Pseudofunctor.CoGrothendieck.map s.left).obj z)).left)
    {z w : P.X.toSchPseudofunctor.CoGrothendieck} (f : z ⟶ w) :
    L z ≫ markedMapCurveMap (fam(g',Y,k,β).map f) = markedMapCurveMap (fam(x',Y,n₁,β₁).map f) ≫ L w := by
  obtain ⟨xl, xr, xw⟩ := x'
  obtain ⟨gl, gr, gw⟩ := g'
  obtain rfl : xl = s.left ≫ x.left := hx
  obtain rfl : gl = s.left ≫ g.left := hg
  obtain rfl : L = fun z => (G.glue ((Pseudofunctor.CoGrothendieck.map s.left).obj z)).left :=
    funext fun z => eq_of_heq (hL z)
  exact curveMap_comm_pull s.left x.left g.left (stableMapFamily Y n₁ β₁) (stableMapFamily Y k β)
    (fun z => (G.glue z).left) G.left_comm f

/-- The maps of the second pieces of a gluing, pulled back along a map of stacks, commute with all arrows. -/
theorem OneNodeCutGluing.right_comm_pull (G : OneNodeCutGluing Y i₁ i₂ e x y g) (s : StackOver.Hom P Q)
    {y' : StackOver.Hom P M(Y,n₂,β₂)} {g' : StackOver.Hom P M(Y,k,β)} (hy : y'.left = s.left ≫ y.left)
    (hg : g'.left = s.left ≫ g.left)
    (L : ∀ z, (fam(y',Y,n₂,β₂).obj z).fiber.of.obj.curve.total ⟶ (fam(g',Y,k,β).obj z).fiber.of.obj.curve.total)
    (hL : ∀ z, HEq (L z) (G.glue ((Pseudofunctor.CoGrothendieck.map s.left).obj z)).right)
    {z w : P.X.toSchPseudofunctor.CoGrothendieck} (f : z ⟶ w) :
    L z ≫ markedMapCurveMap (fam(g',Y,k,β).map f) = markedMapCurveMap (fam(y',Y,n₂,β₂).map f) ≫ L w := by
  obtain ⟨yl, yr, yw⟩ := y'
  obtain ⟨gl, gr, gw⟩ := g'
  obtain rfl : yl = s.left ≫ y.left := hy
  obtain rfl : gl = s.left ≫ g.left := hg
  obtain rfl : L = fun z => (G.glue ((Pseudofunctor.CoGrothendieck.map s.left).obj z)).right :=
    funext fun z => eq_of_heq (hL z)
  exact curveMap_comm_pull s.left y.left g.left (stableMapFamily Y n₂ β₂) (stableMapFamily Y k β)
    (fun z => (G.glue z).right) G.right_comm f

/-- **Gluings pull back.** A gluing of stable maps over `Q` pulls back along a map to `Q`, with the same maps of
curves. -/
theorem OneNodeCutGluing.exists_pull (G : OneNodeCutGluing Y i₁ i₂ e x y g) (s : StackOver.Hom P Q)
    (x' : StackOver.Hom P M(Y,n₁,β₁)) (y' : StackOver.Hom P M(Y,n₂,β₂)) (g' : StackOver.Hom P M(Y,k,β))
    (hx : x'.left = s.left ≫ x.left) (hy : y'.left = s.left ≫ y.left) (hg : g'.left = s.left ≫ g.left) :
    ∃ G' : OneNodeCutGluing Y i₁ i₂ e x' y' g', ∀ z,
      HEq (G'.glue z).left (G.glue ((Pseudofunctor.CoGrothendieck.map s.left).obj z)).left := by
  have h : ∃ G' : ∀ z, OneNodeGlued i₁ i₂ e (fam(x',Y,n₁,β₁).obj z) (fam(y',Y,n₂,β₂).obj z) (fam(g',Y,k,β).obj z),
      ∀ z, ((∃ h, (G' z).baseLeft.hom.left = eqToHom h) ∧ ∃ h, (G' z).baseRight.hom.left = eqToHom h) ∧
        HEq (G' z).left (G.glue ((Pseudofunctor.CoGrothendieck.map s.left).obj z)).left ∧
        HEq (G' z).right (G.glue ((Pseudofunctor.CoGrothendieck.map s.left).obj z)).right := by
    obtain ⟨xl, xr, xw⟩ := x'
    obtain ⟨yl, yr, yw⟩ := y'
    obtain ⟨gl, gr, gw⟩ := g'
    obtain rfl : xl = s.left ≫ x.left := hx
    obtain rfl : yl = s.left ≫ y.left := hy
    obtain rfl : gl = s.left ≫ g.left := hg
    let t := Pseudofunctor.CoGrothendieck.map s.left
    exact ⟨fun z => G.glue (t.obj z), fun z => ⟨⟨G.baseLeft (t.obj z), G.baseRight (t.obj z)⟩, HEq.rfl, HEq.rfl⟩⟩
  obtain ⟨G', h⟩ := h
  exact ⟨⟨G', fun z => (h z).1.1, fun z => (h z).1.2,
    fun f => G.left_comm_pull s hx hg (fun z => (G' z).left) (fun z => (h z).2.1) f,
    fun f => G.right_comm_pull s hy hg (fun z => (G' z).right) (fun z => (h z).2.2) f⟩, fun z => (h z).2.1⟩

/-- **The node of a gluing pulls back.** If a gluing over `P` has the maps of curves of a gluing over `Q`, then its
node is the pull-back of the node over `Q`. -/
theorem OneNodeCutGluing.IsNode.pull {G : OneNodeCutGluing Y i₁ i₂ e x y g} {s : StackOver.Hom P Q}
    {x' : StackOver.Hom P M(Y,n₁,β₁)} {y' : StackOver.Hom P M(Y,n₂,β₂)} {g' : StackOver.Hom P M(Y,k,β)}
    (hx : x'.left = s.left ≫ x.left) (hg : g'.left = s.left ≫ g.left)
    (G' : OneNodeCutGluing Y i₁ i₂ e x' y' g')
    (hG : ∀ z, HEq (G'.glue z).left (G.glue ((Pseudofunctor.CoGrothendieck.map s.left).obj z)).left)
    {hM : IsDeligneMumford M(Y,k,β).X} {U : StableMapMarkedCotangentPresentation Y k β hM}
    {ν : StackInGroupoids.Hom Q.X U.U} (h : G.IsNode U ν) : G'.IsNode U (s.left.vcomp ν) := by
  obtain ⟨xl, xr, xw⟩ := x'
  obtain ⟨gl, gr, gw⟩ := g'
  obtain rfl : xl = s.left ≫ x.left := hx
  obtain rfl : gl = s.left ≫ g.left := hg
  obtain ⟨c⟩ := h.nonempty_iso
  refine G'.isNode_of_point U _ ⟨Bicategory.associator (B := SchPseudofunctor.{0}) s.left ν U.π ≪≫
      Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) s.left c⟩ fun T z ξ hm r hr hrs => ?_
  rw [eq_of_heq (hG ⟨T.left, z⟩)] at hrs
  exact h.point T (at(s.left,T.left).obj z) ξ hm r hr hrs

/-- A map isomorphic to the node of a gluing is the node of that gluing. -/
theorem OneNodeCutGluing.IsNode.of_iso {G : OneNodeCutGluing Y i₁ i₂ e x y g}
    {hM : IsDeligneMumford M(Y,k,β).X} {U : StableMapMarkedCotangentPresentation Y k β hM}
    {ν' : StackInGroupoids.Hom Q.X U.U} (h : G.IsNode U ν') (ν : StackInGroupoids.Hom Q.X U.U)
    (c : Nonempty (@Iso (Q.X.toSchPseudofunctor ⟶ U.U.toSchPseudofunctor)
      Pseudofunctor.StrongTrans.homCategory ν ν')) : G.IsNode U ν := by
  obtain ⟨c⟩ := c
  obtain ⟨c'⟩ := h.nonempty_iso
  refine G.isNode_of_point U ν ⟨Bicategory.whiskerRightIso (B := SchPseudofunctor.{0}) c U.π ≪≫ c'⟩
    fun T z ξ hm r hr hrs => ?_
  let F := (U.U.toSchPseudofunctor.comp catULift.{1}).obj ⟨op T.left⟩
  obtain ⟨a⟩ := (nonempty_iso_uliftHom_iff F).1 (h.point T z ξ hm r hr hrs)
  obtain ⟨b⟩ := nonempty_iso_objUp
    ⟨(Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp c ⟨op T.left⟩)).app z⟩
  exact (nonempty_iso_uliftHom_iff F).2 ⟨b ≪≫ a⟩

end HodgeAtoms
