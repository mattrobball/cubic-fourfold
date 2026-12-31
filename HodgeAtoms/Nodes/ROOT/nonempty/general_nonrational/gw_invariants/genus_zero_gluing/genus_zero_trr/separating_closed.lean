module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.separating_ambient
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.cut
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.separating_cut_square
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.node_class.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.presentation_points
import HodgeAtoms.Nodes.«def».chow.bivariant_cap.proper_cancel
import HodgeAtoms.Nodes.«def».qrr_flow.grr.boundary_mono
import StacksFrontier.AlgebraicGeometry.Spaces.Groupoids.QuotientStackSquares.FunctorialityComparisonFullness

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
set_option quotPrecheck false
/-- The composite of two maps of stacks over the base. -/
local notation "cmp(" f "," g ";" X "," Z ")" =>
  ((show StackOver.toOver X ⟶ StackOver.toOver Z from f ≫ g) : StackOver.Hom X Z)
/-- Two maps of stacks are isomorphic. -/
local notation "Cell(" X "," Z ";" f "," g ")" => Nonempty (@Iso
  (StackInGroupoids.toSchPseudofunctor X ⟶ StackInGroupoids.toSchPseudofunctor Z)
  Pseudofunctor.StrongTrans.homCategory f g)
/-- The functor of a map of stacks on the objects over a scheme. -/
local notation "at(" f "," T ")" => Cat.Hom.toFunctor (Pseudofunctor.StrongTrans.app f ⟨op T⟩)

/-- Arrows between points of the universal curve are determined by the arrows of stable maps below them. -/
theorem Stack.StableMapMarkedCotangentPresentation.faithful_π {Y : SmoothProjectiveComplexVariety} {n : ℕ} {β : H₂(Y)}
    {hM : IsDeligneMumford M(Y,n,β).X} (U : StableMapMarkedCotangentPresentation Y n β hM) (T : Scheme.{0}) :
    at(U.π,T).Faithful := by
  obtain ⟨a, -, ha, hu, -⟩ := presentation_points U
  refine ⟨fun {x y b b'} h => ?_⟩
  have h₁ := ha ((Pseudofunctor.CoGrothendieck.ι U.U.toSchPseudofunctor T).map b)
  rw [Stacks.CategoryTheory.Pseudofunctor.CoGrothendieck.map_ι U.π T b] at h₁
  obtain ⟨_, _, un⟩ := hu T x y _ (h₁.trans (Category.id_comp _))
  exact (un b rfl).trans (un b' h.symm).symm

variable {Y : SmoothProjectiveComplexVariety} {β δ₁ δ₂ : H₂(Y)} {s : ℕ}
  {e : ∀ I : Finset (Fin s), OneNodeMarks (Fin.last (I.card + 1)) (0 : Fin (Iᶜ.card + 3)) ≃ Fin (s + 3)}
  {hM : IsSeparatedDMFiniteType M(Y,(s + 3),β)} (A : TrrSeparatingAmbient Y β s e hM)

/-- The node of the glued curves, as a point of a stack over the universal curve, lies over the glued stable map. -/
theorem TrrSeparatingAmbient.nonempty_iso_push {n₁ n₂ : ℕ} {i₁ : Fin n₁} {i₂ : Fin n₂}
    {e' : OneNodeMarks i₁ i₂ ≃ Fin (s + 3)} {Q W : StackOver S₀} {x : StackOver.Hom Q M(Y,n₁,δ₁)}
    {y : StackOver.Hom Q M(Y,n₂,δ₂)} {g : StackOver.Hom Q M(Y,(s + 3),β)} {G : OneNodeCutGluing Y i₁ i₂ e' x y g}
    {u : StackOver.Hom Q W} {f : StackOver.Hom W ⟨A.pres.U, A.pres.π.vcomp M(Y,(s + 3),β).toBase⟩}
    (h : G.IsNode A.pres (u.left.vcomp f.left)) :
    Cell(Q.X,M(Y,(s + 3),β).X;u.left.vcomp cmp(f,A.π;W,M(Y,(s + 3),β)).left,g.left) := by
  obtain ⟨θ⟩ := h.nonempty_iso
  exact ⟨(Bicategory.associator (B := SchPseudofunctor.{0}) u.left f.left A.π.left).symm ≪≫
    Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) (u.left.vcomp f.left) (eqToIso A.π_eq) ≪≫ θ⟩

/-- **A cut stack is closed in the separating nodes.** A map from a cut stack to a stack `W` over the universal
curve, given by the node of the glued curves, is a closed immersion if arrows of `W` are determined by their images. -/
theorem TrrSeparatingAmbient.isClosedImmersion_of_isNode {n₁ n₂ : ℕ} {i₁ : Fin n₁} {i₂ : Fin n₂}
    {e' : OneNodeMarks i₁ i₂ ≃ Fin (s + 3)} (C : OneNodeCut Y δ₁ δ₂ β i₁ i₂ e') (hδ : δ₁ + δ₂ = β)
    (h₁ : 2 ≤ n₁) (h₂ : 2 ≤ n₂) {W : StackOver S₀} (hW : IsSeparatedDMFiniteType W)
    (f : StackOver.Hom W ⟨A.pres.U, A.pres.π.vcomp M(Y,(s + 3),β).toBase⟩)
    (hf : ∀ T : Scheme.{0}, at(f.left,T).Faithful) (u : StackOver.Hom (StackOver.twoFibreProduct C.test C.ι) W)
    (h : C.glue.IsNode A.pres (u.left.vcomp f.left)) : HodgeAtoms.Stack.IsClosedImmersion u.left := by
  have hQ := twoFibreProduct_dmFiniteType C.matching_dm C.values_dm C.product_dm C.ι C.test
  let q : StackOver.Hom W M(Y,(s + 3),β) := cmp(f,A.π;W,M(Y,(s + 3),β))
  have cell := A.nonempty_iso_push h
  have hu := isProper_of_comp hQ hW hM u q C.p cell C.proper
  obtain ⟨c⟩ := cell
  have key (T : Scheme.{0}) : at(u.left,T).Full ∧ at(u.left,T).Faithful := by
    obtain ⟨_, _⟩ := C.fullyFaithful_p hδ h₁ h₂ T
    have hπ : at(A.π.left,T).Faithful := by
      rw [A.π_eq]
      exact A.pres.faithful_π T
    have := hf T
    have hq : at(q.left,T).Faithful :=
      inferInstanceAs (at(f.left,T) ⋙ at(A.π.left,T)).Faithful
    let i : at(u.left,T) ⋙ at(q.left,T) ≅ at(C.p.left,T) :=
      Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp c ⟨op T⟩)
    exact ⟨Functor.Full.of_comp_faithful_iso i, Functor.Faithful.of_comp_iso i⟩
  exact isClosedImmersion_of_proper_fullyFaithful hW hQ u hu (fun T => (key T).1) fun T => (key T).2

end HodgeAtoms
