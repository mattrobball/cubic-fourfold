module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.stack_closed_immersion
public import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square
public import HodgeAtoms.Nodes.«def».chow.principal_cartier_chow_intersection
public import HodgeAtoms.Nodes.«def».stack_layer.users.vector_bundle_homotopy.two_fibre_product_snd_over
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change_public.twoFibreProductFst
public import Mathlib.Basic.Complex.Basic
import HodgeAtoms.Nodes.«def».chow.refined_gysin_flat_helpers.bundle_comparison
import HodgeAtoms.Nodes.«def».chow.refined_gysin_geometry_exists.closed_immersion_twoFibreProductFst
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_restriction_bijective.rank_one.open_lift
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_restriction_bijective.rank_one.quotient_points
import HodgeAtoms.Nodes.«def».stack_layer.strong_trans_lift_of_fully_faithful
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.base_change_comparison_closed_immersion.closed_immersion_fibrewise_fully_faithful
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.divisor_transfer.squares
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.separating_gysin
import TauCeti.CategoryTheory.Sites.Descent.RelativeGerbe

public section
open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack
set_option backward.isDefEq.respectTransparency false

local notation "S₀" => Spec (CommRingCat.of ℂ)
set_option quotPrecheck false
local notation "at(" f "," T ")" => Cat.Hom.toFunctor (Pseudofunctor.StrongTrans.app f ⟨op T⟩)
local notation "res(" X "," f ")" => Cat.Hom.toFunctor
  ((StackInGroupoids.toSchPseudofunctor X).map (Quiver.Hom.toLoc (Quiver.Hom.op f)))
local notation "Cell(" A "," B ";" f "," g ")" => Nonempty (@Iso
  (StackInGroupoids.toSchPseudofunctor A ⟶ StackInGroupoids.toSchPseudofunctor B)
  Pseudofunctor.StrongTrans.homCategory f g)

/-- An object of a stack that lies in a closed substack locally for the fppf topology lies in it. -/
theorem exists_obj_of_fppf_local {N S : StackInGroupoids.{0}} (i : StackInGroupoids.Hom N S)
    (hi : IsClosedImmersion i) {T : Scheme.{0}} (z : S.toSchPseudofunctor.obj ⟨op T⟩)
    (σ : Sieve T) (hσ : σ ∈ Scheme.fppfTopology T)
    (h : ∀ (W : Scheme.{0}) (f : W ⟶ T), σ f → ∃ ν : N.toSchPseudofunctor.obj ⟨op W⟩,
      Nonempty (at(i,W).obj ν ≅ res(S,f).obj z)) :
    ∃ ν : N.toSchPseudofunctor.obj ⟨op T⟩, Nonempty (at(i,T).obj ν ≅ z) := by
  have hff : ∀ U : Scheme.{0}, at(i,U).FullyFaithful := fun U =>
    have := (isClosedImmersion_fibrewise_fullyFaithful i hi U).1
    have := (isClosedImmersion_fibrewise_fullyFaithful i hi U).2
    Functor.FullyFaithful.ofFullyFaithful _
  have : N.toSchPseudofunctor.IsStack Scheme.fppfTopology := N.isStack
  have : S.toSchPseudofunctor.IsStack Scheme.fppfTopology := S.isStack
  have : S.toSchPseudofunctor.IsPrestack Scheme.fppfTopology := Pseudofunctor.IsStack.toIsPrestack
  have := (N.toSchPseudofunctor.isStackFor' σ hσ).essSurj
  exact Pseudofunctor.StrongTrans.mem_essImage_of_toDescentData i _ hff
    (S.toSchPseudofunctor.isPrestackFor' σ hσ).fullyFaithful z fun k => h _ _ k.property

/-- **A centre that comes from the base is a union of fibres.** Let `n : S ×_B B' ⟶ N` lie over `S` and be
locally essentially surjective. If two objects of `S` have isomorphic images in `B` and one of them lies in
the closed substack `N`, so does the other. -/
theorem exists_obj_of_iso_base {S B B' N : StackInGroupoids.{0}} (h : StackInGroupoids.Hom S B)
    (j : StackInGroupoids.Hom B' B) (i : StackInGroupoids.Hom N S) (hi : IsClosedImmersion i)
    (n : StackInGroupoids.Hom (twoFibreProductStack h j) N)
    (hn : Cell(twoFibreProductStack h j, S; n.vcomp i, TauCeti.Stack.twoFiberProduct.fst.{1, 0} h j))
    (cov : ∀ (T : Scheme.{0}) (ν : N.toSchPseudofunctor.obj ⟨op T⟩), ∃ σ ∈ Scheme.fppfTopology T,
      ∀ (W : Scheme.{0}) (f : W ⟶ T), σ f →
        ∃ y : (twoFibreProductStack h j).toSchPseudofunctor.obj ⟨op W⟩, Nonempty (at(n,W).obj y ≅ res(N,f).obj ν))
    {T : Scheme.{0}} (s₁ s₂ : S.toSchPseudofunctor.obj ⟨op T⟩) (e : at(h,T).obj s₁ ≅ at(h,T).obj s₂)
    (ν : N.toSchPseudofunctor.obj ⟨op T⟩) (hν : Nonempty (at(i,T).obj ν ≅ s₁)) :
    ∃ ν' : N.toSchPseudofunctor.obj ⟨op T⟩, Nonempty (at(i,T).obj ν' ≅ s₂) := by
  obtain ⟨σ, hσ, hl⟩ := cov T ν
  obtain ⟨eν⟩ := hν
  refine exists_obj_of_fppf_local i hi s₂ σ hσ fun W f hf => ?_
  obtain ⟨y, ⟨ey⟩⟩ := hl W f hf
  obtain ⟨e₁⟩ := nonempty_iso_at hn W y
  let y' : CategoricalPullback at(h,W) at(j,W) := y
  let a : y'.fst ≅ res(S,f).obj s₁ := e₁.symm ≪≫ at(i,W).mapIso ey ≪≫
    (Cat.Hom.toNatIso (i.naturality f.op.toLoc)).app ν ≪≫ res(S,f).mapIso eν
  let c : at(h,W).obj (res(S,f).obj s₂) ≅ at(j,W).obj y'.snd :=
    (Cat.Hom.toNatIso (h.naturality f.op.toLoc)).app s₂ ≪≫ res(B,f).mapIso e.symm ≪≫
      ((Cat.Hom.toNatIso (h.naturality f.op.toLoc)).app s₁).symm ≪≫ at(h,W).mapIso a.symm ≪≫ y'.iso
  let w : CategoricalPullback at(h,W) at(j,W) := ⟨res(S,f).obj s₂, y'.snd, c⟩
  obtain ⟨e₂⟩ := nonempty_iso_at hn W w
  exact ⟨at(n,W).obj w, ⟨e₂⟩⟩

/-- **The common centre.** With `N` as above, the inverse images of `N` under the two projections of
`S ×_B S` agree: the first one is also the base change of `N` along the second projection. -/
theorem exists_isTwoCartesian_common_centre {S B B' N : StackOver S₀} (h : StackOver.Hom S B)
    (j : StackOver.Hom B' B) (i : StackOver.Hom N S) (hi : IsClosedImmersion i.left)
    (n : StackInGroupoids.Hom (twoFibreProductStack h.left j.left) N.X)
    (hn : Cell(twoFibreProductStack h.left j.left, S.X; n.vcomp i.left,
      TauCeti.Stack.twoFiberProduct.fst.{1, 0} h.left j.left))
    (cov : ∀ (T : Scheme.{0}) (ν : N.X.toSchPseudofunctor.obj ⟨op T⟩), ∃ σ ∈ Scheme.fppfTopology T,
      ∀ (W : Scheme.{0}) (f : W ⟶ T), σ f →
        ∃ y : (twoFibreProductStack h.left j.left).toSchPseudofunctor.obj ⟨op W⟩,
          Nonempty (at(n,W).obj y ≅ res(N.X,f).obj ν)) :
    ∃ v' : StackOver.Hom (StackOver.twoFibreProduct (StackOver.twoFibreProductFst h h) i) N,
      IsTwoCartesian v'.left (StackOver.twoFibreProductFst (StackOver.twoFibreProductFst h h) i).left
        i.left (StackOver.twoFibreProductSnd h h).left := by
  let v₁ := StackOver.twoFibreProductFst h h
  let v₂ := StackOver.twoFibreProductSnd h h
  let k := StackOver.twoFibreProductFst v₁ i
  have hff := isClosedImmersion_fibrewise_fullyFaithful i.left hi
  have hc := nonempty_iso_of_isTwoCartesian (twoFibreProduct_cartesian v₁ i)
  have hb := nonempty_iso_of_isTwoCartesian (twoFibreProduct_cartesian h h)
  obtain ⟨a, ha⟩ := exists_strongTrans_lift_of_fullyFaithful (k.left.vcomp v₂.left) i.left
    (fun X => by
      obtain ⟨⟨T⟩⟩ := X
      have := (hff T).1
      have := (hff T).2
      exact Functor.FullyFaithful.ofFullyFaithful _)
    (fun X x => by
      obtain ⟨⟨T⟩⟩ := X
      obtain ⟨e₁⟩ := nonempty_iso_at hc T x
      obtain ⟨e₂⟩ := nonempty_iso_at hb T (at(k.left,T).obj x)
      exact exists_obj_of_iso_base h.left j.left i.left hi n hn cov _ _ e₂ _ ⟨e₁.symm⟩)
  obtain ⟨v', rfl⟩ := exists_over_hom i k v₂ a ha
  refine ⟨v', isTwoCartesian_of_fullyFaithful_sides _ _ _ _ ha
    (isClosedImmersion_fibrewise_fullyFaithful _ (isClosedImmersion_twoFibreProductFst i v₁ hi)) hff
    fun T b y e => ?_⟩
  obtain ⟨e₂⟩ := nonempty_iso_at hb T y
  obtain ⟨ν, ⟨eν⟩⟩ := exists_obj_of_iso_base h.left j.left i.left hi n hn cov _ _ e₂.symm b e
  obtain ⟨x, hx, -⟩ := (twoFibreProduct_cartesian v₁ i).exists_obj_of_iso y ν eν.symm
  exact ⟨x, hx⟩

end HodgeAtoms.Stack
