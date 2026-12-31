module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.principal_cartier_chow_intersection
public import HodgeAtoms.Nodes.«def».chow.stack_closed_immersion
public import HodgeAtoms.Nodes.«def».stack_layer.representable_with
public import HodgeAtoms.Nodes.«def».stack_layer.holds_via_some_etale_presentation
public import HodgeAtoms.Nodes.«def».stack_layer.stack_points_map
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.closed_substack_inclusion_over
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.two_fibre_product_stack
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.closed_substack_open_complement
public import HodgeAtoms.Nodes.«def».stack_layer.users.vector_bundle_homotopy.two_fibre_product_snd_over
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change_public.twoFibreProductFst
public import Mathlib.Basic.Complex.Basic
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.fibre_product_lift_etale
import HodgeAtoms.Nodes.«def».chow.bivariant_cap.cells
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_restriction_bijective.rank_one.open_lift
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_restriction_bijective.rank_one.quotient_points
import HodgeAtoms.Nodes.«def».chow.is_two_cartesian_swap
import HodgeAtoms.Nodes.«def».chow.refined_gysin_flat_helpers.bundle_comparison
import HodgeAtoms.Nodes.«def».chow.refined_gysin_geometry_exists.closed_immersion_twoFibreProductFst
import HodgeAtoms.Nodes.«def».chow.transverse_gysin.centre_map
import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.is_representable_with_fst
import HodgeAtoms.Nodes.«def».chow.virtual_localization.fixed_point_free.stratum_lifts
import HodgeAtoms.Nodes.«def».stack_layer.proper_dm_stack_betti_cycle_class.image_reference.points_map
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.base_change_comparison_closed_immersion.closed_immersion_fibrewise_fully_faithful
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.representable_etale_cancellation
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.divisor_transfer.squares
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.separating_gysin
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.is_representable_with_of_iso

public section
open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack
set_option backward.isDefEq.respectTransparency false

local notation "S₀" => Spec (CommRingCat.of ℂ)
set_option quotPrecheck false
local notation "at(" f "," T ")" => Cat.Hom.toFunctor (Pseudofunctor.StrongTrans.app f ⟨op T⟩)
local notation "res(" X "," f ")" => Cat.Hom.toFunctor
  ((StackInGroupoids.toSchPseudofunctor X).map (Quiver.Hom.toLoc (Quiver.Hom.op f)))
local notation "Iso(" A "," B ";" f "," g ")" => @Iso
  (StackInGroupoids.toSchPseudofunctor A ⟶ StackInGroupoids.toSchPseudofunctor B)
  Pseudofunctor.StrongTrans.homCategory f g
/-- The composite of two maps over the base. -/
local notation "cmp(" f "," g ";" A "," B "," C ")" =>
  (@CategoryStruct.comp _ _ (StackOver.toOver A) (StackOver.toOver B) (StackOver.toOver C) f g :
    StackOver.Hom A C)
/-- The identity of `S` as a map over the base. -/
local notation "one(" S ")" => (𝟙 (StackOver.toOver S) : StackOver.Hom S S)

/-- The fibre square of a map restricted along `o : U ⟶ S` is Deligne–Mumford when `S ×_B S` is. -/
theorem isSeparatedDM_restricted_square {B S U : StackOver S₀} (hS : IsSeparatedDMFiniteType S)
    (hU : IsSeparatedDMFiniteType U) (h : StackOver.Hom S B) (o : StackOver.Hom U S)
    (hY : IsSeparatedDMFiniteType (StackOver.twoFibreProduct h h)) :
    IsSeparatedDMFiniteType (StackOver.twoFibreProduct cmp(o,h;U,S,B) cmp(o,h;U,S,B)) := by
  let k := cmp(o,h;U,S,B)
  obtain ⟨c₁, hc₁, -⟩ := exists_testMap (twoFibreProduct_cartesian h h) (twoFibreProduct_cartesian h k) o
    ⟨Iso.refl _⟩
  have h₁ : IsSeparatedDMFiniteType (StackOver.twoFibreProduct h k) := isSeparatedDM_of_cartesian hY hU hS hc₁
  obtain ⟨c₂, hc₂, -⟩ := exists_testMap (isTwoCartesian_swap (twoFibreProduct_cartesian h k))
    (twoFibreProduct_cartesian k k) o ⟨Iso.refl _⟩
  exact isSeparatedDM_of_cartesian h₁ hU hS hc₂

/-- **The covered part of the centre.** Restrict `h : S ⟶ B` along `o : U ⟶ S`, and the centre `N` to `U`.
If the objects of `N` that lie in `U` come locally from `S ×_B B'`, then `U ×_B B'` is étale over the
restricted centre and covers it. -/
theorem exists_covering_restricted_centre {B S N B' U : StackOver S₀} (h : StackOver.Hom S B)
    (i : StackOver.Hom N S) (hi : IsClosedImmersion i.left) (j : StackOver.Hom B' B)
    (n : StackInGroupoids.Hom (twoFibreProductStack h.left j.left) N.X)
    (hnE : IsRepresentableWith (HoldsViaSome @Etale) n)
    (hn : Nonempty (Iso(twoFibreProductStack h.left j.left, S.X; n.vcomp i.left,
      TauCeti.Stack.twoFiberProduct.fst.{1, 0} h.left j.left))) (o : StackOver.Hom U S)
    (cov : ∀ (T : Scheme.{0}) (ν : N.X.toSchPseudofunctor.obj ⟨op T⟩),
      (∃ s : U.X.toSchPseudofunctor.obj ⟨op T⟩, Nonempty (at(o.left,T).obj s ≅ at(i.left,T).obj ν)) →
      ∃ σ ∈ Scheme.fppfTopology T, ∀ (W : Scheme.{0}) (f : W ⟶ T), σ f →
        ∃ y : (twoFibreProductStack h.left j.left).toSchPseudofunctor.obj ⟨op W⟩,
          Nonempty (at(n,W).obj y ≅ res(N.X,f).obj ν)) :
    ∃ m : StackInGroupoids.Hom (twoFibreProductStack cmp(o,h;U,S,B).left j.left)
        (StackOver.twoFibreProduct o i).X,
      IsRepresentableWith (HoldsViaSome @Etale) m ∧
      Nonempty (Iso(twoFibreProductStack cmp(o,h;U,S,B).left j.left, U.X;
        m.vcomp (StackOver.twoFibreProductFst o i).left,
        TauCeti.Stack.twoFiberProduct.fst.{1, 0} cmp(o,h;U,S,B).left j.left)) ∧
      ∀ (T : Scheme.{0}) (ν : (StackOver.twoFibreProduct o i).X.toSchPseudofunctor.obj ⟨op T⟩),
        ∃ σ ∈ Scheme.fppfTopology T, ∀ (W : Scheme.{0}) (f : W ⟶ T), σ f →
          ∃ y : (twoFibreProductStack cmp(o,h;U,S,B).left j.left).toSchPseudofunctor.obj ⟨op W⟩,
            Nonempty (at(m,W).obj y ≅ res((StackOver.twoFibreProduct o i).X,f).obj ν) := by
  let k := cmp(o,h;U,S,B)
  let M := StackOver.twoFibreProduct k j
  let z := StackOver.twoFibreProductFst o i
  let zn := StackOver.twoFibreProductSnd o i
  have hz : IsClosedImmersion z.left := isClosedImmersion_twoFibreProductFst i o hi
  obtain ⟨m, ⟨em⟩, mE⟩ := exists_etale_centre_map (Q := M) k o h ⟨Iso.refl _⟩ i hi j n hnE hn
    (StackOver.twoFibreProductFst k j) ⟨𝟙 M.X.toSchPseudofunctor, isRepresentableEtale_of_isFiberwiseEquiv (X := M.X) (Y := M.X) _
      (StackInGroupoids.Hom.isFiberwiseEquiv_id M.X), 
      ⟨Bicategory.leftUnitor (B := SchPseudofunctor.{0}) (StackOver.twoFibreProductFst k j).left⟩⟩
  refine ⟨m.left, mE, ⟨em⟩, fun T ν => ?_⟩
  obtain ⟨eν⟩ := nonempty_iso_at (nonempty_iso_of_isTwoCartesian (twoFibreProduct_cartesian o i)) T ν
  obtain ⟨σ, hσ, hl⟩ := cov T (at(zn.left,T).obj ν) ⟨at(z.left,T).obj ν, ⟨eν⟩⟩
  refine ⟨σ, hσ, fun W f hf => ?_⟩
  obtain ⟨y, ⟨ey⟩⟩ := hl W f hf
  obtain ⟨e₁⟩ := nonempty_iso_at hn W y
  let y' : CategoricalPullback at(h.left,W) at(j.left,W) := y
  let s := res(U.X,f).obj (at(z.left,T).obj ν)
  have a : at(o.left,W).obj s ≅ y'.fst :=
    (Cat.Hom.toNatIso (o.left.naturality f.op.toLoc)).app (at(z.left,T).obj ν) ≪≫ res(S.X,f).mapIso eν ≪≫
      ((Cat.Hom.toNatIso (i.left.naturality f.op.toLoc)).app (at(zn.left,T).obj ν)).symm ≪≫
      at(i.left,W).mapIso ey.symm ≪≫ e₁
  let w : CategoricalPullback at(k.left,W) at(j.left,W) :=
    ⟨s, y'.snd, at(h.left,W).mapIso a ≪≫ y'.iso⟩
  obtain ⟨e₂⟩ := nonempty_iso_at ⟨em⟩ W w
  have := (isClosedImmersion_fibrewise_fullyFaithful z.left hz W).1
  have := (isClosedImmersion_fibrewise_fullyFaithful z.left hz W).2
  exact ⟨w, ⟨at(z.left,W).preimageIso
    (e₂ ≪≫ ((Cat.Hom.toNatIso (z.left.naturality f.op.toLoc)).app ν).symm)⟩⟩

/-- A map to `S` that lies over `B' ⟶ B` factors through the complement of a closed substack which the image
of `S ×_B B'` avoids. -/
theorem exists_lift_to_complement {B S N B' Q : StackOver S₀} (h : StackOver.Hom S B)
    (i : StackOver.Hom N S) (j : StackOver.Hom B' B)
    (n : StackInGroupoids.Hom (twoFibreProductStack h.left j.left) N.X)
    (hn : Nonempty (Iso(twoFibreProductStack h.left j.left, S.X; n.vcomp i.left,
      TauCeti.Stack.twoFiberProduct.fst.{1, 0} h.left j.left))) (R : ClosedSubstack S.X)
    (hR : ∀ z, stackPointsMap i.left (stackPointsMap n z) ∉
      Set.range (stackPointsMap (R.inclusionOver S).left))
    (t : StackOver.Hom Q S) (q : StackOver.Hom Q B')
    (e : Nonempty (Iso(Q.X, B.X; t.left.vcomp h.left, q.left.vcomp j.left))) :
    ∃ t' : StackOver.Hom Q (R.openComplement S).1,
      t'.left.vcomp (R.openComplement S).2.left = t.left := by
  obtain ⟨m, ⟨e₁⟩, -⟩ := exists_twoFibreProduct_lift h j t q e
  obtain ⟨en⟩ := hn
  refine liftOpenComplement_of_points R t fun x hx => hR (stackPointsMap m.left x) ?_
  have e₂ : Nonempty (Iso(Q.X, S.X; (m.left.vcomp n).vcomp i.left, t.left)) :=
    ⟨Bicategory.associator (B := SchPseudofunctor.{0}) m.left n i.left ≪≫
      Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) m.left en ≪≫ e₁⟩
  have h₁ := congrFun (stackPointsMap_eq_of_nonempty_iso e₂) x
  rw [stackPointsMap_vcomp_apply, stackPointsMap_vcomp_apply] at h₁
  rw [h₁]
  exact hx

/-- **Étale maps to a restricted fibre product.** Let `Q` be étale over `X ×_B B'` and let the map `Q ⟶ X`
factor through an étale map `X' ⟶ X`. Then `Q` is étale over `X' ×_B B'`. -/
theorem exists_etale_restricted_lift {X X' B B' Q : StackOver S₀} (p : StackOver.Hom X B)
    (j : StackOver.Hom B' B) (r : StackOver.Hom X' X) (hr : IsRepresentableWith (HoldsViaSome @Etale) r.left)
    (g : StackOver.Hom Q X) (q : StackOver.Hom Q B')
    (hm : ∃ m : StackInGroupoids.Hom Q.X (StackOver.twoFibreProduct p j).X,
      IsRepresentableWith (HoldsViaSome @Etale) m ∧
      Nonempty (Iso(Q.X, X.X; m.vcomp (StackOver.twoFibreProductFst p j).left, g.left)) ∧
      Nonempty (Iso(Q.X, B'.X; m.vcomp (StackOver.twoFibreProductSnd p j).left, q.left)))
    (g' : StackOver.Hom Q X') (e : Nonempty (Iso(Q.X, X.X; g'.left.vcomp r.left, g.left))) :
    ∃ m : StackInGroupoids.Hom Q.X (StackOver.twoFibreProduct cmp(r,p;X',X,B) j).X,
      IsRepresentableWith (HoldsViaSome @Etale) m ∧
      Nonempty (Iso(Q.X, X'.X; m.vcomp (StackOver.twoFibreProductFst cmp(r,p;X',X,B) j).left, g'.left)) ∧
      Nonempty (Iso(Q.X, B'.X; m.vcomp (StackOver.twoFibreProductSnd cmp(r,p;X',X,B) j).left, q.left)) := by
  obtain ⟨m₀, mE, ⟨m₁⟩, ⟨m₂⟩⟩ := hm
  obtain ⟨e⟩ := e
  let a := StackOver.twoFibreProductFst p j
  let k := cmp(r,p;X',X,B)
  let a' := StackOver.twoFibreProductFst k j
  let b' := StackOver.twoFibreProductSnd k j
  obtain ⟨m, rfl⟩ := exists_over_hom a g one(X) m₀
    ⟨m₁ ≪≫ (Bicategory.rightUnitor (B := SchPseudofunctor.{0}) g.left).symm⟩
  obtain ⟨φ, hφ, ⟨eφ⟩⟩ := exists_testMap (isTwoCartesian_swap (twoFibreProduct_cartesian p j))
    (isTwoCartesian_swap (twoFibreProduct_cartesian k j)) r ⟨Iso.refl _⟩
  have φE := isRepresentableWith_fst_of_isTwoCartesian hφ hr
  let t := cmp(g',r;Q,X',X)
  obtain ⟨c, hc, ⟨ec⟩⟩ := exists_testMap (isTwoCartesian_swap hφ) (twoFibreProduct_cartesian r t) m
    ⟨m₁ ≪≫ e.symm⟩
  obtain ⟨ecc⟩ := nonempty_iso_of_isTwoCartesian hc
  obtain ⟨σ, ⟨s₁⟩, ⟨s₂⟩⟩ := exists_twoFibreProduct_lift r t g' one(Q)
    ⟨(Bicategory.leftUnitor (B := SchPseudofunctor.{0}) t.left).symm⟩
  let y := cmp(σ,c;Q,(StackOver.twoFibreProduct r t),(StackOver.twoFibreProduct k j))
  have ey : Iso(Q.X, (StackOver.twoFibreProduct p j).X; y.left.vcomp φ.left, m.left) :=
    Bicategory.associator (B := SchPseudofunctor.{0}) σ.left c.left φ.left ≪≫
      Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) σ.left ecc ≪≫
      (Bicategory.associator (B := SchPseudofunctor.{0}) σ.left _ m.left).symm ≪≫
      Bicategory.whiskerRightIso (B := SchPseudofunctor.{0}) s₂ m.left ≪≫
      Bicategory.leftUnitor (B := SchPseudofunctor.{0}) m.left
  refine ⟨y.left, isRepresentableEtale_of_comp y.left φ.left φE (isRepresentableWith_of_iso ey.symm mE), ⟨?_⟩, ⟨?_⟩⟩
  · exact Bicategory.associator (B := SchPseudofunctor.{0}) σ.left c.left a'.left ≪≫
      Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) σ.left ec.symm ≪≫ s₁
  · exact Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) y.left eφ ≪≫
      (Bicategory.associator (B := SchPseudofunctor.{0}) y.left φ.left _).symm ≪≫
      Bicategory.whiskerRightIso (B := SchPseudofunctor.{0}) ey _ ≪≫ m₂

end HodgeAtoms.Stack
