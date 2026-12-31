module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.separating_approximation.frames
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.separating_approximation.exists_frameTupleModule
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.separating_approximation.exists_frameLocus
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.separating_approximation.exists_bundleFrame_field
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.separating_approximation.exists_closed_of_open_predicate
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.separating_approximation.exists_schemeOpen_of_terminal
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.separating_approximation.closedBundleMap_dim_of_field_lifts
import HodgeAtoms.Nodes.«def».chow.eg_pair_pullbacks_bijective.bundle_over_field
import HodgeAtoms.Nodes.«def».chow.refined_gysin_geometry_exists.pullback_bundle
import HodgeAtoms.Nodes.«def».section_elements_precomp.api
public import HodgeAtoms.Nodes.«def».qrr_flow.grr.gen_approx
public noncomputable section
open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
local notation "S₀" => Spec (CommRingCat.of ℂ)
/-- The composite of two maps of stacks over the base. -/
local notation "cmp(" f "," g ";" X "," Z ")" =>
  ((show StackOver.toOver X ⟶ StackOver.toOver Z from f ≫ g) : StackOver.Hom X Z)
/-- Two maps of stacks are isomorphic. -/
local notation "Cell(" X "," Z ";" f "," g ")" => Nonempty (@Iso
  (StackInGroupoids.toSchPseudofunctor (StackOver.X X) ⟶ StackInGroupoids.toSchPseudofunctor (StackOver.X Z))
  Pseudofunctor.StrongTrans.homCategory f g)

/-- The open of frames in the tuple bundle meets every fibre and its universal tuple spans the original module there. -/
theorem qrrFrameOpen {B : StackOver S₀} (hB : IsSeparatedDMFiniteType B)
    (E : StackFiniteLocallyFreeModule B.X) {r : ℕ} (_ : 0 < r)
    (_ : ∀ (x : Pseudofunctor.CoGrothendieck B.X.toSchPseudofunctor) (t : x.base), (E.pullback x).rank t = r)
    (R : Over S₀) (x₀ : Pseudofunctor.CoGrothendieck B.X.toSchPseudofunctor) (_ : IsFrameScheme E r R x₀) :
    QrrSpanningOpen B hB E 1 := by
  rename_i hr hE hR
  obtain ⟨F, hF, e, he⟩ := exists_frameTupleModule E hr hE
  obtain ⟨V, -⟩ := exists_algebraicVectorBundleTotalSpaceZeroSection_sec B.X hB.1 _ F hF
  let Y := bundleTotalSpace (W := B) hB.1 V
  let π := Pseudofunctor.CoGrothendieck.map V.proj
  let S := F.carrier.val.presheaf ⋙ CategoryTheory.forget AddCommGrpCat
  let C : V.total.toSchPseudofunctor.CoGrothendieckᵒᵖ ⥤ S.Elements :=
    { obj := fun y => S.elementsMk (π.op.obj y) (V.universal.val y)
      map := fun f => Functor.Elements.homMk (π.op.map f) (V.universal.property f) }
  have : C.IsEquivalence := by
    rw [show C = sectionElementsPrecomp π.op S V.universal from
      (sectionElementsPrecomp_def π.op S V.universal).symm]
    exact V.represents
  let P := fun y : V.total.toSchPseudofunctor.CoGrothendieck =>
    IsBundleFrame E (π.obj y) (e _ (V.universal.val (op y)))
  have hY : IsSeparatedDMFiniteType Y :=
    bundleTotalSpace_isSeparatedDMFiniteType_overBase B hB _ F V
  obtain ⟨Z, hZ⟩ := exists_closed_of_open_predicate hY P (by
    intro x
    obtain ⟨U, hU⟩ := exists_frameLocus E hE (π.obj x) (e _ (V.universal.val (op x)))
    refine ⟨U, fun y f => ?_⟩
    have eq : e (π.obj y) (V.universal.val (op y)) =
        fun i => (E.carrier.val.map (π.map f).op).hom (e _ (V.universal.val (op x)) i) := by
      funext i
      rw [← he (π.map f), show (F.carrier.val.map (π.map f).op).hom
        (V.universal.val (op x)) = V.universal.val (op y) from V.universal.property f.op]
    unfold P
    rw [eq]
    exact hU _ (π.map f))
  -- Realize any frame as an object of the open part, up to isomorphism over the base.
  have liftFrame (x : B.X.toSchPseudofunctor.CoGrothendieck)
      (b : Fin r → E.carrier.val.obj (op x)) (hb : IsBundleFrame E x b) :
      ∃ y : V.total.toSchPseudofunctor.CoGrothendieck, P y ∧
        Nonempty (S.elementsMk (op x) ((e x).symm b) ≅ C.obj (op y)) := by
    let A := S.elementsMk (op x) ((e x).symm b)
    let y := (C.objPreimage A).unop
    let i : A ≅ C.obj (op y) := (C.objObjPreimageIso A).symm
    let f : π.obj y ⟶ x := i.hom.hom.unop
    refine ⟨y, ?_, ⟨i⟩⟩
    have eq : e (π.obj y) (V.universal.val (op y)) =
        fun j => (E.carrier.val.map f.op).hom (b j) := by
      funext j
      rw [← show (F.carrier.val.map f.op).hom ((e x).symm b) = V.universal.val (op y)
        from i.hom.map_val, he f, Equiv.apply_symm_apply]
    unfold P
    rw [eq]
    obtain ⟨U, hU⟩ := exists_frameLocus E hE x b
    apply (hU _ f).mpr
    have idb : (fun j => (E.carrier.val.map (𝟙 x).op).hom (b j)) = b := by
      funext j
      change E.carrier.val.presheaf.map (𝟙 (op x)) (b j) = b j
      rw [CategoryTheory.Functor.map_id]
      rfl
    have hall := hU x (𝟙 x)
    rw [idb] at hall
    exact fun t => hall.mp hb (f.base t)
  have hw := Nat.mul_pos hr hr
  refine (qrrSpanningOpen_iff B hB E 1).mpr ⟨r*r, r*r-1, by omega, F, V, Z, ?_, ?_, ?_⟩
  · apply closedBundleMap_dim_of_field_lifts hB hw V Z
    intro x hx
    obtain ⟨b, hb⟩ := exists_bundleFrame_field E hE x hx
    obtain ⟨y, hy, ⟨i⟩⟩ := liftFrame x b hb
    exact ⟨y, (hZ y).mpr hy, ⟨((Functor.Elements.π S).mapIso i).unop⟩⟩
  · refine qrrFrameSpan E V.proj Z (fun x => e _ (V.universal.val (op x))) ?_ ?_
    · intro x y f i
      rw [← he (π.map f), show (F.carrier.val.map (π.map f).op).hom
        (V.universal.val (op x)) = V.universal.val (op y) from V.universal.property f.op]
    · intro y hy z b
      exact (((isBundleFrame_iff E _ _).mp ((hZ y).mp hy)) z b).2
  obtain ⟨-, b, hb, hu⟩ := (isFrameScheme_iff E r R x₀).mp hR
  obtain ⟨y, hy, ⟨i⟩⟩ := liftFrame x₀ b hb
  apply exists_schemeOpen_of_terminal Z y ((hZ y).mpr hy)
  intro z hz
  obtain ⟨f, hf, huniq⟩ := hu (π.obj z) (e _ (V.universal.val (op z))) ((hZ z).mp hz)
  let A := S.elementsMk (op x₀) ((e x₀).symm b)
  have hmap : S.map f.op A.val = (C.obj (op z)).val := by
    apply (e (π.obj z)).injective
    funext j
    change e (π.obj z) ((F.carrier.val.map f.op).hom ((e x₀).symm b)) j = _
    rw [he f, Equiv.apply_symm_apply]
    exact hf j
  let g : A ⟶ C.obj (op z) := Functor.Elements.homMk f.op hmap
  refine ⟨(C.preimage (i.inv ≫ g)).unop, trivial, fun a _ => ?_⟩
  apply Quiver.Hom.op_inj
  apply C.map_injective
  rw [Quiver.Hom.op_unop, C.map_preimage, ← cancel_epi i.hom, Iso.hom_inv_id_assoc]
  let k : A ⟶ C.obj (op z) := i.hom ≫ C.map a.op
  apply Functor.Elements.hom_ext
  change k.hom = f.op
  suffices k.hom.unop = f from congrArg Quiver.Hom.op this
  apply huniq
  intro j
  have eq : (F.carrier.val.map k.hom).hom ((e x₀).symm b) = V.universal.val (op z) := k.map_val
  have h := he k.hom.unop ((e x₀).symm b) j
  rw [Quiver.Hom.op_unop, eq, Equiv.apply_symm_apply] at h
  exact h.symm

/-- If the frames of a vector bundle of positive rank form a scheme, the bundle of tuples of sections has an open
part that is a scheme and meets every fibre. -/
theorem hasSchemeOpen_one_of_frames {B : StackOver S₀} (hB : IsSeparatedDMFiniteType B)
    (E : StackFiniteLocallyFreeModule B.X) {r : ℕ} (_ : 0 < r)
    (_ : ∀ (x : Pseudofunctor.CoGrothendieck B.X.toSchPseudofunctor) (t : x.base), (E.pullback x).rank t = r)
    (R : Over S₀) (x₀ : Pseudofunctor.CoGrothendieck B.X.toSchPseudofunctor) (_ : IsFrameScheme E r R x₀) :
    HasSchemeOpen B hB 1 := by
  rename_i hr hE hR
  obtain ⟨w,n,hn,F,V,Z,hd,_,hs⟩ :=
    (qrrSpanningOpen_iff B hB E 1).mp (qrrFrameOpen hB E hr hE R x₀ hR)
  exact (hasSchemeOpen_iff B hB 1).mpr ⟨w,n,hn,F,V,Z,hd,hs⟩

end HodgeAtoms.Stack
