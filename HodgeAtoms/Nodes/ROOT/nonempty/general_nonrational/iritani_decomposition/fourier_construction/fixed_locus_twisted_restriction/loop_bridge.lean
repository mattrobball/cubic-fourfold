module
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.space_rep_bicategorical_equivalence
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composition_representable_surjective
import HodgeAtoms.Nodes.«def».stack_layer.users.prestable_curves.smooth_artin_stack_definition
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composition_representable_etale
import HodgeAtoms.Nodes.«def».qrr_flow.grr.boundary_regular_dm
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.loop_rectangle
import HodgeAtoms.Nodes.def.chow.two_cartesian_stack_square.is_representable_with_fst
import HodgeAtoms.Nodes.def.chow.virtual_localization.fixed_stack_conormal_moving_differentials.dm_of_closed_immersion
import HodgeAtoms.Nodes.def.stack_layer.representable_with.api
import HodgeAtoms.Nodes.def.stack_layer.users.normal_cone.representability_for_artin_clauses_transport
import HodgeAtoms.Nodes.Concepts.stack_two_fibre_product_cartesian_cell_public.stackTwoFibreProductCartesianSquare
import HodgeAtoms.Nodes.def.chow.is_two_cartesian_swap
public import HodgeAtoms.Nodes.def.chow.virtual_localization.induced_normal_cone_embedding_public.schemeStackMapCompIso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.representable_projection_descent.dm_derived_flat_base_change_iso.scheme_stack_map_preimage
import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.Pseudo
import HodgeAtoms.Nodes.def.stack_layer.users.normal_cone.stack_two_fibre_products.lift.api
public section
namespace HodgeAtoms.Stack
open CategoryTheory CategoryTheory.Bicategory AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
local notation "St" => StackInGroupoids.toSchPseudofunctor

/-- Precomposition of the outer comparison by an atlas preserves its coherence. -/
theorem bigJFixed_loop_refine {C : Type*} [Bicategory C] {U E Z X Y A V B : C}
    {r : U ⟶ E} {m : Z ⟶ E} {p : E ⟶ X} {q : Z ⟶ Y} {g : Y ⟶ X} {a : U ⟶ X}
    {k : A ⟶ U} {t : A ⟶ Z} {u : B ⟶ Y} {v : B ⟶ U}
    (e : r ≫ p ≅ a) (c : m ≫ p ≅ q ≫ g) (b : k ≫ r ≅ t ≫ m)
    (w : u ≫ g ≅ v ≫ a) (n : V ⟶ A) (L : A ⟶ B)
    (x : L ≫ u ≅ t ≫ q) (y : L ≫ v ≅ k)
    (h : x.hom ▷ g ≫ (whiskerLeftIso k e.symm ≪≫ (α_ k r p).symm ≪≫
      whiskerRightIso b p ≪≫ (α_ t m p) ≪≫ whiskerLeftIso t c ≪≫ (α_ t q g).symm).inv =
      (α_ L u g).hom ≫ L ◁ w.hom ≫ (α_ L v a).inv ≫ y.hom ▷ a) :
    let γ := (α_ n k r) ≪≫ whiskerLeftIso n b ≪≫ (α_ n t m).symm
    let d := whiskerLeftIso (n ≫ k) e.symm ≪≫ (α_ (n ≫ k) r p).symm ≪≫
      whiskerRightIso γ p ≪≫ (α_ (n ≫ t) m p) ≪≫ whiskerLeftIso (n ≫ t) c ≪≫ (α_ (n ≫ t) q g).symm
    whiskerRightIso ((α_ n L u) ≪≫ whiskerLeftIso n x ≪≫ (α_ n t q).symm) g ≪≫ d.symm =
      (α_ (n ≫ L) u g) ≪≫ whiskerLeftIso (n ≫ L) w ≪≫ (α_ (n ≫ L) v a).symm ≪≫
        whiskerRightIso ((α_ n L v) ≪≫ whiskerLeftIso n y) a := by
  intro γ d
  apply Iso.ext
  simp only [d, γ, Iso.trans_hom, Iso.symm_hom, Iso.trans_inv, Iso.symm_inv, whiskerLeftIso_hom,
    whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv] at h ⊢
  calc
    _ = (α_ (n ≫ L) u g).hom ≫ (α_ n L (u ≫ g)).hom ≫
        n ◁ ((α_ L u g).inv ≫ ((α_ L u g).hom ≫ L ◁ w.hom ≫ (α_ L v a).inv ≫ y.hom ▷ a)) ≫
        (α_ n k a).inv := by rw [← h]; bicategory
    _ = _ := by bicategory

set_option cleanup.letToHave false in
theorem bigJFixed_loop_bridge {U E Z X Y : StackInGroupoids.{0}}
    (hZ : IsDeligneMumford Z)
    {r : St U ⟶ St E} {m : St Z ⟶ St E} {p : St E ⟶ St X}
    {q : St Z ⟶ St Y} {g : St Y ⟶ St X} {a : St U ⟶ St X}
    (e : r ≫ p ≅ a) {c : m ≫ p ≅ q ≫ g}
    (hc : IsTwoCartesianWithCell p g m q c)
    (hr : IsRepresentableWith (HoldsViaSome @Etale) r)
    (hs : IsRepresentableWith (HoldsViaSome @Surjective) r) :
    ∃ (A : StackInGroupoids.{0}) (k : St A ⟶ St U) (t : St A ⟶ St Z) (b : k ≫ r ≅ t ≫ m),
      IsDeligneMumford A ∧ IsRepresentableWith (HoldsViaSome @Etale) t ∧
      IsRepresentableWith (HoldsViaSome @Surjective) t ∧
      let d := whiskerLeftIso k e.symm ≪≫ (α_ k r p).symm ≪≫
        whiskerRightIso b p ≪≫ (α_ t m p) ≪≫ whiskerLeftIso t c ≪≫ (α_ t q g).symm
      ∃ (L : St A ⟶ St (twoFibreProductStack g a))
        (x : L ≫ TauCeti.Stack.twoFiberProduct.fst.{1,0} g a ≅ t ≫ q)
        (y : L ≫ TauCeti.Stack.twoFiberProduct.snd.{1,0} g a ≅ k),
        (∀ T, (L.app T).toFunctor.IsEquivalence) ∧
        x.hom ▷ g ≫ d.inv =
          (α_ L (TauCeti.Stack.twoFiberProduct.fst.{1,0} g a) g).hom ≫ L ◁ (twoFibreProductComm g a).hom ≫
            (α_ L (TauCeti.Stack.twoFiberProduct.snd.{1,0} g a) a).inv ≫ y.hom ▷ a := by
  let A := twoFibreProductStack r m
  let k := TauCeti.Stack.twoFiberProduct.fst.{1,0} r m
  let t := TauCeti.Stack.twoFiberProduct.snd.{1,0} r m
  let d := whiskerLeftIso k e.symm ≪≫ (α_ k r p).symm ≪≫
    whiskerRightIso (twoFibreProductComm r m) p ≪≫ (α_ t m p) ≪≫
    whiskerLeftIso t c ≪≫ (α_ t q g).symm
  let L := TauCeti.Stack.twoFiberProduct.lift.{1,0} g a (t ≫ q) k d.symm
  have hl : ∀ T, (L.app T).toFunctor.IsEquivalence := bigJFixed_loop_rectangle e hc
  have ht : @IsTwoCartesian A Z U E t k m r :=
    isTwoCartesian_swap ⟨stackTwoFibreProductCartesianSquare r m,rfl,HEq.rfl,HEq.rfl⟩
  have he := isRepresentableWith_fst_of_isTwoCartesian ht hr
  have hsu := isRepresentableWith_fst_of_isTwoCartesian ht hs
  have ht' : IsRepresentableWith (fun _ _ _ => True) t := by
    obtain ⟨a,b,c⟩ := (isRepresentableWith_iff _).mp he
    exact (isRepresentableWith_iff _).mpr ⟨a,b,fun U u => ⟨(c U u).choose,trivial⟩⟩
  exact ⟨A,k,t,twoFibreProductComm r m,isDeligneMumford_of_representable (X := A) t ht' hZ,
    he,hsu,L,twoFibreProductLift_fstIso.{0,1} g a (t ≫ q) k d.symm,
    twoFibreProductLift_sndIso.{0,1} g a (t ≫ q) k d.symm,hl,
    twoFibreProductLift_comm.{0,1} g a (t ≫ q) k d.symm⟩

end HodgeAtoms.Stack
