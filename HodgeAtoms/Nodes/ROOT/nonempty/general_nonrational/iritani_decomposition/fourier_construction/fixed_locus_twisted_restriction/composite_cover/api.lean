module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.chart_cover
import HodgeAtoms.Nodes.«def».stack_layer.two_fibre_product_change_of_first_factor_cartesian
import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.is_representable_with_fst
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composition_representable_surjective
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composition_representable_etale
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.representability_for_artin_clauses_transport
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.lift_witness_geometry.pasted
import all HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.stack_two_fibre_products.lift.api
import all HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.stack_two_fibre_products_public.twoFibreProductComm

public section
namespace HodgeAtoms
open CategoryTheory HodgeAtoms.Stack AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
universe u
local notation "St" X:arg => StackInGroupoids.toSchPseudofunctor X

set_option backward.isDefEq.respectTransparency false in
set_option cleanup.letToHave false in
/-- Paste two atlas squares whose canonical lifts are étale surjections. -/
theorem bigJFixed_composite_cover {X B S U V W : StackInGroupoids.{u}}
    (g : St X ⟶ St B) (h : St B ⟶ St S) (x : St U ⟶ St X)
    (a : St V ⟶ St B) (b : St W ⟶ St S) (k : St U ⟶ St V) (l : St V ⟶ St W)
    (t : x ≫ g ≅ k ≫ a) (v : a ≫ h ≅ l ≫ b)
    (hg : IsRepresentableWith (HoldsViaSome @Etale) (twoFibreProductLift.{u,u+1,u,u+1} g a x k t) ∧
          IsRepresentableWith (HoldsViaSome @Surjective) (twoFibreProductLift.{u,u+1,u,u+1} g a x k t))
    (hh : IsRepresentableWith (HoldsViaSome @Etale) (twoFibreProductLift.{u,u+1,u,u+1} h b a l v) ∧
          IsRepresentableWith (HoldsViaSome @Surjective) (twoFibreProductLift.{u,u+1,u,u+1} h b a l v)) :
    let c := (α_ x g h).symm ≪≫ Bicategory.whiskerRightIso t h ≪≫ (α_ k a h) ≪≫
      Bicategory.whiskerLeftIso k v ≪≫ (α_ k l b).symm
    ∃ (m : St U ⟶ St (twoFibreProductStack (g ≫ h) b))
      (e : m ≫ TauCeti.Stack.twoFiberProduct.fst.{u+1,u} (g ≫ h) b ≅ x) (f : m ≫ TauCeti.Stack.twoFiberProduct.snd.{u+1,u} (g ≫ h) b ≅ k ≫ l),
      Bicategory.whiskerRightIso e (g ≫ h) ≪≫ c =
        (α_ m (TauCeti.Stack.twoFiberProduct.fst.{u+1,u} (g ≫ h) b) (g ≫ h)) ≪≫ Bicategory.whiskerLeftIso m (twoFibreProductComm.{u,u+1} (g ≫ h) b) ≪≫
          (α_ m (TauCeti.Stack.twoFiberProduct.snd.{u+1,u} (g ≫ h) b) b).symm ≪≫ Bicategory.whiskerRightIso f b ∧
      IsRepresentableWith (HoldsViaSome @Etale) m ∧
      IsRepresentableWith (HoldsViaSome @Surjective) m := by
  intro c
  let A := twoFibreProductLift.{u,u+1,u,u+1} g a x k t
  let D := twoFibreProductLift.{u,u+1,u,u+1} h b a l v
  let π := TauCeti.Stack.twoFiberProduct.fst.{u+1,u} h b
  let ρ := TauCeti.Stack.twoFiberProduct.snd.{u+1,u} h b
  let z := TauCeti.Stack.twoFiberProduct.swap.{u+1,u} g a
  let d := twoFibreProductLift_fstIso.{u,u+1,u,u+1} h b a l v
  let w := (α_ (TauCeti.Stack.twoFiberProduct.fst.{u+1,u} a g) D π) ≪≫ Bicategory.whiskerLeftIso (TauCeti.Stack.twoFiberProduct.fst.{u+1,u} a g) d ≪≫ twoFibreProductComm.{u,u+1} a g
  let L := twoFibreProductLift.{u,u+1,u,u+1} π g (TauCeti.Stack.twoFiberProduct.fst.{u+1,u} a g ≫ D) (TauCeti.Stack.twoFiberProduct.snd.{u+1,u} a g) w
  let i := twoFibreProductLift_fstIso.{u,u+1,u,u+1} π g _ _ w
  let j := twoFibreProductLift_sndIso.{u,u+1,u,u+1} π g _ _ w
  have cart := twoFibreProduct_changeOfFirstFactor_isTwoCartesian
    (X := V) (Y := twoFibreProductStack h b) (Z := B) (B := X) a π g D d L i j
    (twoFibreProductLift_comm.{u,u+1,u,u+1} π g _ _ w)
  let r := TauCeti.Stack.twoFiberProduct.fst.{u+1,u} π g
  let s := TauCeti.Stack.twoFiberProduct.snd.{u+1,u} π g
  let θ := (α_ r ρ b) ≪≫ Bicategory.whiskerLeftIso r (twoFibreProductComm.{u,u+1} h b).symm ≪≫
    (α_ r π h).symm ≪≫ Bicategory.whiskerRightIso (twoFibreProductComm.{u,u+1} π g) h ≪≫
    (α_ s g h) ≪≫ Bicategory.whiskerLeftIso s (Iso.refl (g ≫ h))
  let P := twoFibreProductLift.{u,u+1,u,u+1} b (g ≫ h) (r ≫ ρ) s θ
  let Z := TauCeti.Stack.twoFiberProduct.swap.{u+1,u} b (g ≫ h)
  have : ∀ T, (P.app T).toFunctor.IsEquivalence :=
    twoFibreProductLift_pasted_isEquivalence h b g (g ≫ h) (Iso.refl _)
  have ha := (isRepresentableWith_vcomp_equivalence_hom_iff _
    z.equivalenceOfIsEquivalence A).mp hg.1
  have hb := (isRepresentableWith_vcomp_equivalence_hom_iff _
    z.equivalenceOfIsEquivalence A).mp hg.2
  have hl := compositionRepresentableEtale (A ≫ z) L ha
    (isRepresentableWith_fst_of_isTwoCartesian cart hh.1)
  have hm := compositionRepresentableSurjective (A ≫ z) L ha hb
    (isRepresentableWith_fst_of_isTwoCartesian cart hh.2)
  let N := (A ≫ z) ≫ L
  let m := (N ≫ P) ≫ Z
  have he : IsRepresentableWith (HoldsViaSome @Etale) m :=
    (isRepresentableWith_vcomp_equivalence_hom_iff _ Z.equivalenceOfIsEquivalence _).mp
      ((isRepresentableWith_vcomp_equivalence_hom_iff _ P.equivalenceOfIsEquivalence N).mp hl)
  have hs : IsRepresentableWith (HoldsViaSome @Surjective) m :=
    (isRepresentableWith_vcomp_equivalence_hom_iff _ Z.equivalenceOfIsEquivalence _).mp
      ((isRepresentableWith_vcomp_equivalence_hom_iff _ P.equivalenceOfIsEquivalence N).mp hm)
  let e : m ≫ TauCeti.Stack.twoFiberProduct.fst.{u+1,u} (g ≫ h) b ≅ x :=
    (α_ (N ≫ P) Z _) ≪≫ Bicategory.whiskerLeftIso (N ≫ P)
      (TauCeti.Stack.twoFiberProduct.swapCompFst b (g ≫ h)) ≪≫
    (α_ N P _) ≪≫ Bicategory.whiskerLeftIso N (twoFibreProductLift_sndIso _ _ _ _ θ) ≪≫
    (α_ (A ≫ z) L _) ≪≫ Bicategory.whiskerLeftIso (A ≫ z) j ≪≫
    (α_ A z _) ≪≫ Bicategory.whiskerLeftIso A (TauCeti.Stack.twoFiberProduct.swapCompSnd g a) ≪≫
    twoFibreProductLift_fstIso _ _ _ _ t
  let q : N ≫ r ≅ k ≫ D :=
    (α_ (A ≫ z) L _) ≪≫ Bicategory.whiskerLeftIso (A ≫ z) i ≪≫
    (α_ (A ≫ z) (TauCeti.Stack.twoFiberProduct.fst.{u+1,u} a g) D).symm ≪≫ Bicategory.whiskerRightIso
      ((α_ A z _) ≪≫ Bicategory.whiskerLeftIso A (TauCeti.Stack.twoFiberProduct.swapCompFst g a) ≪≫
        twoFibreProductLift_sndIso _ _ _ _ t) D
  let f : m ≫ TauCeti.Stack.twoFiberProduct.snd.{u+1,u} (g ≫ h) b ≅ k ≫ l :=
    (α_ (N ≫ P) Z _) ≪≫ Bicategory.whiskerLeftIso (N ≫ P)
      (TauCeti.Stack.twoFiberProduct.swapCompSnd b (g ≫ h)) ≪≫
    (α_ N P _) ≪≫ Bicategory.whiskerLeftIso N (twoFibreProductLift_fstIso _ _ _ _ θ) ≪≫
    (α_ N r ρ).symm ≪≫ Bicategory.whiskerRightIso q ρ ≪≫ (α_ k D ρ) ≪≫
      Bicategory.whiskerLeftIso k (twoFibreProductLift_sndIso _ _ _ _ v)
  refine ⟨m,e,f,?_,he,hs⟩
  apply Iso.ext
  ext T y
  have ex : (e.hom.as.app T).toNatTrans.app y = 𝟙 ((x.app T).toFunctor.obj y) := by
    change 𝟙 _ ≫ 𝟙 _ ≫ 𝟙 _ ≫ 𝟙 _ ≫ 𝟙 _ ≫ 𝟙 _ ≫ 𝟙 _ ≫ 𝟙 _ ≫ 𝟙 _ = _
    simp
    rfl
  have ef : (f.hom.as.app T).toNatTrans.app y = 𝟙 ((l.app T).toFunctor.obj
      ((k.app T).toFunctor.obj y)) := by
    change 𝟙 _ ≫ 𝟙 _ ≫ 𝟙 _ ≫ 𝟙 _ ≫ 𝟙 _ ≫
      (ρ.app T).toFunctor.map (𝟙 _ ≫ 𝟙 _ ≫ 𝟙 _ ≫ (D.app T).toFunctor.map
        (𝟙 _ ≫ 𝟙 _ ≫ 𝟙 _)) ≫ 𝟙 _ ≫ 𝟙 _ = _
    simp
    rfl
  change (h.app T).toFunctor.map ((g.app T).toFunctor.map
      ((e.hom.as.app T).toNatTrans.app y)) ≫
      (𝟙 _ ≫ (h.app T).toFunctor.map ((t.hom.as.app T).toNatTrans.app y) ≫ 𝟙 _ ≫
        (v.hom.as.app T).toNatTrans.app ((k.app T).toFunctor.obj y) ≫ 𝟙 _) =
    𝟙 _ ≫ (((((𝟙 _ ≫ 𝟙 _) ≫ (h.app T).toFunctor.map
        (((t.hom.as.app T).toNatTrans.app y ≫ 𝟙 _) ≫ 𝟙 _)) ≫ 𝟙 _) ≫
      (v.hom.as.app T).toNatTrans.app ((k.app T).toFunctor.obj y)) ≫ 𝟙 _) ≫ 𝟙 _ ≫
      (b.app T).toFunctor.map ((f.hom.as.app T).toNatTrans.app y)
  rw [ex,ef]
  simp
  erw [(g.app T).toFunctor.map_id _, (h.app T).toFunctor.map_id _, (b.app T).toFunctor.map_id _, Category.id_comp, Category.comp_id]

end HodgeAtoms
