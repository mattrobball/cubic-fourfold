module
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.space_rep_bicategorical_equivalence
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composition_representable_surjective
import HodgeAtoms.Nodes.«def».stack_layer.users.prestable_curves.smooth_artin_stack_definition
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composition_representable_etale
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.loop_bridge
import HodgeAtoms.Nodes.def.stack_layer.users.normal_cone.representability_for_artin_clauses_transport
import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.Pseudo
public section
namespace HodgeAtoms.Stack
open CategoryTheory CategoryTheory.Bicategory AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
local notation "St" => StackInGroupoids.toSchPseudofunctor
set_option cleanup.letToHave false in
/-- A common étale atlas for the two presentations of the rectangle. -/
theorem bigJFixed_loop_atlas {U E Z X Y : StackInGroupoids.{0}}
    (hZ : IsDeligneMumford Z)
    {r : St U ⟶ St E} {m : St Z ⟶ St E} {p : St E ⟶ St X}
    {q : St Z ⟶ St Y} {g : St Y ⟶ St X} {a : St U ⟶ St X}
    (e : r ≫ p ≅ a) {c : m ≫ p ≅ q ≫ g}
    (hc : IsTwoCartesianWithCell p g m q c)
    (hr : IsRepresentableWith (HoldsViaSome @Etale) r)
    (hs : IsRepresentableWith (HoldsViaSome @Surjective) r) :
    ∃ (V : Scheme.{0}) (j : St (schemeStack V) ⟶ St U) (s : St (schemeStack V) ⟶ St Z)
      (γ : j ≫ r ≅ s ≫ m),
      IsRepresentableWith (HoldsViaSome @Etale) s ∧
      IsRepresentableWith (HoldsViaSome @Surjective) s ∧
      let d := whiskerLeftIso j e.symm ≪≫ (α_ j r p).symm ≪≫
        whiskerRightIso γ p ≪≫ (α_ s m p) ≪≫ whiskerLeftIso s c ≪≫ (α_ s q g).symm
      ∃ (l : St (schemeStack V) ⟶ St (twoFibreProductStack g a))
        (x : l ≫ TauCeti.Stack.twoFiberProduct.fst.{1,0} g a ≅ s ≫ q)
        (y : l ≫ TauCeti.Stack.twoFiberProduct.snd.{1,0} g a ≅ j),
        whiskerRightIso x g ≪≫ d.symm =
          (α_ l (TauCeti.Stack.twoFiberProduct.fst.{1,0} g a) g) ≪≫ whiskerLeftIso l (twoFibreProductComm g a) ≪≫
            (α_ l (TauCeti.Stack.twoFiberProduct.snd.{1,0} g a) a).symm ≪≫ whiskerRightIso y a ∧
        IsRepresentableWith (HoldsViaSome @Etale) l ∧
        IsRepresentableWith (HoldsViaSome @Surjective) l := by
  refine Exists.elim (bigJFixed_loop_bridge hZ e hc hr hs) fun A h => ?_
  refine Exists.elim h fun k h => ?_
  refine Exists.elim h fun t h => ?_
  refine Exists.elim h fun b h => ?_
  refine h.elim fun hA h => ?_
  refine h.elim fun he h => ?_
  refine h.elim fun hsu h => ?_
  refine Exists.elim h fun L h => ?_
  refine Exists.elim h fun x h => ?_
  refine Exists.elim h fun y h => ?_
  refine h.elim fun hl hw => ?_
  obtain ⟨V,n,hn,hns⟩ := hA.exists_etale_atlas
  let γ := (α_ n k r) ≪≫ whiskerLeftIso n b ≪≫ (α_ n t m).symm
  have inst : ∀ T, (L.app T).toFunctor.IsEquivalence := hl
  let u := Pseudofunctor.StrongTrans.equivalenceOfIsEquivalence L
  have hu : u.hom = L := Pseudofunctor.StrongTrans.equivalenceOfIsEquivalence_hom L
  have h₁ := (isRepresentableWith_vcomp_equivalence_hom_iff (HoldsViaSome @Etale) u n).mp hn
  have h₂ := (isRepresentableWith_vcomp_equivalence_hom_iff (HoldsViaSome @Surjective) u n).mp hns
  rw [hu] at h₁ h₂
  have key := bigJFixed_loop_refine e c b (twoFibreProductComm g a) n L x y hw
  refine ⟨V,n ≫ k,n ≫ t,γ,compositionRepresentableEtale n t hn he,
    compositionRepresentableSurjective n t hn hns hsu,?_⟩
  exact ⟨n ≫ L,_,_,key,h₁,h₂⟩

end HodgeAtoms.Stack
