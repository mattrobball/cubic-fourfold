module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.smooth_relative_cotangent_on_cech
public import HodgeAtoms.Nodes.«def».stack_layer.deligne_mumford_stack
public import HodgeAtoms.Nodes.«def».stack_layer.smooth_atlas
import HodgeAtoms.Nodes.Concepts.smooth_atlas_lift_public.IsSmoothAtlasLift.api
public import HodgeAtoms.Nodes.Concepts.simplicial_lisse_module_extension
import HodgeAtoms.Nodes.Concepts.smooth_relative_cotangent_on_cech_public.smoothAtlasSplitPair.api
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.representability_for_artin_clauses_transport
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.is_representable_with_of_iso
public noncomputable section
open CategoryTheory.Bicategory CategoryTheory.Limits
open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack

universe u
set_option backward.isDefEq.respectTransparency false

/-- Smoothness of the level maps of a smooth atlas lift over the identity. -/
theorem smoothAtlasCechMap_smooth_of_chart
    {X : StackInGroupoids.{u}} (hX : IsDeligneMumford X)
    (a b : SmoothAtlas X.toSchPseudofunctor) (j : b.U ⟶ a.U)
    (c : ofPresheafHom (yoneda.map j) ≫ a.map ≅ b.map ≫ 𝟙 X.toSchPseudofunctor)
    (hj : IsRepresentableWith (HoldsViaSome @Smooth) (ofPresheafHom (yoneda.map j))) :
    let p := smoothAtlasCechMap (𝟙 X.toSchPseudofunctor)
      hX.isAlgebraicStack hX.isAlgebraicStack a b j c
    ∀ n, smoothSpaceHom (p.app n) := by
  intro p n
  let f : X.toSchPseudofunctor ⟶ X.toSchPseudofunctor := 𝟙 _
  let k := ofPresheafHom (yoneda.map j)
  let r := TauCeti.Stack.twoFiberProduct.lift.{u+1,u} f a.map b.map k c.symm
  let eB := TauCeti.Stack.twoFiberProduct.liftCompFst.{u+1,u} f a.map b.map k c.symm
  let eS := TauCeti.Stack.twoFiberProduct.liftCompSnd.{u+1,u} f a.map b.map k c.symm
  have he : smoothAtlasLiftCell f a b j r eB eS = c := by
    suffices h : (smoothAtlasLiftCell f a b j r eB eS).symm = c.symm from
      congrArg Iso.symm h
    apply Iso.ext
    ext W v
    rw [Iso.symm_hom, smoothAtlasLiftCell_inv_app]
    change 𝟙 _ ≫ (c.inv.as.app W).toNatTrans.app v ≫ (a.map.app W).toFunctor.map (𝟙 _) =
      (c.inv.as.app W).toNatTrans.app v
    erw [CategoryTheory.Functor.map_id, Category.comp_id, Category.id_comp]
  let snd := TauCeti.Stack.twoFiberProduct.snd.{u+1,u} f a.map
  have : ∀ W : LocallyDiscrete Scheme.{u}ᵒᵖ, (snd.app W).toFunctor.IsEquivalence := by
    intro W
    have hf : (f.app W).toFunctor.IsEquivalence :=
      inferInstanceAs (𝟭 (X.toSchPseudofunctor.obj W)).IsEquivalence
    exact TauCeti.Stack.twoFiberProduct.isEquivalence_snd_app.{u+1,u} f a.map W
  let eqv := Pseudofunctor.StrongTrans.equivalenceOfIsEquivalence snd
  have hr : IsRepresentableWith (HoldsViaSome @Smooth) r := by
    apply (isRepresentableWith_vcomp_equivalence_hom_iff _ eqv r).mpr
    change IsRepresentableWith _ (r ≫ snd)
    exact isRepresentableWith_of_iso eS.symm hj
  let I := Fin (n.unop.len + 1)
  let rep := (relativeCechAlgebraicSpaceModels hX.isAlgebraicStack (𝟙 X.toSchPseudofunctor)
    (stackIdentity_isRepresentable X) a n).1.2
  obtain ⟨q, hq, ⟨e⟩⟩ := smoothAtlasCechMap_exists_smooth_factor_of_comparison (𝟙 X.toSchPseudofunctor)
    hX.isAlgebraicStack hX.isAlgebraicStack a b j c ⟨r, eB, eS, he, hr⟩ n
  have hid (G H : SchPseudofunctor.{u}) (t : H ⟶ G) (J : Type) :
      Nonempty (relativeCechLevelMap.{u+1,u,u,u+1} J (𝟙 G) t ≅
        𝟙 (relativeCechLevel.{u+1,u,u,u+1} J (𝟙 G) t)) := by
    refine ⟨?_⟩
    exact
      Pseudofunctor.StrongTrans.isoMk
        (fun W => Cat.Hom.isoMk (NatIso.ofComponents (fun _ => Iso.refl _) (fun _ => by
          simp only [Iso.refl_hom, Category.comp_id, Category.id_comp]
          rfl)))
        (by
          intro W V k
          ext x
          apply CategoricalPullback.hom_ext
          · simp [relativeCechLevelMap]; rfl
          · funext i
            simp [relativeCechLevelMap]; rfl)
  obtain ⟨i⟩ := hid _ _ a.map I
  have h := (isRepresentableWith_vcomp_equivalence_hom_iff (HoldsViaSome @Smooth) rep q).mp hq
  exact isRepresentableWith_of_iso
    ((whiskerLeftIso q (whiskerRightIso i rep.hom ≪≫ leftUnitor rep.hom)).symm ≪≫ e) h

end HodgeAtoms.Stack
