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
public import HodgeAtoms.Nodes.Concepts.smooth_atlas_lift_public.IsSmoothAtlasLift
import HodgeAtoms.Nodes.def.stack_layer.space_rep_first_projection.two_fibre_product_fst_is_representable_with
import HodgeAtoms.Nodes.def.stack_layer.space_rep_first_projection.precomp_equivalence
import HodgeAtoms.Nodes.def.stack_layer.users.dm_stacks.composition_representable_smooth
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.cech_fibre
public noncomputable section
open CategoryTheory.Bicategory CategoryTheory.Limits
open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack

universe u
set_option backward.isDefEq.respectTransparency false

/-- A smooth comparison of atlases over a representable smooth map
is smooth in every Čech degree, also for an Artin target. -/
theorem bigJFixed_cech_smooth {B S : StackInGroupoids.{u}}
    (h : StackInGroupoids.Hom B S) (hB : IsAlgebraicStack B) (hS : IsAlgebraicStack S)
    (a : SmoothAtlas S.toSchPseudofunctor) (b : SmoothAtlas B.toSchPseudofunctor)
    (k : b.U ⟶ a.U) (c : ofPresheafHom (yoneda.map k) ≫ a.map ≅ b.map ≫ h)
    (hl : IsSmoothAtlasLift h a b k c) (hs : IsRepresentableWith (HoldsViaSome @Smooth) h)
    (n : SemiSimplexCategoryᵒᵖ) :
    smoothSpaceHom ((smoothAtlasCechMap h hB hS a b k c).app n) := by
  let I := Fin (n.unop.len + 1)
  let rep := (relativeCechAlgebraicSpaceModels hS (𝟙 S.toSchPseudofunctor)
    (stackIdentity_isRepresentable S) a n).1.2
  obtain ⟨q,hq,⟨e⟩⟩ := smoothAtlasCechMap_exists_smooth_factor h hB hS a b k c hl n
  let M := relativeCechLevelMap.{u+1,u,u,u+1} I h a.map
  let p := relativeCechPowerDiagonal I S.toSchPseudofunctor
  let t := relativeCechPowerHom I a.map
  let v := TauCeti.Stack.twoFiberProduct.fst.{u+1,u} ((𝟙 S.toSchPseudofunctor) ≫ p) t
  let w := TauCeti.Stack.twoFiberProduct.fst.{u+1,u} (h ≫ p) t
  let d : M ≫ v ≅ w ≫ h :=
    Pseudofunctor.StrongTrans.isoMk
      (fun _ => Cat.Hom.isoMk (NatIso.ofComponents (fun _ => Iso.refl _)
        (fun _ => (Category.comp_id _).trans (Category.id_comp _).symm)))
      (by
        intro U V l
        ext x
        simp
        change 𝟙 _ ≫ (h.app V).toFunctor.map (𝟙 _) ≫ (h.naturality l).hom.toNatTrans.app x.fst = (h.naturality l).hom.toNatTrans.app x.fst ≫ 𝟙 _ ≫ (S.toSchPseudofunctor.map l).toFunctor.map (𝟙 _)
        simp)
  let L := TauCeti.Stack.twoFiberProduct.lift.{u+1,u} v h M w d
  have hL : ∀ b, (L.app b).toFunctor.IsEquivalence := by
    intro b
    exact bigJFixed_cech_fibre (h.app b).toFunctor (p.app b).toFunctor (t.app b).toFunctor
  let E := @Pseudofunctor.StrongTrans.equivalenceOfIsEquivalence _ _ _ _ L hL
  have hV : IsGroupoidValued (relativeCechLevel.{u+1,u,u,u+1} I (𝟙 S.toSchPseudofunctor) a.map) := by
    intro T
    let : IsGroupoid (S.toSchPseudofunctor.obj ⟨Opposite.op T⟩) := S.isGroupoid T
    let : IsGroupoid ((schemeStack a.U).toSchPseudofunctor.obj ⟨Opposite.op T⟩) :=
      (schemeStack a.U).isGroupoid T
    refine ⟨fun {x y} φ => (CategoricalPullback.isIso_iff _ _ φ).mpr ⟨?_,?_⟩⟩
    · exact IsGroupoid.all_isIso _
    · exact ⟨⟨fun i => inv (φ.snd i), funext fun i => IsIso.hom_inv_id (φ.snd i),
        funext fun i => IsIso.inv_hom_id (φ.snd i)⟩⟩
  have hM : IsRepresentableWith (HoldsViaSome @Smooth) M :=
    isRepresentableWith_of_iso (TauCeti.Stack.twoFiberProduct.liftCompFst.{u+1,u} v h M w d)
      (IsRepresentableWith.comp_equivalence E
        (twoFiberProductFst_isRepresentableWith_gen v h hV hs.1 hs))
  exact isRepresentableWith_of_iso e (compositionRepresentableSmooth q _ hq
    ((isRepresentableWith_vcomp_equivalence_hom_iff _ rep M).mp hM))

end HodgeAtoms.Stack
