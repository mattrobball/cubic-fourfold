module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.smooth_atlas
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.definition_bundle_public.dmFiniteTypeProperStacks
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.definition_bundle_public.dmFiniteTypeProperStacks.api
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.atlas_str
import HodgeAtoms.Nodes.«def».stack_layer.space_rep_swap.api
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.hom_eq
import HodgeAtoms.Nodes.«def».stack_layer.users.prestable_curves.smooth_artin_stack_definition
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composition_representable_smooth
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points_public.objOf
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.point_trans_public.pointTrans
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.lft_descends_along_flat_lfp_surjective
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_common_refinement
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.stable_map_intrinsic_relative_normal_cone_from_pieces.dm_to_artin_relative_cone_embedding_charts.atlas_lifts

/-! # An étale chart lifted to a smooth atlas of the target is locally of finite type -/

public section

open CategoryTheory Opposite AlgebraicGeometry Limits TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

attribute [local instance] CategoryTheory.uliftCategory

private lemma holdsViaSome_of_eqToHom_comp {P : MorphismProperty Scheme.{u}}
    {F F' : SchemePresheaf.{u}} (e : F = F') {T : Scheme.{u}} (r : F' ⟶ yoneda.obj T)
    (h : HoldsViaSome P (eqToHom e ≫ r)) : HoldsViaSome P r := by
  subst e
  rwa [eqToHom_refl, Category.id_comp] at h

private lemma app_id_eq_preimage {F : SchemePresheaf.{u}} {V U : Scheme.{u}}
    (a : yoneda.obj V ⟶ F) (r : F ⟶ yoneda.obj U) :
    r.app (op V) (a.app (op V) (𝟙 V)) = yoneda.preimage (a ≫ r) := by
  conv_rhs => rw [← Category.id_comp (yoneda.preimage (a ≫ r))]
  change (a ≫ r).app (op V) (𝟙 V) = (yoneda.map (yoneda.preimage (a ≫ r))).app (op V) (𝟙 V)
  rw [yoneda.map_preimage]

/-- Let `p : X ⟶ S`, let `A` be a smooth atlas of `S` with `X ×_S A.U` locally of finite type
over `A.U`, and let `m : h_W ⟶ X` be étale. A morphism `g : W ⟶ A.U` lifting `p ∘ m` is locally
of finite type. -/
theorem locallyOfFiniteType_of_etale_atlas_lift {X S : StackInGroupoids.{u}}
    (p : StackInGroupoids.Hom X S) (A : SmoothAtlas S.toSchPseudofunctor)
    (hLft : dmFiniteTypeProperStacks.IsLocallyOfFiniteTypeStack
      (⟨twoFibreProductStack p A.map, TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} p A.map⟩ :
        StackOver A.U))
    {W : Scheme.{u}} (m : StackInGroupoids.Hom (schemeStack W) X)
    (hm : IsRepresentableWith (HoldsViaSome @Etale) m) (g : W ⟶ A.U)
    (θ : ∀ (K : Scheme.{u}) (k : K ⟶ W), Nonempty
      ((A.map.app ⟨op K⟩).toFunctor.obj (ULift.up (Discrete.mk (k ≫ g))) ≅
        (p.app ⟨op K⟩).toFunctor.obj
          ((m.app ⟨op K⟩).toFunctor.obj (ULift.up (Discrete.mk k))))) :
    LocallyOfFiniteType g := by
  obtain ⟨-, B, hB⟩ := (dmFiniteTypeProperStacks_isLocallyOfFiniteTypeStack_iff _).mp hLft
  let Z : StackInGroupoids.{u} := twoFibreProductStack p A.map
  let π₁ : Z.toSchPseudofunctor.StrongTrans X.toSchPseudofunctor :=
    TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} p A.map
  have hπSm : IsRepresentableWith (HoldsViaSome @Smooth) π₁ :=
    twoFibreProductFst_isRepresentableWith p A.map A.isSmooth
  have hπSu : IsRepresentableWith (HoldsViaSome @Surjective) π₁ :=
    twoFibreProductFst_isRepresentableWith p A.map A.isSurjective
  let f : (schemeStack B.U).toSchPseudofunctor.StrongTrans X.toSchPseudofunctor :=
    B.map.vcomp π₁
  have hf : IsRepresentableWith (HoldsViaSome @Smooth) f :=
    compositionRepresentableSmooth _ _ B.isSmooth hπSm
  obtain ⟨R, π, hπ⟩ := hm.2.2 B.U f
  let q : π.U ⟶ W := yoneda.preimage (π.a ≫ R.toSource)
  let β : π.U ⟶ B.U := yoneda.preimage (π.a ≫ R.toBase)
  have hβ : Etale β := hπ
  have hq : Smooth q := by
    obtain ⟨R', hR'⟩ := hf.2.2 W m
    have h1 : HoldsViaSome @Smooth R.swap.toBase :=
      (representation_invariance (Or.inl rfl) R' R.swap).mp hR'
    rw [R.swap_toBase] at h1
    have h2 := holdsViaSome_of_eqToHom_comp R.swap_space R.toSource h1
    exact (holdsViaSome_iff_holdsViaEvery (Or.inl rfl) R.isAlgebraicSpace R.toSource).mp h2 π
  have hqs : Surjective q := by
    obtain ⟨R₂, π₂, h₂⟩ := hπSu.2.2 W m
    let γ₂ : π₂.U ⟶ W := yoneda.preimage (π₂.a ≫ R₂.toBase)
    have hγ₂ : Surjective γ₂ := h₂
    let c₂ := R₂.objOf (π₂.a.app (op π₂.U) (𝟙 π₂.U))
    have hc₂ : c₂.snd = ULift.up (Discrete.mk γ₂) :=
      congrArg (fun k : π₂.U ⟶ W => ULift.up (Discrete.mk k)) (app_id_eq_preimage π₂.a R₂.toBase)
    obtain ⟨R₃, π₃, h₃⟩ := B.isSurjective.2.2 π₂.U (pointTrans Z.toSchPseudofunctor π₂.U c₂.fst)
    let γ₃ : π₃.U ⟶ π₂.U := yoneda.preimage (π₃.a ≫ R₃.toBase)
    have hγ₃ : Surjective γ₃ := h₃
    let α₃ : π₃.U ⟶ B.U := yoneda.preimage (π₃.a ≫ R₃.toSource)
    let c₃ := R₃.objOf (π₃.a.app (op π₃.U) (𝟙 π₃.U))
    have hc₃f : c₃.fst = ULift.up (Discrete.mk α₃) :=
      congrArg (fun k : π₃.U ⟶ B.U => ULift.up (Discrete.mk k)) (app_id_eq_preimage π₃.a R₃.toSource)
    have hc₃s : c₃.snd = ULift.up (Discrete.mk γ₃) :=
      congrArg (fun k : π₃.U ⟶ π₂.U => ULift.up (Discrete.mk k)) (app_id_eq_preimage π₃.a R₃.toBase)
    have i₃ : (B.map.app ⟨op π₃.U⟩).toFunctor.obj (ULift.up (Discrete.mk α₃)) ≅
        (Z.toSchPseudofunctor.map γ₃.op.toLoc).toFunctor.obj c₂.fst :=
      (B.map.app ⟨op π₃.U⟩).toFunctor.mapIso (eqToIso hc₃f.symm) ≪≫ c₃.iso ≪≫
        eqToIso (congrArg ((pointTrans Z.toSchPseudofunctor π₂.U c₂.fst).app
          ⟨op π₃.U⟩).toFunctor.obj hc₃s)
    have j : (m.app ⟨op π₃.U⟩).toFunctor.obj (ULift.up (Discrete.mk (γ₃ ≫ γ₂))) ≅
        (f.app ⟨op π₃.U⟩).toFunctor.obj (ULift.up (Discrete.mk α₃)) :=
      (Cat.Hom.toNatIso (m.naturality γ₃.op.toLoc)).app (ULift.up (Discrete.mk γ₂)) ≪≫
        (X.toSchPseudofunctor.map γ₃.op.toLoc).toFunctor.mapIso
          ((m.app ⟨op π₂.U⟩).toFunctor.mapIso (eqToIso hc₂.symm) ≪≫ c₂.iso.symm) ≪≫
        ((Cat.Hom.toNatIso (π₁.naturality γ₃.op.toLoc)).app c₂.fst).symm ≪≫
        (π₁.app ⟨op π₃.U⟩).toFunctor.mapIso i₃.symm
    obtain ⟨s, hs, -⟩ := R.exists_map_of_iso (γ₃ ≫ γ₂) α₃ j
    obtain ⟨V, w, v, _, _, hv⟩ := π.exists_etale_surjective_lift s
    have hcomp : v ≫ q = w ≫ γ₃ ≫ γ₂ := by
      apply yoneda.map_injective
      rw [yoneda.map_comp, yoneda.map_comp w, yoneda.map_preimage, ← Category.assoc, hv,
        Category.assoc, hs]
    have : Surjective (v ≫ q) := by rw [hcomp]; infer_instance
    exact Surjective.of_comp v q
  let σ : B.U ⟶ A.U :=
    (⟨Z, TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} p A.map⟩ : StackOver A.U).atlasStr B
  have : LocallyOfFiniteType σ := hB
  let c := R.objOf (π.a.app (op π.U) (𝟙 π.U))
  have hcf : c.fst = ULift.up (Discrete.mk q) :=
    congrArg (fun k : π.U ⟶ W => ULift.up (Discrete.mk k)) (app_id_eq_preimage π.a R.toSource)
  have hcs : c.snd = ULift.up (Discrete.mk β) :=
    congrArg (fun k : π.U ⟶ B.U => ULift.up (Discrete.mk k)) (app_id_eq_preimage π.a R.toBase)
  let z := (B.map.app ⟨op π.U⟩).toFunctor.obj (ULift.up (Discrete.mk β))
  have i₁ : (m.app ⟨op π.U⟩).toFunctor.obj (ULift.up (Discrete.mk q)) ≅ z.fst :=
    (m.app ⟨op π.U⟩).toFunctor.mapIso (eqToIso hcf.symm) ≪≫ c.iso ≪≫
      eqToIso (congrArg (f.app ⟨op π.U⟩).toFunctor.obj hcs)
  have hz : z.snd = ULift.up (Discrete.mk (β ≫ σ)) := by
    let one : (schemeStack B.U).toSchPseudofunctor.obj ⟨op B.U⟩ := ULift.up (Discrete.mk (𝟙 B.U))
    have n := (Cat.Hom.toNatIso (B.map.naturality β.op.toLoc)).app one
    have h1 : ((schemeStack B.U).toSchPseudofunctor.map β.op.toLoc).toFunctor.obj one =
        ULift.up (Discrete.mk β) :=
      congrArg (fun k : π.U ⟶ B.U => ULift.up (Discrete.mk k)) (Category.comp_id β)
    have n' : z ≅ (Z.toSchPseudofunctor.map β.op.toLoc).toFunctor.obj
        ((B.map.app ⟨op B.U⟩).toFunctor.obj one) :=
      (B.map.app ⟨op π.U⟩).toFunctor.mapIso (eqToIso h1.symm) ≪≫ n
    exact congrArg (fun k : π.U ⟶ A.U => ULift.up (Discrete.mk k))
      (hom_eq (yoneda.obj A.U) n'.hom.snd)
  obtain ⟨θq⟩ := θ π.U q
  have : LocallyOfFiniteType (q ≫ g) :=
    locallyOfFiniteType_of_smooth_lifts A.map A.isSmooth (β ≫ σ) (q ≫ g)
      ((A.map.app ⟨op π.U⟩).toFunctor.mapIso (eqToIso hz.symm) ≪≫ z.iso.symm ≪≫
        (p.app ⟨op π.U⟩).toFunctor.mapIso i₁.symm ≪≫ θq.symm)
  exact lft_descends_along_flat_lfp_surjective q g this

end HodgeAtoms.Stack
