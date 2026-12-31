module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cotangent_descent_object
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.stack_identity_representable
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_module_pullback_conservative.relativeCotangentAugmentation_L_iso_f_u
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.sheaf_valued_site_morphism_public.f_u_faithful
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cotangent_augmented_topos.relative_cotangent_etale_pullback_reflecting

public section

namespace HodgeAtoms.Stack

open CategoryTheory Bicategory CategoryTheory.Limits TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

universe u

/-- The inverse image of sheaves of types along the ringed augmentation of the
Čech presentation of a smooth atlas is faithful. -/
@[blueprint "relative_dm_cotangent_module_pullback_conservative.geometric_faithful"]
theorem relativeCotangentAugmentation_geometricFaithful
    {X : StackInGroupoids.{u}} (hX : IsDeligneMumford X)
    (a : SmoothAtlas X.toSchPseudofunctor) :
    ((relativeCotangentAugmentation hX.isAlgebraicStack
        (𝟙 X.toSchPseudofunctor) (stackIdentity_isRepresentable X) a hX).geometric.L).Faithful := by
  classical
  set J := etaleTopology X.toSchPseudofunctor with hJ
  set ε := relativeCotangentAugmentation hX.isAlgebraicStack
    (𝟙 X.toSchPseudofunctor) (stackIdentity_isRepresentable X) a hX with hε
  set K := SimplicialSpaceEtaleSite.topology (strictifyRepresentedDiagram
    (relativeCechDiagram.{u + 1, u, u, u + 1} (C := AlgebraicGeometry.Scheme.{u})
      (𝟙 X.toSchPseudofunctor) a.map)
    (fun n => (relativeCechAlgebraicSpaceModels hX.isAlgebraicStack
      (𝟙 X.toSchPseudofunctor) (stackIdentity_isRepresentable X) a n).1.1)
    (fun n => (relativeCechAlgebraicSpaceModels hX.isAlgebraicStack
      (𝟙 X.toSchPseudofunctor) (stackIdentity_isRepresentable X) a n).1.2)) with hK
  set uFunc := relativeCechEtalePullbackFunctor hX.isAlgebraicStack
    (𝟙 X.toSchPseudofunctor) (stackIdentity_isRepresentable X) a hX with huFunc
  haveI : HasWeakSheafify K (Type (u + 1)) := (@instHasSheafifyType _ _ K).isRightAdjoint
  haveI : HasColimitsOfSize.{u + 1, u + 1} (Sheaf K (Type (u + 1))) :=
    Sheaf.instHasColimitsOfSize
  haveI : HasBinaryProducts (AlgebraicSpaceEtaleObject X.toSchPseudofunctor) :=
    etaleSite_hasBinaryProducts X hX
  haveI : HasPullbacks (AlgebraicSpaceEtaleObject X.toSchPseudofunctor) :=
    etaleSite_hasPullbacks X.toSchPseudofunctor
  haveI : PreservesLimitsOfShape (Discrete Limits.WalkingPair) uFunc :=
    (relativeCechEtalePullbackFunctor_preservesLimits hX.isAlgebraicStack
      (𝟙 X.toSchPseudofunctor) (stackIdentity_isRepresentable X) a hX).1
  haveI : PreservesLimitsOfShape Limits.WalkingCospan uFunc :=
    (relativeCechEtalePullbackFunctor_preservesLimits hX.isAlgebraicStack
      (𝟙 X.toSchPseudofunctor) (stackIdentity_isRepresentable X) a hX).2
  obtain ⟨h_sieve, hglob⟩ := relativeCechEtalePullbackFunctor_covering hX.isAlgebraicStack
    (𝟙 X.toSchPseudofunctor) (stackIdentity_isRepresentable X) a hX
  haveI : Epi (Limits.Sigma.desc fun V : AlgebraicSpaceEtaleObject X.toSchPseudofunctor =>
    Limits.terminal.from (uFunc.obj V)) := hglob
  have h_reflect := relativeCechEtalePullbackFunctor_reflects_covering hX.isAlgebraicStack
    (𝟙 X.toSchPseudofunctor) (stackIdentity_isRepresentable X) a hX
  haveI : (f_u J K uFunc h_sieve).L.Faithful := f_u_faithful J K uFunc h_sieve h_reflect
  obtain ⟨e⟩ := relativeCotangentAugmentation_L_iso_f_u hX a
  -- The counit identification of a sheaf with its sheafification.
  set κ : ∀ F : Sheaf J (Type (u + 1)),
      (presheafToSheaf J (Type (u + 1))).obj (F.obj) ≅ F :=
    fun F => ((sheafificationNatIso J (Type (u + 1))).app F).symm with hκ
  have hκnat : ∀ {F G : Sheaf J (Type (u + 1))} (f : F ⟶ G),
      (presheafToSheaf J (Type (u + 1))).map f.hom ≫ (κ G).hom = (κ F).hom ≫ f := by
    intro F G f
    have h := (sheafificationNatIso J (Type (u + 1))).hom.naturality f
    simp only [Functor.id_map, Functor.comp_map] at h
    change f ≫ ((sheafificationNatIso J (Type (u + 1))).app G).hom =
      ((sheafificationNatIso J (Type (u + 1))).app F).hom ≫
        (presheafToSheaf J (Type (u + 1))).map f.hom at h
    symm
    change ((sheafificationNatIso J (Type (u + 1))).app F).inv ≫ f =
      (presheafToSheaf J (Type (u + 1))).map f.hom ≫
        ((sheafificationNatIso J (Type (u + 1))).app G).inv
    rw [Iso.inv_comp_eq, ← Category.assoc, ← h, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  refine ⟨?_⟩
  intro F G f g hfg
  have hA : ε.geometric.L.map ((presheafToSheaf J (Type (u + 1))).map f.hom) =
      ε.geometric.L.map ((presheafToSheaf J (Type (u + 1))).map g.hom) := by
    refine (cancel_mono (ε.geometric.L.map (κ G).hom)).mp ?_
    rw [← ε.geometric.L.map_comp, ← ε.geometric.L.map_comp, hκnat f, hκnat g,
      ε.geometric.L.map_comp, ε.geometric.L.map_comp, hfg]
  have hB : (f_u J K uFunc h_sieve).L.map ((presheafToSheaf J (Type (u + 1))).map f.hom) =
      (f_u J K uFunc h_sieve).L.map ((presheafToSheaf J (Type (u + 1))).map g.hom) :=
    (cancel_mono (e.inv.app G.obj)).mp
      ((e.inv.naturality f.hom).trans
        ((congrArg (e.inv.app F.obj ≫ ·) hA).trans (e.inv.naturality g.hom).symm))
  have hC : (presheafToSheaf J (Type (u + 1))).map f.hom =
      (presheafToSheaf J (Type (u + 1))).map g.hom :=
    (f_u J K uFunc h_sieve).L.map_injective hB
  refine (cancel_epi (κ F).hom).mp ?_
  rw [← hκnat f, ← hκnat g, hC]

end HodgeAtoms.Stack
