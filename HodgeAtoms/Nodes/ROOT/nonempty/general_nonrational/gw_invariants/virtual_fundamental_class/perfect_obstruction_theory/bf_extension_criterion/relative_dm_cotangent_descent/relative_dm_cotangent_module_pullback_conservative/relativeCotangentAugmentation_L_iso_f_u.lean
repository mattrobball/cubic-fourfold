module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cotangent_cech_square.lift_identification
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cotangent_augmented_topos.relative_cotangent_etale_pullback_covering
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cotangent_augmented_topos.relative_cotangent_etale_pullback_limits
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cotangent_augmented_topos.f_u_representable_eval
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.stack_identity_representable

public import HodgeAtoms.Nodes.def.stack_layer.users.relative_duality.source_site_binary_products
public import HodgeAtoms.Nodes.def.stack_layer.users.relative_duality.source_site_pullbacks

public section

namespace HodgeAtoms.Stack

open CategoryTheory Bicategory CategoryTheory.Limits TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

universe u

/-- After sheafification of presheaves, the inverse image along the ringed
augmentation of the Čech presentation of a smooth atlas is the left Kan extension
functor defining `f_u` for the Čech pullback functor: both are the pointwise left
Kan extension of that functor along Yoneda. -/
@[blueprint "relative_dm_cotangent_module_pullback_conservative.geometric_iso_f_u"]
theorem relativeCotangentAugmentation_L_iso_f_u
    {X : StackInGroupoids.{u}} (hX : IsDeligneMumford X)
    (a : SmoothAtlas X.toSchPseudofunctor) :
    let D := strictifyRepresentedDiagram
      (relativeCechDiagram.{u + 1, u, u, u + 1} (C := AlgebraicGeometry.Scheme.{u})
        (𝟙 X.toSchPseudofunctor) a.map)
      (fun n => (relativeCechAlgebraicSpaceModels hX.isAlgebraicStack
        (𝟙 X.toSchPseudofunctor) (stackIdentity_isRepresentable X) a n).1.1)
      (fun n => (relativeCechAlgebraicSpaceModels hX.isAlgebraicStack
        (𝟙 X.toSchPseudofunctor) (stackIdentity_isRepresentable X) a n).1.2)
    let K := SimplicialSpaceEtaleSite.topology D
    letI : HasWeakSheafify K (Type (u + 1)) := (@instHasSheafifyType _ _ K).isRightAdjoint
    letI : HasColimitsOfSize.{u + 1, u + 1} (Sheaf K (Type (u + 1))) :=
      Sheaf.instHasColimitsOfSize
    let uFunc := relativeCechEtalePullbackFunctor hX.isAlgebraicStack
      (𝟙 X.toSchPseudofunctor) (stackIdentity_isRepresentable X) a hX
    letI : PreservesLimitsOfShape (Discrete Limits.WalkingPair) uFunc :=
      (relativeCechEtalePullbackFunctor_preservesLimits hX.isAlgebraicStack
        (𝟙 X.toSchPseudofunctor) (stackIdentity_isRepresentable X) a hX).1
    letI : PreservesLimitsOfShape Limits.WalkingCospan uFunc :=
      (relativeCechEtalePullbackFunctor_preservesLimits hX.isAlgebraicStack
        (𝟙 X.toSchPseudofunctor) (stackIdentity_isRepresentable X) a hX).2
    let hcov := relativeCechEtalePullbackFunctor_covering hX.isAlgebraicStack
      (𝟙 X.toSchPseudofunctor) (stackIdentity_isRepresentable X) a hX
    letI : Epi (Limits.Sigma.desc fun V : AlgebraicSpaceEtaleObject X.toSchPseudofunctor =>
      Limits.terminal.from (uFunc.obj V)) := hcov.2
    letI : Limits.HasBinaryProducts (AlgebraicSpaceEtaleObject X.toSchPseudofunctor) :=
      etaleSite_hasBinaryProducts X hX
    letI : Limits.HasPullbacks (AlgebraicSpaceEtaleObject X.toSchPseudofunctor) :=
      etaleSite_hasPullbacks X.toSchPseudofunctor
    Nonempty ((presheafToSheaf (etaleTopology X.toSchPseudofunctor) (Type (u + 1)) ⋙
        (relativeCotangentAugmentation hX.isAlgebraicStack
          (𝟙 X.toSchPseudofunctor) (stackIdentity_isRepresentable X) a hX).geometric.L) ≅
      (presheafToSheaf (etaleTopology X.toSchPseudofunctor) (Type (u + 1)) ⋙
        (f_u (etaleTopology X.toSchPseudofunctor) K uFunc hcov.1).L)) := by
  intro D K uFunc
  classical
  haveI : HasWeakSheafify K (Type (u + 1)) := (@instHasSheafifyType _ _ K).isRightAdjoint
  haveI : HasColimitsOfSize.{u + 1, u + 1} (Sheaf K (Type (u + 1))) :=
    Sheaf.instHasColimitsOfSize
  haveI : HasBinaryProducts (AlgebraicSpaceEtaleObject X.toSchPseudofunctor) :=
    etaleSite_hasBinaryProducts X hX
  haveI : HasPullbacks (AlgebraicSpaceEtaleObject X.toSchPseudofunctor) :=
    etaleSite_hasPullbacks X.toSchPseudofunctor
  haveI : PreservesLimitsOfShape (Discrete WalkingPair) uFunc :=
    (relativeCechEtalePullbackFunctor_preservesLimits hX.isAlgebraicStack
      (𝟙 X.toSchPseudofunctor) (stackIdentity_isRepresentable X) a hX).1
  haveI : PreservesLimitsOfShape WalkingCospan uFunc :=
    (relativeCechEtalePullbackFunctor_preservesLimits hX.isAlgebraicStack
      (𝟙 X.toSchPseudofunctor) (stackIdentity_isRepresentable X) a hX).2
  obtain ⟨h_sieve, hglob⟩ := relativeCechEtalePullbackFunctor_covering hX.isAlgebraicStack
    (𝟙 X.toSchPseudofunctor) (stackIdentity_isRepresentable X) a hX
  haveI : Epi (Sigma.desc fun V : AlgebraicSpaceEtaleObject X.toSchPseudofunctor =>
    terminal.from (uFunc.obj V)) := hglob
  set J := etaleTopology X.toSchPseudofunctor with hJ
  set ε := relativeCotangentAugmentation hX.isAlgebraicStack
    (𝟙 X.toSchPseudofunctor) (stackIdentity_isRepresentable X) a hX with hε
  haveI : (presheafToSheaf J (Type (u + 1))).IsLeftAdjoint :=
    (sheafificationAdjunction J (Type (u + 1))).isLeftAdjoint
  haveI : ε.geometric.L.IsLeftAdjoint := ε.geometric.adj.isLeftAdjoint
  haveI : (f_u J K uFunc h_sieve).L.IsLeftAdjoint := (f_u J K uFunc h_sieve).adj.isLeftAdjoint
  -- Representable identifications for the augmentation inverse image.
  set eV : ∀ V : AlgebraicSpaceEtaleObject X.toSchPseudofunctor,
      ε.geometric.L.obj ((presheafToSheaf J (Type (u + 1))).obj (yoneda.obj V)) ≅
        uFunc.obj V :=
    fun V => (fullyFaithfulSheafToPresheaf K (Type (u + 1))).preimageIso
      (relativeCechLiftIdentification hX.isAlgebraicStack (𝟙 X.toSchPseudofunctor)
        (stackIdentity_isRepresentable X) a hX V) with heV
  have key₁ : ∀ {V W : AlgebraicSpaceEtaleObject X.toSchPseudofunctor} (k : V ⟶ W),
      (eV V).inv ≫ ε.geometric.L.map ((presheafToSheaf J (Type (u + 1))).map
        (yoneda.map k)) ≫ (eV W).hom = uFunc.map k := by
    intro V W k
    apply (fullyFaithfulSheafToPresheaf K (Type (u + 1))).map_injective
    ext U p
    have hspec := (relativeCechLiftIdentification_spec hX.isAlgebraicStack
      (𝟙 X.toSchPseudofunctor) (stackIdentity_isRepresentable X) a hX).1 k U.unop p
    exact hspec
  -- Representable identifications for `f_u`.
  set ηV : ∀ V : AlgebraicSpaceEtaleObject X.toSchPseudofunctor,
      (f_u J K uFunc h_sieve).L.obj ((presheafToSheaf J (Type (u + 1))).obj
        (yoneda.obj V)) ≅ uFunc.obj V :=
    fun V => inverse_image_sheafified_representable J K uFunc h_sieve V with hηV
  have key₂ : ∀ {V W : AlgebraicSpaceEtaleObject X.toSchPseudofunctor} (k : V ⟶ W),
      (ηV V).inv ≫ (f_u J K uFunc h_sieve).L.map ((presheafToSheaf J (Type (u + 1))).map
        (yoneda.map k)) ≫ (ηV W).hom = uFunc.map k :=
    fun k => (f_u_representable_eval J K uFunc h_sieve).1 k
  -- The two extension transformations.
  set F₁ : ((AlgebraicSpaceEtaleObject X.toSchPseudofunctor)ᵒᵖ ⥤ Type (u + 1)) ⥤
      Sheaf K (Type (u + 1)) := presheafToSheaf J (Type (u + 1)) ⋙ ε.geometric.L with hF₁
  set F₂ : ((AlgebraicSpaceEtaleObject X.toSchPseudofunctor)ᵒᵖ ⥤ Type (u + 1)) ⥤
      Sheaf K (Type (u + 1)) :=
    presheafToSheaf J (Type (u + 1)) ⋙ (f_u J K uFunc h_sieve).L with hF₂
  set α₁i : uFunc ≅ yoneda ⋙ F₁ := NatIso.ofComponents (fun V => (eV V).symm) (by
    intro V W k
    refine (cancel_mono ((eV W).hom)).mp ?_
    change (uFunc.map k ≫ (eV W).inv) ≫ (eV W).hom =
      ((eV V).inv ≫ ε.geometric.L.map ((presheafToSheaf J (Type (u + 1))).map
        (yoneda.map k))) ≫ (eV W).hom
    rw [Category.assoc, Iso.inv_hom_id, Category.comp_id]
    exact (key₁ k).symm) with hα₁i
  set α₂i : uFunc ≅ yoneda ⋙ F₂ := NatIso.ofComponents (fun V => (ηV V).symm) (by
    intro V W k
    refine (cancel_mono ((ηV W).hom)).mp ?_
    change (uFunc.map k ≫ (ηV W).inv) ≫ (ηV W).hom =
      ((ηV V).inv ≫ (f_u J K uFunc h_sieve).L.map ((presheafToSheaf J (Type (u + 1))).map
        (yoneda.map k))) ≫ (ηV W).hom
    rw [Category.assoc, Iso.inv_hom_id, Category.comp_id]
    exact (key₂ k).symm) with hα₂i
  -- A colimit-preserving functor with isomorphic components over Yoneda is a
  -- pointwise left Kan extension, by density of Yoneda.
  have hpointwise : ∀ (F : ((AlgebraicSpaceEtaleObject X.toSchPseudofunctor)ᵒᵖ ⥤
        Type (u + 1)) ⥤ Sheaf K (Type (u + 1)))
      (αi : uFunc ≅ yoneda ⋙ F) [F.IsLeftAdjoint],
      (Functor.LeftExtension.mk F αi.hom).IsPointwiseLeftKanExtension := by
    intro F αi _
    intro P
    have hdense : Limits.IsColimit
        ((Functor.LeftExtension.mk (𝟭 _) (yoneda.rightUnitor).inv).coconeAt P) :=
      denseAtYoneda P
    have hmap := Limits.isColimitOfPreserves F hdense
    apply (Limits.IsColimit.equivOfNatIsoOfIso
      (Functor.isoWhiskerLeft (CostructuredArrow.proj yoneda P) αi)
      ((Functor.LeftExtension.mk F αi.hom).coconeAt P)
      (F.mapCocone ((Functor.LeftExtension.mk (𝟭 _) (yoneda.rightUnitor).inv).coconeAt P))
      (Limits.Cocone.ext (Iso.refl _) (fun X => by
        simp [Functor.LeftExtension.coconeAt, Category.assoc]))).symm hmap
  haveI : F₁.IsLeftKanExtension α₁i.hom := (hpointwise F₁ α₁i).isLeftKanExtension
  haveI : F₂.IsLeftKanExtension α₂i.hom := (hpointwise F₂ α₂i).isLeftKanExtension
  exact ⟨Functor.leftKanExtensionUnique F₁ α₁i.hom F₂ α₂i.hom⟩

end HodgeAtoms.Stack
