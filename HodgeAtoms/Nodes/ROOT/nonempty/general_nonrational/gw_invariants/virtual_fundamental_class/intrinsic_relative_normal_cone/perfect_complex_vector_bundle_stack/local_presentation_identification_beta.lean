module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.flat_slice_vector_module_base_change
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.cochain_double_functor
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_symmetric_monoidal.child1_pullback_counit
public import TauCeti.AlgebraicGeometry.VectorBundle.Dual.Bidual
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.big_flat_to_small_etale_ringed_topos
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.geometric_chart_comparison_is_iso.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.derived_sheaf_locally_small
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.derived_slice_module_restriction_comp
public import Mathlib.Algebra.Homology.DerivedCategory.ExactFunctor
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Exactness
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.dm_stack_dual_complex_public.DmStackDualComplex
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.derived_sheaf_monoidal_closed_public.derivedSheafMonoidalClosed
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.chart_slice_module_direct_image_base_change
public import Mathlib.AlgebraicGeometry.Artinian
public import Mathlib.CategoryTheory.Monoidal.Closed.FunctorToTypes
public import Mathlib.CategoryTheory.Sites.CartesianClosed

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry MonoidalClosed
open TauCeti.AlgebraicGeometry
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms.Stack

attribute [local instance] HasDerivedCategory.standard

/-- The square for `localPresentation_betaDual`: the two composites built from
the inverse pullback-dual isomorphisms and the components of `β` at the duals
of `P.right` and `P.left` agree, by naturality of `pullbackDualIso` inverted
and naturality of `β`. -/
private theorem localPresentation_betaDual_square
    {V V' : Scheme} (f : V' ⟶ V)
    {B B' : Type*} [Category B] [Category B']
    {G : FiniteLocallyFreeSheaf V ⥤ B} {G' : FiniteLocallyFreeSheaf V' ⥤ B'}
    {s : B ⥤ B'} (β : FiniteLocallyFreeSheaf.pullback f ⋙ G' ≅ G ⋙ s)
    (P : Arrow (FiniteLocallyFreeSheaf V)) :
    (G'.map (FiniteLocallyFreeSheaf.pullbackDualIso f P.right).inv ≫
        β.hom.app ((FiniteLocallyFreeSheaf.dualFunctor (X := V)).obj (op P.right))) ≫
      (G ⋙ s).map ((FiniteLocallyFreeSheaf.dualFunctor (X := V)).map P.hom.op) =
    G'.map ((FiniteLocallyFreeSheaf.dualFunctor (X := V')).map
        ((FiniteLocallyFreeSheaf.pullback f).map P.hom).op) ≫
      (G'.map (FiniteLocallyFreeSheaf.pullbackDualIso f P.left).inv ≫
        β.hom.app ((FiniteLocallyFreeSheaf.dualFunctor (X := V)).obj (op P.left))) := by
  have hn := FiniteLocallyFreeSheaf.pullbackDualIso_naturality f P.hom
  have key : ∀ {X Y Z W : FiniteLocallyFreeSheaf V'} (i : X ≅ Y) (j : Z ≅ W)
      {a : Z ⟶ X} {b : W ⟶ Y}, a ≫ i.hom = j.hom ≫ b →
      b ≫ i.inv = j.inv ≫ a := by
    intro X Y Z W i j a b h
    rw [Iso.comp_inv_eq, Category.assoc, h, ← Category.assoc, Iso.inv_hom_id,
      Category.id_comp]
  have hinv := key (FiniteLocallyFreeSheaf.pullbackDualIso f P.left)
    (FiniteLocallyFreeSheaf.pullbackDualIso f P.right) hn
  have hβ := β.hom.naturality
    ((FiniteLocallyFreeSheaf.dualFunctor (X := V)).map P.hom.op)
  refine (Category.assoc _ _ _).trans ?_
  refine Eq.trans (congrArg (fun t =>
    G'.map (FiniteLocallyFreeSheaf.pullbackDualIso f P.right).inv ≫ t) hβ.symm) ?_
  refine Eq.trans (Category.assoc _ _ _).symm ?_
  refine Eq.trans (congrArg (fun t => t ≫
    β.hom.app ((FiniteLocallyFreeSheaf.dualFunctor (X := V)).obj (op P.left))) ?_)
    (Category.assoc _ _ _)
  exact (G'.map_comp _ _).symm.trans
    ((congrArg G'.map hinv.symm).trans (G'.map_comp _ _))

/-- The transpose (`βDual`) part of `localPresentation_identification_beta`,
generalised over the base-change isomorphism `β`: for a presentation arrow
`P`, the flat realization of the transpose of its pullback is isomorphic to
the restriction of the flat realization of its transpose, componentwise the
inverse pullback-dual isomorphism followed by `β` at the dual. -/
private theorem localPresentation_betaDual
    {V V' : Scheme} (f : V' ⟶ V)
    {B B' : Type*} [Category B] [Category B']
    {G : FiniteLocallyFreeSheaf V ⥤ B} {G' : FiniteLocallyFreeSheaf V' ⥤ B'}
    {s : B ⥤ B'} (β : FiniteLocallyFreeSheaf.pullback f ⋙ G' ≅ G ⋙ s)
    (P : Arrow (FiniteLocallyFreeSheaf V)) :
    ∃ βDual : G'.mapArrow.obj
        (Arrow.mk ((FiniteLocallyFreeSheaf.dualFunctor (X := V')).map
          ((FiniteLocallyFreeSheaf.pullback f).mapArrow.obj P).hom.op)) ≅
      s.mapArrow.obj (G.mapArrow.obj
        (Arrow.mk ((FiniteLocallyFreeSheaf.dualFunctor (X := V)).map P.hom.op))),
      βDual.hom.left =
        G'.map (FiniteLocallyFreeSheaf.pullbackDualIso f P.right).inv ≫
          β.hom.app (FiniteLocallyFreeSheaf.dual P.right) ∧
      βDual.hom.right =
        G'.map (FiniteLocallyFreeSheaf.pullbackDualIso f P.left).inv ≫
          β.hom.app (FiniteLocallyFreeSheaf.dual P.left) := by
  exact ⟨Arrow.isoMk
    (G'.mapIso (FiniteLocallyFreeSheaf.pullbackDualIso f P.right).symm ≪≫
      β.app (FiniteLocallyFreeSheaf.dual P.right))
    (G'.mapIso (FiniteLocallyFreeSheaf.pullbackDualIso f P.left).symm ≪≫
      β.app (FiniteLocallyFreeSheaf.dual P.left))
    (localPresentation_betaDual_square f β P), rfl, rfl⟩

universe w t s

/-- Naturality of the geometric chart comparison along a morphism of the indexing
category: the inverse image of the sheafified representable of the source map
followed by the comparison at the target equals the comparison at the source
followed by the sheafified representable of the target map. -/
theorem geometricChartComparison_natural
    {C D : Type w} [SmallCategory C] [SmallCategory D]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D}
    [HasWeakSheafify J (Type w)] [HasWeakSheafify K (Type w)]
    {E : Type t} [Category.{s} E] (p : E ⥤ C) (q : E ⥤ D)
    (v : GeometricMorphism J K)
    (d : v.R ⋙ sheafToPresheaf J (Type w) ⋙
        (Functor.whiskeringLeft _ _ _).obj p.op ≅
      sheafToPresheaf K (Type w) ⋙ (Functor.whiskeringLeft _ _ _).obj q.op)
    (A W : E) (f : A ⟶ W) :
    v.L.map ((presheafToSheaf J (Type w)).map (yoneda.map (p.map f))) ≫
        geometricChartComparison p q v d W =
      geometricChartComparison p q v d A ≫
        (presheafToSheaf K (Type w)).map (yoneda.map (q.map f)) := by
  refine (v.adj.homEquiv _ _).injective ?_
  rw [Adjunction.homEquiv_naturality_left, Adjunction.homEquiv_naturality_right,
    geometricChartComparison_def, geometricChartComparison_def]
  simp only [Equiv.apply_symm_apply]
  refine ((sheafificationAdjunction J (Type w)).homEquiv _ _).injective ?_
  rw [Adjunction.homEquiv_naturality_left, Adjunction.homEquiv_naturality_right]
  simp only [Equiv.apply_symm_apply]
  refine yonedaEquiv.injective ?_
  rw [yonedaEquiv_comp, yonedaEquiv_comp]
  simp only [Equiv.apply_symm_apply, yonedaEquiv_yoneda_map, yonedaEquiv_symm_app]
  set VW : Sheaf K (Type w) :=
    (presheafToSheaf K (Type w)).obj (yoneda.obj (q.obj W)) with hVW
  set VA : Sheaf K (Type w) :=
    (presheafToSheaf K (Type w)).obj (yoneda.obj (q.obj A)) with hVA
  have hd2 : ConcreteCategory.hom ((d.inv.app VW).app (op A))
        (((sheafToPresheaf K (Type w)).obj VW).map (q.map f).op
          (ConcreteCategory.hom
            (((sheafificationAdjunction K (Type w)).unit.app
              (yoneda.obj (q.obj W))).app (op (q.obj W))) (𝟙 (q.obj W))))
      = ((sheafToPresheaf J (Type w)).obj (v.R.obj VW)).map
          (p.map f).op
          (ConcreteCategory.hom ((d.inv.app VW).app (op W))
            (ConcreteCategory.hom
              (((sheafificationAdjunction K (Type w)).unit.app
                (yoneda.obj (q.obj W))).app (op (q.obj W))) (𝟙 (q.obj W)))) :=
    ConcreteCategory.congr_hom ((d.inv.app VW).naturality f.op) _
  have hu2 : ConcreteCategory.hom
        (((sheafificationAdjunction K (Type w)).unit.app
          (yoneda.obj (q.obj W))).app (op (q.obj A))) (q.map f)
      = ((sheafToPresheaf K (Type w)).obj VW).map (q.map f).op
          (ConcreteCategory.hom
            (((sheafificationAdjunction K (Type w)).unit.app
              (yoneda.obj (q.obj W))).app (op (q.obj W))) (𝟙 (q.obj W))) := by
    have h := ConcreteCategory.congr_hom
      (((sheafificationAdjunction K (Type w)).unit.app
          (yoneda.obj (q.obj W))).naturality (q.map f).op)
      (𝟙 (q.obj W))
    simpa using h
  have hu1 : ConcreteCategory.hom
        (((sheafificationAdjunction K (Type w)).unit.app
          (yoneda.obj (q.obj W))).app (op (q.obj A))) (q.map f)
      = ConcreteCategory.hom
          (((sheafToPresheaf K (Type w)).map
            ((presheafToSheaf K (Type w)).map (yoneda.map (q.map f)))).app
          (op (q.obj A)))
          (ConcreteCategory.hom
            (((sheafificationAdjunction K (Type w)).unit.app
              (yoneda.obj (q.obj A))).app (op (q.obj A))) (𝟙 (q.obj A))) := by
    have h := ConcreteCategory.congr_hom
      (NatTrans.congr_app
        ((sheafificationAdjunction K (Type w)).unit.naturality
          (yoneda.map (q.map f))) (op (q.obj A))) (𝟙 (q.obj A))
    simpa only [NatTrans.comp_app_apply, Functor.id_map, Functor.comp_map,
      yoneda_map_app, TypeCat.ofHom_apply, Category.id_comp] using h
  have hd1 : ConcreteCategory.hom ((d.inv.app VW).app (op A))
        (ConcreteCategory.hom
          (((sheafToPresheaf K (Type w)).map
            ((presheafToSheaf K (Type w)).map (yoneda.map (q.map f)))).app
          (op (q.obj A)))
          (ConcreteCategory.hom
            (((sheafificationAdjunction K (Type w)).unit.app
              (yoneda.obj (q.obj A))).app (op (q.obj A))) (𝟙 (q.obj A))))
      = ConcreteCategory.hom
          (((sheafToPresheaf J (Type w)).map (v.R.map ((presheafToSheaf K (Type w)).map (yoneda.map (q.map f))))).app
            (op (p.obj A)))
          (ConcreteCategory.hom ((d.inv.app VA).app (op A))
            (ConcreteCategory.hom
              (((sheafificationAdjunction K (Type w)).unit.app
                (yoneda.obj (q.obj A))).app (op (q.obj A))) (𝟙 (q.obj A)))) :=
    ConcreteCategory.congr_hom (NatTrans.congr_app (d.inv.naturality ((presheafToSheaf K (Type w)).map (yoneda.map (q.map f)))) (op A)) _
  show ((sheafToPresheaf J (Type w)).obj (v.R.obj VW)).map (p.map f).op
        (ConcreteCategory.hom ((d.inv.app VW).app (op W))
          (ConcreteCategory.hom
            (((sheafificationAdjunction K (Type w)).unit.app
              (yoneda.obj (q.obj W))).app (op (q.obj W))) (𝟙 (q.obj W))))
      = ConcreteCategory.hom
          (((sheafToPresheaf J (Type w)).map (v.R.map ((presheafToSheaf K (Type w)).map (yoneda.map (q.map f))))).app
            (op (p.obj A)))
          (ConcreteCategory.hom ((d.inv.app VA).app (op A))
            (ConcreteCategory.hom
              (((sheafificationAdjunction K (Type w)).unit.app
                (yoneda.obj (q.obj A))).app (op (q.obj A))) (𝟙 (q.obj A))))
  rw [← hd2, ← hu2, hu1, hd1]

private noncomputable def mapArrow_comp_iso {C D E : Type*} [Category C] [Category D]
    [Category E] (F : C ⥤ D) (G : D ⥤ E) :
    F.mapArrow ⋙ G.mapArrow ≅ (F ⋙ G).mapArrow :=
  NatIso.ofComponents (fun _ => Iso.refl _) (by
    intro P P' f
    apply Arrow.hom_ext _ _ <;> simp)

private noncomputable def mapArrow_iso_of_comp_iso {C D D' E : Type*} [Category C]
    [Category D] [Category D'] [Category E]
    {F : C ⥤ D} {G : D ⥤ E} {H : C ⥤ D'} {K : D' ⥤ E}
    (e : F ⋙ G ≅ H ⋙ K) :
    F.mapArrow ⋙ G.mapArrow ≅ H.mapArrow ⋙ K.mapArrow :=
  mapArrow_comp_iso F G ≪≫ (Functor.mapArrowFunctor _ _).mapIso e ≪≫
    (mapArrow_comp_iso H K).symm

/-- Along a chart arrow `g : Z' ⟶ Z` (source `Z'`, target `Z`), the etale
realization of the pullback of a presentation on `V Z` is the slice
restriction of its etale realization at `Z` (`βEt`), and the flat realization
of its transpose is the slice restriction of the flat realization of the
transpose (`βDual`), componentwise the inverse pullback-dual isomorphism
followed by the flat vector-module base-change component at `q.map g`.
Step of local_presentation_identification. -/

@[no_expose] def BetaGoal {V V' : Scheme.{0}} (f : V' ⟶ V)
    {B B' C C' : Type*} [Category B] [Category B'] [Category C] [Category C']
    (PFl : FiniteLocallyFreeSheaf V ⥤ B) (PFl' : FiniteLocallyFreeSheaf V' ⥤ B')
    (PEt : FiniteLocallyFreeSheaf V ⥤ C) (PEt' : FiniteLocallyFreeSheaf V' ⥤ C')
    (sFl : B ⥤ B') (sEt : C ⥤ C')
    (βFl : FiniteLocallyFreeSheaf.pullback f ⋙ PFl' ≅ PFl ⋙ sFl) : Prop :=
  ∃ (βEt : (FiniteLocallyFreeSheaf.pullback f).mapArrow ⋙ PEt'.mapArrow ≅
      PEt.mapArrow ⋙ sEt.mapArrow)
    (βDual : ∀ P : Arrow (FiniteLocallyFreeSheaf V),
      PFl'.mapArrow.obj (Arrow.mk ((FiniteLocallyFreeSheaf.dualFunctor (X := V')).map
        ((FiniteLocallyFreeSheaf.pullback f).mapArrow.obj P).hom.op)) ≅
        sFl.mapArrow.obj (PFl.mapArrow.obj
          (Arrow.mk ((FiniteLocallyFreeSheaf.dualFunctor (X := V)).map P.hom.op)))),
    ∀ P : Arrow (FiniteLocallyFreeSheaf V),
      (βDual P).hom.left =
        PFl'.map (FiniteLocallyFreeSheaf.pullbackDualIso f P.right).inv ≫
          βFl.hom.app (FiniteLocallyFreeSheaf.dual P.right) ∧
      (βDual P).hom.right =
        PFl'.map (FiniteLocallyFreeSheaf.pullbackDualIso f P.left).inv ≫
          βFl.hom.app (FiniteLocallyFreeSheaf.dual P.left)

private theorem beta_general {V V' : Scheme.{0}} (f : V' ⟶ V)
    {B B' C C' : Type*} [Category B] [Category B'] [Category C] [Category C']
    (PFl : FiniteLocallyFreeSheaf V ⥤ B) (PFl' : FiniteLocallyFreeSheaf V' ⥤ B')
    (PEt : FiniteLocallyFreeSheaf V ⥤ C) (PEt' : FiniteLocallyFreeSheaf V' ⥤ C')
    (G : B ⥤ C) (G' : B' ⥤ C') (sFl : B ⥤ B') (sEt : C ⥤ C')
    (hPEt : PEt = PFl ⋙ G) (hPEt' : PEt' = PFl' ⋙ G')
    (βFl : FiniteLocallyFreeSheaf.pullback f ⋙ PFl' ≅ PFl ⋙ sFl)
    (hbase : sFl ⋙ G' ≅ G ⋙ sEt) :
    BetaGoal f PFl PFl' PEt PEt' sFl sEt βFl := by
  subst PEt
  subst PEt'
  have e : FiniteLocallyFreeSheaf.pullback f ⋙ (PFl' ⋙ G') ≅
      (PFl ⋙ G) ⋙ sEt :=
    (Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight βFl _ ≪≫
      Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft _ hbase
  refine ⟨mapArrow_iso_of_comp_iso e, ?_, ?_⟩
  · intro P
    simp only [Functor.mapArrow_obj, Arrow.mk_left, Arrow.mk_right]
    exact (localPresentation_betaDual f βFl P).choose
  · intro P
    simp only [Functor.mapArrow_obj, Arrow.mk_left, Arrow.mk_right]
    exact (localPresentation_betaDual f βFl P).choose_spec

set_option backward.isDefEq.respectTransparency false in
/-- Along a chart arrow `g : Z' ⟶ Z` (source `Z'`, target `Z`), the etale
realization of the pullback of a presentation on `V Z` is the slice
restriction of its etale realization at `Z` (`βEt`), and the flat realization
of its transpose is the slice restriction of the flat realization of the
transpose (`βDual`), componentwise the inverse pullback-dual isomorphism
followed by the flat vector-module base-change component at `q.map g`.
Step of local_presentation_identification. -/
@[blueprint "local_presentation_identification_beta"]
theorem localPresentation_identification_beta
    {S : Scheme.{0}}
    (F : Pseudofunctor (LocallyDiscrete (Over S)ᵒᵖ) Cat.{0, 1})
    (hF : ∀ U : (Over S)ᵒᵖ, IsGroupoid (F.obj ⟨U⟩))
    (hStk : F.IsStack (Scheme.fppfTopology.over S))
    (site : @StackBigFlatSite S F (fun T => hF (op T)))
    (hX : IsDeligneMumford (StackOver.ofSlice F hF hStk).X) :
    let X := sliceExtension F
    let R := structureSheafCommRing.{0} X
    let T := site.structureSheafAsSmall.{0, 1, 1}
    let A := SheafOfModules.{1} (ringCatSheaf R)
    letI := derivedSheafLocallySmall (ringCatSheaf R)
    let locA : HasDerivedCategory.{1} A :=
      MorphismProperty.hasLocalizationOfLocallySmall
        (HomologicalComplex.quasiIso A (ComplexShape.up ℤ))
        (@DerivedCategory.Q _ _ _ (HasDerivedCategory.standard A))
    letI := locA
    let B := SheafOfModules.{1} (ringCatSheaf T)
    letI := derivedSheafLocallySmall (ringCatSheaf T)
    let locB : HasDerivedCategory.{1} B :=
      MorphismProperty.hasLocalizationOfLocallySmall
        (HomologicalComplex.quasiIso B (ComplexShape.up ℤ))
        (@DerivedCategory.Q _ _ _ (HasDerivedCategory.standard B))
    letI := locB
    let Charts := InducedCategory (AlgebraicSpaceEtaleObject X)
      (fun Z : SchemeChartEtaleObjectData X => Z.object)
    let q : Charts ⥤ AsSmall.{1} F.CoGrothendieck := schemeChartToBigFlat F ⋙ AsSmall.up
    let p : Charts ⥤ AlgebraicSpaceEtaleObject X := inducedFunctor _
    let b := q ⋙ (AsSmall.down : AsSmall.{1} F.CoGrothendieck ⥤ _) ⋙
      Pseudofunctor.CoGrothendieck.forget F
    let V (Z : Charts) := (b.obj Z).left
    let REt (Z : Charts) := R.over (p.obj Z)
    let RFl (Z : Charts) := T.over (q.obj Z)
    let vData := bigFlatToSmallEtaleRingedTopos_exists F hF hStk site hX
    let v : Sheaf.RingedToposMorphism R T := vData.choose
    let chart (Z : Charts) := vData.choose_spec.choose_spec.choose_spec.2 Z
    let vZ (Z : Charts) : Sheaf.RingedToposMorphism (REt Z) (RFl Z) :=
      (((chart Z).2.some).vA)
    let BFl (Z : Charts) := SheafOfModules.{1} (ringCatSheaf (RFl Z))
    let BEt (Z : Charts) := SheafOfModules.{1} (ringCatSheaf (REt Z))
    let rFl (Z : Charts) := SheafOfModules.overFunctor.{1} (ringCatSheaf T) (q.obj Z)
    let rEt (Z : Charts) := SheafOfModules.overFunctor.{1} (ringCatSheaf R) (p.obj Z)
    letI : ∀ Z, PreservesFiniteLimits (rFl Z) := fun Z =>
      (sliceModuleRestriction_exact (ringCatSheaf T) (q.obj Z)).1.1
    letI : ∀ Z, PreservesFiniteColimits (rFl Z) := fun Z =>
      (sliceModuleRestriction_exact (ringCatSheaf T) (q.obj Z)).1.2
    letI : ∀ Z, PreservesFiniteLimits (rEt Z) := fun Z =>
      (sliceModuleRestriction_exact (ringCatSheaf R) (p.obj Z)).1.1
    letI : ∀ Z, PreservesFiniteColimits (rEt Z) := fun Z =>
      (sliceModuleRestriction_exact (ringCatSheaf R) (p.obj Z)).1.2
    letI : ∀ Z, (rFl Z).Additive := fun Z => { map_add := by intros; rfl }
    letI : ∀ Z, (rEt Z).Additive := fun Z => { map_add := by intros; rfl }
    let restrictFl (Z : Charts) :=
      @Functor.mapDerivedCategory B _ _ (HasDerivedCategory.standard B)
        (BFl Z) _ _ (HasDerivedCategory.standard (BFl Z)) (rFl Z) _ _ _
    let restrictEt (Z : Charts) := (rEt Z).mapDerivedCategory (C₁ := A) (C₂ := BEt Z)
    let Vdata (Z : Charts) := flatSlice_vectorModuleRealizationBundle F site (q.obj Z)
    let G (Z : Charts) := (Vdata Z).functor
    let PFl (Z : Charts) : FiniteLocallyFreeSheaf (V Z) ⥤ BFl Z :=
      FiniteLocallyFreeSheaf.toQuasicoherent (V Z) ⋙ G Z
    let PEt (Z : Charts) : FiniteLocallyFreeSheaf (V Z) ⥤ BEt Z :=
      PFl Z ⋙ Sheaf.moduleDirectImage (vZ Z)
    let chartCounit (Z : Charts) :=
      Sheaf.modulePullbackDirectImageCounit (REt Z) (RFl Z) (vZ Z)
    let Vf (Z : Charts) := FiniteLocallyFreeSheaf.dualFunctor (X := V Z)
    let tr {Z : Charts} (P : Arrow (FiniteLocallyFreeSheaf (V Z))) :=
      Arrow.mk ((Vf Z).map P.hom.op)
    let trMap {Z : Charts} {P P' : Arrow (FiniteLocallyFreeSheaf (V Z))}
        (f : P ⟶ P') : tr P' ⟶ tr P :=
      Arrow.homMk ((Vf Z).map f.right.op) ((Vf Z).map f.left.op) (by
        dsimp [tr]
        rw [← Functor.map_comp, ← Functor.map_comp, ← op_comp, ← op_comp, f.w])
    (∀ {Z Z' : Charts} (g : Z' ⟶ Z),
        let f := (b.map g).left
        let pull := FiniteLocallyFreeSheaf.pullback f
        let sEt := SheafOfModules.overMap.{1} (ringCatSheaf R) (p.map g)
        let sFl := SheafOfModules.overMap.{1} (ringCatSheaf T) (q.map g)
        letI := (sliceModuleRestriction_exact (ringCatSheaf R) (p.obj Z)).2 (p.map g) |>.1
        letI := (sliceModuleRestriction_exact (ringCatSheaf R) (p.obj Z)).2 (p.map g) |>.2
        letI := (sliceModuleRestriction_exact (ringCatSheaf T) (q.obj Z)).2 (q.map g) |>.1
        letI := (sliceModuleRestriction_exact (ringCatSheaf T) (q.obj Z)).2 (q.map g) |>.2
        letI : sEt.Additive := { map_add := by intros; rfl }
        letI : sFl.Additive := { map_add := by intros; rfl }
        let sDEt := sEt.mapDerivedCategory (C₁ := BEt Z) (C₂ := BEt Z')
        let sDFl := sFl.mapDerivedCategory (C₁ := BFl Z) (C₂ := BFl Z')
        let cEt : restrictEt Z ⋙ sDEt ≅ restrictEt Z' :=
          derivedSliceModuleRestrictionComp (ringCatSheaf R) (p.map g)
        let cFl : restrictFl Z ⋙ sDFl ≅ restrictFl Z' :=
          @derivedSliceModuleRestrictionComp _ _ _ (ringCatSheaf T) _ _ (q.map g)
            (HasDerivedCategory.standard B) (HasDerivedCategory.standard (BFl Z))
            (HasDerivedCategory.standard (BFl Z'))
        let βFl := (flatSlice_vectorModuleBaseChange F site (q.map g)).choose;
          (BetaGoal f (PFl Z) (PFl Z') (PEt Z) (PEt Z') sFl sEt βFl)) := by
  intro X R T A locA B locB Charts q p b V REt RFl vData v chart vZ BFl BEt
    rFl rEt restrictFl restrictEt Vdata G PFl PEt chartCounit Vf tr trMap
  intro Z Z' g
  intro f pull sEt sFl
  intro sDEt sDFl cEt cFl βFl
  let d := vData.choose_spec.choose
  have hnat := geometricChartComparison_natural p q v.geometric d Z' Z g
  letI : IsIso (geometricChartComparison p q v.geometric d Z) := (chart Z).1
  letI : IsIso (geometricChartComparison p q v.geometric d Z') := (chart Z').1
  have hbase : sFl ⋙ Sheaf.moduleDirectImage (vZ Z') ≅
      Sheaf.moduleDirectImage (vZ Z) ⋙ sEt :=
    (chartSlice_moduleDirectImage_base_change v (p.map g) (q.map g)
      (geometricChartComparison p q v.geometric d Z)
      (geometricChartComparison p q v.geometric d Z')
      (chart Z).2.some (chart Z').2.some hnat).some
  exact beta_general f (PFl Z) (PFl Z') (PEt Z) (PEt Z')
    (Sheaf.moduleDirectImage (vZ Z)) (Sheaf.moduleDirectImage (vZ Z'))
    sFl sEt rfl rfl βFl hbase

end HodgeAtoms.Stack
