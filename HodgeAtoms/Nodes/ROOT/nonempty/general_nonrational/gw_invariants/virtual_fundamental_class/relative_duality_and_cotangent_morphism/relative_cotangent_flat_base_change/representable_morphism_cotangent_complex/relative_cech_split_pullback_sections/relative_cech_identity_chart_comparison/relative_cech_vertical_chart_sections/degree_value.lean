module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_split_pullback_sections.relative_cech_identity_chart_comparison.relative_cech_lift_combination
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.smooth_target_relative_differential.cotangent_etale_augmentation_square_chart_compat.relativeCechDegreeAugmentation_ringed
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_split_pullback_sections.chart_section_pullback.laws
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.qc_face_cartesian.pullback_point_values
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_chart_total.simplicialDegreeRingedRestriction
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cotangent_augmented_topos.relative_cotangent_etale_pullback_covering_public.degreeInclusion
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_split_pullback_sections.relative_cech_identity_chart_comparison.chart_restriction_section_equiv
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_pasting.ringed_topos_cotangent_base_change_of_ring_paste
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.ringed_topos_pullback_sections.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_chart_total.simplicialDegreeRingedRestriction.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_chart_total.simplicialCotangentChartRestrictionIso.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cotangent_augmented_topos.relative_cotangent_etale_pullback_covering_public.degreeInclusion.api
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.test_scheme_cover_local_lifting_child1
import HodgeAtoms.Nodes.«def».stack_layer.strong_trans_to_of_presheaf
import HodgeAtoms.Nodes.«def».stack_layer.discrete_hom_composition.homOfStrongTrans_app
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_split_pullback_sections.relative_cech_identity_chart_comparison.chart_function_linear

public section

namespace HodgeAtoms.Stack

open CategoryTheory CategoryTheory.Limits CategoryTheory.Sheaf Opposite TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces (AlgSpace)
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Pseudofunctor.StrongTrans

set_option autoImplicit false

universe u w

attribute [local instance] CategoryTheory.uliftCategory

/-- The tautological point of the sheafified representable of `U` over `U`. -/
private noncomputable def tautologicalPoint {C : Type w} [SmallCategory C]
    (J : GrothendieckTopology C) (U : C) :
    ((presheafToSheaf J (Type w)).obj (yoneda.obj U)).obj.obj (op U) :=
  ((sheafificationAdjunction J (Type w)).unit.app (yoneda.obj U)).app (op U) (𝟙 U)

/-- The map out of a sheafified representable given by a section sends the
tautological point to that section. -/
private theorem tautologicalPoint_transpose {C : Type w} [SmallCategory C]
    (J : GrothendieckTopology C) (U : C) (A : Sheaf J (Type w)) (x : A.obj.obj (op U)) :
    (((sheafificationAdjunction J (Type w)).homEquiv (yoneda.obj U) A).symm
      (yonedaEquiv.symm x)).hom.app (op U) (tautologicalPoint J U) = x := by
  have h := ((sheafificationAdjunction J (Type w)).homEquiv (yoneda.obj U) A).apply_symm_apply
    (yonedaEquiv.symm x)
  rw [Adjunction.homEquiv_apply] at h
  have h' := congrArg yonedaEquiv h
  rw [Equiv.apply_symm_apply] at h'
  exact h'

/-- Restricting the tautological point along `g` is the image of the
tautological point of the source. -/
private theorem tautologicalPoint_map {C : Type w} [SmallCategory C]
    (J : GrothendieckTopology C) {U U' : C} (g : U' ⟶ U) :
    ((presheafToSheaf J (Type w)).obj (yoneda.obj U)).obj.map g.op (tautologicalPoint J U) =
      ((presheafToSheaf J (Type w)).map (yoneda.map g)).hom.app (op U')
        (tautologicalPoint J U') := by
  have h1 := NatTrans.naturality_apply
    ((sheafificationAdjunction J (Type w)).unit.app (yoneda.obj U)) g.op (𝟙 U)
  have h2 := congrArg (fun m => m.app (op U') (𝟙 U'))
    ((sheafificationAdjunction J (Type w)).unit.naturality (yoneda.map g))
  refine h1.symm.trans (Eq.trans ?_ h2)
  change ((sheafificationAdjunction J (Type w)).unit.app (yoneda.obj U)).app (op U') (g ≫ 𝟙 U) =
    ((sheafificationAdjunction J (Type w)).unit.app (yoneda.obj U)).app (op U') (𝟙 U' ≫ g)
  rw [Category.comp_id, Category.id_comp]

/-- A map which becomes the identity of elements after an equivalence is bijective. -/
private theorem bijective_of_heq_equiv {A B C : Type w} [Nonempty A] (g : A → B) (e : B ≃ C)
    (h : ∀ x, HEq (e (g x)) x) : Function.Bijective g := by
  have hAC : C = A := type_eq_of_heq (h (Classical.arbitrary A))
  subst hAC
  have hg : g = e.symm := funext fun x => by
    simpa using congrArg e.symm (eq_of_heq (h x))
  rw [hg]
  exact e.symm.bijective

/-- A point of the inverse image of a representable which realizes every
section makes the point value of module pullback bijective. -/
private theorem pointValue_bijective
    {C D₁ : Type (u + 1)} [Category.{u + 1} C] [Category.{u + 1} D₁]
    {J₁ : GrothendieckTopology C} {K₁ : GrothendieckTopology D₁}
    [J₁.HasSheafCompose (forget₂ CommRingCat RingCat.{u + 1})]
    [K₁.HasSheafCompose (forget₂ CommRingCat RingCat.{u + 1})]
    [HasSheafify K₁ AddCommGrpCat.{u + 1}] [K₁.WEqualsLocallyBijective AddCommGrpCat.{u + 1}]
    {R : Sheaf J₁ CommRingCat.{u + 1}} {S : Sheaf K₁ CommRingCat.{u + 1}}
    (φ : Sheaf.RingedToposMorphism R S) [IsIso φ.structureMap]
    (Z : SheafOfModules.{u + 1} (ringCatSheaf R)) (V : C) (Q : D₁)
    (s : (φ.geometric.L.obj ((presheafToSheaf J₁ (Type (u + 1))).obj
      (yoneda.obj V))).obj.obj (op Q))
    (hs : ∀ (A : Sheaf J₁ (Type (u + 1))) (x : A.obj.obj (op V)),
      HEq ((φ.geometric.L.map (((sheafificationAdjunction J₁ (Type (u + 1))).homEquiv
        (yoneda.obj V) A).symm (yonedaEquiv.symm x))).hom.app (op Q) s) x) :
    Function.Bijective (fun x : ↥(Z.val.obj (op V)) => modulePullbackPointValue φ Z s x) := by
  let A : Sheaf J₁ (Type (u + 1)) := (SheafOfModules.toSheaf (ringCatSheaf R) ⋙
    sheafCompose J₁ (forget AddCommGrpCat.{u + 1})).obj Z
  refine bijective_of_heq_equiv _ (modulePullbackSectionEquiv φ Z (op Q)) fun x => ?_
  have h1 := genEval_unit_eq_pointValue φ Z V Q s x
  have h2 := pullbackSectionEquiv_genEval_unit φ Z V Q s x
  rw [h1] at h2
  exact (heq_of_eq h2).trans (hs A x)

/-- Point values at a compatible family of points commute with restriction. -/
private theorem pointValue_natural
    {C D₁ : Type (u + 1)} [Category.{u + 1} C] [Category.{u + 1} D₁]
    {J₁ : GrothendieckTopology C} {K₁ : GrothendieckTopology D₁}
    [J₁.HasSheafCompose (forget₂ CommRingCat RingCat.{u + 1})]
    [K₁.HasSheafCompose (forget₂ CommRingCat RingCat.{u + 1})]
    [HasSheafify K₁ AddCommGrpCat.{u + 1}] [K₁.WEqualsLocallyBijective AddCommGrpCat.{u + 1}]
    {R : Sheaf J₁ CommRingCat.{u + 1}} {S : Sheaf K₁ CommRingCat.{u + 1}}
    (φ : Sheaf.RingedToposMorphism R S)
    (Z : SheafOfModules.{u + 1} (ringCatSheaf R)) {V V' : C} (v : V' ⟶ V) {Q Q' : D₁}
    (d : Q' ⟶ Q)
    (s : (φ.geometric.L.obj ((presheafToSheaf J₁ (Type (u + 1))).obj
      (yoneda.obj V))).obj.obj (op Q))
    (s' : (φ.geometric.L.obj ((presheafToSheaf J₁ (Type (u + 1))).obj
      (yoneda.obj V'))).obj.obj (op Q'))
    (h : (φ.geometric.L.obj ((presheafToSheaf J₁ (Type (u + 1))).obj
        (yoneda.obj V))).obj.map d.op s =
      (φ.geometric.L.map ((presheafToSheaf J₁ (Type (u + 1))).map (yoneda.map v))).hom.app
        (op Q') s')
    (x : ↥(Z.val.obj (op V))) :
    modulePullbackPointValue φ Z s' (Z.val.map v.op x) =
      ((Sheaf.modulePullback R S φ).obj Z).val.map d.op (modulePullbackPointValue φ Z s x) := by
  rw [modulePullbackPointValue_map, ← h, modulePullbackPointValue_restrict]

/-- Point values of an iterated module pullback are the evaluation at a single
point of the composite morphism, transported along a 2-isomorphism. -/
private theorem pointValue_iterated
    {C D₁ E : Type (u + 1)} [Category.{u + 1} C] [Category.{u + 1} D₁] [Category.{u + 1} E]
    {J₁ : GrothendieckTopology C} {K₁ : GrothendieckTopology D₁} {H : GrothendieckTopology E}
    [J₁.HasSheafCompose (forget₂ CommRingCat RingCat.{u + 1})]
    [K₁.HasSheafCompose (forget₂ CommRingCat RingCat.{u + 1})]
    [H.HasSheafCompose (forget₂ CommRingCat RingCat.{u + 1})]
    [HasSheafify K₁ AddCommGrpCat.{u + 1}] [K₁.WEqualsLocallyBijective AddCommGrpCat.{u + 1}]
    [HasSheafify H AddCommGrpCat.{u + 1}] [H.WEqualsLocallyBijective AddCommGrpCat.{u + 1}]
    {R : Sheaf J₁ CommRingCat.{u + 1}} {S : Sheaf K₁ CommRingCat.{u + 1}}
    {T : Sheaf H CommRingCat.{u + 1}}
    (ε₁ : Sheaf.RingedToposMorphism R S) (π : Sheaf.RingedToposMorphism S T)
    (ρ : Sheaf.RingedToposMorphism R T)
    (δ : Sheaf.RingedToposMorphism.Iso ρ (ε₁.comp π))
    (M : SheafOfModules.{u + 1} (ringCatSheaf R)) (V : C) (W : D₁) (Q : E)
    (s : (ε₁.geometric.L.obj ((presheafToSheaf J₁ (Type (u + 1))).obj
      (yoneda.obj V))).obj.obj (op W))
    (t : (π.geometric.L.obj ((presheafToSheaf K₁ (Type (u + 1))).obj
      (yoneda.obj W))).obj.obj (op Q))
    (ht : ∀ (A : Sheaf K₁ (Type (u + 1))) (x : A.obj.obj (op W)),
      HEq ((π.geometric.L.map (((sheafificationAdjunction K₁ (Type (u + 1))).homEquiv
        (yoneda.obj W) A).symm (yonedaEquiv.symm x))).hom.app (op Q) t) x)
    (q : (ρ.geometric.L.obj ((presheafToSheaf J₁ (Type (u + 1))).obj
      (yoneda.obj V))).obj.obj (op Q))
    (hq : HEq ((δ.toGeometricIso.alpha.hom.app ((presheafToSheaf J₁ (Type (u + 1))).obj
      (yoneda.obj V))).hom.app (op Q) q) s)
    (x : ↥(M.val.obj (op V))) :
    ((Sheaf.modulePullbackCompIso.{u + 1} ε₁ π).symm.app M ≪≫
        (Sheaf.modulePullbackTwoIso.{u + 1} δ).symm.app M).hom.val.app (op Q)
        (modulePullbackPointValue π ((Sheaf.modulePullback R S ε₁).obj M) t
          (modulePullbackPointValue ε₁ M s x)) =
      genEval ρ ((Sheaf.modulePullbackDirectImageAdjunction.{u + 1} R T ρ).unit.app M)
        V Q q x := by
  let s' := (π.geometric.L.map (((sheafificationAdjunction K₁ (Type (u + 1))).homEquiv
    _ _).symm (yonedaEquiv.symm s))).hom.app (op Q) t
  have hs' : HEq s' s := ht _ s
  have h : (δ.toGeometricIso.alpha.hom.app
      ((presheafToSheaf J₁ (Type (u + 1))).obj (yoneda.obj V))).hom.app (op Q) q = s' :=
    eq_of_heq (hq.trans hs'.symm)
  have hs₁ : q = (δ.toGeometricIso.alpha.inv.app
      ((presheafToSheaf J₁ (Type (u + 1))).obj (yoneda.obj V))).hom.app (op Q) s' := by
    rw [← h]
    exact (congrArg (fun m => m.hom.app (op Q) q)
      (δ.toGeometricIso.alpha.hom_inv_id_app _)).symm
  have hcomp := genEval_comp ε₁ π
    ((Sheaf.modulePullbackCompIso.{u + 1} ε₁ π).hom.app M)
    ((Sheaf.modulePullbackDirectImageAdjunction.{u + 1} R T (ε₁.comp π)).unit.app M)
    ((Sheaf.modulePullbackDirectImageAdjunction.{u + 1} R S ε₁).unit.app M)
    ((Sheaf.modulePullbackDirectImageAdjunction.{u + 1} S T π).unit.app
      ((Sheaf.modulePullback R S ε₁).obj M))
    (modulePullbackCompIso_unit_pub ε₁ π M) V W Q s t x
  have htwo := genEval_twoIso δ ((Sheaf.modulePullbackTwoIso.{u + 1} δ).hom.app M)
    ((Sheaf.modulePullbackDirectImageAdjunction.{u + 1} R T ρ).unit.app M)
    ((Sheaf.modulePullbackDirectImageAdjunction.{u + 1} R T (ε₁.comp π)).unit.app M)
    (modulePullbackTwoIso_unit_pub δ M) V Q s' q hs₁ x
  have hG : genEval π ((Sheaf.modulePullbackDirectImageAdjunction.{u + 1} S T π).unit.app
        ((Sheaf.modulePullback R S ε₁).obj M)) W Q t
        (genEval ε₁ ((Sheaf.modulePullbackDirectImageAdjunction.{u + 1} R S ε₁).unit.app M)
          V W s x) =
      modulePullbackPointValue π ((Sheaf.modulePullback R S ε₁).obj M) t
        (modulePullbackPointValue ε₁ M s x) := by
    rw [genEval_unit_eq_pointValue ε₁ M V W s x]
    exact genEval_unit_eq_pointValue π _ W Q t _
  rw [← hG, ← hcomp, ← htwo]
  exact sheafMod_hom_apply ((Sheaf.modulePullbackCompIso.{u + 1} ε₁ π).symm.app M ≪≫
    (Sheaf.modulePullbackTwoIso.{u + 1} δ).symm.app M).inv_hom_id (op Q) _

/-- The degree restriction has a tautological point over each degree chart. -/
private theorem exists_degreeTautologicalPoint
    (D : SemiSimplexCategoryᵒᵖ ⥤ AlgSpace.{u}) (n : SemiSimplexCategoryᵒᵖ) :
    ∃ pt : ∀ c : AlgebraicSpaceEtaleObject (ofAlgSpace (D.obj n)).toSchPseudofunctor,
      ((simplicialDegreeRingedRestriction D n).geometric.L.obj
        ((presheafToSheaf (SimplicialSpaceEtaleSite.topology D) (Type (u + 1))).obj
          (yoneda.obj ((SimplicialSpaceEtaleSite.degreeInclusion D n).obj c)))).obj.obj (op c),
    (∀ (c : AlgebraicSpaceEtaleObject (ofAlgSpace (D.obj n)).toSchPseudofunctor)
        (A : Sheaf (SimplicialSpaceEtaleSite.topology D) (Type (u + 1)))
        (x : A.obj.obj (op ((SimplicialSpaceEtaleSite.degreeInclusion D n).obj c))),
      HEq (((simplicialDegreeRingedRestriction D n).geometric.L.map
        (((sheafificationAdjunction (SimplicialSpaceEtaleSite.topology D) (Type (u + 1))).homEquiv
          (yoneda.obj ((SimplicialSpaceEtaleSite.degreeInclusion D n).obj c)) A).symm
          (yonedaEquiv.symm x))).hom.app (op c) (pt c)) x) ∧
    (∀ (c c' : AlgebraicSpaceEtaleObject (ofAlgSpace (D.obj n)).toSchPseudofunctor)
        (d : c' ⟶ c),
      ((simplicialDegreeRingedRestriction D n).geometric.L.obj
        ((presheafToSheaf (SimplicialSpaceEtaleSite.topology D) (Type (u + 1))).obj
          (yoneda.obj ((SimplicialSpaceEtaleSite.degreeInclusion D n).obj c)))).obj.map
            d.op (pt c) =
        ((simplicialDegreeRingedRestriction D n).geometric.L.map
          ((presheafToSheaf (SimplicialSpaceEtaleSite.topology D) (Type (u + 1))).map
            (yoneda.map ((SimplicialSpaceEtaleSite.degreeInclusion D n).map d)))).hom.app
              (op c') (pt c')) ∧
    (∀ (c : AlgebraicSpaceEtaleObject (ofAlgSpace (D.obj n)).toSchPseudofunctor)
        (g : globalFunctions c.V.obj),
      cotangentPulledBackRingSections (simplicialDegreeRingedRestriction D n).geometric
          (simplicialDegreeRingedRestriction D n).structureMap (pt c)
          (show (SimplicialSpaceEtaleSite.structureSheaf D).obj.obj
              (op ((SimplicialSpaceEtaleSite.degreeInclusion D n).obj c)) from
            (toSheafify (SimplicialSpaceEtaleSite.topology D)
              (SimplicialSpaceEtaleSite.structurePresheaf D ⋙
                commRingUniverseLift.{0, u + 1})).app
              (op ((SimplicialSpaceEtaleSite.degreeInclusion D n).obj c)) (ULift.up g)) =
        (show (structureSheafCommRing (ofAlgSpace (D.obj n)).toSchPseudofunctor).obj.obj
            (op c) from
          (toSheafify (etaleTopology (ofAlgSpace (D.obj n)).toSchPseudofunctor)
            (structurePresheaf (ofAlgSpace (D.obj n)).toSchPseudofunctor)).app (op c) g)) := by
  have hp := simplicialDegreeRingedRestriction_eq D n
  generalize simplicialDegreeRingedRestriction D n = p at hp ⊢
  subst hp
  refine ⟨fun c => tautologicalPoint (SimplicialSpaceEtaleSite.topology D)
      ((SimplicialSpaceEtaleSite.degreeInclusion D n).obj c),
    fun c A x => heq_of_eq (tautologicalPoint_transpose _ _ A x),
    fun c c' d => tautologicalPoint_map _ ((SimplicialSpaceEtaleSite.degreeInclusion D n).map d),
    fun c g => ?_⟩
  dsimp only
  refine (pulledBackRingSections_eval _ _ _ _).symm.trans ?_
  let F := SimplicialSpaceEtaleSite.degreeInclusion D n
  have h1 := tautologicalPoint_transpose (SimplicialSpaceEtaleSite.topology D) (F.obj c)
    ((sheafCompose (SimplicialSpaceEtaleSite.topology D) (forget CommRingCat.{u + 1})).obj
      (SimplicialSpaceEtaleSite.structureSheaf D))
    (show (SimplicialSpaceEtaleSite.structureSheaf D).obj.obj (op (F.obj c)) from
      (toSheafify (SimplicialSpaceEtaleSite.topology D)
        (SimplicialSpaceEtaleSite.structurePresheaf D ⋙
          commRingUniverseLift.{0, u + 1})).app (op (F.obj c)) (ULift.up g))
  have h2 : ∀ {A₁ A₂ A₃ : Sheaf (etaleTopology (ofAlgSpace (D.obj n)).toSchPseudofunctor)
        (Type (u + 1))} (k : A₁ ⟶ A₂) (l : A₂ ⟶ A₃)
      (W : (AlgebraicSpaceEtaleObject (ofAlgSpace (D.obj n)).toSchPseudofunctor)ᵒᵖ)
      (z : A₁.obj.obj W), (k ≫ l).hom.app W z = l.hom.app W (k.hom.app W z) :=
    fun _ _ _ _ => rfl
  refine (h2 _ _ _ _).trans ?_
  refine (congrArg _ h1).trans ?_
  have : F.IsContinuous (etaleTopology (ofAlgSpace (D.obj n)).toSchPseudofunctor)
      (SimplicialSpaceEtaleSite.topology D) :=
    ⟨fun H => (isSheaf_iff_isSheaf_of_type _ _).1
      (SimplicialSpaceEtaleSite.degreeInclusion_isSheaf D n H)⟩
  change (simplicialDegreeStructureSheafIso (X := D) n).inv.app (op c)
    ((ringedInverseImageIsoOfIso _ _ _ _).hom.hom.app (op c) _) = _
  refine (congrArg (fun z => (simplicialDegreeStructureSheafIso (X := D) n).inv.app (op c) z)
    (ringedInverseImageIsoOfIso_hom_app _ _ _ _ (op c) _)).trans ?_
  exact simplicialDegreeStructureSheafIso_inv_toSheafify D n c g

/-- The degree inclusion of étale charts into the total site is full. -/
theorem degreeInclusion_full (Z : SemiSimplexCategoryᵒᵖ ⥤ AlgSpace.{u})
    (n : SemiSimplexCategoryᵒᵖ) : (SimplicialSpaceEtaleSite.degreeInclusion Z n).Full := by
  have endEq (i k : n ⟶ n) : i = k := by
    have hid (r : n ⟶ n) : r.unop = 𝟙 n.unop := by
      apply SemiSimplexCategory.homEquiv.injective
      rw [SemiSimplexCategory.homEquiv_id]
      ext x
      have h := (SemiSimplexCategory.homEquiv r.unop).strictMono
      exact le_antisymm (h.le_id x) (h.id_le x)
    exact Quiver.Hom.unop_inj ((hid i).trans (hid k).symm)
  let I := SimplicialSpaceEtaleSite.degreeInclusion Z n
  let C := AlgebraicSpaceEtaleObject (ofAlgSpace (Z.obj n)).toSchPseudofunctor
  let p (V : C) : V.V ⟶ Z.obj n := (I.obj V).obj.hom
  have hv (V : C) : V.v = ofPresheafHom (p V).hom := by
    apply strongTrans_ofPresheaf_ext
    rintro ⟨T⟩ ⟨⟨x⟩⟩
    exact (homOfStrongTrans_app V.v T x).symm.trans
      (congrArg (fun k => k.app T x)
        (SimplicialSpaceEtaleSite.degreeInclusion_obj_structure n V).symm)
  have hm {V W : C} (r : V ⟶ W) : (I.map r).hom.left = r.φ := by
    apply ObjectProperty.hom_ext
    exact eq_of_heq (SimplicialSpaceEtaleSite.degreeInclusion_map_presheaf n r)
  constructor
  intro V W r
  have h : r.hom.left ≫ p W = p V := by
    have hw : r.hom.left ≫ p W = p V ≫ Z.map r.hom.right := r.hom.w
    exact hw.trans ((congrArg (fun k => p V ≫ Z.map k) (endEq r.hom.right (𝟙 n))).trans
      ((congrArg (p V ≫ ·) (Z.map_id n)).trans (Category.comp_id _)))
  obtain ⟨s, hs, _⟩ := ((algebraicSpace_etaleSite_comparison (Z.obj n)).2
    V W (p V) (p W) (hv V) (hv W)).2 r.hom.left h
  refine ⟨s, ?_⟩
  apply ObjectProperty.hom_ext
  apply CommaMorphism.ext
  · exact (hm s).trans hs
  · exact endEq _ _

variable {X S : StackInGroupoids.{u}} (hS : IsAlgebraicStack S)
  (f : StackInGroupoids.Hom X S) (hf : IsRepresentableWith (fun _ _ _ => True) f)
  (a : SmoothAtlas S.toSchPseudofunctor) (hX : IsDeligneMumford X)

set_option quotPrecheck false in
local notation "D" => strictifyRepresentedDiagram
  (relativeCechDiagram f a.map)
  (fun n => (relativeCechAlgebraicSpaceModels hS f hf a n).1.1)
  (fun n => (relativeCechAlgebraicSpaceModels hS f hf a n).1.2)
local notation "O" => structureSheafCommRing X.toSchPseudofunctor
local notation "RTot" => SimplicialSpaceEtaleSite.structureSheaf D
local notation "ε" => relativeCotangentAugmentation hS f hf a hX
local notation "ιL" => relativeCechLiftIdentification hS f hf a hX

/-- In each degree there are bijections from the sections of the total
pullback at degree charts to the sections of the level pullback. -/
theorem exists_degreeValue
    (M : SheafOfModules.{u + 1} (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)))
    (n : SemiSimplexCategoryᵒᵖ) :
    ∃ v : ∀ c : AlgebraicSpaceEtaleObject (ofAlgSpace ((D).obj n)).toSchPseudofunctor,
      ((Sheaf.modulePullback O RTot ε).obj M).val.obj
          (op ((SimplicialSpaceEtaleSite.degreeInclusion D n).obj c)) →
        ((Sheaf.modulePullback O
          (structureSheafCommRing (ofAlgSpace ((D).obj n)).toSchPseudofunctor)
          (inducedEtaleRingedToposMorphism (relativeCechSourceAugmentation hS f hf a n) hX
            (algebraicSpace_isDeligneMumford ((D).obj n)))).obj M).val.obj (op c),
    (∀ c, Function.Bijective (v c)) ∧
    (∀ (c c' : AlgebraicSpaceEtaleObject (ofAlgSpace ((D).obj n)).toSchPseudofunctor)
        (d : c' ⟶ c) y,
      v c' (((Sheaf.modulePullback O RTot ε).obj M).val.map
          ((SimplicialSpaceEtaleSite.degreeInclusion D n).map d).op y) =
        ((Sheaf.modulePullback O
          (structureSheafCommRing (ofAlgSpace ((D).obj n)).toSchPseudofunctor)
          (inducedEtaleRingedToposMorphism (relativeCechSourceAugmentation hS f hf a n) hX
            (algebraicSpace_isDeligneMumford ((D).obj n)))).obj M).val.map d.op (v c y)) ∧
    (∀ (c : AlgebraicSpaceEtaleObject (ofAlgSpace ((D).obj n)).toSchPseudofunctor)
        (V : AlgebraicSpaceEtaleObject X.toSchPseudofunctor)
        (q : relativeCechEtaleLift hS f hf a
          ((SimplicialSpaceEtaleSite.degreeInclusion D n).obj c) V)
        (x : M.val.obj (op V)),
      v c (modulePullbackPointValue ε M
          ((ιL V).inv.app (op ((SimplicialSpaceEtaleSite.degreeInclusion D n).obj c)) q) x) =
        etaleSectionPullbackPub (relativeCechSourceAugmentation hS f hf a n) hX
          (algebraicSpace_isDeligneMumford ((D).obj n)) M V c
          (relativeCechDegreeLiftPair hX hS f hf a n V c q) x) ∧
    (∀ c y y', v c (y + y') = v c y + v c y') ∧
    (∀ (c : AlgebraicSpaceEtaleObject (ofAlgSpace ((D).obj n)).toSchPseudofunctor)
        (g : globalFunctions c.V.obj) y,
      v c ((show (ringCatSheaf RTot).obj.obj
            (op ((SimplicialSpaceEtaleSite.degreeInclusion D n).obj c)) from
          (toSheafify (SimplicialSpaceEtaleSite.topology D)
            (SimplicialSpaceEtaleSite.structurePresheaf D ⋙
              commRingUniverseLift.{0, u + 1})).app
            (op ((SimplicialSpaceEtaleSite.degreeInclusion D n).obj c)) (ULift.up g)) • y) =
        chartRingSection (ofAlgSpace ((D).obj n)) c g • v c y) := by
  have : IsIso (simplicialDegreeRingedRestriction D n).structureMap :=
    IsRingedDegreeRestriction.structureMap_isIso
      (simplicialDegreeRingedRestriction_isRestriction D n)
  obtain ⟨pt, hval, hnat, hring⟩ := exists_degreeTautologicalPoint D n
  let i := (Sheaf.modulePullbackCompIso.{u + 1} ε
        (simplicialDegreeRingedRestriction D n)).symm.app M ≪≫
    (Sheaf.modulePullbackTwoIso.{u + 1}
      (relativeCechDegreeAugmentationIso hX hS f hf a n)).symm.app M
  refine ⟨fun c y => sectionEquivOfIso (op c) i
    (modulePullbackPointValue (simplicialDegreeRingedRestriction D n)
      ((Sheaf.modulePullback O RTot ε).obj M) (pt c) y), ?_, ?_, ?_, ?_, ?_⟩
  · intro c
    exact (sectionEquivOfIso (op c) i).bijective.comp
      (pointValue_bijective (simplicialDegreeRingedRestriction D n)
        ((Sheaf.modulePullback O RTot ε).obj M)
        ((SimplicialSpaceEtaleSite.degreeInclusion D n).obj c) c (pt c) (hval c))
  · intro c c' d y
    exact (congrArg (sectionEquivOfIso (op c') i)
      (pointValue_natural (simplicialDegreeRingedRestriction D n)
        ((Sheaf.modulePullback O RTot ε).obj M)
        ((SimplicialSpaceEtaleSite.degreeInclusion D n).map d) d (pt c) (pt c')
        (hnat c c' d) y)).trans (sectionEquivOfIso_map_restrict i d.op _)
  · intro c V q x
    have h := pointValue_iterated (relativeCotangentAugmentation hS f hf a hX)
      (simplicialDegreeRingedRestriction D n)
      (inducedEtaleRingedToposMorphism (relativeCechSourceAugmentation hS f hf a n) hX
        (algebraicSpace_isDeligneMumford ((D).obj n)))
      (relativeCechDegreeAugmentationIso hX hS f hf a n) M V
      ((SimplicialSpaceEtaleSite.degreeInclusion D n).obj c) c
      ((ιL V).inv.app (op ((SimplicialSpaceEtaleSite.degreeInclusion D n).obj c)) q)
      (pt c) (hval c)
      ((sectionPairsToEtaleInverseImage hX (algebraicSpace_isDeligneMumford ((D).obj n))
        (relativeCechSourceAugmentation hS f hf a n) V).hom.app (op c)
        (relativeCechDegreeLiftPair hX hS f hf a n V c q))
      (relativeCechDegreeLiftPair_point hX hS f hf a n V c q) x
    dsimp only
    rw [sectionEquivOfIso_apply, etaleSectionPullback_apply]
    exact h.trans (genEval_at_sectionPair _ _ _ _ _ _ _ _)
  · intro c y y'
    dsimp only
    rw [(modulePullbackPointValue_linear _ _ (pt c)).1]
    simp only [sectionEquivOfIso_apply, map_add]
  · intro c g y
    refine (congrArg (sectionEquivOfIso (op c) i)
      ((modulePullbackPointValue_linear (simplicialDegreeRingedRestriction D n)
        ((Sheaf.modulePullback O RTot ε).obj M) (pt c)).2 _ y)).trans ?_
    refine (sectionEquivOfIso_apply (op c) i _).trans ?_
    refine ((i.hom.val.app (op c)).hom.map_smul _ _).trans ?_
    exact congrArg₂ (· • ·) ((hring c g).trans (chartRingSection_eq _ c g).symm)
      (sectionEquivOfIso_apply (op c) i _).symm

end HodgeAtoms.Stack
