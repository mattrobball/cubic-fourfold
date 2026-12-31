module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.representable_projection_descent.dm_derived_base_change_comparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.representable_projection_descent.dm_derived_flat_base_change_iso.etale_base_change.ringed_topos_cochain_compatibility
public import HodgeAtoms.Nodes.«def».stack_layer.representable_with
public import HodgeAtoms.Nodes.«def».stack_layer.holds_via_some_etale_presentation
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.proper_direct_image_upper_bound.proper_stack_direct_image_preserves_sums_space_rep_chart_pair.api
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.affine_pullback_sections.direct_image_adjoint_evaluation
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.section_pair_cartesian_of_pointwise
public import HodgeAtoms.Nodes.«def».stack_layer.space_rep_comparison_mono
public import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.instSubsingletonHom_CategoryObjLocallyDiscreteOppositeCatPre
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points_public.pointOf_eq_iff
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points.api
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.affine_etale_objects_cover
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.chart_iso_of_iso_underlying
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.stacks_08F4_dm_derived_pullback_qcoh_children.stacks_08F4_chart_scheme_stack_transport
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composition_representable_etale
public import HodgeAtoms.Nodes.«def».stack_layer.space_rep_first_projection.two_fibre_product_fst_is_representable_with
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.representable_projection_descent.dm_derived_flat_base_change_iso.dm_pullback_projection_space_rep
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.space_rep_bicategorical_equivalence_public.bicategoricalEquivalence.bicategoricalEquivalence_hom_app_obj
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.space_rep_bicategorical_equivalence_public.bicategoricalEquivalence.bicategoricalEquivalence_hom_naturality_hom_app
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_split_pullback_sections.relative_cech_identity_chart_comparison.chart_restriction_section_equiv.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_split_pullback_sections.chart_section_pullback.laws
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.etale_composite_section_pair_naturality.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.etale_composite_section_pair_postcomposition
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.etale_ringed_topos_composition_iso
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.etale_ringed_topos_two_cell_iso
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.representable_projection_descent.dm_derived_flat_base_change_iso.etale_base_change.etale_chart_identity_pair
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.representable_projection_descent.dm_derived_flat_base_change_iso.etale_base_change.etale_square_pairing

public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Sheaf Opposite
open AlgebraicGeometry TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

attribute [local instance] _root_.Child1
attribute [local instance] CategoryTheory.uliftCategory
attribute [local instance] CategoryTheory.Pseudofunctor.StrongTrans.instBicategory

set_option synthInstance.maxSize 512

local notation "O(" X ")" =>
  ringCatSheaf (structureSheafCommRing (StackInGroupoids.toSchPseudofunctor X))

local notation "Φ(" h ", " hX ", " hY ")" => inducedEtaleRingedToposMorphism h hX hY

section FibrePoints

variable {CX CW CS CT : Type*} [Category* CX] [Category* CW] [Category* CS] [Category* CT]
  (F : CX ⥤ CS) (A : CW ⥤ CS) (T : CT ⥤ CW)

/-- The object of the iterated categorical pullback defined by a point of the base chart. -/
@[reducible]
private def pastedFibrePoint (w : CX) (s : CT) (τ : F.obj w ≅ A.obj (T.obj s)) :
    CategoricalPullback (CategoricalPullback.π₂ F A) T :=
  ⟨⟨w, T.obj s, τ⟩, s, Iso.refl _⟩

/-- An isomorphism to the object defined by a point gives the compatibility of section
pairs. -/
private theorem pastedFibrePoint_compat (w : CX) (s : CT) (τ : F.obj w ≅ A.obj (T.obj s))
    (z : CategoricalPullback (CategoricalPullback.π₂ F A) T)
    (e : z ≅ pastedFibrePoint F A T w s τ) (z₁ : CategoricalPullback F A) (h : z.fst = z₁) :
    A.map (T.map e.hom.snd) ≫ τ.inv =
      A.map z.iso.inv ≫ z.fst.iso.inv ≫ F.map (eqToHom h).fst ≫
        F.map ((eqToHom h.symm).fst ≫ e.hom.fst.fst) := by
  subst h
  have hfst : z.fst.iso.inv ≫ F.map e.hom.fst.fst = A.map e.hom.fst.snd ≫ τ.inv := by
    rw [Iso.inv_comp_eq, ← Category.assoc, Iso.eq_comp_inv]
    exact e.hom.fst.w
  have hsnd : z.iso.inv ≫ e.hom.fst.snd = T.map e.hom.snd :=
    (Iso.inv_comp_eq z.iso).mpr ((Category.comp_id _).symm.trans e.hom.w)
  have h0 : F.map (eqToHom (rfl : z.fst = z.fst)).fst ≫
      F.map ((eqToHom (rfl : z.fst = z.fst)).fst ≫ e.hom.fst.fst) = F.map e.hom.fst.fst := by
    erw [F.map_id, Category.id_comp, Category.id_comp]
  refine Eq.symm ((congrArg (fun m => A.map z.iso.inv ≫ z.fst.iso.inv ≫ m) h0).trans ?_)
  refine (congrArg (fun m => A.map z.iso.inv ≫ m) hfst).trans ?_
  exact (Category.assoc _ _ _).symm.trans (congrArg (fun m => m ≫ τ.inv)
    ((A.map_comp _ _).symm.trans (congrArg A.map hsnd)))

/-- A compatible pair of isomorphisms gives an isomorphism to the object defined by a
point. -/
private theorem pastedFibrePoint_iso (w : CX) (s : CT) (τ : F.obj w ≅ A.obj (T.obj s))
    (z : CategoricalPullback (CategoricalPullback.π₂ F A) T)
    (z₁ : CategoricalPullback F A) (h : z.fst = z₁) (β : z₁.fst ≅ w) (k : z.snd ≅ s)
    (H : A.map (T.map k.hom) ≫ τ.inv =
      A.map z.iso.inv ≫ z.fst.iso.inv ≫ F.map (eqToHom h).fst ≫ F.map β.hom) :
    ∃ e : z ≅ pastedFibrePoint F A T w s τ, e.hom.fst.fst = (eqToHom h).fst ≫ β.hom := by
  subst h
  simp only [eqToHom_refl, CategoricalPullback.id_fst, Functor.map_id, Category.id_comp] at H ⊢
  have hw : F.map β.hom ≫ τ.hom = z.fst.iso.hom ≫ A.map (z.iso ≪≫ T.mapIso k).hom := by
    have h1 : F.map β.hom = z.fst.iso.hom ≫ A.map z.iso.hom ≫ A.map (T.map k.hom) ≫ τ.inv := by
      erw [H, F.map_id, Category.id_comp, ← A.map_comp_assoc, Iso.hom_inv_id, A.map_id,
        Category.id_comp, Iso.hom_inv_id_assoc]
    rw [h1]
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id, Iso.trans_hom,
      Functor.mapIso_hom]
    exact congrArg (fun m => z.fst.iso.hom ≫ m) (A.map_comp _ _).symm
  let e₁ : z.fst ≅ (pastedFibrePoint F A T w s τ).fst :=
    CategoricalPullback.mkIso β (z.iso ≪≫ T.mapIso k) hw
  refine ⟨CategoricalPullback.mkIso e₁ k ?_, rfl⟩
  change (z.iso.hom ≫ T.map k.hom) ≫ 𝟙 _ = z.iso.hom ≫ T.map k.hom
  exact Category.comp_id _

end FibrePoints

/-- The component of the pasted 2-cell at a point of the representing space. -/
private theorem etaleSquarePairCell_point
    {X S W : StackInGroupoids.{u}}
    (f : StackInGroupoids.Hom X S) (a : StackInGroupoids.Hom W S)
    {A : Scheme.{u}} (t : (schemeStack A).toSchPseudofunctor.StrongTrans W.toSchPseudofunctor)
    (R : SpaceRep (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f a) t)
    (v : (ofAlgSpace ⟨R.space, R.isAlgebraicSpace⟩).toSchPseudofunctor.StrongTrans
      (twoFibreProductStack f a).toSchPseudofunctor)
    (c : @Iso ((ofAlgSpace ⟨R.space, R.isAlgebraicSpace⟩).toSchPseudofunctor ⟶
          W.toSchPseudofunctor)
        (Pseudofunctor.StrongTrans.homCategory
          (F := (ofAlgSpace ⟨R.space, R.isAlgebraicSpace⟩).toSchPseudofunctor)
          (G := W.toSchPseudofunctor))
        (Pseudofunctor.StrongTrans.vcomp (HodgeAtoms.Stack.ofPresheafHom R.toBase) t)
        (Pseudofunctor.StrongTrans.vcomp v
          (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f a)))
    (hc : ∀ (B : Scheme.{u}ᵒᵖ) (y : R.space.obj B),
      ∃ (e₁ : (R.objOf y).snd =
            ((HodgeAtoms.Stack.ofPresheafHom R.toBase).app ⟨B⟩).toFunctor.obj
              (ULift.up (Discrete.mk y)))
        (e₂ : (R.objOf y).fst = (v.app ⟨B⟩).toFunctor.obj (ULift.up (Discrete.mk y))),
        (c.hom.as.app ⟨B⟩).toNatTrans.app (ULift.up (Discrete.mk y)) =
          (t.app ⟨B⟩).toFunctor.map (eqToHom e₁.symm) ≫ (R.objOf y).iso.inv ≫
            ((TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f a).app ⟨B⟩).toFunctor.map
              (eqToHom e₂))
    (B : Scheme.{u}ᵒᵖ) (y : R.space.obj B) :
    ∃ (e₁ : (R.objOf y).snd =
          ((HodgeAtoms.Stack.ofPresheafHom R.toBase).app ⟨B⟩).toFunctor.obj
            (ULift.up (Discrete.mk y)))
      (e₂ : (R.objOf y).fst = (v.app ⟨B⟩).toFunctor.obj (ULift.up (Discrete.mk y))),
      ((etaleSquarePairCell (twoFibreProductComm.{u, u + 1} f a) c).hom.as.app
          ⟨B⟩).toNatTrans.app (ULift.up (Discrete.mk y)) =
        (a.app ⟨B⟩).toFunctor.map ((t.app ⟨B⟩).toFunctor.map (eqToHom e₁.symm)) ≫
          (a.app ⟨B⟩).toFunctor.map (R.objOf y).iso.inv ≫ (R.objOf y).fst.iso.inv ≫
            (f.app ⟨B⟩).toFunctor.map (eqToHom e₂).fst := by
  obtain ⟨e₁, e₂, hcy⟩ := hc B y
  refine ⟨e₁, e₂, ?_⟩
  have hγ : ((twoFibreProductComm.{u, u + 1} f a).inv.as.app ⟨B⟩).toNatTrans.app
      ((v.app ⟨B⟩).toFunctor.obj (ULift.up (Discrete.mk y))) =
      ((v.app ⟨B⟩).toFunctor.obj (ULift.up (Discrete.mk y))).iso.inv :=
    TauCeti.Stack.twoFiberProduct.iso_inv_as_app_toNatTrans_app _ _ _ _
  have hnat : ∀ (z : CategoricalPullback (f.app ⟨B⟩).toFunctor (a.app ⟨B⟩).toFunctor)
      (e : (R.objOf y).fst = z),
      (a.app ⟨B⟩).toFunctor.map (eqToHom e).snd ≫ z.iso.inv =
        (R.objOf y).fst.iso.inv ≫ (f.app ⟨B⟩).toFunctor.map (eqToHom e).fst := by
    intro z e
    subst e
    simp
  refine (etaleSquarePairCell_app (twoFibreProductComm.{u, u + 1} f a) c ⟨B⟩
    (ULift.up (Discrete.mk y))).trans ?_
  refine (congrArg₂ (fun m n => (a.app ⟨B⟩).toFunctor.map m ≫ n) hcy hγ).trans ?_
  have h2 := hnat _ e₂
  refine (congrArg (fun m => m ≫ ((v.app ⟨B⟩).toFunctor.obj (ULift.up (Discrete.mk y))).iso.inv)
    (((a.app ⟨B⟩).toFunctor.map_comp _ _).trans
      (congrArg _ ((a.app ⟨B⟩).toFunctor.map_comp _ _)))).trans ?_
  exact (Category.assoc _ _ _).trans (congrArg _ ((Category.assoc _ _ _).trans (congrArg _ h2)))

/-- Arrows between two points of the discrete pseudofunctor of a presheaf are equal. -/
private theorem presheafPointHom_eq {Q : Scheme.{u}ᵒᵖ ⥤ Type u}
    {b : LocallyDiscrete Scheme.{u}ᵒᵖ} {x y : (Pseudofunctor.ofPresheaf.{u + 1} Q).obj b}
    (g h : x ⟶ y) : g = h := by
  let x' : ULift.{u + 1} (Discrete (Q.obj b.as)) := x
  let y' : ULift.{u + 1} (Discrete (Q.obj b.as)) := y
  exact Subsingleton.elim (α := x'.down ⟶ y'.down) g h

/-- The pasted section pair on the chart of the fibre product is cartesian. -/
theorem etaleSquarePair_cartesian
    {X S W : StackInGroupoids.{u}}
    (f : StackInGroupoids.Hom X S) (a : StackInGroupoids.Hom W S)
    (hX : IsDeligneMumford X) (hS : IsDeligneMumford S)
    {A : Scheme.{u}} (t : (schemeStack A).toSchPseudofunctor.StrongTrans W.toSchPseudofunctor)
    (hta : IsRepresentableWith (HoldsViaSome @Etale) (t.vcomp a))
    (R : SpaceRep (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f a) t)
    (v : (ofAlgSpace ⟨R.space, R.isAlgebraicSpace⟩).toSchPseudofunctor.StrongTrans
      (twoFibreProductStack f a).toSchPseudofunctor)
    (hu : IsRepresentableWith (HoldsViaSome @Etale)
      (v.vcomp (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f a)))
    (c : @Iso ((ofAlgSpace ⟨R.space, R.isAlgebraicSpace⟩).toSchPseudofunctor ⟶
          W.toSchPseudofunctor)
        (Pseudofunctor.StrongTrans.homCategory
          (F := (ofAlgSpace ⟨R.space, R.isAlgebraicSpace⟩).toSchPseudofunctor)
          (G := W.toSchPseudofunctor))
        (Pseudofunctor.StrongTrans.vcomp (HodgeAtoms.Stack.ofPresheafHom R.toBase) t)
        (Pseudofunctor.StrongTrans.vcomp v
          (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f a)))
    (hc : ∀ (B : Scheme.{u}ᵒᵖ) (y : R.space.obj B),
      ∃ (e₁ : (R.objOf y).snd =
            ((HodgeAtoms.Stack.ofPresheafHom R.toBase).app ⟨B⟩).toFunctor.obj
              (ULift.up (Discrete.mk y)))
        (e₂ : (R.objOf y).fst = (v.app ⟨B⟩).toFunctor.obj (ULift.up (Discrete.mk y))),
        (c.hom.as.app ⟨B⟩).toNatTrans.app (ULift.up (Discrete.mk y)) =
          (t.app ⟨B⟩).toFunctor.map (eqToHom e₁.symm) ≫ (R.objOf y).iso.inv ≫
            ((TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f a).app ⟨B⟩).toFunctor.map
              (eqToHom e₂)) :
    ∀ W' : AlgebraicSpaceEtaleObject X.toSchPseudofunctor,
      Function.Bijective
        (fun b : W' ⟶ ⟨⟨R.space, R.isAlgebraicSpace⟩,
            v.vcomp (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f a), hu⟩ =>
          (sectionPairPresheaf f ⟨AlgSpace.ofScheme.obj A, t.vcomp a, hta⟩ hS hX).map b.op
            ⟨ObjectProperty.homMk R.toBase,
              etaleSquarePairCell (twoFibreProductComm.{u, u + 1} f a) c⟩) := by
  classical
  refine sectionPair_cartesian_of_pointwise f hS hX _ _ _ ?_
  intro W' τ B x
  let s : (ofAlgSpace (AlgSpace.ofScheme.obj A)).toSchPseudofunctor.obj ⟨B⟩ :=
    ((HodgeAtoms.Stack.ofPresheafHom τ.1.hom).app ⟨B⟩).toFunctor.obj
      (ULift.up (Discrete.mk x))
  let w : X.toSchPseudofunctor.obj ⟨B⟩ :=
    (W'.v.app ⟨B⟩).toFunctor.obj (ULift.up (Discrete.mk x))
  let τi : (f.app ⟨B⟩).toFunctor.obj w ≅
      (a.app ⟨B⟩).toFunctor.obj ((t.app ⟨B⟩).toFunctor.obj s) :=
    ⟨(τ.2.inv.as.app ⟨B⟩).toNatTrans.app (ULift.up (Discrete.mk x)),
      (τ.2.hom.as.app ⟨B⟩).toNatTrans.app (ULift.up (Discrete.mk x)),
      congrArg (fun m => (m.as.app ⟨B⟩).toNatTrans.app (ULift.up (Discrete.mk x)))
        τ.2.inv_hom_id,
      congrArg (fun m => (m.as.app ⟨B⟩).toNatTrans.app (ULift.up (Discrete.mk x)))
        τ.2.hom_inv_id⟩
  let d : CategoricalPullback
      ((TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f a).app ⟨B⟩).toFunctor
      (t.app ⟨B⟩).toFunctor :=
    pastedFibrePoint (f.app ⟨B⟩).toFunctor (a.app ⟨B⟩).toFunctor (t.app ⟨B⟩).toFunctor w s τi
  obtain ⟨eiso⟩ := (R.pointOf_eq_iff (c := R.objOf (R.pointOf d)) (d := d)).mp
    (by rw [R.pointOf_objOf])
  let y : R.space.obj B := R.pointOf d
  obtain ⟨e₁, e₂, hy⟩ := etaleSquarePairCell_point f a t R v c hc B y
  let α := (CategoricalPullback.π₁ (f.app ⟨B⟩).toFunctor (a.app ⟨B⟩).toFunctor).mapIso
    (((CategoricalPullback.π₁
        ((TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f a).app ⟨B⟩).toFunctor
        (t.app ⟨B⟩).toFunctor).mapIso eiso).symm ≪≫ eqToIso e₂)
  have h1 : R.toBase.app B y = τ.1.hom.app B x := by
    refine (R.toBase_pointOf d).trans ?_
    exact Pseudofunctor.ofPresheaf.objEquiv_ofPresheafMap_app_toFunctor_obj _ _
  refine ⟨⟨y, α⟩, ⟨h1, ?_⟩, ?_⟩
  · have hA := pastedFibrePoint_compat (f.app ⟨B⟩).toFunctor (a.app ⟨B⟩).toFunctor
      (t.app ⟨B⟩).toFunctor w s τi (R.objOf y) eiso _ e₂
    have h6 : (t.app ⟨B⟩).toFunctor.map (eqToHom (congrArg
          (fun z : (AlgSpace.ofScheme.obj A).obj.obj B =>
            (ULift.up (Discrete.mk z) :
              (ofAlgSpace (AlgSpace.ofScheme.obj A)).toSchPseudofunctor.obj ⟨B⟩)) h1)) =
        (t.app ⟨B⟩).toFunctor.map (eqToHom e₁.symm) ≫
          (t.app ⟨B⟩).toFunctor.map eiso.hom.snd := by
      exact (congrArg (t.app ⟨B⟩).toFunctor.map
        (presheafPointHom_eq _ (eqToHom e₁.symm ≫ eiso.hom.snd))).trans (Functor.map_comp _ _ _)
    refine (congrArg (fun m => (a.app ⟨B⟩).toFunctor.map m ≫ τi.inv) h6).trans ?_
    refine (congrArg (fun m => m ≫ τi.inv) ((a.app ⟨B⟩).toFunctor.map_comp _ _)).trans
      ((Category.assoc _ _ _).trans ?_)
    refine (congrArg (fun m => (a.app ⟨B⟩).toFunctor.map ((t.app ⟨B⟩).toFunctor.map
      (eqToHom e₁.symm)) ≫ m) hA).trans ?_
    refine Eq.trans ?_ (congrArg (fun m => m ≫ (f.app ⟨B⟩).toFunctor.map α.inv) hy).symm
    exact ((Category.assoc _ _ _).trans (congrArg _ ((Category.assoc _ _ _).trans
      (congrArg _ (Category.assoc _ _ _))))).symm
  · rintro ⟨y', α'⟩ ⟨h1', h2'⟩
    obtain ⟨e₁', e₂', hy'⟩ := etaleSquarePairCell_point f a t R v c hc B y'
    have h1b : R.toBase.app B y' = τ.1.hom.app B x := h1'
    let k : (R.objOf y').snd ≅ s := eqToIso (e₁'.trans
      (congrArg (fun z : (AlgSpace.ofScheme.obj A).obj.obj B =>
        (ULift.up (Discrete.mk z) :
          (ofAlgSpace (AlgSpace.ofScheme.obj A)).toSchPseudofunctor.obj ⟨B⟩)) h1b))
    have H : (a.app ⟨B⟩).toFunctor.map ((t.app ⟨B⟩).toFunctor.map k.hom) ≫ τi.inv =
        (a.app ⟨B⟩).toFunctor.map (R.objOf y').iso.inv ≫ (R.objOf y').fst.iso.inv ≫
          (f.app ⟨B⟩).toFunctor.map (eqToHom e₂').fst ≫ (f.app ⟨B⟩).toFunctor.map α'.inv := by
      have h6 : (t.app ⟨B⟩).toFunctor.map k.hom =
          (t.app ⟨B⟩).toFunctor.map (eqToHom e₁') ≫ (t.app ⟨B⟩).toFunctor.map (eqToHom (congrArg
            (fun z : (AlgSpace.ofScheme.obj A).obj.obj B =>
              (ULift.up (Discrete.mk z) :
                (ofAlgSpace (AlgSpace.ofScheme.obj A)).toSchPseudofunctor.obj ⟨B⟩)) h1b)) := by
        exact (congrArg (t.app ⟨B⟩).toFunctor.map (presheafPointHom_eq _ (eqToHom e₁' ≫
          eqToHom (congrArg (fun z : (AlgSpace.ofScheme.obj A).obj.obj B =>
            (ULift.up (Discrete.mk z) :
              (ofAlgSpace (AlgSpace.ofScheme.obj A)).toSchPseudofunctor.obj ⟨B⟩)) h1b)))).trans
          (Functor.map_comp _ _ _)
      have h7 : (t.app ⟨B⟩).toFunctor.map (eqToHom e₁') ≫
          (t.app ⟨B⟩).toFunctor.map (eqToHom e₁'.symm) = 𝟙 _ := by
        refine (Functor.map_comp _ _ _).symm.trans ?_
        exact (congrArg (t.app ⟨B⟩).toFunctor.map
          (presheafPointHom_eq _ (𝟙 _))).trans ((t.app ⟨B⟩).toFunctor.map_id _)
      have h8 : (a.app ⟨B⟩).toFunctor.map ((t.app ⟨B⟩).toFunctor.map (eqToHom (congrArg
            (fun z : (AlgSpace.ofScheme.obj A).obj.obj B =>
              (ULift.up (Discrete.mk z) :
                (ofAlgSpace (AlgSpace.ofScheme.obj A)).toSchPseudofunctor.obj ⟨B⟩)) h1b))) ≫
          τi.inv =
          ((etaleSquarePairCell (twoFibreProductComm.{u, u + 1} f a) c).hom.as.app
            ⟨B⟩).toNatTrans.app (ULift.up (Discrete.mk y')) ≫
            (f.app ⟨B⟩).toFunctor.map α'.inv := h2'
      have h9 : (a.app ⟨B⟩).toFunctor.map ((t.app ⟨B⟩).toFunctor.map (eqToHom e₁')) ≫
          (a.app ⟨B⟩).toFunctor.map ((t.app ⟨B⟩).toFunctor.map (eqToHom e₁'.symm)) = 𝟙 _ :=
        ((a.app ⟨B⟩).toFunctor.map_comp _ _).symm.trans
          ((congrArg (a.app ⟨B⟩).toFunctor.map h7).trans ((a.app ⟨B⟩).toFunctor.map_id _))
      refine (congrArg (fun m => (a.app ⟨B⟩).toFunctor.map m ≫ τi.inv) h6).trans ?_
      refine (congrArg (fun m => m ≫ τi.inv) ((a.app ⟨B⟩).toFunctor.map_comp _ _)).trans
        ((Category.assoc _ _ _).trans ?_)
      refine (congrArg (fun m => (a.app ⟨B⟩).toFunctor.map ((t.app ⟨B⟩).toFunctor.map
        (eqToHom e₁')) ≫ m) (h8.trans
          (congrArg (fun m => m ≫ (f.app ⟨B⟩).toFunctor.map α'.inv) hy'))).trans ?_
      refine (congrArg (fun m => (a.app ⟨B⟩).toFunctor.map ((t.app ⟨B⟩).toFunctor.map
        (eqToHom e₁')) ≫ m) ((Category.assoc _ _ _).trans (congrArg _ ((Category.assoc _ _ _).trans
          (congrArg _ (Category.assoc _ _ _)))))).trans ?_
      exact (Category.assoc _ _ _).symm.trans
        ((congrArg (fun m => m ≫ _) h9).trans (Category.id_comp _))
    obtain ⟨e', he'⟩ := pastedFibrePoint_iso (f.app ⟨B⟩).toFunctor (a.app ⟨B⟩).toFunctor
      (t.app ⟨B⟩).toFunctor w s τi (R.objOf y') _ e₂' α'.symm k H
    have hq : y' = y := by
      have h := (R.pointOf_eq_iff (c := R.objOf y') (d := d)).mpr ⟨e'⟩
      rwa [R.pointOf_objOf] at h
    subst hq
    have hhom : e'.hom = eiso.hom := (R.subsingleton_hom B _ _).elim _ _
    have h7 : (eqToHom e₂').fst ≫ α'.inv = eiso.hom.fst.fst :=
      he'.symm.trans (congrArg (fun m : R.objOf y ⟶ d => m.fst.fst) hhom)
    have h8 : α'.inv = α.inv := by
      have h9 : α.inv = (eqToHom e₂.symm).fst ≫ eiso.hom.fst.fst := rfl
      have h10 : ∀ (z : CategoricalPullback (f.app ⟨B⟩).toFunctor (a.app ⟨B⟩).toFunctor)
          (e : (R.objOf y).fst = z) (g : z.fst ⟶ w),
          (eqToHom e.symm).fst ≫ (eqToHom e).fst ≫ g = g := by
        intro z e g
        subst e
        simp
      rw [h9, ← h7]
      exact (h10 _ e₂ α'.inv).symm
    have hα : α' = α := by
      exact Iso.ext ((Iso.inv_eq_inv _ _).mp h8)
    rw [hα]

end HodgeAtoms.Stack
