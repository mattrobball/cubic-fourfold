module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.structure_sheaf_comparison
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_finite_locally_free_to_etale_map
public import HodgeAtoms.Nodes.«def».vector_bundle_projective_completion_chart_package.stack_module_direct_sum_public.stackFiniteLocallyFree_pullbackMap
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.big_flat_to_small_etale_canonical
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_symmetric_monoidal.child1
public import Mathlib.Algebra.Category.Grp.Ulift
import HodgeAtoms.Nodes.Concepts.relative_behrend_fantechi_cone_presentation_public.slice_model.realized_cone.flat_sections.flat_pullback_sections
import HodgeAtoms.Nodes.Concepts.relative_behrend_fantechi_cone_presentation_public.slice_model.realized_cone.dual_sections.equivalence_sections

public import HodgeAtoms.Nodes.Concepts.relative_behrend_fantechi_cone_presentation_public.slice_model.realized_cone.dual_sections
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackFiniteLocallyFree_etalePullbackComparison.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part2.stack_finite_locally_free_to_etale_pullback_iso

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

attribute [local instance] CategoryTheory.uliftCategory

theorem pasted_section_isos_naturality {C₁ C₂ C₃ A B : Type*} [Category* C₁] [Category* C₂] [Category* C₃]
    [Category* A] [Category* B] (U : A ⥤ B) (H : C₁ ⥤ C₂) (K : C₂ ⥤ C₃)
    {P₀ P₁ : C₁ᵒᵖ ⥤ A} {Q₀ Q₁ : C₂ᵒᵖ ⥤ A} {E₀ E₁ D₀ D₁ : C₃ᵒᵖ ⥤ B}
    {δ : P₀ ⟶ P₁} {δ' : Q₀ ⟶ Q₁} {ε : E₀ ⟶ E₁} {d : D₀ ⟶ D₁}
    (w₀ : P₀ ≅ H.op ⋙ Q₀) (w₁ : P₁ ≅ H.op ⋙ Q₁)
    (hw : δ ≫ w₁.hom = w₀.hom ≫ Functor.whiskerLeft H.op δ')
    (c₀ : Q₀ ⋙ U ≅ K.op ⋙ E₀) (c₁ : Q₁ ⋙ U ≅ K.op ⋙ E₁)
    (hc : Functor.whiskerRight δ' U ≫ c₁.hom = c₀.hom ≫ Functor.whiskerLeft K.op ε)
    (b₀ : E₀ ≅ D₀) (b₁ : E₁ ≅ D₁) (hb : ε ≫ b₁.hom = b₀.hom ≫ d) :
    let s₀ := Functor.isoWhiskerRight w₀ U ≪≫ Functor.isoWhiskerLeft H.op c₀ ≪≫
      Functor.isoWhiskerLeft (H ⋙ K).op b₀
    let s₁ := Functor.isoWhiskerRight w₁ U ≪≫ Functor.isoWhiskerLeft H.op c₁ ≪≫
      Functor.isoWhiskerLeft (H ⋙ K).op b₁
    Functor.whiskerRight δ U ≫ s₁.hom = s₀.hom ≫ Functor.whiskerLeft (H ⋙ K).op d := by
  intro s₀ s₁
  refine NatTrans.ext (funext fun x => ?_)
  have h1 : δ.app x ≫ w₁.hom.app x = w₀.hom.app x ≫ δ'.app (H.op.obj x) :=
    NatTrans.congr_app hw x
  have h2 : U.map (δ'.app (H.op.obj x)) ≫ c₁.hom.app (H.op.obj x) =
      c₀.hom.app (H.op.obj x) ≫ ε.app (K.op.obj (H.op.obj x)) :=
    NatTrans.congr_app hc (H.op.obj x)
  have h3 : ε.app (K.op.obj (H.op.obj x)) ≫ b₁.hom.app (K.op.obj (H.op.obj x)) =
      b₀.hom.app (K.op.obj (H.op.obj x)) ≫ d.app (K.op.obj (H.op.obj x)) :=
    NatTrans.congr_app hb _
  change U.map (δ.app x) ≫ U.map (w₁.hom.app x) ≫ c₁.hom.app (H.op.obj x) ≫
      b₁.hom.app (K.op.obj (H.op.obj x)) =
    (U.map (w₀.hom.app x) ≫ c₀.hom.app (H.op.obj x) ≫ b₀.hom.app (K.op.obj (H.op.obj x))) ≫
      d.app (K.op.obj (H.op.obj x))
  rw [← U.map_comp_assoc, h1, U.map_comp_assoc, reassoc_of% h2, h3]
  simp only [Category.assoc]

variable {S : Scheme.{0}} (F : Pseudofunctor (LocallyDiscrete (Over S)ᵒᵖ) Cat.{0, 1})
  (hF : ∀ U : (Over S)ᵒᵖ, IsGroupoid (F.obj ⟨U⟩))
  (hStk : F.IsStack (Scheme.fppfTopology.over S))
  (site : @StackBigFlatSite S F (fun T => hF (op T)))

set_option quotPrecheck false
local notation "Msl" => (StackOver.ofSlice F hF hStk).X
local notation "Rfl" => site.structureSheafAsSmall.{0, 1, 1}
local notation "Rsl" => structureSheafCommRing (sliceExtension F)
local notation "basePts" => sliceExtensionTotalComparison F ⋙ (AsSmall.up : _ ⥤ AsSmall.{1} F.CoGrothendieck)
local notation "comm(" X ")" => SheafOfModules.restrictScalars (structureSheafComparison X).hom

theorem exists_markedFlatSections {X : StackInGroupoids.{0}} (hX : IsDeligneMumford X)
    (hM : IsDeligneMumford Msl)
    (v : Sheaf.RingedToposMorphism Rsl Rfl)
    (hv : IsCanonicalBigFlatToSmallEtaleRingedTopos F hF hStk site hM v)
    (e : Bicategory.Equivalence (Msl).toSchPseudofunctor X.toSchPseudofunctor) :
    let b := Pseudofunctor.CoGrothendieck.map e.inv ⋙ basePts
    let L := comm(X) ⋙ Sheaf.modulePullback (structureSheafCommRing X.toSchPseudofunctor)
      Rsl (inducedEtaleRingedToposMorphism e.hom hX hM) ⋙ Sheaf.modulePullback Rsl Rfl v
    ∃ c : ∀ N : StackFiniteLocallyFreeModule X, N.carrier.val.presheaf ⋙
        AddCommGrpCat.uliftFunctor.{1} ≅ b.op ⋙ (L.obj (stackFiniteLocallyFree_toEtale N)).val.presheaf,
      (∀ (N M : StackFiniteLocallyFreeModule X) (δ : N.carrier ⟶ M.carrier)
          (x : X.toSchPseudofunctor.CoGrothendieck) (m : N.carrier.val.obj (op x)),
        (L.map (stackFiniteLocallyFree_toEtaleMap δ)).val.app (op (b.obj x))
            ((c N).hom.app (op x) (ULift.up m)) =
          (c M).hom.app (op x) (ULift.up (δ.val.app (op x) m))) ∧
      ∀ (N : StackFiniteLocallyFreeModule X) (x : X.toSchPseudofunctor.CoGrothendieck),
        ∃ h : (Rfl).obj.obj (op (b.obj x)) = CommRingCat.of (ULift.{1} (Scheme.Γ.obj (op x.base))),
          ∀ (a : (ringCatSheaf (StackBigFlatSite.structureSheaf X.toSchPseudofunctor
              X.isGroupoid)).obj.obj (op x)) (m : N.carrier.val.obj (op x)),
            (c N).hom.app (op x) (ULift.up (a • m)) =
              (show (ringCatSheaf Rfl).obj.obj (op (b.obj x)) from
                eqToHom h.symm (ULift.up a)) •
                (show (L.obj (stackFiniteLocallyFree_toEtale N)).val.obj (op (b.obj x)) from
                  (c N).hom.app (op x) (ULift.up m)) := by
  intro b L
  obtain ⟨c, hc, hcs⟩ := exists_flatPullback_sections F hF hStk site hM v hv
  obtain ⟨w, hw, hws⟩ := exists_equivalence_sections e
  let T := Sheaf.modulePullback (structureSheafCommRing X.toSchPseudofunctor)
    Rsl (inducedEtaleRingedToposMorphism e.hom hX hM)
  let pull := Sheaf.modulePullback Rsl Rfl v
  let G := pull ⋙ SheafOfModules.toSheaf (ringCatSheaf Rfl) ⋙ sheafToPresheaf _ _
  let iso (N : StackFiniteLocallyFreeModule X) :
      comm(Msl).obj (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback e.hom N)) ≅
        T.obj (comm(X).obj (stackFiniteLocallyFree_toEtale N)) := by
    have := stackFiniteLocallyFree_etalePullbackComparison_iso e.hom hX hM N
    exact (asIso (stackFiniteLocallyFree_etalePullbackComparison e.hom hX hM N)).symm
  let s (N : StackFiniteLocallyFreeModule X) :=
    Functor.isoWhiskerRight (w N) AddCommGrpCat.uliftFunctor.{1} ≪≫
    Functor.isoWhiskerLeft (Pseudofunctor.CoGrothendieck.map e.inv).op
      (c (stackFiniteLocallyFree_pullback e.hom N)) ≪≫
    Functor.isoWhiskerLeft b.op (G.mapIso (iso N))
  refine ⟨s, ?_, ?_⟩
  · intro N M δ x m
    have h : comm(Msl).map (stackFiniteLocallyFree_toEtaleMap (stackFiniteLocallyFree_pullbackMap e.hom δ)) ≫
        (iso M).hom = (iso N).hom ≫ T.map (comm(X).map (stackFiniteLocallyFree_toEtaleMap δ)) := by
      have flip {A : Type 2} [Category.{1} A] {a b c d : A} (s : a ≅ b) (t : c ≅ d)
          (f : a ⟶ c) (g : b ⟶ d) (h : s.inv ≫ f = g ≫ t.inv) :
          f ≫ t.hom = s.hom ≫ g := by
        rw [← s.inv_comp_eq, ← Category.assoc, h, Category.assoc, t.inv_hom_id, Category.comp_id]
      exact flip (iso N) (iso M) _ _
        (stackFiniteLocallyFree_etalePullbackComparison_naturality e.hom hX hM δ).symm
    have hs := pasted_section_isos_naturality AddCommGrpCat.uliftFunctor.{1}
      (Pseudofunctor.CoGrothendieck.map e.inv) (basePts)
      (w N) (w M) (hw δ) (c _) (c _) (hc (stackFiniteLocallyFree_pullbackMap e.hom δ))
      (G.mapIso (iso N)) (G.mapIso (iso M)) (functor_map_iso_square G (iso N) (iso M) h)
    exact (ConcreteCategory.congr_hom (NatTrans.congr_app hs (op x)) (ULift.up m)).symm
  intro N x
  let y := (Pseudofunctor.CoGrothendieck.map e.inv).obj x
  refine ⟨structureSheafAsSmall_obj_eq F hF site y, fun a m => ?_⟩
  refine (congrArg (fun t => (pull.map (iso N).hom).val.app (op ((basePts).obj y))
      ((c (stackFiniteLocallyFree_pullback e.hom N)).hom.app (op y) (ULift.up t)))
    (hws N x a m)).trans ?_
  refine (congrArg ((pull.map (iso N).hom).val.app _) (hcs _ y
    (structureSheafAsSmall_obj_eq F hF site y) a _)).trans ?_
  exact map_smul ((pull.map (iso N).hom).val.app _).hom _ _

end HodgeAtoms.Stack
